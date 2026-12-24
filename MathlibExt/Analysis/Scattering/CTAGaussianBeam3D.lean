/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D

/-!
# Gaussian-beam algebra for the curved CTA Carleman operator (DKSU rung 3b, part 1)

The curved DKSU argument needs approximate solutions `b = e^{i τ Ψ} a` of
`P_τ b ≈ 0`, where `P_τ = ctaCarlemanOp μ τ` is the conjugated operator
`P_τ w = Δ_g w + τ² w + 2 τ ∂₀ w` and `Δ_g = ∂₀² + e^{-2μ}(∂₁² + ∂₂²)`.
This file proves the exact algebra those Gaussian beams rest on. It does no geometry.

* `ctaLaplacian_beam`: the exact WKB expansion
  `Δ_g (e^{iτΨ} a) = e^{iτΨ} (Δ_g a + i τ (2 ⟨∇Ψ, ∇a⟩_g + Δ_g Ψ · a)
    − τ² ⟨∇Ψ, ∇Ψ⟩_g a)`,
  with the complex bilinear (not Hermitian) pairing `ctaGradPair`.
* `ctaCarlemanOp_beam`: the same for `P_τ`, sorted by powers of `τ`: the `τ²` coefficient is
  the eikonal defect `1 − ⟨∇Ψ, ∇Ψ⟩_g + 2 i ∂₀Ψ`, the `τ` coefficient is the transport
  defect.
* `ctaCarlemanOp_star` and `ctaCarlemanOp_neg_of_dx0_eq_zero`: `P_τ` is a real operator, and
  for `x₀`-independent `w`, `P_{-τ} w = P_τ w`. Hence `conj (e^{iτψ} α₀)` with `ψ, α₀`
  independent of `x₀` is a beam for `P_{-τ}` with the same residual
  (`ctaCarlemanOp_neg_star_beam`).
* `beam_mul_star_beam`: `e^{iτΨ} · conj (e^{iτΨ}) = e^{-2 τ Im Ψ}`, the Gaussian weight of
  the product `b₁ b₂`.
* `sqrt_weighted_integral_add_le`, `sqrt_weighted_integral_mul_le`,
  `sqrt_weighted_integral_sub_mul_le`: Minkowski in `L²(Q_L, e^{2μ} dx)` and the bound for the
  potential term, so `‖(P_τ − q) b‖ ≤ ‖P_τ b‖ + M_q ‖b‖` and the potential costs only
  `O(1)`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeam3D

open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open scoped RealInnerProductSpace

/-! ## Directional-derivative helpers -/

private lemma contDiff_dirDeriv_one {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (j : Fin 3) :
    ContDiff ℝ 1 (dirDeriv b3 j f) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  exact (ContinuousLinearMap.apply ℝ ℂ (b3 j)).contDiff.comp hf1

/-- Chain rule for `exp ∘ f` along a basis direction. -/
lemma dirDeriv_cexp {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    dirDeriv b3 j (fun y => Complex.exp (f y)) x = Complex.exp (f x) * dirDeriv b3 j f x := by
  unfold dirDeriv
  rw [hf.hasFDerivAt.cexp.fderiv]
  rfl

/-- `∂_j (c · f) = c · ∂_j f` for a complex constant `c`. -/
lemma dirDeriv_const_mul' (c : ℂ) {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (j : Fin 3) :
    dirDeriv b3 j (fun y => c * f y) x = c * dirDeriv b3 j f x := by
  rw [dirDeriv_mul b3 j (differentiableAt_const c) hf]
  unfold dirDeriv
  rw [fderiv_const_apply]
  simp

/-- `∂_j (conj f) = conj (∂_j f)`. -/
lemma dirDeriv_star' {f : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    dirDeriv b3 j (fun y => star (f y)) x = star (dirDeriv b3 j f x) := by
  unfold dirDeriv
  have h1 := Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (Complex.conjCLE ∘ f) x (b3 j) = _
  rw [h1.fderiv]; rfl

/-! ## The exact WKB expansion of `Δ_g` and `P_τ` -/

/-- Complex bilinear CTA gradient pairing
`⟨∇f, ∇g⟩_g = ∂₀f ∂₀g + e^{-2μ} (∂₁f ∂₁g + ∂₂f ∂₂g)`
(no complex conjugation). -/
noncomputable def ctaGradPair (μ : R2 → ℝ) (f g : R3 → ℂ) (x : R3) : ℂ :=
  dirDeriv b3 0 f x * dirDeriv b3 0 g x +
    ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ) *
      (dirDeriv b3 1 f x * dirDeriv b3 1 g x + dirDeriv b3 2 f x * dirDeriv b3 2 g x)

/-- The beam phase factor `e^{i τ Ψ(x)}`. -/
noncomputable def beamExp (τ : ℝ) (Ψ : R3 → ℂ) (x : R3) : ℂ :=
  Complex.exp (Complex.I * (τ : ℂ) * Ψ x)

private lemma differentiable_beamExp {τ : ℝ} {Ψ : R3 → ℂ} (hΨ : ContDiff ℝ 2 Ψ) :
    Differentiable ℝ (beamExp τ Ψ) := fun x =>
  ((differentiableAt_const _).mul (hΨ.differentiable (by norm_num) x)).cexp

private lemma contDiff_beamExp {τ : ℝ} {Ψ : R3 → ℂ} (hΨ : ContDiff ℝ 2 Ψ) :
    ContDiff ℝ 2 (beamExp τ Ψ) :=
  (contDiff_const.mul hΨ).cexp

private lemma dirDeriv_beamExp {τ : ℝ} {Ψ : R3 → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (j : Fin 3)
    (x : R3) :
    dirDeriv b3 j (beamExp τ Ψ) x =
      beamExp τ Ψ x * (Complex.I * (τ : ℂ) * dirDeriv b3 j Ψ x) := by
  have hΨx : DifferentiableAt ℝ Ψ x := hΨ.differentiable (by norm_num) x
  have h := dirDeriv_cexp (f := fun y => Complex.I * (τ : ℂ) * Ψ y)
    ((differentiableAt_const _).mul hΨx) j
  rw [dirDeriv_const_mul' _ hΨx] at h
  exact h

/-- First derivative of a beam: `∂_j (e^{iτΨ} a) = e^{iτΨ} (i τ ∂_jΨ · a + ∂_j a)`. -/
lemma dirDeriv_beam {τ : ℝ} {Ψ a : R3 → ℂ} (hΨ : ContDiff ℝ 2 Ψ) (ha : ContDiff ℝ 2 a)
    (j : Fin 3) :
    dirDeriv b3 j (fun y => beamExp τ Ψ y * a y) =
      fun x => beamExp τ Ψ x *
        (Complex.I * (τ : ℂ) * dirDeriv b3 j Ψ x * a x + dirDeriv b3 j a x) := by
  funext x
  have hΨx : DifferentiableAt ℝ Ψ x := hΨ.differentiable (by norm_num) x
  have hax : DifferentiableAt ℝ a x := ha.differentiable (by norm_num) x
  rw [dirDeriv_mul b3 j (differentiable_beamExp hΨ x) hax, dirDeriv_beamExp hΨ j x]; ring

/-- Second derivative of a beam along one direction:
`∂_j² (e^{iτΨ} a) = e^{iτΨ} (∂_j² a + i τ (2 ∂_jΨ ∂_j a + ∂_j²Ψ a)
  − τ² (∂_jΨ)² a)`. -/
lemma dirDeriv_dirDeriv_beam {τ : ℝ} {Ψ a : R3 → ℂ} (hΨ : ContDiff ℝ 2 Ψ)
    (ha : ContDiff ℝ 2 a) (j : Fin 3) (x : R3) :
    dirDeriv b3 j (dirDeriv b3 j (fun y => beamExp τ Ψ y * a y)) x =
      beamExp τ Ψ x *
        (dirDeriv b3 j (dirDeriv b3 j a) x +
          Complex.I * (τ : ℂ) *
            (2 * dirDeriv b3 j Ψ x * dirDeriv b3 j a x +
              dirDeriv b3 j (dirDeriv b3 j Ψ) x * a x) -
          (τ : ℂ) ^ 2 * dirDeriv b3 j Ψ x ^ 2 * a x) := by
  rw [dirDeriv_beam hΨ ha j]
  have hΨx : DifferentiableAt ℝ Ψ x := hΨ.differentiable (by norm_num) x
  have hax : DifferentiableAt ℝ a x := ha.differentiable (by norm_num) x
  have hdΨ : DifferentiableAt ℝ (dirDeriv b3 j Ψ) x :=
    (contDiff_dirDeriv_one hΨ j).differentiable one_ne_zero x
  have hda : DifferentiableAt ℝ (dirDeriv b3 j a) x :=
    (contDiff_dirDeriv_one ha j).differentiable one_ne_zero x
  have hprod :
      DifferentiableAt ℝ (fun y => Complex.I * (τ : ℂ) * dirDeriv b3 j Ψ y * a y) x :=
    ((differentiableAt_const _).mul hdΨ).mul hax
  have hsumd : DifferentiableAt ℝ
      (fun y => Complex.I * (τ : ℂ) * dirDeriv b3 j Ψ y * a y + dirDeriv b3 j a y) x :=
    hprod.add hda
  rw [dirDeriv_mul b3 j (f := beamExp τ Ψ)
    (g := fun y => Complex.I * (τ : ℂ) * dirDeriv b3 j Ψ y * a y + dirDeriv b3 j a y)
    (differentiable_beamExp hΨ x) hsumd]
  have hE := dirDeriv_beamExp hΨ j x (τ := τ)
  have hsum : dirDeriv b3 j
      (fun y => Complex.I * (τ : ℂ) * dirDeriv b3 j Ψ y * a y + dirDeriv b3 j a y) x =
      Complex.I * (τ : ℂ) *
          (dirDeriv b3 j (dirDeriv b3 j Ψ) x * a x + dirDeriv b3 j Ψ x * dirDeriv b3 j a x) +
        dirDeriv b3 j (dirDeriv b3 j a) x := by
    change fderiv ℝ _ x (b3 j) = _
    rw [fderiv_fun_add hprod hda]
    change dirDeriv b3 j (fun y => Complex.I * (τ : ℂ) * dirDeriv b3 j Ψ y * a y) x +
      dirDeriv b3 j (dirDeriv b3 j a) x = _
    rw [dirDeriv_mul b3 j (f := fun y => Complex.I * (τ : ℂ) * dirDeriv b3 j Ψ y) (g := a)
        ((differentiableAt_const _).mul hdΨ) hax,
      dirDeriv_const_mul' _ hdΨ]
    unfold dirDeriv; ring
  rw [hE, hsum]; ring_nf; rw [Complex.I_sq]; ring

/-- **Exact WKB expansion of the curved CTA Laplacian on a beam:**
`Δ_g (e^{iτΨ} a) = e^{iτΨ} (Δ_g a + i τ (2 ⟨∇Ψ, ∇a⟩_g + Δ_g Ψ · a)
  − τ² ⟨∇Ψ, ∇Ψ⟩_g a)`. -/
theorem ctaLaplacian_beam (μ : R2 → ℝ) {τ : ℝ} {Ψ a : R3 → ℂ} (hΨ : ContDiff ℝ 2 Ψ)
    (ha : ContDiff ℝ 2 a) (x : R3) :
    ctaLaplacian μ (fun y => beamExp τ Ψ y * a y) x =
      beamExp τ Ψ x *
        (ctaLaplacian μ a x +
          Complex.I * (τ : ℂ) * (2 * ctaGradPair μ Ψ a x + ctaLaplacian μ Ψ x * a x) -
          (τ : ℂ) ^ 2 * ctaGradPair μ Ψ Ψ x * a x) := by
  unfold ctaLaplacian ctaGradPair
  rw [dirDeriv_dirDeriv_beam hΨ ha 0 x, dirDeriv_dirDeriv_beam hΨ ha 1 x,
    dirDeriv_dirDeriv_beam hΨ ha 2 x]
  ring

/-- **Exact WKB expansion of `P_τ = ctaCarlemanOp μ τ` on a beam, by powers of `τ`:**
`P_τ (e^{iτΨ} a) = e^{iτΨ} (τ² (1 − ⟨∇Ψ, ∇Ψ⟩_g + 2 i ∂₀Ψ) a
  + τ (2 ∂₀ a + i (2 ⟨∇Ψ, ∇a⟩_g + Δ_g Ψ · a)) + Δ_g a)`.
The `τ²` coefficient is the eikonal defect, the `τ` coefficient the transport defect. -/
theorem ctaCarlemanOp_beam (μ : R2 → ℝ) {τ : ℝ} {Ψ a : R3 → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (ha : ContDiff ℝ 2 a) (x : R3) :
    ctaCarlemanOp μ τ (fun y => beamExp τ Ψ y * a y) x =
      beamExp τ Ψ x *
        ((τ : ℂ) ^ 2 * (1 - ctaGradPair μ Ψ Ψ x + 2 * Complex.I * dirDeriv b3 0 Ψ x) * a x +
          (τ : ℂ) * (2 * dirDeriv b3 0 a x +
            Complex.I * (2 * ctaGradPair μ Ψ a x + ctaLaplacian μ Ψ x * a x)) +
          ctaLaplacian μ a x) := by
  unfold ctaCarlemanOp
  rw [ctaLaplacian_beam μ hΨ ha x, congrFun (dirDeriv_beam hΨ ha 0) x]
  push_cast
  ring

/-! ## Reality of `P_τ` and the second beam -/

private lemma dirDeriv_star_fun {f : R3 → ℂ} (hf : Differentiable ℝ f) (j : Fin 3) :
    dirDeriv b3 j (fun y => star (f y)) = fun x => star (dirDeriv b3 j f x) :=
  funext fun x => dirDeriv_star' (hf x) j

/-- `Δ_g` is a real operator: `Δ_g (conj w) = conj (Δ_g w)`. -/
theorem ctaLaplacian_star (μ : R2 → ℝ) {w : R3 → ℂ} (hw : ContDiff ℝ 2 w) (x : R3) :
    ctaLaplacian μ (fun y => star (w y)) x = star (ctaLaplacian μ w x) := by
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hd : ∀ j : Fin 3, dirDeriv b3 j (dirDeriv b3 j (fun y => star (w y))) x =
      star (dirDeriv b3 j (dirDeriv b3 j w) x) := fun j => by
    rw [dirDeriv_star_fun hw1 j]
    exact dirDeriv_star' ((contDiff_dirDeriv_one hw j).differentiable one_ne_zero x) j
  unfold ctaLaplacian
  rw [hd 0, hd 1, hd 2]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]

/-- `P_τ` is a real operator: `P_τ (conj w) = conj (P_τ w)`. -/
theorem ctaCarlemanOp_star (μ : R2 → ℝ) (τ : ℝ) {w : R3 → ℂ} (hw : ContDiff ℝ 2 w)
    (x : R3) :
    ctaCarlemanOp μ τ (fun y => star (w y)) x = star (ctaCarlemanOp μ τ w x) := by
  unfold ctaCarlemanOp
  rw [ctaLaplacian_star μ hw x, dirDeriv_star' (hw.differentiable (by norm_num) x) 0]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]

/-- For `x₀`-independent `w` (`∂₀ w ≡ 0`), `P_{-τ} w = P_τ w`. -/
theorem ctaCarlemanOp_neg_of_dx0_eq_zero (μ : R2 → ℝ) (τ : ℝ) {w : R3 → ℂ} (x : R3)
    (h0 : dirDeriv b3 0 w x = 0) :
    ctaCarlemanOp μ (-τ) w x = ctaCarlemanOp μ τ w x := by
  unfold ctaCarlemanOp
  rw [h0]; push_cast; ring

/-- Functions of the transversal variable alone have `∂₀ = 0`. -/
lemma dirDeriv_zero_comp_yz2 {f : R2 → ℂ} (hf : Differentiable ℝ f) (x : R3) :
    dirDeriv b3 0 (fun y => f (yz2 y)) x = 0 := by
  change fderiv ℝ (f ∘ yz2) x (b3 0) = 0
  have hyz : HasFDerivAt yz2 (fderiv ℝ yz2 x) x :=
    (contDiff_yz2.differentiable (by simp) x).hasFDerivAt
  rw [((hf (yz2 x)).hasFDerivAt.comp x hyz).fderiv]
  have hlin : (fun t : ℝ => yz2 (x + t • b3 0)) = fun _ => yz2 x := by
    funext t; ext j
    fin_cases j <;> simp [yz2, mk2, b3, EuclideanSpace.basisFun_apply]
  have hd0 : fderiv ℝ yz2 x (b3 0) = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => yz2 (x + t • b3 0)) (fderiv ℝ yz2 x (b3 0)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add x
      have hyz0 : HasFDerivAt yz2 (fderiv ℝ yz2 x) (x + (0 : ℝ) • b3 0) := by
        simpa only [zero_smul, add_zero] using hyz
      exact hyz0.comp_hasDerivAt 0 hl
    rw [hlin] at h1
    exact h1.unique (hasDerivAt_const 0 _)
  rw [ContinuousLinearMap.comp_apply, hd0, map_zero]

/-- **Second beam for `P_{-τ}`:** if `ψ, α₀` depend only on the transversal variable, then
`conj (e^{iτψ} α₀)` is a beam for `P_{-τ}` with residual the conjugate of the `P_τ` residual:
`P_{-τ} (conj (e^{iτΨ} α₀)) = conj (P_τ (e^{iτΨ} α₀))` for `Ψ = ψ ∘ yz2` and
`α₀ = α ∘ yz2`. -/
theorem ctaCarlemanOp_neg_star_beam (μ : R2 → ℝ) (τ : ℝ) {ψ α : R2 → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (hα : ContDiff ℝ 2 α) (x : R3) :
    ctaCarlemanOp μ (-τ)
        (fun y => star (beamExp τ (fun z => ψ (yz2 z)) y * α (yz2 y))) x =
      star (ctaCarlemanOp μ τ (fun y => beamExp τ (fun z => ψ (yz2 z)) y * α (yz2 y)) x) := by
  have hΨ : ContDiff ℝ 2 (fun z => ψ (yz2 z)) := hψ.comp (contDiff_yz2.of_le le_top)
  have ha : ContDiff ℝ 2 (fun z => α (yz2 z)) := hα.comp (contDiff_yz2.of_le le_top)
  have hb : ContDiff ℝ 2 (fun y => beamExp τ (fun z => ψ (yz2 z)) y * α (yz2 y)) :=
    (contDiff_beamExp hΨ).mul ha
  -- the conjugated beam is again a function of `yz2` alone
  have hfac : (fun y => star (beamExp τ (fun z => ψ (yz2 z)) y * α (yz2 y))) =
      fun y =>
        (fun q : R2 => star (Complex.exp (Complex.I * (τ : ℂ) * ψ q) * α q)) (yz2 y) := by
    funext y; rfl
  have hdiff : Differentiable ℝ
      (fun q : R2 => star (Complex.exp (Complex.I * (τ : ℂ) * ψ q) * α q)) := by
    have h1 :
        Differentiable ℝ (fun q : R2 => Complex.exp (Complex.I * (τ : ℂ) * ψ q) * α q) :=
      fun q => (((differentiableAt_const _).mul (hψ.differentiable (by norm_num) q)).cexp).mul
        (hα.differentiable (by norm_num) q)
    exact fun q => (Complex.conjCLE.differentiableAt).comp q (h1 q)
  rw [ctaCarlemanOp_neg_of_dx0_eq_zero μ τ x (by rw [hfac]; exact dirDeriv_zero_comp_yz2 hdiff x)]
  exact ctaCarlemanOp_star μ τ hb x

/-- **Gaussian product of the two beams:** `e^{iτΨ} · conj (e^{iτΨ}) = e^{-2 τ Im Ψ}`. -/
theorem beam_mul_star_beam (τ : ℝ) (Ψ : R3 → ℂ) (x : R3) :
    beamExp τ Ψ x * star (beamExp τ Ψ x) = ((Real.exp (-2 * τ * (Ψ x).im) : ℝ) : ℂ) := by
  unfold beamExp
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  rw [show Complex.I * (τ : ℂ) * Ψ x + (starRingEnd ℂ) (Complex.I * (τ : ℂ) * Ψ x) =
      (((-2 * τ * (Ψ x).im) : ℝ) : ℂ) by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]; ring
    · simp [Complex.mul_re, Complex.mul_im]]
  rw [Complex.ofReal_exp]

/-! ## Weighted `L²(Q_L, e^{2μ})` triangle inequality and the potential term -/

private lemma integrableOn_box_real (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) volume := by
  have hsub : boxSetND b3 L ⊆
      boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2)) := by
    intro x hx
    refine ⟨fun j => ⟪b3 j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
    rw [boxCoordEquiv_apply]
    have hrepr : WithLp.toLp 2 (fun j => ⟪b3 j, x⟫) = b3.repr x := by
      ext j; rw [b3.repr_apply_apply]
    rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
  have hK : IsCompact
      (boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (b3.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)))
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

private lemma exp_two_mul_eq_sq (r : ℝ) : Real.exp (2 * r) = Real.exp r ^ 2 := by
  rw [sq, ← Real.exp_add]; congr 1; ring

/-- **Minkowski in `L²(Q_L, e^{2μ} dx)`:** for continuous `f, g`,
`‖f + g‖ ≤ ‖f‖ + ‖g‖` in the weighted `L²` norm used by the DKSU limit theorem. -/
theorem sqrt_weighted_integral_add_le (L : ℝ) {μ : R2 → ℝ} (hμ : Continuous μ)
    {f g : R3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Real.sqrt (∫ x in boxSetND b3 L, ‖f x + g x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
      Real.sqrt (∫ x in boxSetND b3 L, ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) +
        Real.sqrt (∫ x in boxSetND b3 L, ‖g x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := by
  have hE : Continuous (fun x : R3 => Real.exp (μ (yz2 x))) :=
    Real.continuous_exp.comp (hμ.comp contDiff_yz2.continuous)
  set nf : R3 → ℝ := fun x => ‖f x‖ * Real.exp (μ (yz2 x))
  set ng : R3 → ℝ := fun x => ‖g x‖ * Real.exp (μ (yz2 x))
  have hnf : Continuous nf := hf.norm.mul hE
  have hng : Continuous ng := hg.norm.mul hE
  have hsqf : ∀ x, ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) = nf x ^ 2 := fun x => by
    simp only [nf]; rw [exp_two_mul_eq_sq]; ring
  have hsqg : ∀ x, ‖g x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) = ng x ^ 2 := fun x => by
    simp only [ng]; rw [exp_two_mul_eq_sq]; ring
  simp_rw [hsqf, hsqg]
  set A := ∫ x in boxSetND b3 L, nf x ^ 2
  set C := ∫ x in boxSetND b3 L, ng x ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hcs := sq_integral_mul_le_boxSetND b3 L hnf hng
  have hB : ∫ x in boxSetND b3 L, nf x * ng x ≤ Real.sqrt A * Real.sqrt C := by
    have h := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hA] at h
    exact (le_abs_self _).trans h
  have hpt : ∀ x ∈ boxSetND b3 L, ‖f x + g x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤
      nf x ^ 2 + 2 * (nf x * ng x) + ng x ^ 2 := fun x _ => by
    have htri : ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    have h0 : 0 ≤ ‖f x + g x‖ := norm_nonneg _
    have hsq : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ h0 htri 2
    have hEp : 0 ≤ Real.exp (2 * μ (yz2 x)) := (Real.exp_pos _).le
    calc ‖f x + g x‖ ^ 2 * Real.exp (2 * μ (yz2 x))
        ≤ (‖f x‖ + ‖g x‖) ^ 2 * Real.exp (2 * μ (yz2 x)) :=
          mul_le_mul_of_nonneg_right hsq hEp
      _ = nf x ^ 2 + 2 * (nf x * ng x) + ng x ^ 2 := by
          simp only [nf, ng]; rw [exp_two_mul_eq_sq]; ring
  have hint_l : IntegrableOn (fun x => ‖f x + g x‖ ^ 2 * Real.exp (2 * μ (yz2 x)))
      (boxSetND b3 L) volume :=
    integrableOn_box_real L (((hf.add hg).norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (hμ.comp contDiff_yz2.continuous))))
  have hi1 : IntegrableOn (fun x => nf x ^ 2) (boxSetND b3 L) volume :=
    integrableOn_box_real L (hnf.pow 2)
  have hi2 : IntegrableOn (fun x => 2 * (nf x * ng x)) (boxSetND b3 L) volume :=
    integrableOn_box_real L (continuous_const.mul (hnf.mul hng))
  have hi3 : IntegrableOn (fun x => ng x ^ 2) (boxSetND b3 L) volume :=
    integrableOn_box_real L (hng.pow 2)
  have hi12 : IntegrableOn (fun x => nf x ^ 2 + 2 * (nf x * ng x)) (boxSetND b3 L) volume :=
    integrableOn_box_real L ((hnf.pow 2).add (continuous_const.mul (hnf.mul hng)))
  have hi123 : IntegrableOn (fun x => nf x ^ 2 + 2 * (nf x * ng x) + ng x ^ 2)
      (boxSetND b3 L) volume :=
    integrableOn_box_real L (((hnf.pow 2).add (continuous_const.mul (hnf.mul hng))).add
      (hng.pow 2))
  have hmono : ∫ x in boxSetND b3 L, ‖f x + g x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤
      ∫ x in boxSetND b3 L, (nf x ^ 2 + 2 * (nf x * ng x) + ng x ^ 2) :=
    setIntegral_mono_on hint_l hi123 (measurableSet_boxSetND b3 L) hpt
  rw [integral_add (f := fun x => nf x ^ 2 + 2 * (nf x * ng x)) (g := fun x => ng x ^ 2)
    hi12 hi3, integral_add (f := fun x => nf x ^ 2) (g := fun x => 2 * (nf x * ng x))
    hi1 hi2, integral_const_mul] at hmono
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc ∫ x in boxSetND b3 L, ‖f x + g x‖ ^ 2 * Real.exp (2 * μ (yz2 x))
      ≤ A + 2 * (∫ x in boxSetND b3 L, nf x * ng x) + C := hmono
    _ ≤ A + 2 * (Real.sqrt A * Real.sqrt C) + C := by linarith
    _ = (Real.sqrt A + Real.sqrt C) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hC]; ring

/-- **Potential term in `L²(Q_L, e^{2μ} dx)`:** if `‖q‖ ≤ M` on `Q_L` then
`‖q b‖ ≤ M ‖b‖`. -/
theorem sqrt_weighted_integral_mul_le {L M : ℝ} (hM : 0 ≤ M) {μ : R2 → ℝ}
    (hμ : Continuous μ)
    {q b : R3 → ℂ} (hq : Continuous q) (hb : Continuous b)
    (hq_bd : ∀ x ∈ boxSetND b3 L, ‖q x‖ ≤ M) :
    Real.sqrt (∫ x in boxSetND b3 L, ‖q x * b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
      M * Real.sqrt (∫ x in boxSetND b3 L, ‖b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := by
  have hW : Continuous (fun x : R3 => Real.exp (2 * μ (yz2 x))) :=
    Real.continuous_exp.comp (continuous_const.mul (hμ.comp contDiff_yz2.continuous))
  have hint_l : IntegrableOn (fun x => ‖q x * b x‖ ^ 2 * Real.exp (2 * μ (yz2 x)))
      (boxSetND b3 L) volume :=
    integrableOn_box_real L (((hq.mul hb).norm.pow 2).mul hW)
  have hint_r : IntegrableOn (fun x => M ^ 2 * (‖b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))))
      (boxSetND b3 L) volume :=
    integrableOn_box_real L (continuous_const.mul ((hb.norm.pow 2).mul hW))
  have hpt : ∀ x ∈ boxSetND b3 L, ‖q x * b x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤
      M ^ 2 * (‖b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := fun x hx => by
    rw [norm_mul, mul_pow, ← mul_assoc]
    have h1 : ‖q x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hq_bd x hx) 2
    have h2 : 0 ≤ ‖b x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have hmono := setIntegral_mono_on hint_l hint_r (measurableSet_boxSetND b3 L) hpt
  rw [integral_const_mul] at hmono
  calc Real.sqrt (∫ x in boxSetND b3 L, ‖q x * b x‖ ^ 2 * Real.exp (2 * μ (yz2 x)))
      ≤ Real.sqrt (M ^ 2 * ∫ x in boxSetND b3 L, ‖b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) :=
        Real.sqrt_le_sqrt hmono
    _ = M * Real.sqrt (∫ x in boxSetND b3 L, ‖b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

/-- **The potential costs only `O(1)`:** in `L²(Q_L, e^{2μ} dx)`,
`‖(P b) − q b‖ ≤ ‖P b‖ + M ‖b‖` whenever `‖q‖ ≤ M` on `Q_L`. With `‖b‖ ≤ B` uniformly, an `O(√τ)`
bound for `P_τ b` therefore gives the `O(√τ)` bound for `(P_τ − q) b`. -/
theorem sqrt_weighted_integral_sub_mul_le {L M : ℝ} (hM : 0 ≤ M) {μ : R2 → ℝ}
    (hμ : Continuous μ) {Pb q b : R3 → ℂ} (hPb : Continuous Pb) (hq : Continuous q)
    (hb : Continuous b) (hq_bd : ∀ x ∈ boxSetND b3 L, ‖q x‖ ≤ M) :
    Real.sqrt (∫ x in boxSetND b3 L, ‖Pb x - q x * b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
      Real.sqrt (∫ x in boxSetND b3 L, ‖Pb x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) +
        M * Real.sqrt (∫ x in boxSetND b3 L, ‖b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := by
  have h1 := sqrt_weighted_integral_add_le L hμ (g := fun x => -(q x * b x)) hPb
    ((hq.mul hb).neg)
  have h2 := sqrt_weighted_integral_mul_le hM hμ hq hb hq_bd
  simp only [norm_neg, ← sub_eq_add_neg] at h1
  linarith

end MathlibExt.Analysis.Scattering.CTAGaussianBeam3D
