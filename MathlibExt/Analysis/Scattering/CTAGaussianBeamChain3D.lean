/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeam3D

/-!
# Chain rule from tube coordinates to the CTA operator (DKSU rung 3b-2b)

A Gaussian beam is built in tube coordinates `(t, s) = θ(y)` on the transversal plane
`y = (x₁, x₂)`, where `θ : R2 → ℝ × ℝ` is the inverse of the tube chart. For functions
`Ψ = F ∘ θ ∘ yz2` and `A = G ∘ θ ∘ yz2` with `F, G : ℝ × ℝ → ℂ`, this file expresses the two
quantities that `CTAGaussianBeam3D.ctaCarlemanOp_beam` needs in tube coordinates:

* `ctaGradPair_comp_chart`: `⟨∇Ψ, ∇A⟩_g = g¹¹ F₁ G₁ + g¹² (F₁ G₂ + F₂ G₁) + g²² F₂ G₂`;
* `ctaLaplacian_comp_chart`:
  `Δ_g Ψ = g¹¹ F₁₁ + g¹² (F₁₂ + F₂₁) + g²² F₂₂ + L¹ F₁ + L² F₂`.

Here the inverse metric of the tube coordinates is `gⁱˡ = e^{-2μ} ∇θᵢ · ∇θₗ` (`chartInvMetric`),
and `Lⁱ = e^{-2μ} Δθᵢ` (`chartLap`), both at `y`. `Fᵢ` is the partial derivative in the
`i`-th tube coordinate, and `Fᵢₖ = ∂ₖ ∂ᵢ F`. Both mixed partials are kept, so no symmetry of
second derivatives is used.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D

open Real
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3 e2)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transversal partial derivative `∂ₖ f(y) = Df(y)(eₖ)` on `R2`. -/
noncomputable def dT (k : Fin 2) (f : R2 → E) (y : R2) : E := fderiv ℝ f y (e2 k)

/-- First tube-coordinate partial `∂_t F(p) = DF(p)(1, 0)`. -/
noncomputable def pd1 (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderiv ℝ F p (1, 0)

/-- Second tube-coordinate partial `∂_s F(p) = DF(p)(0, 1)`. -/
noncomputable def pd2 (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderiv ℝ F p (0, 1)

/-! ## From `R3` to the transversal plane -/

/-- Along the transversal basis directions, `yz2` moves along `e2`. -/
lemma yz2_add_smul (x : R3) (k : Fin 2) (t : ℝ) :
    yz2 (x + t • b3 k.succ) = yz2 x + t • e2 k := by
  ext j
  fin_cases k <;> fin_cases j <;> simp [yz2, mk2, b3, e2, EuclideanSpace.basisFun_apply]

/-- `∂_{k+1} (f ∘ yz2) = (∂ₖ f) ∘ yz2`. -/
lemma dirDeriv_succ_comp_yz2 {f : R2 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f (yz2 x))
    (k : Fin 2) :
    dirDeriv b3 k.succ (fun y => f (yz2 y)) x = dT k f (yz2 x) := by
  have hyz : HasFDerivAt yz2 (fderiv ℝ yz2 x) x :=
    (contDiff_yz2.differentiable (by simp) x).hasFDerivAt
  have hd : fderiv ℝ yz2 x (b3 k.succ) = e2 k := by
    have h1 : HasDerivAt (fun t : ℝ => yz2 (x + t • b3 k.succ)) (fderiv ℝ yz2 x (b3 k.succ))
        0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • b3 k.succ) (b3 k.succ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 k.succ)).const_add x
      have hyz0 : HasFDerivAt yz2 (fderiv ℝ yz2 x) (x + (0 : ℝ) • b3 k.succ) := by
        simpa only [zero_smul, add_zero] using hyz
      exact hyz0.comp_hasDerivAt 0 hl
    have h2 : HasDerivAt (fun t : ℝ => yz2 (x + t • b3 k.succ)) (e2 k) 0 := by
      simp_rw [yz2_add_smul]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 k)).const_add (yz2 x)
    exact h1.unique h2
  change fderiv ℝ (f ∘ yz2) x (b3 k.succ) = _
  rw [(hf.hasFDerivAt.comp x hyz).fderiv, ContinuousLinearMap.comp_apply, hd]
  rfl

/-! ## The 2D chain rule through the chart -/

/-- **2D chain rule:** `∂ₖ (F ∘ θ) = F₁(θ) ∂ₖθ₁ + F₂(θ) ∂ₖθ₂`. -/
lemma dT_comp_chart {F : ℝ × ℝ → ℂ} {θ : R2 → ℝ × ℝ} {y : R2}
    (hF : DifferentiableAt ℝ F (θ y)) (hθ : DifferentiableAt ℝ θ y) (k : Fin 2) :
    dT k (fun z => F (θ z)) y =
      pd1 F (θ y) * (((dT k θ y).1 : ℝ) : ℂ) + pd2 F (θ y) * (((dT k θ y).2 : ℝ) : ℂ) := by
  unfold dT pd1 pd2
  change fderiv ℝ (F ∘ θ) y (e2 k) = _
  rw [(hF.hasFDerivAt.comp y hθ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  set v : ℝ × ℝ := fderiv ℝ θ y (e2 k)
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
    mul_zero, add_zero, zero_add]
  ring

/-- Entries of the inverse metric of the tube coordinates, `gⁱˡ = e^{-2μ} ∇θᵢ · ∇θₗ`
(`i, l ∈ {1, 2}` encoded as `Bool`-free pairs below). -/
noncomputable def chartInvMetric11 (μ : R2 → ℝ) (θ : R2 → ℝ × ℝ) (y : R2) : ℝ :=
  Real.exp (-2 * μ y) * ((dT 0 θ y).1 * (dT 0 θ y).1 + (dT 1 θ y).1 * (dT 1 θ y).1)

/-- `g¹² = e^{-2μ} ∇θ₁ · ∇θ₂`. -/
noncomputable def chartInvMetric12 (μ : R2 → ℝ) (θ : R2 → ℝ × ℝ) (y : R2) : ℝ :=
  Real.exp (-2 * μ y) * ((dT 0 θ y).1 * (dT 0 θ y).2 + (dT 1 θ y).1 * (dT 1 θ y).2)

/-- `g²² = e^{-2μ} ∇θ₂ · ∇θ₂`. -/
noncomputable def chartInvMetric22 (μ : R2 → ℝ) (θ : R2 → ℝ × ℝ) (y : R2) : ℝ :=
  Real.exp (-2 * μ y) * ((dT 0 θ y).2 * (dT 0 θ y).2 + (dT 1 θ y).2 * (dT 1 θ y).2)

/-- **Gradient pairing in tube coordinates:** for `Ψ = F ∘ θ ∘ yz2`, `A = G ∘ θ ∘ yz2`,
`⟨∇Ψ, ∇A⟩_g = g¹¹ F₁ G₁ + g¹² (F₁ G₂ + F₂ G₁) + g²² F₂ G₂`. -/
theorem ctaGradPair_comp_chart (μ : R2 → ℝ) {F G : ℝ × ℝ → ℂ} {θ : R2 → ℝ × ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (hθ : Differentiable ℝ θ) (x : R3) :
    ctaGradPair μ (fun z => F (θ (yz2 z))) (fun z => G (θ (yz2 z))) x =
      (chartInvMetric11 μ θ (yz2 x) : ℂ) * pd1 F (θ (yz2 x)) * pd1 G (θ (yz2 x)) +
        (chartInvMetric12 μ θ (yz2 x) : ℂ) *
          (pd1 F (θ (yz2 x)) * pd2 G (θ (yz2 x)) + pd2 F (θ (yz2 x)) * pd1 G (θ (yz2 x))) +
        (chartInvMetric22 μ θ (yz2 x) : ℂ) * pd2 F (θ (yz2 x)) * pd2 G (θ (yz2 x)) := by
  have hFθ : Differentiable ℝ (fun z => F (θ z)) := fun z => (hF (θ z)).comp z (hθ z)
  have hGθ : Differentiable ℝ (fun z => G (θ z)) := fun z => (hG (θ z)).comp z (hθ z)
  have h0F := dirDeriv_zero_comp_yz2 hFθ x
  have h0G := dirDeriv_zero_comp_yz2 hGθ x
  have h1F := dirDeriv_succ_comp_yz2 (hFθ (yz2 x)) 0
  have h2F := dirDeriv_succ_comp_yz2 (hFθ (yz2 x)) 1
  have h1G := dirDeriv_succ_comp_yz2 (hGθ (yz2 x)) 0
  have h2G := dirDeriv_succ_comp_yz2 (hGθ (yz2 x)) 1
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1F h2F h1G h2G
  unfold ctaGradPair
  rw [h0F, h0G, h1F, h2F, h1G, h2G,
    dT_comp_chart (hF _) (hθ _) 0, dT_comp_chart (hF _) (hθ _) 1,
    dT_comp_chart (hG _) (hθ _) 0, dT_comp_chart (hG _) (hθ _) 1]
  unfold chartInvMetric11 chartInvMetric12 chartInvMetric22
  push_cast
  ring

/-! ## The Laplacian in tube coordinates -/

/-- Second transversal derivative `∂ₖ∂ₖ θ` of the chart. -/
noncomputable def dTT (k : Fin 2) (θ : R2 → ℝ × ℝ) (y : R2) : ℝ × ℝ :=
  dT k (dT k θ) y

/-- First-order coefficients `Lⁱ = e^{-2μ} Δθᵢ` of the Laplacian in tube coordinates. -/
noncomputable def chartLap1 (μ : R2 → ℝ) (θ : R2 → ℝ × ℝ) (y : R2) : ℝ :=
  Real.exp (-2 * μ y) * ((dTT 0 θ y).1 + (dTT 1 θ y).1)

/-- `L² = e^{-2μ} Δθ₂`. -/
noncomputable def chartLap2 (μ : R2 → ℝ) (θ : R2 → ℝ × ℝ) (y : R2) : ℝ :=
  Real.exp (-2 * μ y) * ((dTT 0 θ y).2 + (dTT 1 θ y).2)

private lemma contDiff_pd1 {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (pd1 F) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := (contDiff_succ_iff_fderiv.mp hF).2.2
  exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.comp h1

private lemma contDiff_pd2 {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (pd2 F) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := (contDiff_succ_iff_fderiv.mp hF).2.2
  exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.comp h1

private lemma contDiff_dT {θ : R2 → ℝ × ℝ} (hθ : ContDiff ℝ 2 θ) (k : Fin 2) :
    ContDiff ℝ 1 (dT k θ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ θ) := (contDiff_succ_iff_fderiv.mp hθ).2.2
  exact (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (e2 k)).contDiff.comp h1

/-- Product rule for `∂ₖ` of `f · ((r : ℝ) : ℂ)`. -/
private lemma dT_mul_ofReal {f : R2 → ℂ} {r : R2 → ℝ} {y : R2} (hf : DifferentiableAt ℝ f y)
    (hr : DifferentiableAt ℝ r y) (k : Fin 2) :
    dT k (fun z => f z * ((r z : ℝ) : ℂ)) y =
      dT k f y * ((r y : ℝ) : ℂ) + f y * ((dT k r y : ℝ) : ℂ) := by
  have hrc : DifferentiableAt ℝ (fun z => ((r z : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y hr
  unfold dT
  rw [fderiv_fun_mul hf hrc]
  have hcast : fderiv ℝ (fun z => ((r z : ℝ) : ℂ)) y (e2 k) = ((fderiv ℝ r y (e2 k) : ℝ) : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ r) y (e2 k) = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp y hr.hasFDerivAt).fderiv]
    rfl
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hcast]
  ring

private lemma dT_add {f g : R2 → ℂ} {y : R2} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (k : Fin 2) :
    dT k (fun z => f z + g z) y = dT k f y + dT k g y := by
  simp only [dT]
  rw [fderiv_fun_add hf hg]
  rfl

/-- Components of `dT` commute with taking the first/second component. -/
private lemma dT_fst {θ : R2 → ℝ × ℝ} {y : R2} (hθ : DifferentiableAt ℝ θ y) (k : Fin 2) :
    dT k (fun z => (θ z).1) y = (dT k θ y).1 := by
  unfold dT
  rw [hθ.hasFDerivAt.fst.fderiv]
  rfl

private lemma dT_snd {θ : R2 → ℝ × ℝ} {y : R2} (hθ : DifferentiableAt ℝ θ y) (k : Fin 2) :
    dT k (fun z => (θ z).2) y = (dT k θ y).2 := by
  unfold dT
  rw [hθ.hasFDerivAt.snd.fderiv]
  rfl

/-- Second transversal derivative of `F ∘ θ` along `eₖ`. -/
lemma dT_dT_comp_chart {F : ℝ × ℝ → ℂ} {θ : R2 → ℝ × ℝ} (hF : ContDiff ℝ 2 F)
    (hθ : ContDiff ℝ 2 θ) (k : Fin 2) (y : R2) :
    dT k (dT k (fun z => F (θ z))) y =
      pd1 (pd1 F) (θ y) * (((dT k θ y).1 : ℝ) : ℂ) * (((dT k θ y).1 : ℝ) : ℂ) +
        pd2 (pd1 F) (θ y) * (((dT k θ y).2 : ℝ) : ℂ) * (((dT k θ y).1 : ℝ) : ℂ) +
        pd1 (pd2 F) (θ y) * (((dT k θ y).1 : ℝ) : ℂ) * (((dT k θ y).2 : ℝ) : ℂ) +
        pd2 (pd2 F) (θ y) * (((dT k θ y).2 : ℝ) : ℂ) * (((dT k θ y).2 : ℝ) : ℂ) +
        pd1 F (θ y) * (((dTT k θ y).1 : ℝ) : ℂ) + pd2 F (θ y) * (((dTT k θ y).2 : ℝ) : ℂ) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hθd : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  have hp1 : Differentiable ℝ (pd1 F) := (contDiff_pd1 hF).differentiable one_ne_zero
  have hp2 : Differentiable ℝ (pd2 F) := (contDiff_pd2 hF).differentiable one_ne_zero
  have hdθ : Differentiable ℝ (dT k θ) := (contDiff_dT hθ k).differentiable one_ne_zero
  have hfun : dT k (fun z => F (θ z)) = fun z =>
      pd1 F (θ z) * (((dT k θ z).1 : ℝ) : ℂ) + pd2 F (θ z) * (((dT k θ z).2 : ℝ) : ℂ) :=
    funext fun z => dT_comp_chart (hFd _) (hθd _) k
  rw [hfun]
  have hA : DifferentiableAt ℝ (fun z => pd1 F (θ z) * (((dT k θ z).1 : ℝ) : ℂ)) y :=
    ((hp1 _).comp y (hθd y)).mul (Complex.ofRealCLM.differentiableAt.comp y
      (hdθ y).fst)
  have hB : DifferentiableAt ℝ (fun z => pd2 F (θ z) * (((dT k θ z).2 : ℝ) : ℂ)) y :=
    ((hp2 _).comp y (hθd y)).mul (Complex.ofRealCLM.differentiableAt.comp y
      (hdθ y).snd)
  have hsplit : dT k (fun z => pd1 F (θ z) * (((dT k θ z).1 : ℝ) : ℂ) +
      pd2 F (θ z) * (((dT k θ z).2 : ℝ) : ℂ)) y =
      dT k (fun z => pd1 F (θ z) * (((dT k θ z).1 : ℝ) : ℂ)) y +
        dT k (fun z => pd2 F (θ z) * (((dT k θ z).2 : ℝ) : ℂ)) y := by
    exact dT_add hA hB k
  rw [hsplit,
    dT_mul_ofReal (f := fun z => pd1 F (θ z)) (r := fun z => (dT k θ z).1)
      ((hp1 _).comp y (hθd y)) (hdθ y).fst k,
    dT_mul_ofReal (f := fun z => pd2 F (θ z)) (r := fun z => (dT k θ z).2)
      ((hp2 _).comp y (hθd y)) (hdθ y).snd k,
    dT_comp_chart (hp1 _) (hθd y) k, dT_comp_chart (hp2 _) (hθd y) k,
    dT_fst (hdθ y) k, dT_snd (hdθ y) k]
  unfold dTT
  ring

/-- **Laplacian in tube coordinates:** for `Ψ = F ∘ θ ∘ yz2` with `F, θ` of class `C²`,
`Δ_g Ψ = g¹¹ F₁₁ + g¹² (F₁₂ + F₂₁) + g²² F₂₂ + L¹ F₁ + L² F₂`, where `F₁₂ = ∂₂∂₁F` and
`F₂₁ = ∂₁∂₂F`. -/
theorem ctaLaplacian_comp_chart (μ : R2 → ℝ) {F : ℝ × ℝ → ℂ} {θ : R2 → ℝ × ℝ}
    (hF : ContDiff ℝ 2 F) (hθ : ContDiff ℝ 2 θ) (x : R3) :
    ctaLaplacian μ (fun z => F (θ (yz2 z))) x =
      (chartInvMetric11 μ θ (yz2 x) : ℂ) * pd1 (pd1 F) (θ (yz2 x)) +
        (chartInvMetric12 μ θ (yz2 x) : ℂ) *
          (pd2 (pd1 F) (θ (yz2 x)) + pd1 (pd2 F) (θ (yz2 x))) +
        (chartInvMetric22 μ θ (yz2 x) : ℂ) * pd2 (pd2 F) (θ (yz2 x)) +
        (chartLap1 μ θ (yz2 x) : ℂ) * pd1 F (θ (yz2 x)) +
        (chartLap2 μ θ (yz2 x) : ℂ) * pd2 F (θ (yz2 x)) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hθd : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  have hFθ : Differentiable ℝ (fun z => F (θ z)) := fun z => (hFd (θ z)).comp z (hθd z)
  -- `∂₀ Ψ ≡ 0`, hence `∂₀∂₀ Ψ = 0`
  have h00 : dirDeriv b3 0 (dirDeriv b3 0 (fun z => F (θ (yz2 z)))) x = 0 := by
    have hz : dirDeriv b3 0 (fun z => F (θ (yz2 z))) = fun _ => 0 :=
      funext fun z => dirDeriv_zero_comp_yz2 hFθ z
    rw [hz]; unfold dirDeriv; simp
  -- `∂_{k+1}∂_{k+1} Ψ = (∂ₖ∂ₖ (F ∘ θ)) ∘ yz2`
  have hkk : ∀ k : Fin 2, dirDeriv b3 k.succ (dirDeriv b3 k.succ (fun z => F (θ (yz2 z)))) x =
      dT k (dT k (fun z => F (θ z))) (yz2 x) := fun k => by
    have hfun : dirDeriv b3 k.succ (fun z => F (θ (yz2 z))) =
        fun z => dT k (fun w => F (θ w)) (yz2 z) :=
      funext fun z => dirDeriv_succ_comp_yz2 (hFθ (yz2 z)) k
    rw [hfun]
    have hdiff : Differentiable ℝ (dT k (fun w => F (θ w))) := by
      have hfun2 : dT k (fun w => F (θ w)) = fun z =>
          pd1 F (θ z) * (((dT k θ z).1 : ℝ) : ℂ) + pd2 F (θ z) * (((dT k θ z).2 : ℝ) : ℂ) :=
        funext fun z => dT_comp_chart (hFd _) (hθd _) k
      rw [hfun2]
      have hp1 : Differentiable ℝ (pd1 F) := (contDiff_pd1 hF).differentiable one_ne_zero
      have hp2 : Differentiable ℝ (pd2 F) := (contDiff_pd2 hF).differentiable one_ne_zero
      have hdθ : Differentiable ℝ (dT k θ) := (contDiff_dT hθ k).differentiable one_ne_zero
      intro z
      exact (((hp1 _).comp z (hθd z)).mul (Complex.ofRealCLM.differentiableAt.comp z
        (hdθ z).fst)).add
        (((hp2 _).comp z (hθd z)).mul (Complex.ofRealCLM.differentiableAt.comp z
        (hdθ z).snd))
    exact dirDeriv_succ_comp_yz2 (hdiff _) k
  have h11 := hkk 0
  have h22 := hkk 1
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h11 h22
  unfold ctaLaplacian
  rw [h00, h11, h22, dT_dT_comp_chart hF hθ 0, dT_dT_comp_chart hF hθ 1]
  unfold chartInvMetric11 chartInvMetric12 chartInvMetric22 chartLap1 chartLap2
  push_cast
  ring

end MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D
