/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D

/-!
# Gradient of the cut-off Gaussian beam (`AH103`, second half, part 1)

The beam `b = cutBeam τ lam H χ A Θ V` has phase `τ Θ₁ + O(τ s²)`, so to leading order its gradient
is `i τ ∇Θ₁ · b`.

* `norm_dirDeriv_cutBeam_sub_le`: on the tube, `|∂_j b - i τ d_j b|` is at most
  `τ^{1/4} (M₁ τ |s| + M₀) e^{-(c₀/2) τ s²}`, where `d = (0, ∇Θ₁)`.
* `cutBeam_gradient_L2_le` (**main result**):
  `‖∂_j b - i τ d_j b‖_{L²(Q_L, e^{2μ})} ≤ C √τ` for `τ ≥ 1`.
* `star_cutBeam_gradient_sub`: the conjugate beam has the same error with `-i τ d_j`.
* `exists_continuous_direction`: a continuous `d` on the plane equal to `∇Θ₁` on the tube.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D

open MeasureTheory Filter Topology Real Set
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D

variable {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2} {a b δ C C₂ : ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ}
  {V : Set R2}

/-- The covector `(0, d₀, d₁)` on `R3` built from a planar covector field `d`. -/
noncomputable def liftDir (d : Fin 2 → R2 → ℝ) (j : Fin 3) (x : R3) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) 0 (fun k => d k (yz2 x)) j

@[simp] lemma liftDir_zero (d : Fin 2 → R2 → ℝ) (x : R3) : liftDir d 0 x = 0 := rfl

@[simp] lemma liftDir_succ (d : Fin 2 → R2 → ℝ) (k : Fin 2) (x : R3) :
    liftDir d k.succ x = d k (yz2 x) := rfl

lemma continuous_liftDir {d : Fin 2 → R2 → ℝ} (hd : ∀ k, Continuous (d k)) (j : Fin 3) :
    Continuous (liftDir d j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact continuous_const
  · exact (hd k).comp contDiff_yz2.continuous

/-! ## Pointwise formula -/

private lemma pd_phase_amp {τ : ℝ} {F G : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p)
    (hG : DifferentiableAt ℝ G p) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => Complex.exp (Complex.I * (τ : ℂ) * F q) * G q) p v =
      Complex.exp (Complex.I * (τ : ℂ) * F p) *
        (Complex.I * (τ : ℂ) * fderiv ℝ F p v * G p + fderiv ℝ G p v) := by
  have h1 : HasFDerivAt (fun q => Complex.I * (τ : ℂ) * F q)
      ((Complex.I * (τ : ℂ)) • fderiv ℝ F p) p := hF.hasFDerivAt.const_mul _
  have h2 := (h1.cexp.mul hG.hasFDerivAt).fderiv
  change fderiv ℝ ((fun x => Complex.exp (Complex.I * (τ : ℂ) * F x)) * G) p v = _
  rw [h2]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The profile function `(t, s) ↦ e^{iτ F} χ A` of the beam. -/
noncomputable def beamProf (τ : ℝ) (H : ℝ → ℂ) (χ : ℝ → ℝ) (A : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (τ : ℂ) * tubeF H p) * cutAmp χ A p

lemma contDiff_beamProf (τ : ℝ) {H : ℝ → ℂ} {χ : ℝ → ℝ} {A : ℝ → ℂ} (hH : ContDiff ℝ 2 H)
    (hχ : ContDiff ℝ 2 χ) (hA : ContDiff ℝ 2 A) : ContDiff ℝ 2 (beamProf τ H χ A) :=
  ((contDiff_const.mul (contDiff_tubeF hH)).cexp).mul (contDiff_cutAmp hχ hA)

/-- **Gradient of the beam on the tube.** `∂₀ b = i λ b`, and
`∂_{k+1} b - i τ ∂ₖΘ₁ b = r e^{iλx₀} e^{iτψ} (…)` with an explicit remainder. -/
theorem dirDeriv_cutBeam_tube (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
    (hχ : ContDiff ℝ 2 χ) {lam τ : ℝ} {x : R3} (hV : yz2 x ∈ V) :
    dirDeriv b3 0 (cutBeam τ lam H χ A Θ V) x =
        Complex.I * (lam : ℂ) * cutBeam τ lam H χ A Θ V x ∧
      ∀ k : Fin 2, dirDeriv b3 k.succ (cutBeam τ lam H χ A Θ V) x -
          Complex.I * (τ : ℂ) * (((dT k Θ (yz2 x)).1 : ℝ) : ℂ) * cutBeam τ lam H χ A Θ V x =
        ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (xPhase lam x *
          (Complex.exp (Complex.I * (τ : ℂ) * tubeF H (Θ (yz2 x))) *
            ((Complex.I * (τ : ℂ) * (deriv H (Θ (yz2 x)).1 * ((Θ (yz2 x)).2 : ℂ) ^ 2 / 2) *
                cutAmp χ A (Θ (yz2 x)) +
                ((χ (Θ (yz2 x)).2 : ℝ) : ℂ) * deriv A (Θ (yz2 x)).1) *
                (((dT k Θ (yz2 x)).1 : ℝ) : ℂ) +
              (Complex.I * (τ : ℂ) * (H (Θ (yz2 x)).1 * ((Θ (yz2 x)).2 : ℂ)) *
                cutAmp χ A (Θ (yz2 x)) +
                ((deriv χ (Θ (yz2 x)).2 : ℝ) : ℂ) * A (Θ (yz2 x)).1) *
                (((dT k Θ (yz2 x)).2 : ℝ) : ℂ)))) := by
  obtain ⟨θ, hθ, hθe⟩ := exists_contDiff_eventuallyEq hT.isOpen hT.contDiffOn hV
  have hθx : θ (yz2 x) = Θ (yz2 x) := hθe.eq_of_nhds
  have hdθ : ∀ k, dT k θ (yz2 x) = dT k Θ (yz2 x) := fun k => by
    unfold dT; rw [hθe.fderiv_eq]
  set P := beamProf τ H χ A with hP
  have hP2 : ContDiff ℝ 2 P := contDiff_beamProf τ hH hχ hA
  have hPd : Differentiable ℝ P := hP2.differentiable (by norm_num)
  have hf : ContDiff ℝ 2 (fun y => P (θ y)) := hP2.comp hθ
  have hfd : Differentiable ℝ (fun y => P (θ y)) := hf.differentiable (by norm_num)
  have hev : cutBeam τ lam H χ A Θ V =ᶠ[𝓝 x] fun y => ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (xPhase lam y * (fun z => P (θ z)) (yz2 y)) := by
    have h2 : ∀ᶠ z in 𝓝 (yz2 x), θ z = Θ z ∧ z ∈ V :=
      hθe.and (hT.isOpen.mem_nhds hV)
    filter_upwards [(contDiff_yz2.continuous.tendsto x).eventually h2] with y hy
    unfold cutBeam cutW
    simp only [hP, beamProf, hy.2, ↓reduceIte, hy.1]
  have hbx : cutBeam τ lam H χ A Θ V x =
      ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (xPhase lam x * P (Θ (yz2 x))) := by
    rw [hev.eq_of_nhds, ← hθx]
  have hd1 : DifferentiableAt ℝ (fun y => xPhase lam y * (fun z => P (θ z)) (yz2 y)) x :=
    (differentiable_xPhase lam x).mul
      ((hfd _).comp x (contDiff_yz2.differentiable (by simp) x))
  refine ⟨?_, fun k => ?_⟩
  · rw [(dirDeriv_eventuallyEq hev 0).eq_of_nhds, dirDeriv_const_mul' _ hd1,
      dirDeriv_xPhase_mul_zero lam hfd, hbx, hθx]
    ring
  · have hF := (contDiff_tubeF hH).differentiable (by norm_num) (Θ (yz2 x))
    have hG := (contDiff_cutAmp hχ hA).differentiable (by norm_num) (Θ (yz2 x))
    obtain ⟨e1, e2', -⟩ := pd_cutAmp hχ hA (Θ (yz2 x))
    have p1 : pd1 P (Θ (yz2 x)) = _ := pd_phase_amp (τ := τ) hF hG (1, 0)
    have p2 : pd2 P (Θ (yz2 x)) = _ := pd_phase_amp (τ := τ) hF hG (0, 1)
    have q1 := congrFun (pd1_tubeF hH) (Θ (yz2 x))
    have q2 := congrFun (pd2_tubeF hH) (Θ (yz2 x))
    unfold pd1 at e1 q1
    unfold pd2 at e2' q2
    rw [q1, e1] at p1
    rw [q2, e2'] at p2
    rw [(dirDeriv_eventuallyEq hev k.succ).eq_of_nhds, dirDeriv_const_mul' _ hd1,
      dirDeriv_xPhase_mul_succ lam hfd, dirDeriv_succ_comp_yz2 (hfd _) k,
      dT_comp_chart (hPd _) (hθ.differentiable (by norm_num) _) k, hθx, hdθ, p1, p2, hbx]
    simp only [hP, beamProf]
    ring

/-- **Pointwise gradient bound on the tube.** -/
theorem norm_dirDeriv_cutBeam_sub_le (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
    (hχ : ContDiff ℝ 2 χ) {lam τ : ℝ} (hτ : 0 ≤ τ) {x : R3} (hV : yz2 x ∈ V)
    {d : Fin 2 → R2 → ℝ} (hd : ∀ k, d k (yz2 x) = (dT k Θ (yz2 x)).1)
    {MH MH' c₀ Mα Mα' Mχ' G : ℝ} (hδ : |(Θ (yz2 x)).2| ≤ δ)
    (hHb : ‖H (Θ (yz2 x)).1‖ ≤ MH) (hH' : ‖deriv H (Θ (yz2 x)).1‖ ≤ MH')
    (hIm : c₀ ≤ (H (Θ (yz2 x)).1).im)
    (hαb : ‖A (Θ (yz2 x)).1‖ ≤ Mα) (hα1 : ‖deriv A (Θ (yz2 x)).1‖ ≤ Mα')
    (hχ0 : |χ (Θ (yz2 x)).2| ≤ 1) (hχ1 : |deriv χ (Θ (yz2 x)).2| ≤ Mχ')
    (hG1 : ∀ k, |(dT k Θ (yz2 x)).1| ≤ G) (hG2 : ∀ k, |(dT k Θ (yz2 x)).2| ≤ G) (j : Fin 3) :
    ‖dirDeriv b3 j (cutBeam τ lam H χ A Θ V) x -
        Complex.I * (τ : ℂ) * ((liftDir d j x : ℝ) : ℂ) * cutBeam τ lam H χ A Θ V x‖ ≤
      τ ^ (1 / 4 : ℝ) * ((MH' * δ / 2 + MH) * Mα * G * τ * |(Θ (yz2 x)).2| +
        ((Mα' + Mχ' * Mα) * G + |lam| * Mα)) *
        Real.exp (-(c₀ / 2) * τ * (Θ (yz2 x)).2 ^ 2) := by
  obtain ⟨h0, h1⟩ := dirDeriv_cutBeam_tube hT hH hA hχ (lam := lam) (τ := τ) hV
  set t := (Θ (yz2 x)).1
  set s := (Θ (yz2 x)).2
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG1 0)
  have hMα : 0 ≤ Mα := (norm_nonneg _).trans hαb
  have hMα' : 0 ≤ Mα' := (norm_nonneg _).trans hα1
  have hMH : 0 ≤ MH := (norm_nonneg _).trans hHb
  have hMH' : 0 ≤ MH' := (norm_nonneg _).trans hH'
  have hMχ : 0 ≤ Mχ' := (abs_nonneg _).trans hχ1
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have has : 0 ≤ |s| := abs_nonneg s
  have hr : 0 ≤ τ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hτ _
  have hcut : ‖cutAmp χ A (Θ (yz2 x))‖ ≤ Mα := by
    unfold cutAmp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 1 * Mα := mul_le_mul hχ0 hαb (norm_nonneg _) zero_le_one
      _ = Mα := one_mul _
  have hE : ‖Complex.exp (Complex.I * (τ : ℂ) * tubeF H (Θ (yz2 x)))‖ ≤
      Real.exp (-(c₀ / 2) * τ * s ^ 2) := by
    have he : ‖Complex.exp (Complex.I * (τ : ℂ) * tubeF H (Θ (yz2 x)))‖ =
        Real.exp (-(τ * (H t).im * s ^ 2 / 2)) := norm_cexp_tubePhase τ H _ _
    rw [he]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ τ * s ^ 2 := mul_nonneg hτ (sq_nonneg s)
    nlinarith
  set E := Real.exp (-(c₀ / 2) * τ * s ^ 2)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]
  have hsn : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [h0, liftDir_zero]
    have hb : ‖cutBeam τ lam H χ A Θ V x‖ ≤ τ ^ (1 / 4 : ℝ) * (Mα * E) := by
      unfold cutBeam cutW
      simp only [hV, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_mul, norm_xPhase, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr, one_mul, mul_comm Mα E]
      gcongr
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |lam| * ‖cutBeam τ lam H χ A Θ V x‖ ≤ |lam| * (τ ^ (1 / 4 : ℝ) * (Mα * E)) := by gcongr
      _ = τ ^ (1 / 4 : ℝ) * (0 + (0 + |lam| * Mα)) * E := by ring
      _ ≤ _ := by gcongr <;> positivity
  · rw [liftDir_succ, hd k, h1 k, norm_mul, norm_mul, norm_mul, norm_xPhase, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr, one_mul, mul_assoc (τ ^ (1 / 4 : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ hr
    rw [mul_comm _ E]
    refine mul_le_mul hE ?_ (norm_nonneg _) hE0
    have t1 : ‖Complex.I * (τ : ℂ) * (deriv H t * (s : ℂ) ^ 2 / 2) * cutAmp χ A (Θ (yz2 x)) +
        ((χ s : ℝ) : ℂ) * deriv A t‖ ≤ τ * (MH' * (δ * |s|) / 2) * Mα + 1 * Mα' := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hτn, norm_div, norm_mul, norm_pow,
        hsn, Complex.norm_two, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq]
      gcongr
    have t2 : ‖Complex.I * (τ : ℂ) * (H t * (s : ℂ)) * cutAmp χ A (Θ (yz2 x)) +
        ((deriv χ s : ℝ) : ℂ) * A t‖ ≤ τ * (MH * |s|) * Mα + Mχ' * Mα := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hτn, norm_mul, hsn, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    calc _ ≤ (τ * (MH' * (δ * |s|) / 2) * Mα + 1 * Mα') * G +
          (τ * (MH * |s|) * Mα + Mχ' * Mα) * G := by
          gcongr
          · exact hG1 k
          · exact hG2 k
      _ = (MH' * δ / 2 + MH) * Mα * G * τ * |s| + ((Mα' + Mχ' * Mα) * G + 0) := by ring
      _ ≤ _ := by gcongr; positivity

/-- The beam vanishes near every point off the closed tube, so its gradient is `0` there. -/
lemma dirDeriv_cutBeam_eq_zero (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) (hΦ : Continuous Φ)
    {τ lam : ℝ} {H : ℝ → ℂ} {χ : ℝ → ℝ} {A : ℝ → ℂ}
    (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0) (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) {x : R3}
    (hx : yz2 x ∉ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) (j : Fin 3) :
    dirDeriv b3 j (cutBeam τ lam H χ A Θ V) x = 0 := by
  have hc : IsClosed (Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) :=
    ((isCompact_Icc.prod isCompact_Icc).image hΦ).isClosed
  have hev : cutBeam τ lam H χ A Θ V =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(contDiff_yz2.continuous.tendsto x).eventually
      (hc.isOpen_compl.mem_nhds hx)] with y hy
    exact cutBeam_eq_zero hT hχs hAs hy
  rw [(dirDeriv_eventuallyEq hev j).eq_of_nhds]
  simp [dirDeriv]

/-! ## The `L²` bound -/

/-- **`L²` gradient estimate for the cut-off beam.** -/
theorem cutBeam_gradient_L2_le (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hΦ : ContDiff ℝ 1 Φ) (hμ : Continuous μ) {L : ℝ} (hL : 0 ≤ L) (hab : a ≤ b)
    {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) (lam : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hIm : ∀ t ∈ Set.Icc a b, c₀ ≤ (H t).im) (hχ0 : ∀ s, |χ s| ≤ 1)
    {d : Fin 2 → R2 → ℝ} (hdc : ∀ k, Continuous (d k))
    (hd : ∀ y ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ), ∀ k, d k y = (dT k Θ y).1) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ j : Fin 3,
      Real.sqrt (∫ x in boxSetND b3 L, ‖dirDeriv b3 j (cutBeam τ lam H χ A Θ V) x -
        Complex.I * (τ : ℂ) * ((liftDir d j x : ℝ) : ℂ) * cutBeam τ lam H χ A Θ V x‖ ^ 2 *
          Real.exp (2 * μ (yz2 x))) ≤ C' * Real.sqrt τ := by
  set S := Set.Icc a b ×ˢ Set.Icc (-δ) δ with hSdef
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hinj : Set.InjOn Φ S := fun p hp q hq h => by
    rw [← hT.left_inv p hp, ← hT.left_inv q hq, h]
  have hΘc : ContinuousOn Θ (Φ '' S) := hT.contDiffOn.continuousOn.mono hT.image_subset
  have hmem : ∀ {y : R2}, y ∈ Φ '' S → Θ y ∈ S := by
    rintro _ ⟨p, hp, rfl⟩; rw [hT.left_inv p hp]; exact hp
  obtain ⟨K, hK, hKb⟩ := weighted_integral_le_of_tube hL hμ hΦ hSc hSm hinj hΘc hT.left_inv
  -- constants
  have hH1 : Continuous (deriv H) := hH.continuous_deriv (by norm_num)
  have hA1 : Continuous (deriv A) := hA.continuous_deriv (by norm_num)
  have hχ1 : Continuous (deriv χ) := hχ.continuous_deriv (by norm_num)
  obtain ⟨MH, hMH⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hH.continuous.continuousOn
  obtain ⟨MH', hMH'⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hH1.continuousOn
  obtain ⟨Mα, hMα⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  obtain ⟨Mα', hMα'⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hA1.continuousOn
  obtain ⟨Mχ, hMχ⟩ := (isCompact_Icc (a := -δ) (b := δ)).exists_bound_of_continuousOn
    hχ1.continuousOn
  have hdT : ∀ k, ContinuousOn (dT k Θ) V := fun k =>
    (hT.contDiffOn.continuousOn_fderiv_of_isOpen hT.isOpen (by norm_num)).clm_apply
      continuousOn_const
  choose G hG using fun k => (hSc.image hΦ.continuous).exists_bound_of_continuousOn
    ((hdT k).mono hT.image_subset)
  set G' := max (G 0) (G 1)
  have hG' : ∀ y ∈ Φ '' S, ∀ k, ‖dT k Θ y‖ ≤ G' := fun y hy k => by
    fin_cases k
    · exact (hG 0 y hy).trans (le_max_left _ _)
    · exact (hG 1 y hy).trans (le_max_right _ _)
  rcases (S.eq_empty_or_nonempty) with hS | ⟨p₀, hp₀⟩
  · refine ⟨0, le_rfl, fun τ _ j => ?_⟩
    have hz : ∀ x, yz2 x ∉ Φ '' S := fun x => by simp [hS]
    have h0 : ∀ x, dirDeriv b3 j (cutBeam τ lam H χ A Θ V) x -
        Complex.I * (τ : ℂ) * ((liftDir d j x : ℝ) : ℂ) * cutBeam τ lam H χ A Θ V x = 0 :=
      fun x => by
        rw [dirDeriv_cutBeam_eq_zero hT hΦ.continuous hχs hAs (hz x) j,
          cutBeam_eq_zero hT hχs hAs (hz x)]; simp
    simp [h0]
  have hMH0 : 0 ≤ MH := (norm_nonneg _).trans (hMH _ hp₀.1)
  have hMH0' : 0 ≤ MH' := (norm_nonneg _).trans (hMH' _ hp₀.1)
  have hMα0 : 0 ≤ Mα := (norm_nonneg _).trans (hMα _ hp₀.1)
  have hMα0' : 0 ≤ Mα' := (norm_nonneg _).trans (hMα' _ hp₀.1)
  have hMχ0 : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ _ hp₀.2)
  have hG0 : 0 ≤ G' := (norm_nonneg _).trans (hG' _ ⟨p₀, hp₀, rfl⟩ 0)
  have hδ0 : 0 ≤ δ := by have := hp₀.2.1.trans hp₀.2.2; linarith
  set M₁ := (MH' * δ / 2 + MH) * Mα * G' with hM₁
  set M₀ := (Mα' + Mχ * Mα) * G' + |lam| * Mα with hM₀
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hM₀0 : 0 ≤ M₀ := by positivity
  set c := c₀ / 2 with hcdef
  have hc : 0 < c := by positivity
  set K₀ := (3 * (0 : ℝ) ^ 2 * (6 / c ^ 3) + 3 * M₁ ^ 2 * (1 / c) + 3 * M₀ ^ 2) *
    Real.sqrt (Real.pi / c)
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨Real.sqrt (K * L * ((b - a) * K₀)), Real.sqrt_nonneg _, fun τ hτ1 j => ?_⟩
  have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  obtain ⟨Cf, _, hfermi⟩ := fermi_gaussian_beam_L2_residual (a := a) (b := b) (c := c)
    (M₂ := 0) (M₁ := M₁) (M₀ := M₀) hab hc le_rfl hM₁0 hM₀0
  set g : ℝ → ℝ := fun s => τ ^ (1 / 4 : ℝ) * (0 * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀) *
    Real.exp (-c * τ * s ^ 2)
  have hgc : Continuous g := by fun_prop
  have hcont := contDiff_cutBeam hT hΦ.continuous (τ := τ) (lam := lam) hH hχ hA hχs hAs
  have hFc : Continuous (fun x => dirDeriv b3 j (cutBeam τ lam H χ A Θ V) x -
      Complex.I * (τ : ℂ) * ((liftDir d j x : ℝ) : ℂ) * cutBeam τ lam H χ A Θ V x) :=
    (continuous_dirDeriv b3 j hcont).sub ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_liftDir hdc j))).mul hcont.continuous)
  have hb := hKb _ (fun p : ℝ × ℝ => g p.2) hFc (hgc.comp continuous_snd).continuousOn
    (fun x _ hx => by
      rw [dirDeriv_cutBeam_eq_zero hT hΦ.continuous hχs hAs hx j, cutBeam_eq_zero hT hχs hAs hx]
      simp)
    (fun x _ hx => by
      have hp := hmem hx
      refine (norm_dirDeriv_cutBeam_sub_le hT hH hA hχ hτ.le (hT.image_subset hx)
        (d := d) (fun k => hd _ hx k) (abs_le.mpr hp.2) (hMH _ hp.1) (hMH' _ hp.1)
        (hIm _ hp.1) (hMα _ hp.1) (hMα' _ hp.1) (hχ0 _) (hMχ _ hp.2)
        (fun k => (norm_fst_le _).trans (hG' _ hx k))
        (fun k => (norm_snd_le _).trans (hG' _ hx k)) j).trans (le_of_eq ?_)
      simp only [g, hM₁, hM₀, hcdef]
      ring_nf)
  have hint : ∫ p in S, g p.2 ^ 2 ≤ (b - a) * (K₀ * τ) := by
    have hg2 : Integrable fun s => g s ^ 2 := integrable_sq_residual_profile hc hτ
    refine (setIntegral_strip_le hab hg2 (fun s => sq_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h := (hfermi hτ1 (fun _ s => ((g s : ℝ) : ℂ)) (fun _ _ =>
      Complex.continuous_ofReal.comp hgc) (fun _ _ s => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_of_eq (abs_of_nonneg (by positivity)))).1 a ⟨le_rfl, hab⟩
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  refine (Real.sqrt_le_sqrt (hb.trans (mul_le_mul_of_nonneg_left hint (by positivity)))).trans
    (le_of_eq ?_)
  rw [show K * L * ((b - a) * (K₀ * τ)) = K * L * ((b - a) * K₀) * τ by ring,
    Real.sqrt_mul (by
      have : 0 ≤ b - a := by linarith
      positivity)]

/-- **The conjugate beam:** `|∂_j b̄ + i τ d_j b̄| = |∂_j b - i τ d_j b|` pointwise. -/
theorem star_cutBeam_gradient_sub (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hΦ : Continuous Φ) {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) (lam τ : ℝ) (d : Fin 2 → R2 → ℝ) (j : Fin 3)
    (x : R3) :
    ‖dirDeriv b3 j (fun y => star (cutBeam τ lam H χ A Θ V y)) x +
        Complex.I * (τ : ℂ) * ((liftDir d j x : ℝ) : ℂ) * star (cutBeam τ lam H χ A Θ V x)‖ =
      ‖dirDeriv b3 j (cutBeam τ lam H χ A Θ V) x -
        Complex.I * (τ : ℂ) * ((liftDir d j x : ℝ) : ℂ) * cutBeam τ lam H χ A Θ V x‖ := by
  have hc := contDiff_cutBeam hT hΦ (τ := τ) (lam := lam) hH hχ hA hχs hAs
  rw [dirDeriv_star' (hc.differentiable (by norm_num) x), ← norm_star]
  congr 1
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

/-- A continuous planar covector field equal to `∇Θ₁` on the closed tube. -/
theorem exists_continuous_direction (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hΦ : Continuous Φ) :
    ∃ d : Fin 2 → R2 → ℝ, (∀ k, Continuous (d k)) ∧
      ∀ y ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ), ∀ k, d k y = (dT k Θ y).1 := by
  set Z := Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)
  have hZ : IsClosed Z := ((isCompact_Icc.prod isCompact_Icc).image hΦ).isClosed
  have hdT : ∀ k, ContinuousOn (fun y => (dT k Θ y).1) Z := fun k =>
    ((hT.contDiffOn.continuousOn_fderiv_of_isOpen hT.isOpen (by norm_num)).clm_apply
      continuousOn_const).fst.mono hT.image_subset
  choose g hg using fun k => ContinuousMap.exists_restrict_eq hZ
    ⟨Z.domRestrict (fun y => (dT k Θ y).1), (hdT k).domRestrict⟩
  refine ⟨fun k => g k, fun k => (g k).continuous, fun y hy k => ?_⟩
  exact congrArg (fun f : C(Z, ℝ) => f ⟨y, hy⟩) (hg k)

end MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D
