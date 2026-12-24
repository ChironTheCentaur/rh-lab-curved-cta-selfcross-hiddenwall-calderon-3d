/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D
public import MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D

/-!
# The leading term for a general symmetric perturbation vanishes (`AH103`, part 9)

Background `A₀ = diag(e^{2μ(x₁, x₂)}, 1, 1)`, `S` a continuous matrix field supported in
`closedBall 0 R`, `2R < L`, such that `A₀ + t S` and `A₀` have equal pairings on weak
`A₀`-solutions for one `t ≠ 0`.

* `exists_cgo_approx`: `C²` functions `v_n` with `div(A₀∇v_n) → 0` whose conjugated remainders
  `e^{-σx₀} v_n - b` obey the Carleman bounds.
* `exists_quasimode_pair`: one pair per `τ` with `|∫ S∇v₁·∇v₂| ≤ 1`.
* `wNorm_correction_le`: the gradient of the remainder is `O(√τ)` on the support of `S`.
* `tensor_limit_eq_zero`: since `τ² ∫ ∑ S_{il} G₁ᵢ G₂ₗ = O(τ^{3/2})`, the limit is `0`.
* `attenuated_tensor_ray_eq_zero_of_zeroDataDiff`: the attenuated ray integrals of `raySymbol μ S`
  vanish.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D

open MeasureTheory Real Set Filter Topology Metric
open scoped NNReal
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamJacobi
open MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D
open MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamPairIntegral3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D

open MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D
open MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D

open MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D
open MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D
open MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D
open MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open scoped RealInnerProductSpace

/-! ## Weighted norms of `L²` functions -/

section Norms

variable {μ : R2 → ℝ} {L : ℝ}

lemma wNorm_eq_eLpNorm (hL : 0 < L) (hμ : Continuous μ) {f : R3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (boxSetND b3 L))) :
    wNorm L μ f = (eLpNorm (fun x => ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * f x) 2
      (volume.restrict (boxSetND b3 L))).toReal := by
  have hE : Continuous fun x : R3 => ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hμ.comp contDiff_yz2.continuous))
  have hF := memLp_box_mul hL hE hf
  rw [hF.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity), wNorm, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), one_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [show 2 * μ (yz2 x) = μ (yz2 x) + μ (yz2 x) by ring, Real.exp_add]
  ring

/-- Triangle inequality for `wNorm` on `L²(Q_L)`. -/
lemma wNorm_add_le (hL : 0 < L) (hμ : Continuous μ) {f g : R3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (boxSetND b3 L)))
    (hg : MemLp g 2 (volume.restrict (boxSetND b3 L))) :
    wNorm L μ (fun x => f x + g x) ≤ wNorm L μ f + wNorm L μ g := by
  have hE : Continuous fun x : R3 => ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (hμ.comp contDiff_yz2.continuous))
  have hF := memLp_box_mul hL hE hf
  have hG := memLp_box_mul hL hE hg
  have hfg : MemLp (fun x => f x + g x) 2 (volume.restrict (boxSetND b3 L)) := hf.add hg
  rw [wNorm_eq_eLpNorm hL hμ hf, wNorm_eq_eLpNorm hL hμ hg, wNorm_eq_eLpNorm hL hμ hfg,
    ← ENNReal.toReal_add hF.eLpNorm_ne_top hG.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF.eLpNorm_ne_top, hG.eLpNorm_ne_top⟩) ?_
  have h := eLpNorm_add_le (f := fun x => ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * f x)
    (g := fun x => ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * g x)
    (μ := volume.restrict (boxSetND b3 L)) (one_le_two : (1 : ENNReal) ≤ 2)
  refine le_trans (le_of_eq ?_) h
  congr 1; funext x; simp only [Pi.add_apply]; ring

lemma wNorm_congr {f g : R3 → ℂ} (h : ∀ x ∈ boxSetND b3 L, f x = g x) :
    wNorm L μ f = wNorm L μ g := by
  unfold wNorm
  congr 1
  exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by simp only [h x hx]

lemma wNorm_neg (f : R3 → ℂ) : wNorm L μ (fun x => -f x) = wNorm L μ f := by
  simp only [wNorm, norm_neg]

/-- Multiplication by a continuous function, from `L²(Q_L)` to the weighted norm. -/
lemma exists_wNorm_mul_le (hL : 0 < L) (hμ : Continuous μ) {m : R3 → ℂ} (hm : Continuous m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : R3 → ℂ, MemLp f 2 (volume.restrict (boxSetND b3 L)) →
      wNorm L μ (fun x => m x * f x) ≤ K * √(∫ x in boxSetND b3 L, ‖f x‖ ^ 2) := by
  have hE : Continuous fun x : R3 => ‖m x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
    (hm.norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (hμ.comp contDiff_yz2.continuous)))
  obtain ⟨K, hK⟩ := exists_bound_box hL hE
  refine ⟨√(max K 0), Real.sqrt_nonneg _, fun f hf => ?_⟩
  rw [wNorm, ← Real.sqrt_mul (le_max_right _ _), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (setIntegral_mono_on
    (integrable_norm_sq_mul_exp hL hμ (memLp_box_mul hL hm hf))
    (hf.norm.integrable_sq.const_mul _) (measurableSet_boxSetND b3 L) fun x hx => ?_)
  rw [norm_mul, mul_pow]
  have h := (le_abs_self _).trans ((hK x hx).trans (le_max_left K 0))
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖f x‖)]

end Norms

/-! ## Conjugation by `e^{σ x₀}` -/

section Conj

variable {μ : R2 → ℝ}

lemma dirDeriv_exp_x0 (σ : ℝ) {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) (j : Fin 3) (x : R3) :
    dirDeriv b3 j (fun y => Complex.exp (((σ * y 0 : ℝ) : ℂ)) * w y) x =
      Complex.exp (((σ * x 0 : ℝ) : ℂ)) *
        (dirDeriv b3 j w x + (σ : ℂ) * delta0 j * w x) := by
  have hp : HasFDerivAt (fun y : R3 => y 0) (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt
  have hE : HasFDerivAt (fun y : R3 => Complex.exp (((σ * y 0 : ℝ) : ℂ))) _ x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x (hp.const_mul σ))).cexp
  have hw' := (hw.differentiable (by norm_num) x).hasFDerivAt
  unfold dirDeriv
  change fderiv ℝ ((fun y : R3 => Complex.exp (((σ * y 0 : ℝ) : ℂ))) * w) x (b3 j) = _
  rw [(hE.mul hw').fderiv]
  have hb : (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) (b3 j) =
      if j = 0 then (1 : ℝ) else 0 := by
    fin_cases j <;> simp [b3]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, hb, delta0, Function.comp_apply]
  split_ifs <;> push_cast <;> ring

lemma ctaCarlemanOp_sub (μ : R2 → ℝ) (τ : ℝ) {f g : R3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : R3) :
    ctaCarlemanOp μ τ (fun y => f y - g y) x = ctaCarlemanOp μ τ f x - ctaCarlemanOp μ τ g x := by
  have h1 : ∀ j, dirDeriv b3 j (fun y => f y - g y) =
      fun y => dirDeriv b3 j f y - dirDeriv b3 j g y := fun j => funext fun y =>
    dirDeriv_sub b3 j (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  have h2 : ∀ j, dirDeriv b3 j (fun y => dirDeriv b3 j f y - dirDeriv b3 j g y) x =
      dirDeriv b3 j (dirDeriv b3 j f) x - dirDeriv b3 j (dirDeriv b3 j g) x := fun j =>
    dirDeriv_sub b3 j ((contDiff_dirDeriv b3 j hf).differentiable (by norm_num) x)
      ((contDiff_dirDeriv b3 j hg).differentiable (by norm_num) x)
  simp only [ctaCarlemanOp, ctaLaplacian, h1, h2]
  ring

/-- `P_σ (e^{-σ x₀} v) = e^{-σ x₀} e^{-2μ} div(A₀ ∇v)`. -/
lemma ctaCarlemanOp_exp_neg (hμ : ContDiff ℝ 2 μ) (σ : ℝ) {v : R3 → ℂ} (hv : ContDiff ℝ 2 v)
    (x : R3) : ctaCarlemanOp μ σ (fun y => Complex.exp (((-σ * y 0 : ℝ) : ℂ)) * v y) x =
      Complex.exp (((-σ * x 0 : ℝ) : ℂ)) * ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) *
        divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) v x := by
  have hw := contDiff_exp_x0_mul (-σ) hv
  have h := conj_residual_eq μ σ (q := fun _ => 0) hw x
  have hz : ∀ y : R3, Complex.exp (((σ * y 0 : ℝ) : ℂ)) *
      (Complex.exp (((-σ * y 0 : ℝ) : ℂ)) * v y) = v y := fun y => by
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  simp only [hz, zero_mul, sub_zero] at h
  rw [← h, show divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) v x =
    ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaLaplacian μ v x from
      divAnisoOpND_cta_unit_eq (hμ.of_le (by norm_num)) hv x]
  have hE : ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  rw [neg_mul]
  linear_combination (-(Complex.exp (((-(σ * x 0) : ℝ) : ℂ)) * ctaLaplacian μ v x)) * hE

end Conj

/-! ## Smooth approximate exponential solutions -/

section Approx

variable {μ : R2 → ℝ} {L : ℝ}

/-- For `b ∈ C²` and `σ ≠ 0` there are `C²` functions `v_n` with bounded gradient norm and
`div(A₀∇v_n) → 0` in `L²(Q_L)`, such that `ρ_n = e^{-σ x₀} v_n - b` is eventually of size
`O(‖P_σ b‖/|σ|)` with `P_σ ρ_n` of size `O(‖P_σ b‖)`. -/
theorem exists_cgo_approx (hL : 0 < L) (hμ : ContDiff ℝ 2 μ) {σ : ℝ} (hσ : σ ≠ 0) {b : R3 → ℂ}
    (hb : ContDiff ℝ 2 b) :
    ∃ (v : ℕ → R3 → ℂ) (hv : ∀ n, ContDiff ℝ 2 (v n)) (H : ℝ),
      Tendsto (fun n => ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) (v n) x‖ ^ 2) atTop (𝓝 0) ∧
      (∀ n, h1GradNormSqC L (embH1C L hL (v n) ((hv n).of_le (by norm_num))) ≤ H) ∧
      ∀ᶠ n in atTop,
        wNorm L μ (fun x => Complex.exp (((-σ * x 0 : ℝ) : ℂ)) * v n x - b x) ≤
            L / |σ| * wNorm (2 * L) μ (ctaCarlemanOp μ σ b) + 1 / |σ| ∧
          wNorm L μ (ctaCarlemanOp μ σ
            (fun x => Complex.exp (((-σ * x 0 : ℝ) : ℂ)) * v n x - b x)) ≤
            wNorm (2 * L) μ (ctaCarlemanOp μ σ b) + 1 := by
  have h2L : 0 < 2 * L := by positivity
  have hμc := hμ.continuous
  set Q : Set R3 := boxSetND b3 L
  set Q2 : Set R3 := boxSetND b3 (2 * L)
  have hQm : MeasurableSet Q := measurableSet_boxSetND b3 _
  have hQ2m : MeasurableSet Q2 := measurableSet_boxSetND b3 _
  have hQsub := Measure.restrict_mono (μ := (volume : Measure R3)) (boxSetND_subset_two hL) le_rfl
  have hwmono : ∀ {f : R3 → ℂ}, MemLp f 2 (volume.restrict Q2) →
      wNorm L μ f ≤ wNorm (2 * L) μ f := fun {f} hf => by
    unfold wNorm
    exact Real.sqrt_le_sqrt (setIntegral_mono_set
      (integrable_norm_sq_mul_exp (by positivity) hμc hf)
      (Eventually.of_forall fun x => by positivity)
      (Eventually.of_forall (boxSetND_subset_two hL)))
  have hq0 : Continuous (0 : R3 → ℂ) := continuous_const
  obtain ⟨r, hrm, hrn, hsol⟩ := exists_veryWeak_cta_cgo hL le_rfl hμ hq0
    (fun x _ => by simp) hσ (by simp)
    (contDiff_exp_x0_mul σ hb)
  have hrn' : wNorm (2 * L) μ r ≤ L / |σ| * wNorm (2 * L) μ (ctaCarlemanOp μ σ b) := by
    refine hrn.trans_eq ?_
    simp only [wNorm]
    congr 3; funext x
    rw [conj_residual_eq μ σ hb x]; simp
  set u : R3 → ℂ := Q2.indicator fun x => Complex.exp (((σ * x 0 : ℝ) : ℂ)) * b x +
    Complex.exp (((σ * x 0 : ℝ) : ℂ)) * r x with hu
  have hum : MemLp u 2 volume := (memLp_indicator_iff_restrict hQ2m.nullMeasurableSet).mpr
    ((memLp_box_of_continuous h2L (contDiff_exp_x0_mul σ hb).continuous).add
      (memLp_box_mul h2L (continuous_exp_x0 σ) hrm))
  obtain ⟨v, hv, H, hr0, hH, hvm, hvu⟩ := exists_smooth_approx hL hμ hum hsol
  refine ⟨v, hv, H, hr0, hH, ?_⟩
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_wNorm_mul_le hL hμc (continuous_exp_x0 (-σ))
  have hEn : Continuous fun x : R3 => ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (hμc.comp contDiff_yz2.continuous)).neg)
  obtain ⟨K₂, hK₂, hK₂'⟩ := exists_wNorm_mul_le hL hμc ((continuous_exp_x0 (-σ)).mul hEn)
  have t1 : Tendsto (fun n => K₁ * √(∫ x in Q, ‖v n x - u x‖ ^ 2)) atTop (𝓝 0) := by
    simpa using hvu.sqrt.const_mul K₁
  have t2 : Tendsto (fun n => K₂ * √(∫ x in Q,
      ‖divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) (v n) x‖ ^ 2)) atTop (𝓝 0) := by
    simpa using hr0.sqrt.const_mul K₂
  have hσ' : 0 < 1 / |σ| := by positivity
  filter_upwards [t1.eventually (gt_mem_nhds hσ'), t2.eventually (gt_mem_nhds one_pos)]
    with n h1 h2
  have hPc := continuous_ctaCarlemanOp hμc σ hb
  constructor
  · have hd : MemLp (fun x => v n x - u x) 2 (volume.restrict Q) := ((hvm n).sub hum).restrict Q
    have hr' : MemLp r 2 (volume.restrict Q) := hrm.mono_measure hQsub
    rw [wNorm_congr (g := fun x => Complex.exp (((-σ * x 0 : ℝ) : ℂ)) * (v n x - u x) + r x)]
    · refine (wNorm_add_le hL hμc (memLp_box_mul hL (continuous_exp_x0 (-σ)) hd) hr').trans ?_
      have a1 := hK₁' _ hd
      have a2 := (hwmono hrm).trans hrn'
      linarith
    · intro x hx
      have hz : Complex.exp (((-σ * x 0 : ℝ) : ℂ)) * Complex.exp (((σ * x 0 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hux : u x = Complex.exp (((σ * x 0 : ℝ) : ℂ)) * b x +
          Complex.exp (((σ * x 0 : ℝ) : ℂ)) * r x :=
        Set.indicator_of_mem (boxSetND_subset_two hL hx) _
      beta_reduce
      rw [hux]
      linear_combination (b x + r x) * hz
  · have e : ∀ x, ctaCarlemanOp μ σ (fun x => Complex.exp (((-σ * x 0 : ℝ) : ℂ)) * v n x - b x) x =
        Complex.exp (((-σ * x 0 : ℝ) : ℂ)) * ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) *
          divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) (v n) x + -ctaCarlemanOp μ σ b x := fun x => by
      rw [ctaCarlemanOp_sub μ σ (contDiff_exp_x0_mul (-σ) (hv n)) hb,
        ctaCarlemanOp_exp_neg hμ σ (hv n), sub_eq_add_neg]
    have hD : Continuous (divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) (v n)) :=
      continuous_divAnisoOpND (contDiff_anisoRealToC (contDiff_ctaAnisoMatR_unit hμ)) (hv n)
    rw [wNorm_congr fun x _ => e x]
    refine (wNorm_add_le hL hμc (f := fun x => Complex.exp (((-σ * x 0 : ℝ) : ℂ)) *
      ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) * divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) (v n) x)
      (g := fun x => -ctaCarlemanOp μ σ b x) (memLp_box_of_continuous hL
      (((continuous_exp_x0 (-σ)).mul hEn).mul hD)) (memLp_box_of_continuous hL hPc.neg)).trans ?_
    have a1 : wNorm L μ (fun x => Complex.exp (((-σ * x 0 : ℝ) : ℂ)) *
        ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) *
          divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) (v n) x) ≤ _ :=
      hK₂' _ (memLp_box_of_continuous hL hD)
    have a2 := hwmono (memLp_box_of_continuous h2L hPc)
    rw [wNorm_neg]
    linarith

end Approx

/-! ## The trilinear integral -/

section Tensor

variable {μ : R2 → ℝ} {L : ℝ}

/-- `∫_{Q_L} ∑_{i,l} S_{il} f_i g_l`. -/
noncomputable def tensorInt (L : ℝ) (S : Fin 3 → Fin 3 → R3 → ℂ) (f g : Fin 3 → R3 → ℂ) : ℂ :=
  ∫ x in boxSetND b3 L, ∑ i, ∑ l, S i l x * f i x * g l x

lemma integrableOn_tensor {S : Fin 3 → Fin 3 → R3 → ℂ} (hS : ∀ i l, Continuous (S i l))
    {f g : Fin 3 → R3 → ℂ} (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IntegrableOn (fun x => ∑ i, ∑ l, S i l x * f i x * g l x) (boxSetND b3 L) volume :=
  integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun l _ => ((hS i l).mul (hf i)).mul (hg l))

/-- Weighted Cauchy-Schwarz for `tensorInt`. -/
lemma norm_tensorInt_le (hL : 0 < L) (hμ : Continuous μ) {S : Fin 3 → Fin 3 → R3 → ℂ}
    (hS : ∀ i l, Continuous (S i l)) {N : ℝ} (hN : 0 ≤ N)
    (hSN : ∀ i l, ∀ x ∈ boxSetND b3 L, ‖S i l x * ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ)‖ ≤ N)
    {f g : Fin 3 → R3 → ℂ} (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) {α β : ℝ}
    (hα : 0 ≤ α) (hfα : ∀ i, wNorm L μ (f i) ≤ α) (hgβ : ∀ i, wNorm L μ (g i) ≤ β) :
    ‖tensorInt L S f g‖ ≤ 9 * N * (α * β) := by
  have hEn : Continuous fun x : R3 => ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (hμ.comp contDiff_yz2.continuous)).neg)
  have hi : ∀ i l, IntegrableOn (fun x => S i l x * f i x * g l x) (boxSetND b3 L) volume :=
    fun i l => integrableOn_boxSetND_of_continuous b3 L (((hS i l).mul (hf i)).mul (hg l))
  have hone : ∀ i l, ‖∫ x in boxSetND b3 L, S i l x * f i x * g l x‖ ≤ N * (α * β) := fun i l => by
    have h := (weighted_pairing_le hL hN hμ
      (dq := fun x => S i l x * ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ))
      ((hS i l).mul hEn) (hSN i l)
      (memLp_box_of_continuous hL (hf i)) (memLp_box_of_continuous hL (hg l))).2
    have e : ∀ x, S i l x * ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) * f i x * g l x *
        ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) = S i l x * f i x * g l x := fun x => by
      have hE : ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
      linear_combination (S i l x * f i x * g l x) * hE
    simp only [e] at h
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hfα i) (hgβ l) (wNorm_nonneg _) hα) hN
  unfold tensorInt
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hi i l]
  calc ‖∑ i, ∫ x in boxSetND b3 L, ∑ l, S i l x * f i x * g l x‖
      ≤ ∑ _i : Fin 3, ∑ _l : Fin 3, N * (α * β) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [integral_finsetSum _ fun l _ => hi i l]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hone i l)
    _ = 9 * N * (α * β) := by simp; ring

/-- Expansion of `∫ S X₁ X₂` for `X₁ = τ G₁ + E₁`, `X₂ = -τ G₂ + E₂` with a cut-off that is `1` on
the support of `S`. -/
lemma tensorInt_expand {S : Fin 3 → Fin 3 → R3 → ℂ} (hS : ∀ i l, Continuous (S i l))
    {χ : R3 → ℂ} (hSχ : ∀ i l x, S i l x * χ x = S i l x) (τ : ℝ)
    {X₁ X₂ G₁ G₂ F₁ F₂ : Fin 3 → R3 → ℂ}
    (hG₁ : ∀ i, Continuous (G₁ i)) (hG₂ : ∀ i, Continuous (G₂ i))
    (hF₁ : ∀ i, Continuous (F₁ i)) (hF₂ : ∀ i, Continuous (F₂ i))
    (h₁ : ∀ i x, F₁ i x = χ x * (X₁ i x - (τ : ℂ) * G₁ i x))
    (h₂ : ∀ i x, F₂ i x = χ x * (X₂ i x + (τ : ℂ) * G₂ i x)) :
    (τ : ℂ) ^ 2 * tensorInt L S G₁ G₂ = -tensorInt L S X₁ X₂ + (τ : ℂ) * tensorInt L S G₁ F₂ -
      (τ : ℂ) * tensorInt L S F₁ G₂ + tensorInt L S F₁ F₂ := by
  have i1 := integrableOn_tensor (L := L) hS hG₁ hG₂
  have i2 := integrableOn_tensor (L := L) hS hG₁ hF₂
  have i3 := integrableOn_tensor (L := L) hS hF₁ hG₂
  have i4 := integrableOn_tensor (L := L) hS hF₁ hF₂
  have key : tensorInt L S X₁ X₂ = (τ : ℂ) * tensorInt L S G₁ F₂ -
      (τ : ℂ) * tensorInt L S F₁ G₂ + tensorInt L S F₁ F₂ -
        (τ : ℂ) ^ 2 * tensorInt L S G₁ G₂ := by
    set T : (Fin 3 → R3 → ℂ) → (Fin 3 → R3 → ℂ) → R3 → ℂ := fun f g x =>
      ∑ i, ∑ l, S i l x * f i x * g l x with hT
    have j1 : IntegrableOn (fun x => (τ : ℂ) * T G₁ F₂ x - (τ : ℂ) * T F₁ G₂ x) (boxSetND b3 L)
        volume := (i2.const_mul _).sub (i3.const_mul _)
    have j2 : IntegrableOn (fun x => (τ : ℂ) * T G₁ F₂ x - (τ : ℂ) * T F₁ G₂ x + T F₁ F₂ x)
        (boxSetND b3 L) volume := j1.add i4
    have k1 := integral_sub (i2.const_mul (τ : ℂ)) (i3.const_mul (τ : ℂ))
    have k2 := integral_add j1 i4
    have k3 := integral_sub j2 (i1.const_mul ((τ : ℂ) ^ 2))
    have e : ∀ f g, tensorInt L S f g = ∫ x in boxSetND b3 L, T f g x := fun _ _ => rfl
    rw [e, e, e, e, e, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      (k3.trans (congrArg₂ _ (k2.trans (congrArg₂ _ k1 rfl)) rfl))
    simp only [hT]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h₁, h₂]
    have hx := hSχ i l x
    linear_combination (-(X₁ i x * X₂ l x) - χ x * (X₁ i x - (τ : ℂ) * G₁ i x) *
      (X₂ l x + (τ : ℂ) * G₂ l x) + (X₁ i x * X₂ l x) - (τ : ℂ) * G₁ i x *
      (X₂ l x + (τ : ℂ) * G₂ l x) + (τ : ℂ) * (X₁ i x - (τ : ℂ) * G₁ i x) * G₂ l x -
      (X₁ i x - (τ : ℂ) * G₁ i x) * (X₂ l x + (τ : ℂ) * G₂ l x)) * hx
  rw [key]; ring

end Tensor

/-! ## Zero linearized data force the leading term to vanish -/

section Leading

variable {μ : R2 → ℝ} {S : AnisoMatR 3} {R L c_min C_max t : ℝ}

/-- The entries of `S` as complex functions. -/
noncomputable def matC (S : AnisoMatR 3) : Fin 3 → Fin 3 → R3 → ℂ := fun i l x => (S x i l : ℂ)

/-- `A₀ + t S`. -/
noncomputable def ctaPert (μ : R2 → ℝ) (S : AnisoMatR 3) (t : ℝ) : AnisoMatR 3 :=
  fun x => ctaUnit μ x + t • S x

lemma continuous_ctaPert (hμ : Continuous μ) (hS : ∀ i j, Continuous fun x => S x i j) (t : ℝ)
    (i j : Fin 3) : Continuous fun x => ctaPert μ S t x i j := by
  have h : Continuous fun x => ctaUnit μ x i j :=
    (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ)
      (contDiff_zero.mpr continuous_const) i j).continuous
  exact h.add ((hS i j).const_smul t)

lemma bilinC_pert_sub (hL : 0 < L) (hμ : ContDiff ℝ 2 μ) (hS : ∀ i j, Continuous fun x => S x i j)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) :
    h1AnisoBilinC L (ctaPert μ S t)
        (embH1C L hL v₁ (hv₁.of_le (by norm_num))) (embH1C L hL v₂ (hv₂.of_le (by norm_num))) -
      h1AnisoBilinC L (ctaUnit μ) (embH1C L hL v₁ (hv₁.of_le (by norm_num)))
        (embH1C L hL v₂ (hv₂.of_le (by norm_num))) =
      (t : ℂ) * tensorInt L (matC S) (fun i => dirDeriv b3 i v₁) (fun i => dirDeriv b3 i v₂) := by
  have hc := continuous_ctaPert hμ.continuous hS t
  have hc0 : ∀ i j : Fin 3, Continuous (fun x => ctaUnit μ x i j) :=
    fun i j => (contDiff_ctaAnisoMatR_unit hμ i j).continuous
  have hint : ∀ {B : AnisoMatR 3}, (∀ i j, Continuous fun x => B x i j) →
      IntegrableOn (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i v₁ x * dirDeriv b3 j v₂ x) (boxSetND b3 L) volume :=
    fun hB => integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((Complex.continuous_ofReal.comp (hB i j)).mul
        (continuous_dirDeriv b3 i hv₁)).mul (continuous_dirDeriv b3 j hv₂))
  unfold tensorInt
  rw [h1AnisoBilinC_embH1C hL hc, h1AnisoBilinC_embH1C hL hc0, ← integral_const_mul,
    ← integral_sub (hint hc) (hint hc0)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : anisoRealToC (ctaPert μ S t) x i j =
      anisoRealToC (ctaUnit μ) x i j + (t : ℂ) * matC S i j x := by
    simp [anisoRealToC, ctaPert, matC]
  rw [this]; ring

/-- **Smooth quasimode pair at one frequency.** If the data of `A₀ + t S` and `A₀` agree on weak
`A₀`-solutions, then near any `C²` amplitudes `b₁, b₂` there are `C²` functions `w₁, w₂`, at
distance `O(‖P b‖/τ)`, for which the quadratic form of `S` on the gradients of `e^{τx₀} w₁`,
`e^{-τx₀} w₂` is at most `1`. -/
theorem exists_quasimode_pair (hL : 0 < L) (hc : 0 < c_min) (hμ : ContDiff ℝ 2 μ)
    (hS : ∀ i j, Continuous fun x => S x i j) (ht : t ≠ 0)
    (hE : IsAnisoElliptic c_min C_max (ctaUnit μ))
    (hE' : IsAnisoElliptic c_min C_max (ctaPert μ S t))
    (h0 : HasZeroDataDiff hL hc (fun i j => (contDiff_ctaAnisoMatR_unit hμ i j).continuous) hE
      (ctaPert μ S t))
    {τ : ℝ} (hτ : 1 ≤ τ) {b₁ b₂ : R3 → ℂ} (hb₁ : ContDiff ℝ 2 b₁) (hb₂ : ContDiff ℝ 2 b₂) :
    ∃ w₁ w₂ : R3 → ℂ, ContDiff ℝ 2 w₁ ∧ ContDiff ℝ 2 w₂ ∧
      wNorm L μ (fun x => w₁ x - b₁ x) ≤
        L / τ * wNorm (2 * L) μ (ctaCarlemanOp μ τ b₁) + 1 / τ ∧
      wNorm L μ (fun x => w₂ x - b₂ x) ≤
        L / τ * wNorm (2 * L) μ (ctaCarlemanOp μ (-τ) b₂) + 1 / τ ∧
      wNorm L μ (ctaCarlemanOp μ τ (fun x => w₁ x - b₁ x)) ≤
        wNorm (2 * L) μ (ctaCarlemanOp μ τ b₁) + 1 ∧
      wNorm L μ (ctaCarlemanOp μ (-τ) (fun x => w₂ x - b₂ x)) ≤
        wNorm (2 * L) μ (ctaCarlemanOp μ (-τ) b₂) + 1 ∧
      ‖tensorInt L (matC S) (fun i x => dirDeriv b3 i w₁ x + (τ : ℂ) * delta0 i * w₁ x)
        (fun i x => dirDeriv b3 i w₂ x - (τ : ℂ) * delta0 i * w₂ x)‖ ≤ 1 := by
  have hτ0 : τ ≠ 0 := by linarith
  have habs : |τ| = τ := abs_of_pos (by linarith)
  obtain ⟨v₁, hv₁, H₁, hr₁, hH₁, he₁⟩ := exists_cgo_approx hL hμ hτ0 hb₁
  obtain ⟨v₂, hv₂, H₂, hr₂, hH₂, he₂⟩ := exists_cgo_approx hL hμ (neg_ne_zero.mpr hτ0) hb₂
  rw [habs] at he₁
  rw [abs_neg, habs] at he₂
  have hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => ctaUnit μ x i j) := contDiff_ctaAnisoMatR_unit hμ
  set P : (R3 → ℂ) → R3 → ℂ := fun v => divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) v with hPdef
  set J : ℕ → ℂ := fun n => tensorInt L (matC S) (fun i => dirDeriv b3 i (v₁ n))
    (fun i => dirDeriv b3 i (v₂ n)) with hJdef
  have hJ : Tendsto J atTop (𝓝 0) := by
    set κ := L ^ 2 / (12 * c_min ^ 2)
    have hb : ∀ n, ‖(t : ℂ) * J n‖ ≤ 4 * C_max *
        (√(κ * ∫ x in boxSetND b3 L, ‖P (v₁ n) x‖ ^ 2) * √H₂ +
          √H₁ * √(κ * ∫ x in boxSetND b3 L, ‖P (v₂ n) x‖ ^ 2) +
          √(κ * ∫ x in boxSetND b3 L, ‖P (v₁ n) x‖ ^ 2) *
            √(κ * ∫ x in boxSetND b3 L, ‖P (v₂ n) x‖ ^ 2)) := fun n => by
      rw [hJdef]
      simp only
      rw [← bilinC_pert_sub hL hμ hS (hv₁ n) (hv₂ n)]
      exact norm_bilinC_diff_le hL hc hA (continuous_ctaPert hμ.continuous hS t) hE hE' h0
        (hv₁ n) (hv₂ n) le_rfl le_rfl (hH₁ n) (hH₂ n)
    have s1 : Tendsto (fun n => √(κ * ∫ x in boxSetND b3 L, ‖P (v₁ n) x‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (hr₁.const_mul κ).sqrt
    have s2 : Tendsto (fun n => √(κ * ∫ x in boxSetND b3 L, ‖P (v₂ n) x‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (hr₂.const_mul κ).sqrt
    have hup := (((s1.mul_const (√H₂)).add (s2.const_mul (√H₁))).add (s1.mul s2)).const_mul
      (4 * C_max)
    have h2 : Tendsto (fun n => (t : ℂ) * J n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hup)
        (fun _ => norm_nonneg _) hb
    have h3 := h2.const_mul ((t : ℂ)⁻¹)
    simp only [mul_zero] at h3
    refine h3.congr fun n => ?_
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_mul]
  have hJ1 : ∀ᶠ n in atTop, ‖J n‖ < 1 := by
    have := hJ.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨n, ⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅⟩ := (he₁.and (he₂.and hJ1)).exists
  refine ⟨_, _, contDiff_exp_x0_mul (-τ) (hv₁ n), contDiff_exp_x0_mul (- -τ) (hv₂ n),
    a₁, a₃, a₂, a₄, le_trans (le_of_eq ?_) a₅.le⟩
  rw [hJdef]
  simp only [tensorInt]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [dirDeriv_exp_x0 (-τ) ((hv₁ n).of_le (by norm_num)) i x,
    dirDeriv_exp_x0 (- -τ) ((hv₂ n).of_le (by norm_num)) l x]
  have hz : Complex.exp (((-τ * x 0 : ℝ) : ℂ)) * Complex.exp (((- -τ * x 0 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.ofReal_add]; simp
  push_cast at hz ⊢
  linear_combination (matC S i l x * dirDeriv b3 i (v₁ n) x * dirDeriv b3 l (v₂ n) x) * hz

end Leading

/-! ## The attenuated mixed ray transform -/

section Ray

variable {μ : R2 → ℝ} {S : AnisoMatR 3} {R L T c_min C_max t : ℝ}

/-- The gradient error of a corrected amplitude `w` near `b`, cut off to the support of `S`, is
`O(√|σ|)`. -/
lemma wNorm_correction_le (hL : 0 < L) (hμ : ContDiff ℝ 2 μ) {χ : R3 → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) {K : ℝ} (hK0 : 0 ≤ K) {σ : ℝ} (hσ : 1 ≤ |σ|)
    {b w G : R3 → ℂ} (hb : ContDiff ℝ 2 b) (hw : ContDiff ℝ 2 w) (hG : Continuous G) (i : Fin 3)
    (hK : wNorm L μ (fun x => toC χ x * dirDeriv b3 i (fun y => w y - b y) x) ≤
      K * (|σ| * wNorm L μ (fun y => w y - b y) +
        wNorm L μ (ctaCarlemanOp μ σ (fun y => w y - b y))))
    {C : ℝ} (hPb : wNorm (2 * L) μ (ctaCarlemanOp μ σ b) ≤ C * √|σ|)
    (hρ : wNorm L μ (fun x => w x - b x) ≤
      L / |σ| * wNorm (2 * L) μ (ctaCarlemanOp μ σ b) + 1 / |σ|)
    (hPρ : wNorm L μ (ctaCarlemanOp μ σ (fun x => w x - b x)) ≤
      wNorm (2 * L) μ (ctaCarlemanOp μ σ b) + 1)
    (hGb : wNorm L μ (fun x => dirDeriv b3 i b x + (σ : ℂ) * delta0 i * b x - (σ : ℂ) * G x) ≤
      C * √|σ|) :
    wNorm L μ (fun x => toC χ x *
        (dirDeriv b3 i w x + (σ : ℂ) * delta0 i * w x - (σ : ℂ) * G x)) ≤
      (C + K * ((L * C + 1) + (C + 1)) + (L * C + 1)) * √|σ| := by
  have hμc := hμ.continuous
  have hσ0 : 0 < |σ| := by linarith
  have hs1 : 1 ≤ √|σ| := Real.one_le_sqrt.mpr hσ
  set ρ : R3 → ℂ := fun x => w x - b x with hρdef
  have hρ2 : ContDiff ℝ 2 ρ := hw.sub hb
  have hχc : Continuous (toC χ) := (contDiff_toC hχ).continuous
  have hχb : ∀ x ∈ boxSetND b3 L, ‖toC χ x‖ ≤ 1 := fun x _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ0 x)]; exact hχ1 x
  have hδ : ‖delta0 i‖ ≤ 1 := by unfold delta0; split_ifs <;> simp
  -- `|σ| ‖ρ‖ ≤ (L C + 1) √|σ|`
  have r1 : |σ| * wNorm L μ ρ ≤ (L * C + 1) * √|σ| := by
    calc |σ| * wNorm L μ ρ ≤ |σ| * (L / |σ| * (C * √|σ|) + 1 / |σ|) := by
          refine mul_le_mul_of_nonneg_left (hρ.trans ?_) hσ0.le
          gcongr
      _ = L * C * √|σ| + 1 := by field_simp
      _ ≤ (L * C + 1) * √|σ| := by linarith
  have r2 : wNorm L μ (ctaCarlemanOp μ σ ρ) ≤ (C + 1) * √|σ| := by linarith
  have cA : Continuous fun x => dirDeriv b3 i b x + (σ : ℂ) * delta0 i * b x - (σ : ℂ) * G x :=
    ((continuous_dirDeriv b3 i hb).add (continuous_const.mul hb.continuous)).sub
      (continuous_const.mul hG)
  have b1 : wNorm L μ (fun x => toC χ x *
      (dirDeriv b3 i b x + (σ : ℂ) * delta0 i * b x - (σ : ℂ) * G x)) ≤ C * √|σ| := by
    have h := wNorm_mul_le hμc hχc cA zero_le_one hχb
    linarith
  have b2 : wNorm L μ (fun x => toC χ x * dirDeriv b3 i ρ x) ≤
      K * ((L * C + 1) + (C + 1)) * √|σ| := by
    refine hK.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    linarith
  have b3' : wNorm L μ (fun x => (toC χ x * ((σ : ℂ) * delta0 i)) * ρ x) ≤
      (L * C + 1) * √|σ| := by
    refine (wNorm_mul_le hμc (hχc.mul continuous_const) hρ2.continuous hσ0.le
      fun x hx => ?_).trans r1
    change ‖toC χ x * ((σ : ℂ) * delta0 i)‖ ≤ |σ|
    rw [norm_mul, norm_mul, Complex.norm_real σ, Real.norm_eq_abs σ]
    calc ‖toC χ x‖ * (|σ| * ‖delta0 i‖) ≤ 1 * (|σ| * 1) := by
          gcongr
          exact hχb x hx
      _ = |σ| := by ring
  have cB : Continuous fun x => toC χ x * dirDeriv b3 i ρ x :=
    hχc.mul (continuous_dirDeriv b3 i hρ2)
  have cC : Continuous fun x => (toC χ x * ((σ : ℂ) * delta0 i)) * ρ x :=
    (hχc.mul continuous_const).mul hρ2.continuous
  have e : ∀ x ∈ boxSetND b3 L, toC χ x *
      (dirDeriv b3 i w x + (σ : ℂ) * delta0 i * w x - (σ : ℂ) * G x) =
      toC χ x * (dirDeriv b3 i b x + (σ : ℂ) * delta0 i * b x - (σ : ℂ) * G x) +
        (toC χ x * dirDeriv b3 i ρ x + (toC χ x * ((σ : ℂ) * delta0 i)) * ρ x) := fun x _ => by
    rw [hρdef, dirDeriv_sub b3 i (hw.differentiable (by norm_num) x)
      (hb.differentiable (by norm_num) x)]
    ring
  rw [wNorm_congr e]
  refine (wNorm_add_le hL hμc
    (f := fun x => toC χ x *
      (dirDeriv b3 i b x + (σ : ℂ) * delta0 i * b x - (σ : ℂ) * G x))
    (g := fun x => toC χ x * dirDeriv b3 i ρ x + (toC χ x * ((σ : ℂ) * delta0 i)) * ρ x)
    (memLp_box_of_continuous hL (hχc.mul cA))
    (memLp_box_of_continuous hL (cB.add cC))).trans ?_
  have h2 := wNorm_add_le hL hμc (memLp_box_of_continuous hL cB) (memLp_box_of_continuous hL cC)
  linarith

/-- A smooth cut-off equal to `1` on `closedBall 0 R` and supported in a ball of radius `< L/2`. -/
lemma exists_cutoff (hL : 0 < L) (hRL : 2 * R < L) : ∃ (χ : R3 → ℝ) (R' : ℝ), 2 * R' < L ∧
    ContDiff ℝ 2 χ ∧ tsupport χ ⊆ closedBall (0 : R3) R' ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
    ∀ x : R3, ‖x‖ ≤ R → χ x = 1 := by
  set r : ℝ := max R (L / 8)
  have hr : 0 < r := lt_max_of_lt_right (by positivity)
  have hrL : r < L / 2 := max_lt (by linarith) (by linarith)
  let η : ContDiffBump (0 : R3) := ⟨r, (r + L / 2) / 2, hr, by linarith⟩
  refine ⟨η, (r + L / 2) / 2, by linarith, η.contDiff, η.tsupport_eq.subset, fun x => η.nonneg,
    fun x => η.le_one, fun x hx => η.one_of_mem_closedBall ?_⟩
  rw [mem_closedBall, dist_zero_right]
  exact hx.trans (le_max_left _ _)

/-- **The leading term vanishes.** Let `S` be a continuous matrix field supported in
`closedBall 0 R`, `2R < L`, such that `A₀ + t S` and `A₀` have equal data on weak `A₀`-solutions
for one `t ≠ 0`. Then for amplitude families as in `exists_tensor_beam_pair` the limit of
`∫ ∑ S_{il} G₁ᵢ G₂ₗ` is `0`. -/
theorem tensor_limit_eq_zero (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c_min)
    (hμ : ContDiff ℝ 2 μ) (hS : ∀ i j, Continuous fun x => S x i j)
    (hSR : ∀ x : R3, R < ‖x‖ → S x = 0) (ht : t ≠ 0)
    (hE : IsAnisoElliptic c_min C_max (ctaUnit μ))
    (hE' : IsAnisoElliptic c_min C_max (ctaPert μ S t))
    (h0 : HasZeroDataDiff hL hc (fun i j => (contDiff_ctaAnisoMatR_unit hμ i j).continuous) hE
      (ctaPert μ S t))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {b₁ b₂ : ℝ → R3 → ℂ} {G₁ G₂ : ℝ → Fin 3 → R3 → ℂ}
    (hb_c : ∀ τ ≥ 1, ContDiff ℝ 2 (b₁ τ) ∧ ContDiff ℝ 2 (b₂ τ))
    (hres : ∀ τ ≥ 1, wNorm (2 * L) μ (ctaCarlemanOp μ τ (b₁ τ)) ≤ C * √τ ∧
      wNorm (2 * L) μ (ctaCarlemanOp μ (-τ) (b₂ τ)) ≤ C * √τ)
    (hG : ∀ τ ≥ 1, ∀ i, Continuous (G₁ τ i) ∧ Continuous (G₂ τ i) ∧ wNorm L μ (G₁ τ i) ≤ B ∧
      wNorm L μ (G₂ τ i) ≤ B)
    (hgrad : ∀ τ ≥ 1, ∀ i, wNorm L μ (fun x => dirDeriv b3 i (b₁ τ) x +
          (τ : ℂ) * delta0 i * b₁ τ x - (τ : ℂ) * G₁ τ i x) ≤ C * √τ ∧
      wNorm L μ (fun x => dirDeriv b3 i (b₂ τ) x - (τ : ℂ) * delta0 i * b₂ τ x +
          (τ : ℂ) * G₂ τ i x) ≤ C * √τ)
    {ℓ : ℂ} (hlim : Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
      ∑ i, ∑ l, (S x i l : ℂ) * G₁ τ i x * G₂ τ l x) atTop (𝓝 ℓ)) : ℓ = 0 := by
  have hSc : ∀ i l, Continuous (matC S i l) := fun i l => Complex.continuous_ofReal.comp (hS i l)
  obtain ⟨χ, R', hR', hχ, hχs, hχ0, hχ1, hχR⟩ := exists_cutoff hL hRL
  obtain ⟨K, hK0, hK⟩ := wNorm_cutoff_dirDeriv_le hL hR' hμ hχ hχs hχ0 hχ1
  have hSχ : ∀ i l x, matC S i l x * toC χ x = matC S i l x := fun i l x => by
    by_cases hx : ‖x‖ ≤ R
    · simp [toC, hχR x hx]
    · simp [matC, hSR x (not_le.mp hx)]
  have hEn : Continuous fun x : R3 => ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)).neg)
  choose N hN using fun i l => exists_bound_box hL ((hSc i l).mul hEn).norm
  set N' : ℝ := ∑ i, ∑ l, |N i l| with hN'
  have hN'0 : 0 ≤ N' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hNb : ∀ i l, ∀ x ∈ boxSetND b3 L,
      ‖matC S i l x * ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ)‖ ≤ N' := fun i l x hx => by
    refine (le_abs_self _).trans ((hN i l x hx).trans ((le_abs_self _).trans ?_))
    refine (Finset.single_le_sum (f := fun l => |N i l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ l, |N i l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  set D : ℝ := C + K * ((L * C + 1) + (C + 1)) + (L * C + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  set KK : ℝ := 1 + 9 * N' * (2 * (B * D) + D * D) with hKK
  have hbound : ∀ τ ≥ 1, ‖tensorInt L (matC S) (G₁ τ) (G₂ τ)‖ ≤ KK / √τ := by
    intro τ hτ
    have hτ0 : 0 < τ := by linarith
    have habs : |τ| = τ := abs_of_pos hτ0
    have hs0 : 0 < √τ := Real.sqrt_pos.mpr hτ0
    have hss : √τ * √τ = τ := Real.mul_self_sqrt hτ0.le
    obtain ⟨w₁, w₂, hw₁, hw₂, a₁, a₂, a₃, a₄, a₅⟩ := exists_quasimode_pair hL hc hμ hS ht hE hE' h0
      hτ (hb_c τ hτ).1 (hb_c τ hτ).2
    set F₁ : Fin 3 → R3 → ℂ := fun i x => toC χ x *
      (dirDeriv b3 i w₁ x + (τ : ℂ) * delta0 i * w₁ x - (τ : ℂ) * G₁ τ i x) with hF₁
    set F₂ : Fin 3 → R3 → ℂ := fun i x => toC χ x *
      (dirDeriv b3 i w₂ x - (τ : ℂ) * delta0 i * w₂ x + (τ : ℂ) * G₂ τ i x) with hF₂
    have hχc : Continuous (toC χ) := (contDiff_toC hχ).continuous
    have cF₁ : ∀ i, Continuous (F₁ i) := fun i => hχc.mul
      (((continuous_dirDeriv b3 i hw₁).add (continuous_const.mul hw₁.continuous)).sub
        (continuous_const.mul (hG τ hτ i).1))
    have cF₂ : ∀ i, Continuous (F₂ i) := fun i => hχc.mul
      (((continuous_dirDeriv b3 i hw₂).sub (continuous_const.mul hw₂.continuous)).add
        (continuous_const.mul (hG τ hτ i).2.1))
    have nF₁ : ∀ i, wNorm L μ (F₁ i) ≤ D * √τ := fun i => by
      have h := wNorm_correction_le (σ := τ) hL hμ hχ hχ0 hχ1 hK0 (by rw [habs]; exact hτ)
        (hb_c τ hτ).1 hw₁ (hG τ hτ i).1 i
        (hK τ (by rw [habs]; exact hτ) _ (hw₁.sub (hb_c τ hτ).1) i) (C := C)
        (by rw [habs]; exact (hres τ hτ).1) (by rw [habs]; exact a₁) a₃
        (by rw [habs]; exact (hgrad τ hτ i).1)
      rwa [habs] at h
    have nF₂ : ∀ i, wNorm L μ (F₂ i) ≤ D * √τ := fun i => by
      have habs' : |(-τ)| = τ := by rw [abs_neg, habs]
      have h := wNorm_correction_le (σ := -τ) hL hμ hχ hχ0 hχ1 hK0 (by rw [habs']; exact hτ)
        (hb_c τ hτ).2 hw₂ (hG τ hτ i).2.1 i
        (hK (-τ) (by rw [habs']; exact hτ) _ (hw₂.sub (hb_c τ hτ).2) i) (C := C)
        (by rw [habs']; exact (hres τ hτ).2) (by rw [habs']; exact a₂) a₄
        (by
          rw [habs']
          refine le_trans (le_of_eq (wNorm_congr fun x _ => ?_)) (hgrad τ hτ i).2
          push_cast; ring)
      rw [habs'] at h
      refine le_trans (le_of_eq (wNorm_congr fun x _ => ?_)) h
      rw [hF₂]; push_cast; ring
    have key := tensorInt_expand (L := L) hSc hSχ τ (fun i => (hG τ hτ i).1)
      (fun i => (hG τ hτ i).2.1) cF₁ cF₂ (fun _ _ => rfl) (fun _ _ => rfl)
    have hμc := hμ.continuous
    have m1 := norm_tensorInt_le hL hμc hSc hN'0 hNb (fun i => (hG τ hτ i).1) cF₂ hB
      (fun i => (hG τ hτ i).2.2.1) nF₂
    have m2 := norm_tensorInt_le hL hμc hSc hN'0 hNb cF₁ (fun i => (hG τ hτ i).2.1)
      (by positivity) nF₁ (fun i => (hG τ hτ i).2.2.2)
    have m3 := norm_tensorInt_le hL hμc hSc hN'0 hNb cF₁ cF₂ (by positivity) nF₁ nF₂
    have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, habs]
    have n1 : τ ^ 2 * ‖tensorInt L (matC S) (G₁ τ) (G₂ τ)‖ ≤
        1 + τ * (9 * N' * (B * (D * √τ))) + τ * (9 * N' * (D * √τ * B)) +
          9 * N' * (D * √τ * (D * √τ)) := by
      calc τ ^ 2 * ‖tensorInt L (matC S) (G₁ τ) (G₂ τ)‖
          = ‖(τ : ℂ) ^ 2 * tensorInt L (matC S) (G₁ τ) (G₂ τ)‖ := by
            rw [norm_mul, norm_pow, hτn]
        _ ≤ _ := by
            rw [key]
            refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact a₅) ?_)) ?_)) m3)
            · rw [norm_mul, hτn]; exact mul_le_mul_of_nonneg_left m1 hτ0.le
            · rw [norm_mul, hτn]; exact mul_le_mul_of_nonneg_left m2 hτ0.le
    have hs1 : 1 ≤ √τ := Real.one_le_sqrt.mpr hτ
    have n2 : 1 + τ * (9 * N' * (B * (D * √τ))) + τ * (9 * N' * (D * √τ * B)) +
        9 * N' * (D * √τ * (D * √τ)) ≤ KK * (τ * √τ) := by
      have q1 : 1 ≤ τ * √τ := one_le_mul_of_one_le_of_one_le hτ hs1
      have q2 : 9 * N' * (D * D) * τ ≤ 9 * N' * (D * D) * (τ * √τ) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hτ0.le hs1) (by positivity)
      have q3 : 9 * N' * (D * √τ * (D * √τ)) = 9 * N' * (D * D) * τ := by
        calc 9 * N' * (D * √τ * (D * √τ)) = 9 * N' * (D * D) * (√τ * √τ) := by ring
          _ = _ := by rw [hss]
      rw [q3, hKK]
      linarith
    rw [le_div_iff₀ hs0]
    have n3 := n1.trans n2
    have n4 : τ ^ 2 = τ * √τ * √τ := by rw [mul_assoc, hss]; ring
    rw [n4] at n3
    have hpos : 0 < τ * √τ := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    linarith
  have hz : Tendsto (fun τ : ℝ => KK / √τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hlim0 : Tendsto (fun τ : ℝ => tensorInt L (matC S) (G₁ τ) (G₂ τ)) atTop (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop 1] with τ hτ using hbound τ hτ) hz
  exact tendsto_nhds_unique hlim hlim0

/-- **The attenuated mixed ray transform of the perturbation vanishes, difference form.** -/
theorem attenuated_tensor_ray_eq_zero_of_zeroDataDiff (hL : 0 < L) (hRL : 2 * R < L)
    (hc : 0 < c_min) (hμ : ContDiff ℝ (5 : ℕ) μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hesc : HasUniformEscapeTime L T hM hK) (hnt : HasNonTrappingExit L hM hK)
    (hS : ∀ i j, Continuous fun x => S x i j) (hSR : ∀ x : R3, R < ‖x‖ → S x = 0) (ht : t ≠ 0)
    (hE : IsAnisoElliptic c_min C_max (ctaUnit μ))
    (hE' : IsAnisoElliptic c_min C_max (ctaPert μ S t))
    (h0 : HasZeroDataDiff hL hc
      (fun i j => (contDiff_ctaAnisoMatR_unit (hμ.of_le (by norm_num)) i j).continuous) hE
      (ctaPert μ S t))
    (lam : ℝ) (p : R3) (hp0 : |p 0| ≤ L) (hp1 : |p 1| ≤ L) :
    ∫ s in (-T)..T, ((Real.exp (lam * s) : ℝ) : ℂ) *
      partialFourierX0 L (raySymbol μ (matC S) ((geodesicFlow2D hM hK s p) 2)) lam
        (xy2 (geodesicFlow2D hM hK s p)) = 0 := by
  obtain ⟨B, C, b₁, b₂, G₁, G₂, hB, hC, hb_c, -, hres, hG, hgrad, hlim⟩ :=
    exists_tensor_beam_pair hL hRL hμ hM hK hW hesc hnt (S := matC S)
      (fun i l => Complex.continuous_ofReal.comp (hS i l))
      (fun i l x hx => by simp [matC, hSR x hx]) lam p hp0 hp1
  have h := tensor_limit_eq_zero hL hRL hc (hμ.of_le (by norm_num)) hS hSR ht hE hE' h0 hB hC
    hb_c hres hG hgrad hlim
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'

end Ray


end MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D
