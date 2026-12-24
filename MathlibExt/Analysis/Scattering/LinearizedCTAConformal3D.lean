/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D
public import MathlibExt.Analysis.Scattering.LinearizedCTABeamPairs3D
public import MathlibExt.Analysis.Scattering.CTAAttenuatedXRayInjective3D
public import MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D

/-!
# Linearized Calderón in the conformal class of a product metric (`AH103`, part 5)

Background `A₀ = diag(e^{2μ(x₁, x₂)}, 1, 1)`, perturbation `f A₀` with `f ∈ C⁵` real and supported
in `closedBall 0 R`, `2R < L`.

* `eq_zero_of_zeroDataDiff`, `linearized_conformal_injective`: if the derivative of the weak
  `H¹(Q_L)` DtN pairing at `A₀` in the direction `f A₀` vanishes, then `f = 0`. The geometric
  hypotheses are those of `dksu_curved_calderon_3D_nontrapping_selfcrossing` (non-positive
  curvature on the box, convexity, uniform escape, non-trapping).
* `linearized_conformal_injective_witness`: all geometric hypotheses discharged for
  `μ = boundedHypConfFactor (1/100)`, `L = 1`.
* `boundedHypConfFactor_not_conformallyFlat`: for the same `μ` no `C³` map `G` satisfies
  `DGᵀ DG = s (dx₀² + e^{2μ} dx'²)`, `s > 0`, on any cube inside
  `{x₁² + x₂² < 1}`. The background is therefore not a push-forward of an isotropic conductivity.

Only directions in the conformal class are treated. The kernel for a general symmetric matrix
field is not computed here.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D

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

open MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D
open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D
open MathlibExt.Analysis.Scattering.LinearizedCTABeamPairs3D
open MathlibExt.Analysis.Scattering.CTAAttenuatedXRayInjective3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D
open scoped RealInnerProductSpace

/-! ## `Δ_g f = 0` with compact support forces `f = 0` -/

section Uniqueness

variable {μ : R2 → ℝ} {f : R3 → ℝ} {R L : ℝ}

lemma dirDeriv_one_add (ε : ℝ) {F : R3 → ℂ} (hF : Differentiable ℝ F) (i : Fin 3) :
    dirDeriv b3 i (fun x => 1 + (ε : ℂ) * F x) = fun x => (ε : ℂ) * dirDeriv b3 i F x := by
  funext x
  unfold dirDeriv
  rw [(((hF x).hasFDerivAt.const_mul (ε : ℂ)).const_add 1).fderiv]
  simp

lemma dirDeriv_const_mul' (ε : ℝ) {F : R3 → ℂ} (hF : Differentiable ℝ F) (i : Fin 3) (x : R3) :
    dirDeriv b3 i (fun x => (ε : ℂ) * F x) x = (ε : ℂ) * dirDeriv b3 i F x := by
  unfold dirDeriv
  rw [((hF x).hasFDerivAt.const_mul (ε : ℂ)).fderiv]
  simp

lemma contDiff_dirDeriv' {n : ℕ} {F : R3 → ℂ} (hF : ContDiff ℝ (n + 1 : ℕ) F) (i : Fin 3) :
    ContDiff ℝ n (dirDeriv b3 i F) :=
  (hF.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

lemma ctaLaplacian_one_add (ε : ℝ) {F : R3 → ℂ} (hF : ContDiff ℝ 2 F) (x : R3) :
    ctaLaplacian μ (fun x => 1 + (ε : ℂ) * F x) x = (ε : ℂ) * ctaLaplacian μ F x := by
  have h1 : ∀ i, Differentiable ℝ (dirDeriv b3 i F) := fun i =>
    (contDiff_dirDeriv' (n := 1) (by exact_mod_cast hF) i).differentiable (by norm_num)
  unfold ctaLaplacian
  simp only [dirDeriv_one_add ε (hF.differentiable (by norm_num)), dirDeriv_const_mul' ε (h1 _)]
  ring

lemma contDiff_ctaLaplacian_three (hμ : ContDiff ℝ 3 μ) {F : R3 → ℂ} (hF : ContDiff ℝ 5 F) :
    ContDiff ℝ 3 (ctaLaplacian μ F) := by
  have h2 : ∀ i, ContDiff ℝ 3 (dirDeriv b3 i (dirDeriv b3 i F)) := fun i =>
    contDiff_dirDeriv' (n := 3) (contDiff_dirDeriv' (n := 4) (by exact_mod_cast hF) i) i
  have he : ContDiff ℝ 3 (fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hμ.comp (contDiff_yz2.of_le le_top))).exp
  exact (h2 0).add (he.mul ((h2 1).add (h2 2)))

lemma eq_zero_of_notMem (hs : tsupport f ⊆ closedBall (0 : R3) R) {x : R3} (hx : R < ‖x‖) :
    f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => by
    have := hs h; rw [mem_closedBall, dist_zero_right] at this; linarith

/-- A `C²` function with support in `closedBall 0 R`, `2R < L`, and `Δ_g f = 0` on `Q_L` is `0`. -/
theorem eq_zero_of_ctaLaplacian_eq_zero (hL : 0 < L) (hRL : 2 * R < L) (hμ : ContDiff ℝ 2 μ)
    (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ closedBall (0 : R3) R)
    (h0 : ∀ x ∈ boxSetND b3 L, ctaLaplacian μ (toC f) x = 0) : ∀ x, f x = 0 := by
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hs h))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set ε : ℝ := 1 / (2 * (B + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hεB : ∀ x, |ε * f x| ≤ 1 / 2 := fun x => by
    rw [abs_mul, abs_of_pos hεpos]
    calc ε * |f x| ≤ ε * (B + 1) := by
          gcongr; have := hB x; rw [Real.norm_eq_abs] at this; linarith
      _ = 1 / 2 := by rw [hε]; field_simp
  have hpos : ∀ x, 0 < 1 + ε * f x := fun x => by linarith [(abs_le.mp (hεB x)).1]
  set c : R3 → ℝ := fun x => (1 + ε * f x) ^ 2 with hc
  have hcC : ContDiff ℝ 2 c := (contDiff_const.add (contDiff_const.mul hf)).pow 2
  have hsq : realCondSqrt c = fun x => 1 + (ε : ℂ) * toC f x := by
    funext x
    simp only [realCondSqrt, hc]
    rw [Real.sqrt_sq (hpos x).le]; push_cast; ring
  have hsq1 : realCondSqrt (fun _ : R3 => (1 : ℝ)) = fun x => 1 + ((0 : ℝ) : ℂ) * toC f x := by
    funext x; simp [realCondSqrt]
  have hF : ContDiff ℝ 2 (toC f) := contDiff_toC hf
  have hface : ∀ x : R3, (∃ i : Fin 3, |⟪b3 i, x⟫| = L / 2) → c x = 1 := fun x hx => by
    have : f x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      notMem_closedBall_of_face hRL hx (hs h)
    simp [hc, this]
  have hu := cta_conformal_uniqueness_3D hL hμ hcC (contDiff_const (c := (1 : ℝ)))
    (fun x => pow_pos (hpos x) 2) (fun _ => one_pos)
    (fun j y _ => ⟨hface _ (face_of_boxPoint j (abs_of_pos (by linarith)) y),
      hface _ (face_of_boxPoint j (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]) y)⟩)
    (fun x hx => by
      unfold ctaPotential
      rw [hsq, hsq1, ctaLaplacian_one_add ε hF, ctaLaplacian_one_add 0 hF, h0 x hx]; simp)
  intro x
  by_cases hx : x ∈ boxSetND b3 L
  · have h1 : (1 + ε * f x) ^ 2 = 1 := hu x hx
    have h2 : 1 + ε * f x = 1 := by nlinarith [hpos x]
    have h3 : ε * f x = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hεpos.ne'
  · refine eq_zero_of_notMem hs ?_
    by_contra hR
    push Not at hR
    refine hx fun i => ?_
    have hi : ⟪b3 i, x⟫ = x i := by simp [b3, EuclideanSpace.inner_single_left]
    have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    rw [hi]
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]

end Uniqueness

/-! ## The injectivity theorem -/

section Injective

variable {μ : R2 → ℝ} {f : R3 → ℝ} {R L T c_min C_max t : ℝ}

/-- **Injectivity in the conformal class, difference form.** If the data of `(1 + t f) A₀ - A₀`
vanish on weak `A₀`-solutions for one `t ≠ 0`, then `f = 0`. -/
theorem eq_zero_of_zeroDataDiff (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c_min)
    (hμ : ContDiff ℝ (5 : ℕ) μ)
    (hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK) (hnt : HasNonTrappingExit L hM hK)
    (hf : ContDiff ℝ 5 f) (hs : tsupport f ⊆ closedBall (0 : R3) R)
    (ht : t ≠ 0) (hE : IsAnisoElliptic c_min C_max (ctaUnit μ))
    (hE' : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ (fun x => 1 + t * f x)))
    (h0 : HasZeroDataDiff hL hc
      (fun i j => (contDiff_ctaAnisoMatR_unit (hμ.of_le (by norm_num)) i j).continuous) hE
      (ctaAnisoMatR μ (fun x => 1 + t * f x))) : ∀ x, f x = 0 := by
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hμ3 : ContDiff ℝ 3 μ := hμ.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hdq : ContDiff ℝ 3 (ctaLaplacian μ (toC f)) :=
    contDiff_ctaLaplacian_three hμ3 (contDiff_toC hf)
  have hfR : ∀ x : R3, R < ‖x‖ → ctaLaplacian μ (toC f) x = 0 := fun x hx =>
    ctaLaplacian_toC_eq_zero hs fun h => by
      rw [mem_closedBall, dist_zero_right] at h; linarith
  refine eq_zero_of_ctaLaplacian_eq_zero hL hRL hμ2 hf2 hs ?_
  refine eq_zero_of_attenuated_xray hL hμ3 hK_curv hM hK (isBoundedContDiff_of_le (by norm_num) hW)
    hconv hesc hdq (fun x hx => hfR x ?_) fun lam _ p hp0 hp1 => ?_
  · have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
    have h2 : |x 2| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 2
    rw [not_and_or, not_lt, not_lt] at hx
    rcases hx with hx | hx <;> linarith
  · obtain ⟨B, C, b₁, b₂, hB, hC, hb_c, hb_bd, hres, hlim⟩ :=
      exists_beam_pair_of_nonTrapping hL hRL hμ hM hK hW hesc hnt hdq.continuous hfR lam p hp0 hp1
    have h := leading_limit_eq_zero hL hRL hc hμ2 hf2 hs ht hE hE' h0 hB hC hb_c hb_bd hres hlim
    refine (mul_eq_zero.mp h).resolve_left ?_
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- The linearized DtN data of the conformal direction `f A₀` at `A₀` vanish: for all `C²` real
traces `g, k`, the weak `H¹(Q_L)` DtN pairing of `A₀ + t (f A₀)` has derivative `0` at `t = 0`. -/
def HasZeroLinearizedConformalData (hL : 0 < L) (μ : R2 → ℝ) (f : R3 → ℝ) : Prop :=
  ∀ (g k : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hk : ContDiff ℝ 2 k),
    HasDerivAt (fun t : ℝ => dtnPairing L (fun x => ctaUnit μ x + t • (f x • ctaUnit μ x))
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL k (hk.of_le (by norm_num)))) 0 0

lemma ctaAnisoMatR_eq_smul (c : R3 → ℝ) (x : R3) :
    ctaAnisoMatR μ c x = c x • ctaUnit μ x := by
  ext i j
  simp [ctaAnisoMatR, ctaUnit]

lemma elliptic_conformal (hE : IsAnisoElliptic c_min C_max (ctaUnit μ)) {c : R3 → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c_min) (hac : ∀ x, a ≤ c x) (hcb : ∀ x, c x ≤ b) :
    IsAnisoElliptic (a * c_min) (b * C_max) (ctaAnisoMatR μ c) := fun x => by
  rw [ctaAnisoMatR_eq_smul]
  refine ⟨(hE x).1.smul _, fun v => ?_⟩
  obtain ⟨h1, h2⟩ := (hE x).2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hq : 0 ≤ dotProduct v ((ctaUnit μ x).mulVec v) := (mul_nonneg hc hn).trans h1
  have hcx : 0 ≤ c x := ha.trans (hac x)
  constructor
  · calc a * c_min * ∑ i : Fin 3, v i ^ 2 = a * (c_min * ∑ i : Fin 3, v i ^ 2) := by ring
      _ ≤ c x * (dotProduct v ((ctaUnit μ x).mulVec v)) :=
        mul_le_mul (hac x) h1 (mul_nonneg hc hn) hcx
  · calc c x * (dotProduct v ((ctaUnit μ x).mulVec v))
        ≤ b * (C_max * ∑ i : Fin 3, v i ^ 2) :=
        mul_le_mul (hcb x) h2 hq (hcx.trans (hcb x))
      _ = b * C_max * ∑ i : Fin 3, v i ^ 2 := by ring

/-- **Linearized Calderón in the conformal class of a product metric.** Under the geometric
hypotheses of `dksu_curved_calderon_3D_nontrapping_selfcrossing`, if the linearized weak `H¹(Q_L)`
DtN data of the direction `f A₀` vanish, `f ∈ C⁵` supported in `closedBall 0 R`, `2R < L`, then
`f = 0`. -/
theorem linearized_conformal_injective (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c_min)
    (hμ : ContDiff ℝ (5 : ℕ) μ)
    (hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK) (hnt : HasNonTrappingExit L hM hK)
    (hE₀ : IsAnisoElliptic c_min C_max (ctaUnit μ))
    (hf : ContDiff ℝ 5 f) (hs : tsupport f ⊆ closedBall (0 : R3) R)
    (hdata : HasZeroLinearizedConformalData hL μ f) : ∀ x, f x = 0 := by
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hs h))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set t : ℝ := 1 / (2 * (B + 1)) with ht
  have htpos : 0 < t := by positivity
  have htB : ∀ x, |t * f x| ≤ 1 / 2 := fun x => by
    rw [abs_mul, abs_of_pos htpos]
    calc t * |f x| ≤ t * (B + 1) := by
          gcongr; have := hB x; rw [Real.norm_eq_abs] at this; linarith
      _ = 1 / 2 := by rw [ht]; field_simp
  have hE' : IsAnisoElliptic (1 / 2 * c_min) (3 / 2 * C_max)
      (ctaAnisoMatR μ (fun x => 1 + t * f x)) :=
    elliptic_conformal hE₀ (by norm_num) hc.le (fun x => by linarith [(abs_le.mp (htB x)).1])
      (fun x => by linarith [(abs_le.mp (htB x)).2])
  have hE : IsAnisoElliptic (1 / 2 * c_min) (3 / 2 * C_max) (ctaUnit μ) :=
    elliptic_conformal hE₀ (by norm_num) hc.le (fun _ => by norm_num) (fun _ => by norm_num)
  have hc' : 0 < 1 / 2 * c_min := by positivity
  have hAc : ∀ i j : Fin 3, Continuous (fun x => ctaUnit μ x i j) :=
    fun i j => (contDiff_ctaAnisoMatR_unit hμ2 i j).continuous
  have hAc' : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ (fun x => 1 + t * f x) x i j) :=
    fun i j => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
      (contDiff_zero.mpr (continuous_const.add (continuous_const.mul hf.continuous)))
      i j).continuous
  have hEm := isMeasurableAnisoElliptic_of_continuous (L := L) hAc hE
  have hEm' := isMeasurableAnisoElliptic_of_continuous (L := L) hAc' hE'
  -- the perturbation `f A₀`
  set H : AnisoMatR 3 := fun x => f x • ctaUnit μ x with hHdef
  have hHc : ∀ i j : Fin 3, Continuous (fun x => H x i j) := fun i j =>
    hf.continuous.mul (hAc i j)
  have hbd : ∀ i j : Fin 3, ∃ N, ∀ x, |H x i j| ≤ N := fun i j => by
    obtain ⟨N, hN⟩ := (hHc i j).bounded_above_of_compact_support
      (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
        have : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
        simp [hHdef, this])
    exact ⟨N, fun x => by simpa using hN x⟩
  choose N hN using hbd
  set M' : ℝ := ∑ i, ∑ j, |N i j|
  have hH : IsBddSymmPert L M' H := by
    refine ⟨fun i j => (hHc i j).aestronglyMeasurable, Eventually.of_forall fun x =>
      ⟨(hE x).1.smul _, fun i j => ((hN i j x).trans (le_abs_self _)).trans ?_⟩⟩
    refine (Finset.single_le_sum (f := fun j => |N i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, |N i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- zero derivative gives zero pairing on lifts
  have hz : ∀ (g k : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hk : ContDiff ℝ 2 k),
      h1AnisoBilin L (ctaAnisoMatR μ (fun x => 1 + t * f x))
          (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL g (hg.of_le (by norm_num))))
          (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL k (hk.of_le (by norm_num)))) =
        h1AnisoBilin L (ctaUnit μ)
          (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL g (hg.of_le (by norm_num))))
          (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL k (hk.of_le (by norm_num)))) := by
    intro g k hg hk
    have h1 := (hasDerivAt_dtnPairing hL hc' hEm hM' hH (embH1 L hL k (hk.of_le (by norm_num)))
      (embH1 L hL g (hg.of_le (by norm_num)))).unique (hdata k g hk hg)
    rw [weakAnisoDirichletLiftMeas_eq_continuous hL hc' hAc hE,
      weakAnisoDirichletLiftMeas_eq_continuous hL hc' hAc hE] at h1
    have h2 := h1AnisoBilin_sub_mat_meas hL hc' hEm' hEm
      (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL g (hg.of_le (by norm_num))))
      (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL k (hk.of_le (by norm_num))))
    have h3 : (fun x => ctaAnisoMatR μ (fun x => 1 + t * f x) x - ctaUnit μ x) =
        fun x => t • H x := by
      funext x
      rw [ctaAnisoMatR_eq_smul, add_smul, one_smul, add_sub_cancel_left, hHdef, smul_smul]
    have h4 : ∀ u v : H1Box3 L, h1AnisoBilin L (fun x => t • H x) u v =
        t * h1AnisoBilin L H u v := fun u v => by
      unfold h1AnisoBilin
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h3, h4, h1, mul_zero] at h2
    linarith
  refine eq_zero_of_zeroDataDiff hL hRL hc' hμ hK_curv hM hK hW hconv hesc hnt hf hs htpos.ne' hE
    hE' fun g₁ g₂ hg₁ hg₂ => ?_
  have re := fun {g : R3 → ℂ} (hg : ContDiff ℝ 2 g) => Complex.reCLM.contDiff.comp hg
  have im := fun {g : R3 → ℂ} (hg : ContDiff ℝ 2 g) => Complex.imCLM.contDiff.comp hg
  have e1 := hz _ _ (re hg₁) (re hg₂)
  have e2 := hz _ _ (im hg₁) (im hg₂)
  have e3 := hz _ _ (re hg₁) (im hg₂)
  have e4 := hz _ _ (im hg₁) (re hg₂)
  unfold h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at e1 e2 e3 e4
  simp only [e1, e2, e3, e4]

end Injective

/-! ## An explicit background -/

section Witness

/-- Trajectories of `boundedHypConfFactor (1/100)` from `[-1, 1]²` leave `[-1, 1]²` for good. -/
theorem boundedHypConfFactor_hasNonTrappingExit {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (boundedHypConfFactor (1 / 100)) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (boundedHypConfFactor (1 / 100)))) :
    HasNonTrappingExit 1 hM hK := by
  have h := boundedHypConfFactor_uniform_escape (ε := 1 / 100) (L := 3) (by norm_num) (by norm_num)
    (by norm_num) hM hK
  intro p hp0 hp1
  refine ⟨-13, 13, fun t ht hin => ?_, fun t ht hin => ?_⟩
  · refine h.2 p (by linarith) (by linarith) t ?_ ⟨by linarith [hin.1], by linarith [hin.2]⟩
    rw [abs_of_neg (by linarith)]; linarith
  · refine h.2 p (by linarith) (by linarith) t ?_ ⟨by linarith [hin.1], by linarith [hin.2]⟩
    rw [abs_of_pos (by linarith)]; linarith

lemma boundedHypConfFactor_elliptic :
    IsAnisoElliptic (1 / 2) 1 (ctaUnit (boundedHypConfFactor (1 / 100))) := fun x => by
  have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h1 := Real.add_one_le_exp (-(1 / 2) : ℝ); linarith
  refine ⟨ctaAnisoMatR_unit_isSymm _ x, fun v => ?_⟩
  have hdot : dotProduct v ((ctaUnit (boundedHypConfFactor (1 / 100)) x).mulVec v) =
      Real.exp (2 * boundedHypConfFactor (1 / 100) (yz2 x)) * v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ctaAnisoMatR]; ring
  rw [hdot, Fin.sum_univ_three]
  obtain ⟨hμ_lo, hμ_hi⟩ := boundedHypConfFactor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 100) (yz2 x)
  have he_lo : (1 / 2 : ℝ) ≤ Real.exp (2 * boundedHypConfFactor (1 / 100) (yz2 x)) :=
    hexp_lo.trans (Real.exp_le_exp.mpr (by linarith))
  have he_hi : Real.exp (2 * boundedHypConfFactor (1 / 100) (yz2 x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- **The linearized theorem with no geometric hypothesis.** For `μ = boundedHypConfFactor (1/100)`,
`A₀ = diag(e^{2μ}, 1, 1)`, `L = 1`: zero linearized DtN data of `f A₀` force `f = 0`. -/
theorem linearized_conformal_injective_witness {R : ℝ} (hRL : 2 * R < 1) {f : R3 → ℝ}
    (hf : ContDiff ℝ 5 f) (hs : tsupport f ⊆ closedBall (0 : R3) R)
    (hdata : HasZeroLinearizedConformalData zero_lt_one (boundedHypConfFactor (1 / 100)) f) :
    ∀ x, f x = 0 := by
  obtain ⟨M, K, hM, hK, _, hKneg, hconv, hesc⟩ :=
    boundedHypConfFactor_satisfies_flow_hypotheses (ε := 1 / 100) (L := 1)
      (by norm_num) (by norm_num) zero_lt_one (by norm_num)
  exact linearized_conformal_injective zero_lt_one hRL (by norm_num)
    ((boundedHypConfFactor_contDiff (1 / 100)).of_le le_top)
    (fun x hx y hy => (hKneg x hx y hy).le) hM hK
    (boundedHypConfFactor_vecField_boundedContDiff (by norm_num) 5) hconv hesc
    (boundedHypConfFactor_hasNonTrappingExit hM hK) boundedHypConfFactor_elliptic hf hs hdata

open MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D in
/-- **The background is not conformally flat.** On a cube inside `{x₁² + x₂² < 1}` no `C³` map `G`
and positive `s` satisfy `DGᵀ DG = s (dx₀² + e^{2μ} dx'²)` for `μ = boundedHypConfFactor ε`,
`ε > 0`. No regularity of `s` is assumed. -/
theorem boundedHypConfFactor_not_conformallyFlat {ε : ℝ} (hε : 0 < ε) {c : E3} {r : ℝ}
    (hr : 0 < r) (hc : ∀ x ∈ cube c r, x 1 ^ 2 + x 2 ^ 2 < 1) (G : Fin 3 → E3 → ℝ)
    (hG : ∀ a, ContDiff ℝ 3 (G a)) (s : E3 → ℝ) (hs : ∀ x ∈ cube c r, 0 < s x) :
    ¬ ∀ x ∈ cube c r, ∀ i j, ∑ a, pd i (G a) x * pd j (G a) x =
      if i = j then (if i = 0 then s x else s x * Real.exp (2 * boundedHypConfFactor ε (yz2 x)))
      else 0 := by
  intro h
  have hbowl : ∀ x : E3, boundedHypConfFactor ε (yz2 x) = bowlExp ε x := fun x => rfl
  refine no_conformal_chart_bowl hε hr hc G s
    ⟨isOpen_cube c r, hG, fun x hx => ?_, fun x _ => ?_, hs, fun x _ => Real.exp_pos _,
      fun x _ => ?_, fun x hx i j => by rw [h x hx i j, hbowl]⟩
  · have h1 : ContDiffAt ℝ 2 (fun y => ∑ a, pd 0 (G a) y * pd 0 (G a) y) x :=
      ContDiffAt.sum fun a _ =>
        (contDiffAt_pd (n := 2) 0 (by exact_mod_cast (hG a).contDiffAt)).mul
          (contDiffAt_pd (n := 2) 0 (by exact_mod_cast (hG a).contDiffAt))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_cube c r).mem_nhds hx] with y hy
    simpa using (h y hy 0 0).symm
  · exact (contDiff_const.mul (contDiff_bowlExp ε (n := 2))).exp.contDiffAt
  · exact pd_zero_exp_bowl ε x

end Witness

end MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D
