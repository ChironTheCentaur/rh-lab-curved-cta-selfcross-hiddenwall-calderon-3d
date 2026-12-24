/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D

/-!
# A self-crossing geodesic for non-trapping curved DKSU Calderón (board AH100, witness half)

`CTAGaussianBeamSelfCross3D.dksu_curved_calderon_3D_nontrapping_selfcrossing` proves curved 3D
anisotropic Calderón uniqueness for non-trapping metrics, with no simplicity hypothesis. This file
gives a concrete conformal factor `μ = coneFactor` meeting **every** hypothesis of that capstone
(with `L = 1`) that has a geodesic **crossing itself transversally** inside `[-1, 1]²`. So the
non-trapping capstone covers genuinely non-simple metrics.

## The metric

`μ(q) = coneMu (|q|²)` with `coneMu s = -(3/8) ∫₁ˢ ρ(v)/v dv` and `ρ` a smooth cutoff equal to `0`
for `v ≤ 5/8` and for `v ≥ 17`, and to `1` on `[7/8, 16]`, `0 ≤ ρ ≤ 1`. So:

* `μ` is constant on the disc `|q|² ≤ 5/8`, which contains the inner square `[-1/2, 1/2]²`
  (curvature `0` there, straight geodesics);
* `μ` is constant for `|q|² ≥ 17`;
* on the annulus `7/8 ≤ |q|² ≤ 16`, `μ = -(3/4) log |q|`: `e^{2μ}|dq|² = |q|^{-3/2}|dq|²` is a
  **flat cone of angle `π/2`** (the map `z ↦ 4 z^{1/4}` is an isometry onto a Euclidean sector).
  Geodesics there are preimages of straight lines: `z(t) = (4 + i t)⁴ / 256`, which sweeps polar
  angle `4 · 2 arctan(t/4)`, i.e. a full turn for `t ∈ [-4, 4]`, so `z(-4) = z(4) = -4`.

## Hypotheses of the capstone

* Non-trapping and escape: with `F = ½|γ|²`, `F'' = e^{-2μ}(1 + m((γ·u⊥)² - (γ·u)²))` where
  `∇μ = m γ`, `m = -(3/4) ρ(|γ|²)/|γ|²`, so `F'' ≥ e^{-2μ}/4 ≥ 1/8` everywhere. Every trajectory
  leaves every bounded set for good, forwards and backwards.
* Convex inner square: `F` is convex along geodesics, so a geodesic arc with both ends in
  `(-1/2, 1/2)²` stays in the disc `|q|² < 1/2`, where `μ` is constant; there it is a straight
  segment.
* Bounded `C^n` field for every `n` (everything is constant outside a compact set in `q`).

## Main results

* `coneFactor_selfCrossing`: the trajectory from `(1, 0, π/2)` satisfies
  `xy2 (φ (-4)) = xy2 (φ 4) = (-4, 0)` and its angle turns by `3π/2` in between (transversal).
* `coneFactor_flow_hypotheses`: `hM`, `hK`, `IsBoundedContDiff n` for every `n`, curvature `0` on
  `[-1/2, 1/2]²`, `IsGeodesicallyConvexSquare (1/2)`, `HasUniformEscapeTime 1 T`,
  `HasNonTrappingExit 1`.
* `dksu_curved_selfcross_witness_calderon_3D`: the capstone for this `μ`, hypotheses on the
  conductivities only.
* `dksu_curved_selfcross_witness_nonvacuous`: a non-constant admissible conductivity for this `μ`.

Known mathematics; formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D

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
open MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D

/-! ## The radial profile -/


noncomputable def coneRho (v : ℝ) : ℝ :=
  smoothTransition (4 * v - 5 / 2) * (1 - smoothTransition (v - 16))

noncomputable def coneG (v : ℝ) : ℝ := coneRho v * v⁻¹

noncomputable def coneMu (s : ℝ) : ℝ := -(3 / 8) * ∫ v in (1 : ℝ)..s, coneG v

lemma coneRho_contDiff : ContDiff ℝ (⊤ : ℕ∞) coneRho := by
  unfold coneRho
  exact (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

lemma coneRho_nonneg (v : ℝ) : 0 ≤ coneRho v :=
  mul_nonneg (smoothTransition.nonneg _) (by linarith [smoothTransition.le_one (v - 16)])

lemma coneRho_le_one (v : ℝ) : coneRho v ≤ 1 := by
  unfold coneRho
  have h1 := smoothTransition.le_one (4 * v - 5 / 2)
  have h2 := smoothTransition.nonneg (4 * v - 5 / 2)
  have h3 := smoothTransition.nonneg (v - 16)
  have h4 := smoothTransition.le_one (v - 16)
  nlinarith

lemma coneRho_of_le {v : ℝ} (hv : v ≤ 5 / 8) : coneRho v = 0 := by
  unfold coneRho; rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma coneRho_of_ge {v : ℝ} (hv : 17 ≤ v) : coneRho v = 0 := by
  unfold coneRho; rw [smoothTransition.one_of_one_le (by linarith : (1:ℝ) ≤ v - 16)]; ring

lemma coneRho_eq_one {v : ℝ} (h1 : 7 / 8 ≤ v) (h2 : v ≤ 16) : coneRho v = 1 := by
  unfold coneRho
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma coneG_of_le {v : ℝ} (hv : v ≤ 5 / 8) : coneG v = 0 := by
  simp [coneG, coneRho_of_le hv]

lemma coneG_of_ge {v : ℝ} (hv : 17 ≤ v) : coneG v = 0 := by
  simp [coneG, coneRho_of_ge hv]

lemma coneG_contDiff : ContDiff ℝ (⊤ : ℕ∞) coneG := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x < 5 / 8
  · have hev : coneG =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with v hv using coneG_of_le (le_of_lt hv)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hx
    exact coneRho_contDiff.contDiffAt.mul (contDiffAt_inv ℝ (by linarith))

lemma coneG_nonneg (v : ℝ) : 0 ≤ coneG v := by
  by_cases hv : v ≤ 5 / 8
  · rw [coneG_of_le hv]
  · exact mul_nonneg (coneRho_nonneg v) (inv_nonneg.mpr (by linarith))

lemma coneG_le (v : ℝ) : coneG v ≤ 8 / 5 := by
  by_cases hv : v ≤ 5 / 8
  · rw [coneG_of_le hv]; norm_num
  · push Not at hv
    have h1 : v⁻¹ ≤ 8 / 5 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have := coneRho_le_one v
    have := coneRho_nonneg v
    unfold coneG; nlinarith [inv_nonneg.mpr (by linarith : (0:ℝ) ≤ v)]

lemma coneMu_hasDerivAt (s : ℝ) : HasDerivAt coneMu (-(3 / 8) * coneG s) s := by
  have hc : Continuous coneG := coneG_contDiff.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul _

lemma coneMu_contDiff : ContDiff ℝ (⊤ : ℕ∞) coneMu := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (coneMu_hasDerivAt s).differentiableAt, ?_⟩
  have : deriv coneMu = fun s => -(3 / 8) * coneG s := funext fun s => (coneMu_hasDerivAt s).deriv
  rw [this]; exact contDiff_const.mul coneG_contDiff

lemma coneMu_eq_log {s : ℝ} (h1 : 7 / 8 ≤ s) (h2 : s ≤ 16) : coneMu s = -(3 / 8) * Real.log s := by
  unfold coneMu
  congr 1
  have heq : EqOn coneG (fun v => v⁻¹) (uIcc 1 s) := by
    intro v hv
    have hv' : v ∈ Icc (min 1 s) (max 1 s) := hv
    have hlo : 7 / 8 ≤ v := le_trans (le_min (by norm_num) h1) hv'.1
    have hhi : v ≤ 16 := le_trans hv'.2 (max_le (by norm_num) h2)
    simp [coneG, coneRho_eq_one hlo hhi]
  rw [intervalIntegral.integral_congr heq, integral_inv_of_pos one_pos (by linarith), div_one]

lemma integral_coneG_zero {a b : ℝ} (h : ∀ v ∈ uIcc a b, coneG v = 0) :
    ∫ v in a..b, coneG v = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) h]; simp

lemma coneMu_of_le {s : ℝ} (hs : s ≤ 5 / 8) : coneMu s = coneMu (5 / 8) := by
  have hc : Continuous coneG := coneG_contDiff.continuous
  unfold coneMu
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 5 / 8)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [integral_coneG_zero (a := 5/8) (b := s) fun v hv => coneG_of_le (by
    have hv' : v ∈ Icc (min (5/8) s) (max (5/8) s) := hv
    exact hv'.2.trans (max_le le_rfl hs))]
  ring

lemma coneMu_of_ge {s : ℝ} (hs : 17 ≤ s) : coneMu s = coneMu 17 := by
  have hc : Continuous coneG := coneG_contDiff.continuous
  unfold coneMu
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 17)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [integral_coneG_zero (a := 17) (b := s) fun v hv => coneG_of_ge (by
    have hv' : v ∈ Icc (min 17 s) (max 17 s) := hv
    exact (le_min le_rfl hs).trans hv'.1)]
  ring

lemma abs_integral_coneG_le (a b : ℝ) : |∫ v in a..b, coneG v| ≤ 8 / 5 * |b - a| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := coneG)
    (C := 8 / 5) (fun v _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (coneG_nonneg v)]; exact coneG_le v)
  simpa [Real.norm_eq_abs] using this

lemma coneMu_le (s : ℝ) : coneMu s ≤ 9 / 40 := by
  rcases le_total s (5 / 8) with hs | hs
  · rw [coneMu_of_le hs]
    have := abs_integral_coneG_le 1 (5 / 8)
    unfold coneMu; norm_num at this ⊢; linarith [(abs_le.mp this).1]
  rcases le_total s 1 with hs1 | hs1
  · have := abs_integral_coneG_le 1 s
    rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - s)] at this
    unfold coneMu; linarith [(abs_le.mp this).1]
  · have hnn : 0 ≤ ∫ v in (1:ℝ)..s, coneG v :=
      intervalIntegral.integral_nonneg hs1 fun v _ => coneG_nonneg v
    unfold coneMu; linarith

lemma coneMu_ge (s : ℝ) : -(48 / 5) ≤ coneMu s := by
  rcases le_total 17 s with hs | hs
  · rw [coneMu_of_ge hs]
    have := abs_integral_coneG_le 1 17
    unfold coneMu; norm_num at this ⊢; linarith [(abs_le.mp this).2]
  rcases le_total 1 s with hs1 | hs1
  · have := abs_integral_coneG_le 1 s
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s - 1)] at this
    unfold coneMu; linarith [(abs_le.mp this).2]
  · have hnp : ∫ v in (1:ℝ)..s, coneG v ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hs1 fun v _ => coneG_nonneg v)
    unfold coneMu; linarith

lemma coneG_mul_le_one (v : ℝ) : coneG v * v ≤ 1 := by
  by_cases hv : v ≤ 5 / 8
  · rw [coneG_of_le hv]; norm_num
  · push Not at hv
    have : coneG v * v = coneRho v := by
      unfold coneG; field_simp
    rw [this]; exact coneRho_le_one v

lemma coneMu_exp_bounds (s : ℝ) :
    31 / 40 ≤ Real.exp (-coneMu s) ∧ Real.exp (-coneMu s) ≤ Real.exp (48 / 5) := by
  constructor
  · have h1 := Real.add_one_le_exp (-coneMu s)
    have h2 := coneMu_le s
    linarith
  · exact Real.exp_le_exp.mpr (by linarith [coneMu_ge s])

/-! ## The conformal factor on `ℝ²` -/

@[simp] private lemma e2_apply_00 : e2 0 0 = 1 := by simp [e2]
@[simp] private lemma e2_apply_01 : e2 0 1 = 0 := by simp [e2]
@[simp] private lemma e2_apply_10 : e2 1 0 = 0 := by simp [e2]
@[simp] private lemma e2_apply_11 : e2 1 1 = 1 := by simp [e2]

/-- The cone-lens conformal factor `μ(q) = coneMu (q₀² + q₁²)`. -/
noncomputable def coneFactor (q : R2) : ℝ := coneMu (q 0 ^ 2 + q 1 ^ 2)

lemma contDiff_sqnorm2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : R2 => q 0 ^ 2 + q 1 ^ 2) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)

lemma coneFactor_contDiff : ContDiff ℝ (⊤ : ℕ∞) coneFactor :=
  coneMu_contDiff.comp contDiff_sqnorm2

lemma coneFactor_mk2 (a b : ℝ) : coneFactor (mk2 a b) = coneMu (a ^ 2 + b ^ 2) := by
  simp [coneFactor]

lemma d2_coneFactor (k : Fin 2) (q : R2) :
    d2 k coneFactor q = -(3 / 4) * coneG (q 0 ^ 2 + q 1 ^ 2) * q k := by
  have hl : HasDerivAt (fun t : ℝ => q + t • e2 k) (e2 k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 k)).const_add q
  have h2 : HasDerivAt (fun t : ℝ => coneFactor (q + t • e2 k)) (d2 k coneFactor q) 0 := by
    have hfd : HasFDerivAt coneFactor (fderiv ℝ coneFactor (q + (0 : ℝ) • e2 k))
        (q + (0 : ℝ) • e2 k) :=
      (coneFactor_contDiff.differentiable (by simp) _).hasFDerivAt
    simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hl
  have hfun : (fun t : ℝ => coneFactor (q + t • e2 k)) =
      fun t => coneMu ((q 0 + t * e2 k 0) ^ 2 + (q 1 + t * e2 k 1) ^ 2) := by
    funext t; simp [coneFactor]
  have hs : HasDerivAt (fun t : ℝ => (q 0 + t * e2 k 0) ^ 2 + (q 1 + t * e2 k 1) ^ 2)
      (2 * q 0 * e2 k 0 + 2 * q 1 * e2 k 1) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => q 0 + t * e2 k 0) (e2 k 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e2 k 0)).const_add (q 0)
    have h1 : HasDerivAt (fun t : ℝ => q 1 + t * e2 k 1) (e2 k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e2 k 1)).const_add (q 1)
    refine ((h0.pow 2).add (h1.pow 2)).congr_deriv ?_
    simp
  have hline := (coneMu_hasDerivAt ((q 0 + 0 * e2 k 0) ^ 2 + (q 1 + 0 * e2 k 1) ^ 2)).comp
    (0 : ℝ) hs
  rw [hfun] at h2
  have heq := h2.unique hline
  rw [heq]
  simp only [zero_mul, add_zero]
  fin_cases k <;> simp <;> ring

lemma d2_coneFactor_fun (k : Fin 2) :
    d2 k coneFactor = fun q : R2 => -(3 / 4) * coneG (q 0 ^ 2 + q 1 ^ 2) * q k :=
  funext (d2_coneFactor k)

/-- `μ` is locally constant on `|q|² < 5/8`, so its Gaussian curvature vanishes there. -/
lemma gaussCurv2D_coneFactor_eq_zero {q : R2} (hq : q 0 ^ 2 + q 1 ^ 2 < 5 / 8) :
    gaussCurv2D coneFactor q = 0 := by
  have hev : ∀ k : Fin 2, d2 k coneFactor =ᶠ[𝓝 q] fun _ => 0 := fun k => by
    have hc : Continuous (fun q : R2 => q 0 ^ 2 + q 1 ^ 2) := contDiff_sqnorm2.continuous
    filter_upwards [hc.isOpen_preimage _ isOpen_Iio |>.mem_nhds hq] with r hr
    rw [d2_coneFactor, coneG_of_le (le_of_lt hr)]; ring
  have h0 : ∀ k : Fin 2, d2 k (d2 k coneFactor) q = 0 := fun k => by
    change fderiv ℝ (d2 k coneFactor) q (e2 k) = 0
    rw [(hev k).fderiv_eq]; simp
  unfold gaussCurv2D
  rw [h0 0, h0 1]; ring

/-! ## Bounded derivatives of the geodesic field -/

private lemma ibcd_add {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p + g p) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  obtain ⟨Cg, hCg⟩ := hg.2 k hk
  refine ⟨Cf + Cg, fun p => ?_⟩
  have h : (fun q => f q + g q) = f + g := rfl
  rw [h, iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt
    (hg.1.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hCf p) (hCg p))

private lemma ibcd_const_mul {n : ℕ} (c : ℝ) {f : R3 → ℝ}
    (hf : IsBoundedContDiff n f) : IsBoundedContDiff n (fun p => c * f p) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  refine ⟨|c| * max Cf 0, fun p => ?_⟩
  have h : (fun q => c * f q) = c • f := funext fun q => by simp [smul_eq_mul]
  rw [h, iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by exact_mod_cast hk)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hCf p).trans (le_max_left _ _)) (abs_nonneg _)

private lemma ibcd_mul {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p * g p) := by
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  let Cf : ℕ → ℝ := fun i => if h : i ≤ k then (hf.2 i (h.trans hk)).choose else 0
  let Cg : ℕ → ℝ := fun i => if h : i ≤ k then (hg.2 i (h.trans hk)).choose else 0
  have hCf : ∀ i (hi : i ≤ k), ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ Cf i := by
    intro i hi p; simp only [Cf, hi, ↓reduceDIte]; exact (hf.2 i (hi.trans hk)).choose_spec p
  have hCg : ∀ i (hi : i ≤ k), ∀ p, ‖iteratedFDeriv ℝ i g p‖ ≤ Cg i := by
    intro i hi p; simp only [Cg, hi, ↓reduceDIte]; exact (hg.2 i (hi.trans hk)).choose_spec p
  set Bf : ℝ := ∑ i ∈ Finset.range (k + 1), max (Cf i) 0
  set Bg : ℝ := ∑ i ∈ Finset.range (k + 1), max (Cg i) 0
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      (‖ContinuousLinearMap.mul ℝ ℝ‖ * Bf) * Bg, fun p => ?_⟩
  have hmulL : ContDiff ℝ n (fun q : R3 => ContinuousLinearMap.mul ℝ ℝ (f q)) :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff.comp hf.1
  have hle := norm_iteratedFDeriv_clm_apply hmulL hg.1 p (by exact_mod_cast hk)
  refine hle.trans (Finset.sum_le_sum fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hki : k - i ≤ k := Nat.sub_le k i
  have h1 : ‖iteratedFDeriv ℝ i (fun q : R3 => ContinuousLinearMap.mul ℝ ℝ (f q)) p‖ ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ * Bf :=
    ((ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_comp_left (hf.1.contDiffAt (x := p))
      (by exact_mod_cast (hik.trans hk))).trans
      (mul_le_mul_of_nonneg_left (((hCf i hik p).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (fun r _ => le_max_right _ _) hi)) (norm_nonneg _))
  have h2 : ‖iteratedFDeriv ℝ (k - i) g p‖ ≤ Bg :=
    ((hCg (k - i) hki p).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun r _ => le_max_right _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hki)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (norm_nonneg (ContinuousLinearMap.mul ℝ ℝ))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)))

private lemma ibcd_const {n : ℕ} (c : ℝ) : IsBoundedContDiff n (fun _ : R3 => c) := by
  refine ⟨contDiff_const, fun k _ => ⟨|c|, fun p => ?_⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · rw [iteratedFDeriv_const_of_ne hk.ne']; simp

/-- The projection `R3 → R2`, `p ↦ (p 0, p 1)`, as a continuous linear map. -/
noncomputable def xyL : R3 →L[ℝ] R2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).smulRight (e2 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).smulRight (e2 1)

lemma xyL_apply (p : R3) : xyL p = xy2 p := by
  ext j; fin_cases j <;> simp [xyL, xy2, mk2]

private lemma ibcd_comp_xy2 {n : ℕ} {f : R2 → ℝ} (hf : IsBoundedContDiff n f) :
    IsBoundedContDiff n (fun p : R3 => f (xy2 p)) := by
  have h := isBoundedContDiff_comp_clm_right xyL hf
  have : (f ∘ xyL) = fun p : R3 => f (xy2 p) := funext fun p => by simp [xyL_apply]
  rwa [this] at h

private lemma ibcd_comp_proj2 {n : ℕ} {f : ℝ → ℝ} (hf : IsBoundedContDiff n f) :
    IsBoundedContDiff n (fun p : R3 => f (p 2)) :=
  isBoundedContDiff_comp_clm_right (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ) hf

private lemma ibcd_cos (n : ℕ) : IsBoundedContDiff n Real.cos :=
  ⟨Real.contDiff_cos, fun k _ => ⟨1, fun x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact abs_iteratedDeriv_cos_le_one k x⟩⟩

private lemma ibcd_sin (n : ℕ) : IsBoundedContDiff n Real.sin :=
  ⟨Real.contDiff_sin, fun k _ => ⟨1, fun x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact abs_iteratedDeriv_sin_le_one k x⟩⟩

lemma sqnorm_ge_of_norm {q : R2} {R : ℝ} (hR : 0 ≤ R) (hq : R ≤ ‖q‖) :
    R ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq q
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  rw [← h]; exact pow_le_pow_left₀ hR hq 2

private lemma ibcd_expCone (n : ℕ) :
    IsBoundedContDiff n (fun q : R2 => Real.exp (-coneFactor q)) := by
  have hcs : IsBoundedContDiff n
      (fun q : R2 => Real.exp (-coneFactor q) - Real.exp (-coneMu 17)) := by
    refine isBoundedContDiff_of_compact_support (coneFactor_contDiff.neg.exp.sub contDiff_const)
      (R := 5) (fun q hq => ?_) n
    have := sqnorm_ge_of_norm (by norm_num) hq
    simp only [coneFactor, coneMu_of_ge (by linarith : (17:ℝ) ≤ q 0 ^ 2 + q 1 ^ 2), sub_self]
  refine ⟨contDiff_infty.mp coneFactor_contDiff.neg.exp n, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hcs.2 k hk
  refine ⟨C + Real.exp (-coneMu 17), fun q => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have := hC q
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this ⊢
    have h1 := abs_sub_abs_le_abs_sub (Real.exp (-coneFactor q)) (Real.exp (-coneMu 17))
    rw [abs_of_pos (Real.exp_pos (-coneMu 17))] at h1
    linarith
  · have heq : (fun q : R2 => Real.exp (-coneFactor q)) =
        (fun q => Real.exp (-coneFactor q) - Real.exp (-coneMu 17)) +
          (fun _ : R2 => Real.exp (-coneMu 17)) := by
      funext q; simp
    rw [heq, iteratedFDeriv_add_apply (hcs.1.of_le (by exact_mod_cast hk)).contDiffAt
      contDiffAt_const, iteratedFDeriv_const_of_ne hk0.ne', Pi.zero_apply, add_zero]
    exact (hC q).trans (by linarith [Real.exp_pos (-coneMu 17)])

private lemma ibcd_d2Cone (k : Fin 2) (n : ℕ) : IsBoundedContDiff n (d2 k coneFactor) := by
  rw [d2_coneFactor_fun]
  refine isBoundedContDiff_of_compact_support ?_ (R := 5) (fun q hq => ?_) n
  · exact (contDiff_const.mul (coneG_contDiff.comp contDiff_sqnorm2)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) k : R2 →L[ℝ] ℝ).contDiff
  · have := sqnorm_ge_of_norm (by norm_num) hq
    simp [coneG_of_ge (by linarith : (17:ℝ) ≤ q 0 ^ 2 + q 1 ^ 2)]

/-- The geodesic field of `coneFactor` has bounded derivatives of every order. -/
theorem coneFactor_vecField_boundedContDiff (n : ℕ) :
    IsBoundedContDiff n (geodesicVecField coneFactor) := by
  have hw := ibcd_comp_xy2 (ibcd_expCone n)
  have hv0 := ibcd_comp_xy2 (ibcd_d2Cone 0 n)
  have hv1 := ibcd_comp_xy2 (ibcd_d2Cone 1 n)
  have hc := ibcd_comp_proj2 (ibcd_cos n)
  have hs := ibcd_comp_proj2 (ibcd_sin n)
  have hcomp0 : IsBoundedContDiff n
      (fun p : R3 => Real.exp (-coneFactor (xy2 p)) * Real.cos (p 2)) := ibcd_mul hw hc
  have hcomp1 : IsBoundedContDiff n
      (fun p : R3 => Real.exp (-coneFactor (xy2 p)) * Real.sin (p 2)) := ibcd_mul hw hs
  have hcomp2 : IsBoundedContDiff n (fun p : R3 =>
      Real.exp (-coneFactor (xy2 p)) *
        (-d2 0 coneFactor (xy2 p) * Real.sin (p 2) +
          d2 1 coneFactor (xy2 p) * Real.cos (p 2))) := by
    have heq : (fun p : R3 => Real.exp (-coneFactor (xy2 p)) *
        (-d2 0 coneFactor (xy2 p) * Real.sin (p 2) + d2 1 coneFactor (xy2 p) * Real.cos (p 2))) =
        fun p : R3 => (-1) * (d2 0 coneFactor (xy2 p) *
            (Real.exp (-coneFactor (xy2 p)) * Real.sin (p 2))) +
          d2 1 coneFactor (xy2 p) * (Real.exp (-coneFactor (xy2 p)) * Real.cos (p 2)) := by
      funext p; ring
    rw [heq]
    exact ibcd_add (ibcd_const_mul _ (ibcd_mul hv0 hcomp1)) (ibcd_mul hv1 hcomp0)
  let smB : Fin 3 → ℝ →L[ℝ] R3 := fun i => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b3 i)
  let g0 : R3 → R3 := (smB 0) ∘ (fun p : R3 => Real.exp (-coneFactor (xy2 p)) * Real.cos (p 2))
  let g1 : R3 → R3 := (smB 1) ∘ (fun p : R3 => Real.exp (-coneFactor (xy2 p)) * Real.sin (p 2))
  let g2 : R3 → R3 := (smB 2) ∘ (fun p : R3 => Real.exp (-coneFactor (xy2 p)) *
      (-d2 0 coneFactor (xy2 p) * Real.sin (p 2) + d2 1 coneFactor (xy2 p) * Real.cos (p 2)))
  have hsplit : geodesicVecField coneFactor = (g0 + g1) + g2 := by
    funext p; ext j
    fin_cases j <;>
      simp [geodesicVecField, mk3, g0, g1, g2, smB, ContinuousLinearMap.smulRight_apply, b3]
  rw [hsplit]
  have hcd0 : ContDiff ℝ (n : ℕ) g0 := (smB 0).contDiff.comp hcomp0.1
  have hcd1 : ContDiff ℝ (n : ℕ) g1 := (smB 1).contDiff.comp hcomp1.1
  have hcd2 : ContDiff ℝ (n : ℕ) g2 := (smB 2).contDiff.comp hcomp2.1
  have hcd01 : ContDiff ℝ (n : ℕ) (g0 + g1) := hcd0.add hcd1
  refine ⟨hcd01.add hcd2, fun k hk => ?_⟩
  obtain ⟨C0, hC0⟩ := hcomp0.2 k hk
  obtain ⟨C1, hC1⟩ := hcomp1.2 k hk
  obtain ⟨C2, hC2⟩ := hcomp2.2 k hk
  refine ⟨‖smB 0‖ * max C0 0 + ‖smB 1‖ * max C1 0 + ‖smB 2‖ * max C2 0, fun p => ?_⟩
  rw [iteratedFDeriv_add_apply (hcd01.of_le (by exact_mod_cast hk)).contDiffAt
      (hcd2.of_le (by exact_mod_cast hk)).contDiffAt,
    iteratedFDeriv_add_apply (hcd0.of_le (by exact_mod_cast hk)).contDiffAt
      (hcd1.of_le (by exact_mod_cast hk)).contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact ((smB 0).norm_iteratedFDeriv_comp_left
      ((hcomp0.1.of_le (by exact_mod_cast hk)).contDiffAt (x := p)) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((hC0 p).trans (le_max_left _ _)) (norm_nonneg _))
  · exact ((smB 1).norm_iteratedFDeriv_comp_left
      ((hcomp1.1.of_le (by exact_mod_cast hk)).contDiffAt (x := p)) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((hC1 p).trans (le_max_left _ _)) (norm_nonneg _))
  · exact ((smB 2).norm_iteratedFDeriv_comp_left
      ((hcomp2.1.of_le (by exact_mod_cast hk)).contDiffAt (x := p)) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((hC2 p).trans (le_max_left _ _)) (norm_nonneg _))

/-- Global bound and Lipschitz constant for the geodesic field of `coneFactor`. -/
theorem coneFactor_vecField_bounds :
    ∃ (M K : ℝ≥0), (∀ p, ‖geodesicVecField coneFactor p‖ ≤ M) ∧
      LipschitzWith K (geodesicVecField coneFactor) :=
  isBoundedContDiff_bounds (le_refl 1) (coneFactor_vecField_boundedContDiff 1)

noncomputable def gx (t : ℝ) : ℝ := (256 - 96 * t ^ 2 + t ^ 4) / 256
noncomputable def gy (t : ℝ) : ℝ := t - t ^ 3 / 16
noncomputable def gθ (t : ℝ) : ℝ := π / 2 + 3 * arctan (t / 4)

lemma gs_eq (t : ℝ) : gx t ^ 2 + gy t ^ 2 = (sqrt (16 + t ^ 2) / 4) ^ 8 := by
  have hw : sqrt (16 + t ^ 2) ^ 2 = 16 + t ^ 2 := sq_sqrt (by positivity)
  have : (sqrt (16 + t ^ 2) / 4) ^ 8 = (sqrt (16 + t ^ 2) ^ 2) ^ 4 / 65536 := by ring
  rw [this, hw]; unfold gx gy; ring

lemma cos_sin_arctan4 (t : ℝ) :
    cos (arctan (t / 4)) = 4 / sqrt (16 + t ^ 2) ∧
      sin (arctan (t / 4)) = t / sqrt (16 + t ^ 2) := by
  have h1 : sqrt (1 + (t / 4) ^ 2) = sqrt (16 + t ^ 2) / 4 := by
    rw [show 1 + (t / 4) ^ 2 = (16 + t ^ 2) / 4 ^ 2 by ring,
      sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4 ^ 2),
      sqrt_sq (by norm_num)]
  have hw : 0 < sqrt (16 + t ^ 2) := sqrt_pos.mpr (by positivity)
  rw [cos_arctan, sin_arctan, h1]
  constructor <;> field_simp

lemma gθ_cos_sin (t : ℝ) :
    cos (gθ t) = -(3 * t * (16 + t ^ 2) - 4 * t ^ 3) / sqrt (16 + t ^ 2) ^ 3 ∧
    sin (gθ t) = (4 * 64 - 3 * 4 * (16 + t ^ 2)) / sqrt (16 + t ^ 2) ^ 3 := by
  obtain ⟨hc, hs⟩ := cos_sin_arctan4 t
  have hw : 0 < sqrt (16 + t ^ 2) := sqrt_pos.mpr (by positivity)
  have hw2 : sqrt (16 + t ^ 2) ^ 2 = 16 + t ^ 2 := sq_sqrt (by positivity)
  unfold gθ
  rw [cos_add, sin_add, cos_pi_div_two, sin_pi_div_two, sin_three_mul, cos_three_mul, hc, hs]
  constructor
  · field_simp; rw [hw2]; ring_nf
  · field_simp; rw [hw2]; ring

lemma gs_bounds {t : ℝ} (ht : t ∈ Set.Icc (-4 : ℝ) 4) :
    1 ≤ gx t ^ 2 + gy t ^ 2 ∧ gx t ^ 2 + gy t ^ 2 ≤ 16 := by
  have hw2 : sqrt (16 + t ^ 2) ^ 2 = 16 + t ^ 2 := sq_sqrt (by positivity)
  have ht2 : t ^ 2 ≤ 16 := by nlinarith [ht.1, ht.2]
  rw [gs_eq]
  have : (sqrt (16 + t ^ 2) / 4) ^ 8 = (16 + t ^ 2) ^ 4 / 65536 := by
    rw [show (sqrt (16 + t ^ 2) / 4) ^ 8 = (sqrt (16 + t ^ 2) ^ 2) ^ 4 / 65536 by ring, hw2]
  rw [this]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg t, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16)
      (by nlinarith : (16:ℝ) ≤ 16 + t ^ 2) 4]
  · rw [div_le_iff₀ (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 16 + t ^ 2)
      (by nlinarith : 16 + t ^ 2 ≤ (32:ℝ)) 4]

/-- the conformal speed on the curve -/
lemma exp_speed (t : ℝ) :
    Real.exp ((3 / 8) * Real.log (gx t ^ 2 + gy t ^ 2)) = sqrt (16 + t ^ 2) ^ 3 / 64 := by
  have hw : 0 < sqrt (16 + t ^ 2) := sqrt_pos.mpr (by positivity)
  rw [gs_eq, Real.log_pow, show (3 / 8 : ℝ) * ((8 : ℕ) * Real.log (sqrt (16 + t ^ 2) / 4)) =
    ((3 : ℕ) : ℝ) * Real.log (sqrt (16 + t ^ 2) / 4) by push_cast; ring, ← Real.log_pow,
    Real.exp_log (by positivity)]
  ring

lemma gx_deriv (t : ℝ) : HasDerivAt gx ((-192 * t + 4 * t ^ 3) / 256) t := by
  have := ((((hasDerivAt_const t (256:ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 96)).add
    (hasDerivAt_pow 4 t)).div_const 256)
  unfold gx; convert this using 1; push_cast; ring

lemma gy_deriv (t : ℝ) : HasDerivAt gy (1 - 3 * t ^ 2 / 16) t := by
  have := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 16)
  unfold gy; convert this using 1

lemma gθ_deriv (t : ℝ) : HasDerivAt gθ (12 / (16 + t ^ 2)) t := by
  have h := ((Real.hasDerivAt_arctan (t / 4)).comp t ((hasDerivAt_id t).div_const 4)).const_mul 3
  have h2 : HasDerivAt (fun x => π / 2 + 3 * arctan (x / 4))
      (3 * (1 / (1 + (t / 4) ^ 2) * (1 / 4))) t := by
    simpa using h.const_add (π / 2)
  unfold gθ
  refine h2.congr_deriv ?_
  field_simp; ring

lemma ode_id (t : ℝ) :
    (-192 * t + 4 * t ^ 3) / 256 = sqrt (16 + t ^ 2) ^ 3 / 64 * cos (gθ t) ∧
    1 - 3 * t ^ 2 / 16 = sqrt (16 + t ^ 2) ^ 3 / 64 * sin (gθ t) ∧
    12 / (16 + t ^ 2) = sqrt (16 + t ^ 2) ^ 3 / 64 *
      (-(-(3 / 4) * ((sqrt (16 + t ^ 2) / 4) ^ 8)⁻¹ * gx t) * sin (gθ t) +
        -(3 / 4) * ((sqrt (16 + t ^ 2) / 4) ^ 8)⁻¹ * gy t * cos (gθ t)) := by
  obtain ⟨hc, hs⟩ := gθ_cos_sin t
  have hw : 0 < sqrt (16 + t ^ 2) := sqrt_pos.mpr (by positivity)
  have hw2 : sqrt (16 + t ^ 2) ^ 2 = 16 + t ^ 2 := sq_sqrt (by positivity)
  have h8 : (sqrt (16 + t ^ 2) / 4) ^ 8 = (16 + t ^ 2) ^ 4 / 65536 := by
    rw [show (sqrt (16 + t ^ 2) / 4) ^ 8 = (sqrt (16 + t ^ 2) ^ 2) ^ 4 / 65536 by ring, hw2]
  rw [hc, hs, h8]
  have h16 : (0:ℝ) < 16 + t ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · unfold gx gy
    field_simp
    ring

/-! ## Derivatives along trajectories -/

section Traj

variable {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField coneFactor p‖ ≤ M)
  (hK : LipschitzWith K (geodesicVecField coneFactor))

/-- Derivatives of `x`, `y`, `θ` along a trajectory, and of `G = e^{-μ} (γ·u)`:
`G' = e^{-2μ} (1 + m (Q² - P²))`, `m = -(3/4) coneG |γ|²`, `P = γ·u`, `Q = γ·u⊥`. -/
theorem cone_traj_hasDerivAt (p : R3) (s : ℝ) :
    let γ : ℝ → R3 := fun τ => geodesicFlow2D hM hK τ p
    HasDerivAt (fun τ => (γ τ) 0) (Real.exp (-coneFactor (xy2 (γ s))) * Real.cos ((γ s) 2)) s ∧
    HasDerivAt (fun τ => (γ τ) 1) (Real.exp (-coneFactor (xy2 (γ s))) * Real.sin ((γ s) 2)) s ∧
    HasDerivAt (fun τ => (γ τ) 2) (Real.exp (-coneFactor (xy2 (γ s))) *
      (-(-(3 / 4) * coneG ((γ s) 0 ^ 2 + (γ s) 1 ^ 2) * (γ s) 0) * Real.sin ((γ s) 2) +
        -(3 / 4) * coneG ((γ s) 0 ^ 2 + (γ s) 1 ^ 2) * (γ s) 1 * Real.cos ((γ s) 2))) s ∧
    HasDerivAt (fun τ => Real.exp (-coneFactor (xy2 (γ τ))) *
        ((γ τ) 0 * Real.cos ((γ τ) 2) + (γ τ) 1 * Real.sin ((γ τ) 2)))
      (Real.exp (-coneFactor (xy2 (γ s))) * Real.exp (-coneFactor (xy2 (γ s))) *
        (1 + -(3 / 4) * coneG ((γ s) 0 ^ 2 + (γ s) 1 ^ 2) *
          ((-(γ s) 0 * Real.sin ((γ s) 2) + (γ s) 1 * Real.cos ((γ s) 2)) ^ 2 -
            ((γ s) 0 * Real.cos ((γ s) 2) + (γ s) 1 * Real.sin ((γ s) 2)) ^ 2))) s := by
  intro γ
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  have hxd : ∀ s, HasDerivAt x (Real.exp (-coneFactor (xy2 (γ s))) * Real.cos (θ s)) s :=
    fun s => by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        s (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, x, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y (Real.exp (-coneFactor (xy2 (γ s))) * Real.sin (θ s)) s :=
    fun s => by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        s (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, y, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hθd0 : ∀ s, HasDerivAt θ (Real.exp (-coneFactor (xy2 (γ s))) *
      (-d2 0 coneFactor (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 coneFactor (xy2 (γ s)) * Real.cos (θ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-coneFactor (xy2 (γ s))) *
      (-(-(3 / 4) * coneG ((γ s) 0 ^ 2 + (γ s) 1 ^ 2) * (γ s) 0) * Real.sin ((γ s) 2) +
        -(3 / 4) * coneG ((γ s) 0 ^ 2 + (γ s) 1 ^ 2) * (γ s) 1 * Real.cos ((γ s) 2))) s :=
    fun s => by
      have := hθd0 s
      rw [d2_coneFactor, d2_coneFactor] at this
      simpa [xy2_apply_0, xy2_apply_1] using this
  have hμd : ∀ s, HasDerivAt (fun τ => coneFactor (xy2 (γ τ)))
      (Real.exp (-coneFactor (xy2 (γ s))) *
        (d2 0 coneFactor (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 coneFactor (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-coneFactor (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-coneFactor (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      (coneFactor_contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  refine ⟨hxd s, hyd s, hθd s, ?_⟩
  have h1 := ((hμd s).neg.exp).mul
    (((hxd s).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))).add
      ((hyd s).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))))
  refine h1.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply]
  rw [d2_coneFactor, d2_coneFactor]
  simp only [xy2_apply_0, xy2_apply_1]
  dsimp only [x, y, θ]
  linear_combination (Real.exp (-coneFactor (xy2 (γ s))) * Real.exp (-coneFactor (xy2 (γ s)))) *
    Real.cos_sq_add_sin_sq ((γ s) 2)

end Traj

/-- The bracket `1 + m (Q² - P²)` is at least `1/4`. -/
lemma cone_bracket_ge (a b c σ : ℝ) (hsc : c ^ 2 + σ ^ 2 = 1) :
    1 / 4 ≤ 1 + -(3 / 4) * coneG (a ^ 2 + b ^ 2) *
      ((-a * σ + b * c) ^ 2 - (a * c + b * σ) ^ 2) := by
  have hPQ : (-a * σ + b * c) ^ 2 + (a * c + b * σ) ^ 2 = a ^ 2 + b ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * hsc
  have hg0 := coneG_nonneg (a ^ 2 + b ^ 2)
  have hg1 := coneG_mul_le_one (a ^ 2 + b ^ 2)
  have hQ : (-a * σ + b * c) ^ 2 - (a * c + b * σ) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a * c + b * σ)]
  have : coneG (a ^ 2 + b ^ 2) * ((-a * σ + b * c) ^ 2 - (a * c + b * σ) ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hQ hg0).trans hg1
  linarith

/-! ## Escape, non-trapping and convexity -/

section Global

variable {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField coneFactor p‖ ≤ M)
  (hK : LipschitzWith K (geodesicVecField coneFactor))

/-- The escape constant `T₀ = 32 e^{48/5} + 16`. -/
noncomputable def coneT0 : ℝ := 32 * Real.exp (48 / 5) + 16

lemma coneT0_pos : 0 < coneT0 := by unfold coneT0; positivity

/-- `G' ≥ 1/8` for `G = e^{-μ}(γ·u)`, `F = ½|γ|²` with `F' = G`. -/
lemma cone_F_G (p : R3) :
    let γ : ℝ → R3 := fun τ => geodesicFlow2D hM hK τ p
    (∀ s, HasDerivAt (fun τ => (1 / 2 : ℝ) * ((γ τ) 0 ^ 2 + (γ τ) 1 ^ 2))
      (Real.exp (-coneFactor (xy2 (γ s))) *
        ((γ s) 0 * Real.cos ((γ s) 2) + (γ s) 1 * Real.sin ((γ s) 2))) s) ∧
    (∀ s, ∃ d, 1 / 8 ≤ d ∧ HasDerivAt (fun τ => Real.exp (-coneFactor (xy2 (γ τ))) *
        ((γ τ) 0 * Real.cos ((γ τ) 2) + (γ τ) 1 * Real.sin ((γ τ) 2))) d s) := by
  intro γ
  have hD := fun s => cone_traj_hasDerivAt hM hK p s
  refine ⟨fun s => ?_, fun s => ⟨_, ?_, (hD s).2.2.2⟩⟩
  · have h := (((hD s).1.pow 2).add ((hD s).2.1.pow 2)).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    simp only [γ]; push_cast; ring
  · have hE := (coneMu_exp_bounds (((γ s) 0) ^ 2 + ((γ s) 1) ^ 2)).1
    have hEq : coneFactor (xy2 (γ s)) = coneMu (((γ s) 0) ^ 2 + ((γ s) 1) ^ 2) := by
      simp [coneFactor]
    rw [hEq]
    have hb := cone_bracket_ge ((γ s) 0) ((γ s) 1) (Real.cos ((γ s) 2)) (Real.sin ((γ s) 2))
      (Real.cos_sq_add_sin_sq _)
    have : (31 / 40) ^ 2 ≤ Real.exp (-coneMu ((γ s) 0 ^ 2 + (γ s) 1 ^ 2)) *
        Real.exp (-coneMu ((γ s) 0 ^ 2 + (γ s) 1 ^ 2)) := by nlinarith
    nlinarith

/-- **Quadratic escape.** Every trajectory from `[-1, 1]²` has `|γ(t)|² > 2` once
`|t| ≥ T₀`. -/
theorem cone_far (p : R3) (hp0 : |p 0| ≤ 1) (hp1 : |p 1| ≤ 1) (t : ℝ) (ht : coneT0 ≤ |t|) :
    2 < (geodesicFlow2D hM hK t p) 0 ^ 2 + (geodesicFlow2D hM hK t p) 1 ^ 2 := by
  set γ : ℝ → R3 := fun τ => geodesicFlow2D hM hK τ p with hγ
  obtain ⟨hRd, hGd⟩ := cone_F_G hM hK p
  set R : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * ((γ τ) 0 ^ 2 + (γ τ) 1 ^ 2)
  set G : ℝ → ℝ := fun s => Real.exp (-coneFactor (xy2 (γ s))) *
      ((γ s) 0 * Real.cos ((γ s) 2) + (γ s) 1 * Real.sin ((γ s) 2))
  have h0x : (γ 0) 0 = p 0 := by simp [γ, geodesicFlow2D, odeGlobalFlow_zero]
  have h0y : (γ 0) 1 = p 1 := by simp [γ, geodesicFlow2D, odeGlobalFlow_zero]
  set h : ℝ → ℝ := fun s => R s - R 0 - G 0 * s - s ^ 2 / 16
  set h' : ℝ → ℝ := fun s => G s - G 0 - s / 8
  have hhd : ∀ s, HasDerivAt h (h' s) s := fun s => by
    have := (((hRd s).sub_const (R 0)).sub ((hasDerivAt_id s).const_mul (G 0))).sub
      ((hasDerivAt_pow 2 s).div_const 16)
    refine this.congr_deriv ?_
    simp only [h']; push_cast; ring
  have hh'_mono : Monotone h' := by
    refine monotone_of_deriv_nonneg (fun s => ?_) (fun s => ?_)
    · obtain ⟨_, _, hd⟩ := hGd s
      exact ((hd.sub_const (G 0)).sub ((hasDerivAt_id s).div_const 8)).differentiableAt
    · obtain ⟨d, hd_ge, hd⟩ := hGd s
      have : HasDerivAt h' (d - 1 / 8) s :=
        ((hd.sub_const (G 0)).sub ((hasDerivAt_id s).div_const 8)).congr_deriv (by simp)
      rw [this.deriv]; linarith
  have hh'0 : h' 0 = 0 := by simp [h']
  have hh0 : h 0 = 0 := by simp [h]
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun s => (hhd s).continuousAt
  have hht : 0 ≤ h t := by
    rcases lt_trichotomy 0 t with h0t | rfl | ht0
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope h h' h0t hcont.continuousOn
        (fun s _ => hhd s)
      have := hh'_mono hc.1.le
      rw [hh'0, hmv, hh0] at this
      have := (div_nonneg_iff.mp this)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    · exact hh0.ge
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope h h' ht0 hcont.continuousOn
        (fun s _ => hhd s)
      have := hh'_mono hc.2.le
      rw [hh'0, hmv, hh0] at this
      have h3 : 0 < 0 - t := by linarith
      have h4 : (0 - h t) ≤ 0 := by
        have := mul_le_mul_of_nonneg_right this h3.le
        rwa [div_mul_cancel₀ _ h3.ne', zero_mul] at this
      linarith
  have hR0 : 0 ≤ R 0 := by simp only [R]; positivity
  have hG0 : |G 0| ≤ 2 * Real.exp (48 / 5) := by
    simp only [G]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb : |(γ 0) 0 * Real.cos ((γ 0) 2) + (γ 0) 1 * Real.sin ((γ 0) 2)| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, h0x, h0y]
      nlinarith [Real.abs_cos_le_one ((γ 0) 2), Real.abs_sin_le_one ((γ 0) 2),
        abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (Real.cos ((γ 0) 2)),
        abs_nonneg (Real.sin ((γ 0) 2))]
    have hE : Real.exp (-coneFactor (xy2 (γ 0))) ≤ Real.exp (48 / 5) := by
      have := (coneMu_exp_bounds (((γ 0) 0) ^ 2 + ((γ 0) 1) ^ 2)).2
      simpa [coneFactor] using this
    nlinarith [abs_nonneg ((γ 0) 0 * Real.cos ((γ 0) 2) + (γ 0) 1 * Real.sin ((γ 0) 2)),
      Real.exp_pos (-coneFactor (xy2 (γ 0)))]
  have hGt := abs_le.mp hG0
  have hT : 32 * Real.exp (48 / 5) + 16 ≤ |t| := ht
  have hexp := Real.exp_pos (48 / 5)
  simp only [h] at hht
  change 2 < (γ t) 0 ^ 2 + (γ t) 1 ^ 2
  have hRt : R t = (1 / 2) * ((γ t) 0 ^ 2 + (γ t) 1 ^ 2) := rfl
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at hT
    nlinarith
  · rw [abs_of_neg ht0] at hT
    nlinarith

lemma not_mem_closed_square {a b : ℝ} (h : 2 < a ^ 2 + b ^ 2) : ¬ (|a| ≤ 1 ∧ |b| ≤ 1) := by
  rintro ⟨ha, hb⟩
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]

/-- `HasUniformEscapeTime 1 T₀`. -/
theorem coneFactor_uniform_escape : HasUniformEscapeTime 1 coneT0 hM hK := by
  refine ⟨coneT0_pos, fun p hp0 hp1 t ht hin => ?_⟩
  have := cone_far hM hK p hp0 hp1 t ht
  simp only [xy2_apply_0, xy2_apply_1] at hin
  obtain ⟨h0, h1⟩ := hin
  have h0' : |(geodesicFlow2D hM hK t p) 0| ≤ 1 := by linarith
  have h1' : |(geodesicFlow2D hM hK t p) 1| ≤ 1 := by linarith
  exact not_mem_closed_square this ⟨h0', h1'⟩

/-- **Non-trapping exit** from `[-1, 1]²`. -/
theorem coneFactor_nonTrappingExit : HasNonTrappingExit 1 hM hK := by
  intro p hp0 hp1
  refine ⟨-coneT0, coneT0, fun t ht => ?_, fun t ht => ?_⟩
  · have h := cone_far hM hK p hp0 hp1 t (by
      rw [abs_of_neg (by linarith [coneT0_pos])]; linarith)
    simpa [xy2_apply_0, xy2_apply_1] using not_mem_closed_square h
  · have h := cone_far hM hK p hp0 hp1 t (by
      rw [abs_of_pos (by linarith [coneT0_pos])]; linarith)
    simpa [xy2_apply_0, xy2_apply_1] using not_mem_closed_square h

/-- An affine function on `[t₁, t₂]` with both end values in `(-a, a)` stays there. -/
lemma abs_affine_lt {f : ℝ → ℝ} {c a t₁ t₂ t : ℝ} (ht1 : t₁ ≤ t) (ht2 : t ≤ t₂)
    (hf : ∀ τ ∈ Icc t₁ t₂, f τ = f t₁ + c * (τ - t₁)) (h1 : |f t₁| < a) (h2 : |f t₂| < a) :
    |f t| < a := by
  have hft := hf t ⟨ht1, ht2⟩
  have hft2 := hf t₂ ⟨ht1.trans ht2, le_rfl⟩
  rcases eq_or_lt_of_le (ht1.trans ht2) with heq | hlt
  · have : t = t₁ := le_antisymm (heq ▸ ht2) ht1
    rw [this]; exact h1
  · rw [abs_lt] at h1 h2 ⊢
    set l := (t - t₁) / (t₂ - t₁)
    have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
    have hl1 : l ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hft' : f t = (1 - l) * f t₁ + l * f t₂ := by
      rw [hft, hft2]; simp only [l]; field_simp; ring
    have hA : 0 < f t₁ + a := by linarith
    have hB : 0 < f t₂ + a := by linarith
    have hC : 0 < a - f t₁ := by linarith
    have hD : 0 < a - f t₂ := by linarith
    have e1 : f t + a = (1 - l) * (f t₁ + a) + l * (f t₂ + a) := by rw [hft']; ring
    have e2 : a - f t = (1 - l) * (a - f t₁) + l * (a - f t₂) := by rw [hft']; ring
    constructor
    · rcases eq_or_lt_of_le hl0 with h | h
      · rw [← h] at e1; nlinarith
      · nlinarith [mul_pos h hB, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - l) hA.le]
    · rcases eq_or_lt_of_le hl0 with h | h
      · rw [← h] at e2; nlinarith
      · nlinarith [mul_pos h hD, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - l) hC.le]

/-- **The inner square `(-1/2, 1/2)²` is geodesically convex.** -/
theorem coneFactor_convex_square : IsGeodesicallyConvexSquare (1 / 2) hM hK := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  set γ : ℝ → R3 := fun τ => geodesicFlow2D hM hK τ p with hγ
  obtain ⟨hRd, hGd⟩ := cone_F_G hM hK p
  have hD := fun s => cone_traj_hasDerivAt hM hK p s
  set R : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * ((γ τ) 0 ^ 2 + (γ τ) 1 ^ 2) with hRdef
  set G : ℝ → ℝ := fun s => Real.exp (-coneFactor (xy2 (γ s))) *
      ((γ s) 0 * Real.cos ((γ s) 2) + (γ s) 1 * Real.sin ((γ s) 2))
  simp only [xy2_apply_0, xy2_apply_1] at h10 h11 h20 h21
  -- `R` is convex
  have hGmono : Monotone G := by
    refine monotone_of_deriv_nonneg (fun s => ?_) (fun s => ?_)
    · obtain ⟨_, _, hd⟩ := hGd s; exact hd.differentiableAt
    · obtain ⟨d, hd_ge, hd⟩ := hGd s; rw [hd.deriv]; linarith
  have hRconv : ConvexOn ℝ univ R := by
    refine MonotoneOn.convexOn_of_deriv convex_univ
      (continuous_iff_continuousAt.mpr fun s => (hRd s).continuousAt).continuousOn
      (fun s _ => (hRd s).differentiableAt.differentiableWithinAt) ?_
    intro a _ b _ hab
    rw [(hRd a).deriv, (hRd b).deriv]; exact hGmono hab
  have hsmall : ∀ τ ∈ Icc t₁ t₂, (γ τ) 0 ^ 2 + (γ τ) 1 ^ 2 < 1 / 2 := by
    intro τ hτ
    have hle := hRconv.le_on_segment (mem_univ t₁) (mem_univ t₂)
      (by rw [segment_eq_Icc (hτ.1.trans hτ.2)]; exact hτ)
    have hR1 : R t₁ < 1 / 4 := by
      simp only [R]; nlinarith [sq_abs ((γ t₁) 0), sq_abs ((γ t₁) 1), abs_nonneg ((γ t₁) 0),
        abs_nonneg ((γ t₁) 1)]
    have hR2 : R t₂ < 1 / 4 := by
      simp only [R]; nlinarith [sq_abs ((γ t₂) 0), sq_abs ((γ t₂) 1), abs_nonneg ((γ t₂) 0),
        abs_nonneg ((γ t₂) 1)]
    have : R τ < 1 / 4 := lt_of_le_of_lt hle (max_lt hR1 hR2)
    simp only [R] at this; linarith
  -- on `[t₁, t₂]` the angle is constant and the speed is `E₀ = e^{-coneMu (5/8)}`
  have hg0 : ∀ τ ∈ Icc t₁ t₂, coneG ((γ τ) 0 ^ 2 + (γ τ) 1 ^ 2) = 0 := fun τ hτ =>
    coneG_of_le (by linarith [hsmall τ hτ])
  have hE0 : ∀ τ ∈ Icc t₁ t₂, Real.exp (-coneFactor (xy2 (γ τ))) = Real.exp (-coneMu (5 / 8)) :=
    fun τ hτ => by
      simp only [coneFactor, xy2_apply_0, xy2_apply_1]
      rw [coneMu_of_le (by linarith [hsmall τ hτ])]
  have hθc : ∀ τ ∈ Icc t₁ t₂, (γ τ) 2 = (γ t₁) 2 := by
    refine constant_of_has_deriv_right_zero
      (continuous_iff_continuousAt.mpr fun s => (hD s).2.2.1.continuousAt).continuousOn
      (fun τ hτ => ?_)
    have h := (hD τ).2.2.1
    rw [hg0 τ ⟨hτ.1, hτ.2.le⟩] at h
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  have hcoord : ∀ (j : Fin 3) (v : ℝ → ℝ), (∀ τ ∈ Icc t₁ t₂,
      HasDerivAt (fun s => (γ s) j) (Real.exp (-coneFactor (xy2 (γ τ))) * v ((γ τ) 2)) τ) →
      ∀ τ ∈ Icc t₁ t₂, (γ τ) j =
        (γ t₁) j + Real.exp (-coneMu (5 / 8)) * v ((γ t₁) 2) * (τ - t₁) := by
    intro j v hv τ hτ
    have hzero := constant_of_has_deriv_right_zero
      (f := fun s => (γ s) j - Real.exp (-coneMu (5 / 8)) * v ((γ t₁) 2) * s)
      (a := t₁) (b := t₂) ?_ ?_ τ hτ
    · simp only at hzero; linarith
    · refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
      exact fun s hs => (hv s hs).continuousAt.continuousWithinAt
    · intro s hs
      have hsI : s ∈ Icc t₁ t₂ := ⟨hs.1, hs.2.le⟩
      have h := ((hv s hsI).sub ((hasDerivAt_id s).const_mul
        (Real.exp (-coneMu (5 / 8)) * v ((γ t₁) 2))))
      rw [hE0 s hsI, hθc s hsI] at h
      exact (h.congr_deriv (by ring)).hasDerivWithinAt
  have hx := hcoord 0 Real.cos (fun τ _ => (hD τ).1)
  have hy := hcoord 1 Real.sin (fun τ _ => (hD τ).2.1)
  simp only [xy2_apply_0, xy2_apply_1]
  exact ⟨abs_affine_lt ht1 ht2 hx h10 h20, abs_affine_lt ht1 ht2 hy h11 h21⟩

end Global

/-! ## The self-crossing geodesic -/

/-- The explicit state `Γ(t) = ((4 + i t)⁴ / 256, π/2 + 3 arctan (t/4))`. -/
noncomputable def coneGeod (t : ℝ) : R3 := mk3 (gx t) (gy t) (gθ t)

lemma coneGeod_hasDerivAt {t : ℝ} (ht : t ∈ Icc (-4 : ℝ) 4) :
    HasDerivAt coneGeod (geodesicVecField coneFactor (coneGeod t)) t := by
  have hmk : ∀ τ, coneGeod τ = gx τ • b3 0 + gy τ • b3 1 + gθ τ • b3 2 := fun τ => by
    ext i; fin_cases i <;> simp [coneGeod, mk3, b3]
  have hd : HasDerivAt coneGeod
      (((-192 * t + 4 * t ^ 3) / 256) • b3 0 + (1 - 3 * t ^ 2 / 16) • b3 1 +
        (12 / (16 + t ^ 2)) • b3 2) t := by
    rw [show coneGeod = fun τ => gx τ • b3 0 + gy τ • b3 1 + gθ τ • b3 2 from funext hmk]
    exact (((gx_deriv t).smul_const _).add ((gy_deriv t).smul_const _)).add
      ((gθ_deriv t).smul_const _)
  refine hd.congr_deriv ?_
  obtain ⟨h1, h2, h3⟩ := ode_id t
  obtain ⟨hs1, hs2⟩ := gs_bounds ht
  have hxy : xy2 (coneGeod t) = mk2 (gx t) (gy t) := by
    ext j; fin_cases j <;> simp [xy2, coneGeod, mk2, mk3]
  have hE : Real.exp (-coneFactor (xy2 (coneGeod t))) = sqrt (16 + t ^ 2) ^ 3 / 64 := by
    rw [hxy, coneFactor_mk2, coneMu_eq_log (by linarith) hs2, ← exp_speed t]; ring_nf
  have hG : coneG (gx t ^ 2 + gy t ^ 2) = ((sqrt (16 + t ^ 2) / 4) ^ 8)⁻¹ := by
    rw [coneG, coneRho_eq_one (by linarith) hs2, one_mul, gs_eq]
  have hW : geodesicVecField coneFactor (coneGeod t) =
      mk3 (sqrt (16 + t ^ 2) ^ 3 / 64 * cos (gθ t)) (sqrt (16 + t ^ 2) ^ 3 / 64 * sin (gθ t))
        (sqrt (16 + t ^ 2) ^ 3 / 64 *
          (-(-(3 / 4) * ((sqrt (16 + t ^ 2) / 4) ^ 8)⁻¹ * gx t) * sin (gθ t) +
            -(3 / 4) * ((sqrt (16 + t ^ 2) / 4) ^ 8)⁻¹ * gy t * cos (gθ t))) := by
    unfold geodesicVecField
    rw [hE, d2_coneFactor, d2_coneFactor, hxy]
    simp only [mk2_apply_0, mk2_apply_1, hG]
    simp [coneGeod]
  rw [hW, ← h1, ← h2, ← h3]
  ext i; fin_cases i <;> simp [mk3, b3]

/-- **The geodesic of `coneFactor` from `(1, 0, π/2)` crosses itself**: at times `∓4` it is at
`(-4, 0)`, with angles `-π/4` and `5π/4` (a transversal crossing, not a periodic orbit). -/
theorem coneFactor_selfCrossing {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField coneFactor p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField coneFactor)) :
    xy2 (geodesicFlow2D hM hK (-4) (mk3 1 0 (π / 2))) = mk2 (-4) 0 ∧
    xy2 (geodesicFlow2D hM hK 4 (mk3 1 0 (π / 2))) = mk2 (-4) 0 ∧
    (geodesicFlow2D hM hK (-4) (mk3 1 0 (π / 2))) 2 = -(π / 4) ∧
    (geodesicFlow2D hM hK 4 (mk3 1 0 (π / 2))) 2 = 5 * π / 4 := by
  have h0 : coneGeod 0 = mk3 1 0 (π / 2) := by
    simp [coneGeod, gx, gy, gθ]
  have heq : EqOn coneGeod (fun t => geodesicFlow2D hM hK t (mk3 1 0 (π / 2))) (Icc (-4) 4) := by
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => geodesicVecField coneFactor)
      (s := fun _ => univ) (fun _ _ => hK.lipschitzOnWith) (by norm_num : (0:ℝ) ∈ Ioo (-4) 4)
      (fun t ht => (coneGeod_hasDerivAt ht).continuousAt.continuousWithinAt)
      (fun t ht => coneGeod_hasDerivAt (Ioo_subset_Icc_self ht)) (fun _ _ => mem_univ _)
      (fun t _ => (odeGlobalFlow_hasDerivAt hM hK _ t).continuousAt.continuousWithinAt)
      (fun t _ => odeGlobalFlow_hasDerivAt hM hK _ t) (fun _ _ => mem_univ _) ?_
    rw [h0]; exact (odeGlobalFlow_zero hM hK _).symm
  have hm := heq (⟨by norm_num, by norm_num⟩ : (-4:ℝ) ∈ Icc (-4) 4)
  have hp := heq (⟨by norm_num, by norm_num⟩ : (4:ℝ) ∈ Icc (-4) 4)
  simp only at hm hp
  rw [← hm, ← hp]
  have ha1 : arctan (-4 / 4) = -(π / 4) := by norm_num [arctan_neg, arctan_one]
  have ha2 : arctan (4 / 4) = π / 4 := by norm_num [arctan_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [xy2, coneGeod, mk2, mk3, gx, gy] <;> norm_num
  · ext j; fin_cases j <;> simp [xy2, coneGeod, mk2, mk3, gx, gy] <;> norm_num
  · simp only [coneGeod, mk3_apply_2, gθ, ha1]; ring
  · simp only [coneGeod, mk3_apply_2, gθ, ha2]; ring

/-! ## Every hypothesis of the non-trapping capstone, and the capstone for `coneFactor` -/

/-- **All geometric hypotheses at once**, plus a self-crossing trajectory from `[-1, 1]²`. -/
theorem coneFactor_flow_hypotheses :
    ∃ (M K : ℝ≥0) (hM : ∀ p, ‖geodesicVecField coneFactor p‖ ≤ M)
      (hK : LipschitzWith K (geodesicVecField coneFactor)),
      ContDiff ℝ (⊤ : ℕ∞) coneFactor ∧
      (∀ n : ℕ, IsBoundedContDiff n (geodesicVecField coneFactor)) ∧
      (∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        gaussCurv2D coneFactor (mk2 x y) = 0) ∧
      IsGeodesicallyConvexSquare (1 / 2) hM hK ∧
      HasUniformEscapeTime 1 coneT0 hM hK ∧ HasNonTrappingExit 1 hM hK ∧
      ∃ p : R3, |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
        xy2 (geodesicFlow2D hM hK t₁ p) = xy2 (geodesicFlow2D hM hK t₂ p) ∧
        (geodesicFlow2D hM hK t₂ p) 2 - (geodesicFlow2D hM hK t₁ p) 2 = 3 * π / 2 := by
  obtain ⟨M, K, hM, hK⟩ := coneFactor_vecField_bounds
  refine ⟨M, K, hM, hK, coneFactor_contDiff, coneFactor_vecField_boundedContDiff,
    fun x hx y hy => ?_, coneFactor_convex_square hM hK, coneFactor_uniform_escape hM hK,
    coneFactor_nonTrappingExit hM hK, mk3 1 0 (π / 2), by simp, by simp, -4, 4, by norm_num, ?_⟩
  · apply gaussCurv2D_coneFactor_eq_zero
    simp only [mk2_apply_0, mk2_apply_1]
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  · obtain ⟨h1, h2, h3, h4⟩ := coneFactor_selfCrossing hM hK
    exact ⟨h1.trans h2.symm, by rw [h3, h4]; ring⟩

/-- **Curved 3D anisotropic Calderón for a metric with a self-crossing geodesic.** For
`μ = coneFactor` (a smooth cone lens; a geodesic from `[-1, 1]²` crosses itself, see
`coneFactor_flow_hypotheses`), positive `C⁵` conductivities equal to `1` outside
`closedBall 0 R` (`2R < 1`) with equal weak `H¹(Q₁)` DtN maps agree on `Q₁`: every geometric
hypothesis of `dksu_curved_calderon_3D_nontrapping_selfcrossing` is discharged. -/
theorem dksu_curved_selfcross_witness_calderon_3D {R c_min C_max : ℝ} (hRL : 2 * R < 1)
    (hc_min : 0 < c_min)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 5 c₁) (hc₂ : ContDiff ℝ 5 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR coneFactor c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR coneFactor c₂))
    (hdtn : HasEqualWeakH1AnisoDtN zero_lt_one hc_min
      (fun i k => (contDiff_ctaAnisoMatR (n := 0)
        (contDiff_zero.mpr coneFactor_contDiff.continuous)
        (contDiff_zero.mpr hc₁.continuous) i k).continuous)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0)
        (contDiff_zero.mpr coneFactor_contDiff.continuous)
        (contDiff_zero.mpr hc₂.continuous) i k).continuous)
      hE₁ hE₂) :
    ∀ x ∈ boxSetND b3 1, c₁ x = c₂ x := by
  obtain ⟨M, K, hM, hK, hμ, hW, hcurv, hconv, hesc, hnt, -⟩ := coneFactor_flow_hypotheses
  exact dksu_curved_calderon_3D_nontrapping_selfcrossing zero_lt_one hRL hc_min
    (contDiff_infty.mp hμ 5)
    (fun x hx y hy => (hcurv x (by simpa using hx) y (by simpa using hy)).le) hM hK (hW 5)
    (by simpa using hconv) hesc hnt hc₁ hc₂ hc₁pos hc₂pos hsupp₁ hsupp₂ hE₁ hE₂ hdtn

lemma coneFactor_bounds (q : R2) : -(48 / 5) ≤ coneFactor q ∧ coneFactor q ≤ 9 / 40 :=
  ⟨coneMu_ge _, coneMu_le _⟩

/-- **The witness capstone is not vacuous.** A non-constant positive `C⁵` conductivity
`c = 1 + ½ b` (`b` a bump of radius `1/4`), equal to `1` outside `closedBall 0 (1/4)`, with
`ctaAnisoMatR coneFactor c` uniformly elliptic. -/
theorem dksu_curved_selfcross_witness_nonvacuous :
    ∃ c : R3 → ℝ, ContDiff ℝ 5 c ∧ (∀ x, 0 < c x) ∧
      tsupport (fun x => c x - 1) ⊆ Metric.closedBall (0 : R3) (1 / 4) ∧
      IsAnisoElliptic (Real.exp (-(96 / 5))) 3 (ctaAnisoMatR coneFactor c) ∧
      c 0 ≠ 1 := by
  let b : ContDiffBump (0 : R3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let c : R3 → ℝ := fun x => 1 + (1 / 2) * b x
  have hc_bd : ∀ x, 1 ≤ c x ∧ c x ≤ 3 / 2 := fun x => by
    have h0 := b.nonneg (x := x)
    have h1 := b.le_one (x := x)
    dsimp only [c]; constructor <;> linarith
  have hexp_hi : Real.exp (9 / 20) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (x := 9 / 20) (by norm_num) (by norm_num)
    have : (1 : ℝ) / (1 - 9 / 20) ≤ 2 := by norm_num
    linarith
  have hsmall : Real.exp (-(96 / 5)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  refine ⟨c, contDiff_const.add (contDiff_const.mul (b.contDiff)), fun x => by
    linarith [(hc_bd x).1], ?_, ?_, ?_⟩
  · have heq : (fun x => c x - 1) = fun x => (1 / 2 : ℝ) * b x := by
      funext x; simp only [c]; ring
    rw [heq]
    refine (tsupport_mul_subset_right (f := fun _ => (1 / 2 : ℝ)) (g := fun x => b x)).trans ?_
    rw [b.tsupport_eq]
  · intro x
    refine ⟨?_, fun v => ?_⟩
    · ext i k
      by_cases hik : i = k
      · subst hik; simp [Matrix.transpose_apply, ctaAnisoMatR_apply_eq]
      · simp [Matrix.transpose_apply, ctaAnisoMatR_apply_eq, hik, Ne.symm hik]
    · have hdot : dotProduct v ((ctaAnisoMatR coneFactor c x).mulVec v) =
          c x * Real.exp (2 * coneFactor (yz2 x)) * v 0 ^ 2 + c x * v 1 ^ 2 + c x * v 2 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ctaAnisoMatR]; ring
      have hsum : ∑ i : Fin 3, v i ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Fin.sum_univ_three _
      rw [hdot, hsum]
      obtain ⟨hμ_lo, hμ_hi⟩ := coneFactor_bounds (yz2 x)
      have he_lo : Real.exp (-(96 / 5)) ≤ Real.exp (2 * coneFactor (yz2 x)) :=
        Real.exp_le_exp.mpr (by linarith)
      have he_hi : Real.exp (2 * coneFactor (yz2 x)) ≤ 2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans hexp_hi
      obtain ⟨hc_lo, hc_hi⟩ := hc_bd x
      have hpos := Real.exp_pos (2 * coneFactor (yz2 x))
      have hce_lo : Real.exp (-(96 / 5)) ≤ c x * Real.exp (2 * coneFactor (yz2 x)) := by
        nlinarith
      have hce_hi : c x * Real.exp (2 * coneFactor (yz2 x)) ≤ 3 := by
        nlinarith
      constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · have : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp only [c, this]; norm_num

end MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D
