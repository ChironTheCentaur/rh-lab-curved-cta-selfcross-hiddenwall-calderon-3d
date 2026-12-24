/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# The hidden side wall over a hyperbolic transversal metric: no ray hypothesis

`CTAHiddenWallFlat3D` proves the hypothesis `LocalRayInjective` of Kenig–Salo Theorem 2.2 for a
flat transversal metric. This file proves it for a **curved** one: on `|y₀| < 27L/4`, which contains
the transversal square `[-L, L]²`, the metric is the hyperbolic metric

  `(8L - y₀)⁻² (dy₀² + dy₁²)`,  of Gaussian curvature `-1` (`gaussCurv2D_hypWallFactor`).

Away from the cube it is cut off (`μ = -log φ(y₀)`, `φ(t) = 8L - t ρ(t)` with a bump `ρ`) so that
the geodesic vector field is bounded with bounded derivatives, as the library flow requires.

## How the proof goes

* The metric depends on `y₀` only, so `sin θ / φ(y₀)` is constant along every geodesic (Clairaut).
  A geodesic that starts with `sin θ > 0` therefore has `y₁` increasing for all time, whatever the
  cut-off does to it: it exits both ways and never comes back.
* Near the cube, with `x = 8L - y₀`, the geodesics are the half-circles `x² + (y₁ - y_c)² = r²`,
  run at unit speed as `x = r / cosh t`, `y₁ = y_c + r tanh t`, `θ = π/2 - arctan (sinh t)`
  (`hypGeod`). They agree with the library flow on the window `|t + t₀| ≤ 2` by uniqueness
  of ODE solutions, and that window carries them out of `[-L, L]²` on both sides.
* The hidden wall is `x = 17L/2`. A half-circle with `r < 17L/2` never reaches it.
* Under `(x, y₁) ↦ (x² + y₁², y₁)` these half-circles become the straight lines
  `X = c + s y₁` with `s = 2 y_c`, `c = r² - y_c²`, and the hyperbolic arc length is
  `r dy₁ / x²`. So the ray integral of `h` is `r` times the line integral of
  `h / x²` (`lineDensity`).
* The family `c + s²/4 < (17L/2)²` of these lines is open and closed under lowering `c`. The moment
  recursion of the flat case (`line_step`) works for any such family, and the line of slope `2y₁`
  through a point recovers `h` there.

## Main results

* `localRayInjective_hyperbolic`: `LocalRayInjective` with `O` the whole plane, for the metric
  above.
* `hiddenWall_conductivity_eq_hyperbolic`: for that curved metric, equal hidden-face DtN data give
  `c₁ = c₂` on `{x₁ ≥ -L/2}`, with no ray-transform hypothesis.
* `gaussCurv2D_hypWallFactor`: the curvature is `-1` on `|y₀| < 27L/4`.

## Scope

This is one explicit curved family. A general smooth transversal metric stays conditional on
`LocalRayInjective`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D

open MeasureTheory Real Set Filter Topology Metric
open scoped NNReal
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D
open MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D

@[simp] private lemma e2_0_0 : e2 0 0 = 1 := by simp [e2]
@[simp] private lemma e2_1_0 : e2 1 0 = 0 := by simp [e2]

/-! ## The moment recursion for an open family of lines -/

/-- One step of the moment recursion for an open family `S` of lines `x = c + s t` that is closed
under lowering the intercept `c`, for an `H` that vanishes for `x < X₀`: differentiate the
integrals of `∫_{-∞}^x H` in the slope. -/
lemma line_step {a X0 : ℝ} (ha : 0 < a) {S : Set (ℝ × ℝ)} (hSo : IsOpen S)
    (hSd : ∀ c c' s : ℝ, (c, s) ∈ S → c' ≤ c → (c', s) ∈ S)
    {H : ℝ → ℝ → ℂ} (hH : Continuous fun w : ℝ × ℝ => H w.1 w.2)
    (h0 : ∀ x t, x < X0 → H x t = 0)
    (h : ∀ c s : ℝ, (c, s) ∈ S → ∫ t in (-a)..a, H (c + s * t) t = 0) :
    ∀ c s : ℝ, (c, s) ∈ S → ∫ t in (-a)..a, (t : ℂ) * H (c + s * t) t = 0 := by
  intro c s hcs
  set B : ℝ := (|s| + 1) * a with hB
  have hB0 : 0 < B := by positivity
  set X : ℝ := min c (X0 - B - 1) with hX
  have hXc : X ≤ c := min_le_left _ _
  have hXB : X + B < X0 := by have := min_le_right c (X0 - B - 1); linarith
  set G : ℝ → ℝ → ℂ := fun σ t => ∫ u in X..(c + σ * t), H u t with hG
  have hHt : ∀ t, Continuous fun u => H u t := fun t => hH.comp (Continuous.prodMk_left t)
  have hσt : ∀ σ t, |σ| < |s| + 1 → |t| ≤ a → |σ * t| ≤ B := fun σ t hσ ht => by
    rw [abs_mul, hB]
    exact mul_le_mul hσ.le ht (abs_nonneg _) (by positivity)
  -- the integrals of the primitive vanish
  have hφ : ∀ σ : ℝ, |σ| < |s| + 1 → (c, σ) ∈ S → ∫ t in (-a)..a, G σ t = 0 := by
    intro σ hσ hσS
    have e1 : ∀ t ∈ uIcc (-a) a, G σ t = ∫ w in X..c, H (w + σ * t) t := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have hst := hσt σ t hσ (abs_le.mpr ht)
      simp only [hG]
      have hsub := intervalIntegral.integral_comp_add_right (fun u => H u t) (σ * t)
        (a := X - σ * t) (b := c)
      rw [show X - σ * t + σ * t = X by ring] at hsub
      rw [← hsub]
      have hz : ∫ w in (X - σ * t)..X, H (w + σ * t) t = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun w hw => ?_).trans
          (by simp)
        refine h0 _ t ?_
        have h1 := hw.2
        have h3 : w + σ * t ≤ X + B := by
          rcases le_total 0 (σ * t) with hp | hn
          · rw [max_eq_right (by linarith)] at h1; linarith [(abs_le.mp hst).2]
          · rw [max_eq_left (by linarith)] at h1; linarith
        linarith
      have hc1 : Continuous fun w => H (w + σ * t) t :=
        (hHt t).comp (continuous_id.add continuous_const)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hc1.intervalIntegrable (μ := volume) (X - σ * t) X)
        (hc1.intervalIntegrable (μ := volume) X c)
      rw [← hadd, hz, zero_add]
    rw [intervalIntegral.integral_congr e1, intervalIntegral_intervalIntegral_swap]
    · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun w hw => ?_).trans
        (by simp)
      rw [uIcc_of_le hXc] at hw
      exact h w σ (hSd c w σ hσS hw.2)
    · have hc2 : Continuous (Function.uncurry fun t w => H (w + σ * t) t) :=
        hH.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 + σ * p.1, p.1))
      exact (hc2.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hGc : ∀ σ : ℝ, Continuous (G σ) := fun σ => by
    have hsw : Continuous (Function.uncurry fun t u => H u t) := hH.comp continuous_swap
    have h1 : G σ = fun t => (∫ u in (0 : ℝ)..(c + σ * t), H u t) - ∫ u in (0 : ℝ)..X, H u t :=
      funext fun t => (intervalIntegral.integral_interval_sub_left
        ((hHt t).intervalIntegrable _ _) ((hHt t).intervalIntegrable _ _)).symm
    rw [h1]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hsw
      (by fun_prop)).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hsw
        continuous_const)
  -- a bound for `H`
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := c - B) (b := c + B)).prod
    (isCompact_Icc (a := -a) (b := a))).exists_bound_of_continuousOn hH.continuousOn
  set U : Set ℝ := {σ | |σ| < |s| + 1} ∩ {σ | (c, σ) ∈ S} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_abs continuous_const).inter
    (hSo.preimage (Continuous.prodMk_right c))
  have hsU : s ∈ U := ⟨by simp, hcs⟩
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (𝕜 := ℝ) (F := G) (F' := fun σ t => (t : ℂ) * H (c + σ * t) t) (x₀ := s) (a := -a) (b := a)
    (s := U) (bound := fun _ => a * C)
    (hUo.mem_nhds hsU)
    (Eventually.of_forall fun σ => ?_) ?_ ?_ (Eventually.of_forall fun t ht σ hσ => ?_)
    intervalIntegrable_const (Eventually.of_forall fun t _ σ _ => ?_)).2
  · have hev : (fun σ => ∫ t in (-a)..a, G σ t) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [hUo.mem_nhds hsU] with σ hσ using hφ σ hσ.1 hσ.2
    exact (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℂ))
  · exact (hGc σ).aestronglyMeasurable
  · exact (hGc s).intervalIntegrable _ _
  · exact Continuous.aestronglyMeasurable (Complex.continuous_ofReal.mul
      (hH.comp (by fun_prop : Continuous fun t : ℝ => (c + s * t, t))))
  · rw [uIoc_of_le (by linarith)] at ht
    have hta : |t| ≤ a := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hst := hσt σ t hσ.1 hta
    have h1 := hC (c + σ * t, t) ⟨⟨by linarith [(abs_le.mp hst).1],
      by linarith [(abs_le.mp hst).2]⟩, ⟨ht.1.le, ht.2⟩⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hta h1 (norm_nonneg _) ha.le
  · have h1 : HasDerivAt (fun σ : ℝ => c + σ * t) t σ := by
      simpa using ((hasDerivAt_id σ).mul_const t).const_add c
    have h2 := intervalIntegral.integral_hasDerivAt_right
      ((hHt t).intervalIntegrable (μ := volume) X (c + σ * t))
      ((hHt t).stronglyMeasurableAtFilter _ _) (hHt t).continuousAt
    have h3 := h2.scomp σ h1
    refine h3.congr_deriv ?_
    rw [Complex.real_smul]

/-- All moments along the lines of the family vanish. -/
lemma line_moments {a X0 : ℝ} (ha : 0 < a) {S : Set (ℝ × ℝ)} (hSo : IsOpen S)
    (hSd : ∀ c c' s : ℝ, (c, s) ∈ S → c' ≤ c → (c', s) ∈ S)
    {H : ℝ → ℝ → ℂ} (hH : Continuous fun w : ℝ × ℝ => H w.1 w.2)
    (h0 : ∀ x t, x < X0 → H x t = 0)
    (h : ∀ c s : ℝ, (c, s) ∈ S → ∫ t in (-a)..a, H (c + s * t) t = 0) (k : ℕ) :
    ∀ c s : ℝ, (c, s) ∈ S → ∫ t in (-a)..a, (t : ℂ) ^ k * H (c + s * t) t = 0 := by
  induction k with
  | zero =>
    intro c s hcs
    simp only [pow_zero, one_mul]
    exact h c s hcs
  | succ k ih =>
    have h1 := line_step (X0 := X0) ha hSo hSd (H := fun x t => (t : ℂ) ^ k * H x t)
      (((Complex.continuous_ofReal.comp continuous_snd).pow k).mul hH)
      (fun x t hx => by simp only [h0 x t hx, mul_zero]) ih
    intro c s hcs
    rw [← h1 c s hcs]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring

/-- A continuous function that vanishes for `|u| > a` vanishes for `|u| ≥ a`. -/
lemma zero_of_zero_beyond {F : ℝ → ℂ} (hF : Continuous F) {a : ℝ}
    (h : ∀ u, a < |u| → F u = 0) (u : ℝ) (hu : a ≤ |u|) : F u = 0 := by
  rcases hu.lt_or_eq with hu | hu
  · exact h u hu
  set d : ℝ := if 0 ≤ u then 1 else -1 with hd
  have hlim : Tendsto (fun n : ℕ => u + d * (1 / ((n : ℝ) + 1))) atTop (𝓝 u) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d).const_add u
  have hz : ∀ n : ℕ, F (u + d * (1 / ((n : ℝ) + 1))) = 0 := fun n => by
    refine h _ ?_
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rw [hd]
    split_ifs with hu0
    · rw [abs_of_nonneg (by positivity), hu, abs_of_nonneg hu0]; linarith
    · push Not at hu0
      rw [abs_of_neg (by linarith), hu, abs_of_neg hu0]; linarith
  have h2 := (hF.tendsto u).comp hlim
  exact tendsto_nhds_unique h2 (by simp only [Function.comp_def, hz]; exact tendsto_const_nhds)

/-! ## The metric -/

/-- The bump `ρ`: `ρ = 1` on `[-27L/4, 27L/4]`, `ρ = 0` off `(-7L, 7L)`. -/
noncomputable def wallBump {L : ℝ} (hL : 0 < L) : ContDiffBump (0 : ℝ) :=
  ⟨27 * L / 4, 7 * L, by positivity, by linarith⟩

/-- `ψ(t) = t ρ(t)`: the identity near the cube, compactly supported. -/
noncomputable def wallShift {L : ℝ} (hL : 0 < L) (t : ℝ) : ℝ := t * wallBump hL t

/-- `φ(t) = 8L - ψ(t)`: equal to `8L - t` near the cube, and `≥ L` everywhere. -/
noncomputable def wallHeight {L : ℝ} (hL : 0 < L) (t : ℝ) : ℝ := 8 * L - wallShift hL t

/-- **The conformal factor** `μ(y) = -log φ(y₀)`. On `|y₀| < 27L/4` the metric
`e^{2μ} (dy₀² + dy₁²)` is the hyperbolic metric `(8L - y₀)⁻² (dy₀² + dy₁²)`. -/
noncomputable def hypWallFactor {L : ℝ} (hL : 0 < L) (y : R2) : ℝ := -Real.log (wallHeight hL (y 0))

lemma contDiff_wallShift {L : ℝ} (hL : 0 < L) : ContDiff ℝ (⊤ : ℕ∞) (wallShift hL) :=
  contDiff_id.mul (wallBump hL).contDiff

lemma wallShift_eventuallyEq {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : |t| < 27 * L / 4) :
    wallShift hL =ᶠ[𝓝 t] id := by
  have h1 : (wallBump hL : ℝ → ℝ) =ᶠ[𝓝 t] 1 := (wallBump hL).eventuallyEq_one_of_mem_ball
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; exact ht)
  filter_upwards [h1] with u hu
  simp [wallShift, hu]

lemma wallShift_eq {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : |t| < 27 * L / 4) : wallShift hL t = t :=
  (wallShift_eventuallyEq hL ht).self_of_nhds

lemma deriv_wallShift_eq {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : |t| < 27 * L / 4) :
    deriv (wallShift hL) t = 1 := by
  rw [(wallShift_eventuallyEq hL ht).deriv_eq, deriv_id]

lemma wallShift_eq_zero {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 7 * L ≤ |t|) : wallShift hL t = 0 := by
  have : (wallBump hL) t = 0 := (wallBump hL).zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs]; exact ht)
  simp [wallShift, this]

lemma abs_wallShift_le {L : ℝ} (hL : 0 < L) (t : ℝ) : |wallShift hL t| ≤ 7 * L := by
  rcases lt_or_ge |t| (7 * L) with ht | ht
  · rw [wallShift, abs_mul, abs_of_nonneg ((wallBump hL).nonneg' t)]
    have := (wallBump hL).le_one (x := t)
    nlinarith [abs_nonneg t]
  · rw [wallShift_eq_zero hL ht, abs_zero]; positivity

lemma wallHeight_ge {L : ℝ} (hL : 0 < L) (t : ℝ) : L ≤ wallHeight hL t := by
  have := abs_wallShift_le hL t
  rw [wallHeight]; linarith [le_abs_self (wallShift hL t)]

lemma wallHeight_pos {L : ℝ} (hL : 0 < L) (t : ℝ) : 0 < wallHeight hL t :=
  hL.trans_le (wallHeight_ge hL t)

lemma wallHeight_eq {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : |t| < 27 * L / 4) :
    wallHeight hL t = 8 * L - t := by
  rw [wallHeight, wallShift_eq hL ht]

lemma hasDerivAt_wallShift {L : ℝ} (hL : 0 < L) (t : ℝ) :
    HasDerivAt (wallShift hL) (deriv (wallShift hL) t) t :=
  ((contDiff_wallShift hL).differentiable (by simp) t).hasDerivAt

lemma hasDerivAt_wallHeight {L : ℝ} (hL : 0 < L) (t : ℝ) :
    HasDerivAt (wallHeight hL) (-deriv (wallShift hL) t) t :=
  (hasDerivAt_wallShift hL t).const_sub (8 * L)

lemma contDiff_deriv_wallShift {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv (wallShift hL)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_wallShift hL)).2

lemma deriv_wallShift_eq_zero {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 8 * L ≤ |t|) :
    deriv (wallShift hL) t = 0 := by
  have hev : wallShift hL =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
      (show 7 * L < |t| by linarith)] with u hu using wallShift_eq_zero hL (le_of_lt hu)
  rw [hev.deriv_eq, deriv_const]

lemma contDiff_hypWallFactor {L : ℝ} (hL : 0 < L) : ContDiff ℝ (⊤ : ℕ∞) (hypWallFactor hL) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (wallHeight hL) := contDiff_const.sub (contDiff_wallShift hL)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun y : R2 => wallHeight hL (y 0) :=
    h1.comp (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  exact (h2.log fun y => (wallHeight_pos hL _).ne').neg

lemma hasFDerivAt_hypWallFactor {L : ℝ} (hL : 0 < L) (q : R2) :
    HasFDerivAt (hypWallFactor hL)
      ((deriv (wallShift hL) (q 0) / wallHeight hL (q 0)) •
        (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ)) q := by
  have h1 : HasDerivAt (fun t => -Real.log (wallHeight hL t))
      (deriv (wallShift hL) (q 0) / wallHeight hL (q 0)) (q 0) := by
    have := ((hasDerivAt_wallHeight hL (q 0)).log (wallHeight_pos hL (q 0)).ne').neg
    convert this using 1
    ring
  have h2 := HasDerivAt.comp_hasFDerivAt q h1
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  exact h2

lemma d2_hypWallFactor_0 {L : ℝ} (hL : 0 < L) (q : R2) :
    d2 0 (hypWallFactor hL) q = deriv (wallShift hL) (q 0) / wallHeight hL (q 0) := by
  simp [d2, (hasFDerivAt_hypWallFactor hL q).fderiv]

lemma d2_hypWallFactor_1 {L : ℝ} (hL : 0 < L) (q : R2) : d2 1 (hypWallFactor hL) q = 0 := by
  simp [d2, (hasFDerivAt_hypWallFactor hL q).fderiv]

/-- The geodesic vector field of the metric, in closed form. -/
lemma geodesicVecField_hyp {L : ℝ} (hL : 0 < L) (p : R3) :
    geodesicVecField (hypWallFactor hL) p =
      mk3 (wallHeight hL (p 0) * Real.cos (p 2)) (wallHeight hL (p 0) * Real.sin (p 2))
        (-deriv (wallShift hL) (p 0) * Real.sin (p 2)) := by
  have he : Real.exp (-hypWallFactor hL (xy2 p)) = wallHeight hL (p 0) := by
    rw [hypWallFactor, neg_neg, xy2_apply_0, Real.exp_log (wallHeight_pos hL _)]
  have hp := (wallHeight_pos hL (p 0)).ne'
  unfold geodesicVecField
  rw [he, d2_hypWallFactor_0, d2_hypWallFactor_1, xy2_apply_0]
  congr 1
  field_simp
  ring

/-! ## Bounded derivatives -/

private lemma isBoundedContDiff_add' {n : ℕ} {f g : R3 → ℝ}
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

private lemma isBoundedContDiff_const_mul' {n : ℕ} (c : ℝ) {f : R3 → ℝ}
    (hf : IsBoundedContDiff n f) : IsBoundedContDiff n (fun p => c * f p) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  refine ⟨|c| * max Cf 0, fun p => ?_⟩
  have h : (fun q => c * f q) = c • f := funext fun q => by simp [smul_eq_mul]
  rw [h, iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by exact_mod_cast hk)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hCf p).trans (le_max_left _ _)) (abs_nonneg _)

private lemma isBoundedContDiff_mul' {n : ℕ} {f g : R3 → ℝ}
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

/-- A smooth `2π`-periodic function on `ℝ` has bounded derivatives of every order. -/
lemma isBoundedContDiff_of_periodic {g : ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg : Function.Periodic g (2 * π)) (n : ℕ) : IsBoundedContDiff n g := by
  refine ⟨hcd.of_le (by simp), fun k _ => ?_⟩
  have hper : Function.Periodic (iteratedFDeriv ℝ k g) (2 * π) := fun θ => by
    have hcomp : (fun τ => g (τ + 2 * π)) = g := funext fun τ => hg τ
    have htr := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) k (2 * π) θ
    rw [hcomp] at htr
    exact htr.symm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    (hcd.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  refine ⟨C, fun θ => ?_⟩
  obtain ⟨θ₀, hθ₀, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  rw [he]
  exact hC θ₀ (Ico_subset_Icc_self hθ₀)

private lemma isBoundedContDiff_comp_coord {n : ℕ} {g : ℝ → ℝ} (hg : IsBoundedContDiff n g)
    (i : Fin 3) : IsBoundedContDiff n (fun p : R3 => g (p i)) :=
  isBoundedContDiff_comp_clm_right (EuclideanSpace.proj i : R3 →L[ℝ] ℝ) hg

/-- A field `p ↦ (f p, g p, k p)` with bounded derivatives in each component. -/
lemma isBoundedContDiff_mk3 {n : ℕ} {f g k : R3 → ℝ} (hf : IsBoundedContDiff n f)
    (hg : IsBoundedContDiff n g) (hk : IsBoundedContDiff n k) :
    IsBoundedContDiff n (fun p => mk3 (f p) (g p) (k p)) := by
  let smB : Fin 3 → ℝ →L[ℝ] R3 := fun i => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b3 i)
  let g0 : R3 → R3 := (smB 0) ∘ f
  let g1 : R3 → R3 := (smB 1) ∘ g
  let g2 : R3 → R3 := (smB 2) ∘ k
  have hsplit : (fun p => mk3 (f p) (g p) (k p)) = (g0 + g1) + g2 := by
    funext p; ext j
    fin_cases j <;> simp [mk3, g0, g1, g2, smB, ContinuousLinearMap.smulRight_apply, b3]
  rw [hsplit]
  have hcd0 : ContDiff ℝ (n : ℕ) g0 := (smB 0).contDiff.comp hf.1
  have hcd1 : ContDiff ℝ (n : ℕ) g1 := (smB 1).contDiff.comp hg.1
  have hcd2 : ContDiff ℝ (n : ℕ) g2 := (smB 2).contDiff.comp hk.1
  have hcd01 : ContDiff ℝ (n : ℕ) (g0 + g1) := hcd0.add hcd1
  refine ⟨hcd01.add hcd2, fun j hj => ?_⟩
  obtain ⟨C0, hC0⟩ := hf.2 j hj
  obtain ⟨C1, hC1⟩ := hg.2 j hj
  obtain ⟨C2, hC2⟩ := hk.2 j hj
  refine ⟨‖smB 0‖ * max C0 0 + ‖smB 1‖ * max C1 0 + ‖smB 2‖ * max C2 0, fun p => ?_⟩
  rw [iteratedFDeriv_add_apply (hcd01.of_le (by exact_mod_cast hj)).contDiffAt
      (hcd2.of_le (by exact_mod_cast hj)).contDiffAt,
    iteratedFDeriv_add_apply (hcd0.of_le (by exact_mod_cast hj)).contDiffAt
      (hcd1.of_le (by exact_mod_cast hj)).contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact ((smB 0).norm_iteratedFDeriv_comp_left
      ((hf.1.of_le (by exact_mod_cast hj)).contDiffAt (x := p)) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((hC0 p).trans (le_max_left _ _)) (norm_nonneg _))
  · exact ((smB 1).norm_iteratedFDeriv_comp_left
      ((hg.1.of_le (by exact_mod_cast hj)).contDiffAt (x := p)) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((hC1 p).trans (le_max_left _ _)) (norm_nonneg _))
  · exact ((smB 2).norm_iteratedFDeriv_comp_left
      ((hk.1.of_le (by exact_mod_cast hj)).contDiffAt (x := p)) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((hC2 p).trans (le_max_left _ _)) (norm_nonneg _))

/-- The geodesic vector field of the metric has bounded derivatives of every order. -/
theorem isBoundedContDiff_hyp {L : ℝ} (hL : 0 < L) (n : ℕ) :
    IsBoundedContDiff n (geodesicVecField (hypWallFactor hL)) := by
  have hψ : IsBoundedContDiff n (wallShift hL) :=
    isBoundedContDiff_of_compact_support (contDiff_wallShift hL) (R := 7 * L)
      (fun x hx => wallShift_eq_zero hL (by rwa [Real.norm_eq_abs] at hx)) n
  have hψ' : IsBoundedContDiff n (deriv (wallShift hL)) :=
    isBoundedContDiff_of_compact_support (contDiff_deriv_wallShift hL) (R := 8 * L)
      (fun x hx => deriv_wallShift_eq_zero hL (by rwa [Real.norm_eq_abs] at hx)) n
  have hc := isBoundedContDiff_comp_coord
    (isBoundedContDiff_of_periodic Real.contDiff_cos Real.cos_periodic n) 2
  have hs := isBoundedContDiff_comp_coord
    (isBoundedContDiff_of_periodic Real.contDiff_sin Real.sin_periodic n) 2
  have hψ0 := isBoundedContDiff_comp_coord hψ 0
  have hψ'0 := isBoundedContDiff_comp_coord hψ' 0
  have h0 := isBoundedContDiff_add' (isBoundedContDiff_const_mul' (8 * L) hc)
    (isBoundedContDiff_const_mul' (-1) (isBoundedContDiff_mul' hψ0 hc))
  have h1 := isBoundedContDiff_add' (isBoundedContDiff_const_mul' (8 * L) hs)
    (isBoundedContDiff_const_mul' (-1) (isBoundedContDiff_mul' hψ0 hs))
  have h2 := isBoundedContDiff_const_mul' (-1) (isBoundedContDiff_mul' hψ'0 hs)
  have heq : geodesicVecField (hypWallFactor hL) = fun p => mk3
      (8 * L * Real.cos (p 2) + -1 * (wallShift hL (p 0) * Real.cos (p 2)))
      (8 * L * Real.sin (p 2) + -1 * (wallShift hL (p 0) * Real.sin (p 2)))
      (-1 * (deriv (wallShift hL) (p 0) * Real.sin (p 2))) := by
    funext p
    rw [geodesicVecField_hyp, wallHeight]
    congr 1 <;> ring
  rw [heq]
  exact isBoundedContDiff_mk3 h0 h1 h2

/-! ## Clairaut: `y₁` increases along every geodesic that starts with `sin θ > 0` -/

section Flow

variable {L : ℝ} (hL : 0 < L) {M K : ℝ≥0}
  (hM : ∀ p, ‖geodesicVecField (hypWallFactor hL) p‖ ≤ M)
  (hK : LipschitzWith K (geodesicVecField (hypWallFactor hL)))

include hL in
lemma hasDerivAt_flow_coord (p : R3) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => geodesicFlow2D hM hK s p i)
      (geodesicVecField (hypWallFactor hL) (geodesicFlow2D hM hK t p) i) t := by
  have hd := odeGlobalFlow_hasDerivAt hM hK p t
  exact (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd

/-- **Clairaut's integral** for the metric: `sin θ / φ(y₀)` is constant along the flow. -/
lemma flow_clairaut (p : R3) (t : ℝ) :
    Real.sin (geodesicFlow2D hM hK t p 2) / wallHeight hL (geodesicFlow2D hM hK t p 0) =
      Real.sin (p 2) / wallHeight hL (p 0) := by
  set Q : ℝ → ℝ := fun s =>
    Real.sin (geodesicFlow2D hM hK s p 2) / wallHeight hL (geodesicFlow2D hM hK s p 0) with hQ
  have hd : ∀ s, HasDerivAt Q 0 s := fun s => by
    have h0 := hasDerivAt_flow_coord hL hM hK p 0 s
    have h2 := hasDerivAt_flow_coord hL hM hK p 2 s
    rw [geodesicVecField_hyp] at h0 h2
    simp only [mk3_apply_0, mk3_apply_2] at h0 h2
    have hφ := (hasDerivAt_wallHeight hL (geodesicFlow2D hM hK s p 0)).comp s h0
    have hsn := (Real.hasDerivAt_sin (geodesicFlow2D hM hK s p 2)).comp s h2
    have := hsn.div hφ (wallHeight_pos hL _).ne'
    refine this.congr_deriv ?_
    simp only [Function.comp_def]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [hQ, geodesicFlow2D, odeGlobalFlow_zero] using hc

/-- Along a geodesic that starts with `sin θ > 0`, `y₁` is increasing for all time. -/
lemma flow_y1_monotone (p : R3) (hp : 0 < Real.sin (p 2)) :
    Monotone fun t => geodesicFlow2D hM hK t p 1 := by
  have hpos : ∀ t, 0 < Real.sin (geodesicFlow2D hM hK t p 2) := fun t => by
    have h := flow_clairaut hL hM hK p t
    have h1 : 0 < Real.sin (p 2) / wallHeight hL (p 0) := div_pos hp (wallHeight_pos hL _)
    rw [← h] at h1
    exact (div_pos_iff_of_pos_right (wallHeight_pos hL _)).mp h1
  have hd : ∀ t, HasDerivAt (fun s => geodesicFlow2D hM hK s p 1)
      (wallHeight hL (geodesicFlow2D hM hK t p 0) * Real.sin (geodesicFlow2D hM hK t p 2)) t :=
    fun t => by simpa [geodesicVecField_hyp] using hasDerivAt_flow_coord hL hM hK p 1 t
  exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
    rw [(hd t).deriv]; exact (mul_pos (wallHeight_pos hL _) (hpos t)).le

end Flow

/-! ## The explicit geodesics near the cube -/

/-- The half-circle `x² + (y₁ - y_c)² = r²` (`x = 8L - y₀`) at unit hyperbolic speed, time shifted
by `t₀`. -/
noncomputable def hypGeod (L r yc t0 : ℝ) (t : ℝ) : R3 :=
  mk3 (8 * L - r / Real.cosh (t + t0)) (yc + r * (Real.sinh (t + t0) / Real.cosh (t + t0)))
    (π / 2 - Real.arctan (Real.sinh (t + t0)))

lemma cosh_two_lt : Real.cosh 2 < 5 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rw [Real.cosh_eq]
  nlinarith [Real.exp_pos 1]

lemma tanh_two_gt : 11 * Real.cosh 2 < 15 * Real.sinh 2 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  have h4 : 7 < Real.exp 2 := by rw [h2]; nlinarith
  rw [Real.cosh_eq, Real.sinh_eq]
  nlinarith [mul_pos (Real.exp_pos (-2)) (sub_pos.mpr h4)]

lemma sqrt_one_add_sinh_sq (s : ℝ) : √(1 + Real.sinh s ^ 2) = Real.cosh s := by
  rw [show 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 by
    linear_combination -(Real.cosh_sq_sub_sinh_sq s), Real.sqrt_sq (Real.cosh_pos s).le]

lemma hasDerivAt_tanh_shift (t0 t : ℝ) :
    HasDerivAt (fun t => Real.sinh (t + t0) / Real.cosh (t + t0))
      (1 / Real.cosh (t + t0) ^ 2) t := by
  have hs := (Real.hasDerivAt_sinh (t + t0)).comp_add_const t t0
  have hc := (Real.hasDerivAt_cosh (t + t0)).comp_add_const t t0
  have h := hs.div hc (Real.cosh_pos _).ne'
  convert h using 1
  have := Real.cosh_sq_sub_sinh_sq (t + t0)
  rw [show Real.cosh (t + t0) * Real.cosh (t + t0) - Real.sinh (t + t0) * Real.sinh (t + t0) = 1
    by linear_combination this]

lemma hasDerivAt_sech_shift (t0 t : ℝ) :
    HasDerivAt (fun t => 1 / Real.cosh (t + t0))
      (-(Real.sinh (t + t0) / Real.cosh (t + t0) ^ 2)) t := by
  have hc := (Real.hasDerivAt_cosh (t + t0)).comp_add_const t t0
  have h := (hasDerivAt_const t (1 : ℝ)).div hc (Real.cosh_pos _).ne'
  convert h using 1
  ring

lemma hasDerivAt_arctan_sinh_shift (t0 t : ℝ) :
    HasDerivAt (fun t => Real.arctan (Real.sinh (t + t0))) (1 / Real.cosh (t + t0)) t := by
  have hs := (Real.hasDerivAt_sinh (t + t0)).comp_add_const t t0
  have h := hs.arctan
  convert h using 1
  have hc := Real.cosh_pos (t + t0)
  rw [show 1 + Real.sinh (t + t0) ^ 2 = Real.cosh (t + t0) ^ 2 by
    linear_combination -(Real.cosh_sq_sub_sinh_sq (t + t0))]
  field_simp

lemma hypGeod_eq_sum (L r yc t0 : ℝ) : hypGeod L r yc t0 = fun t =>
    (8 * L - r * (1 / Real.cosh (t + t0))) • b3 0 +
    (yc + r * (Real.sinh (t + t0) / Real.cosh (t + t0))) • b3 1 +
    (π / 2 - Real.arctan (Real.sinh (t + t0))) • b3 2 := by
  funext s; ext j; fin_cases j <;> simp [hypGeod, mk3, b3, div_eq_mul_inv]

/-- Near the cube the explicit half-circles solve the geodesic equation. -/
lemma hasDerivAt_hypGeod {L : ℝ} (hL : 0 < L) {r yc t0 t : ℝ} (hr1 : 15 * L / 2 ≤ r)
    (hr2 : r < 17 * L / 2) (ht : |t + t0| ≤ 2) :
    HasDerivAt (hypGeod L r yc t0)
      (geodesicVecField (hypWallFactor hL) (hypGeod L r yc t0 t)) t := by
  have hch := Real.cosh_pos (t + t0)
  have hcu : Real.cosh (t + t0) ≤ Real.cosh 2 :=
    Real.cosh_le_cosh.mpr (by rw [abs_two]; exact ht)
  have hc1 : 1 ≤ Real.cosh (t + t0) := Real.one_le_cosh _
  have hc5 := cosh_two_lt
  -- the curve stays where the metric is hyperbolic
  have hreg : |8 * L - r / Real.cosh (t + t0)| < 27 * L / 4 := by
    have hle : r / Real.cosh (t + t0) ≤ r := div_le_self (by linarith) hc1
    have hge : 3 * L / 2 < r / Real.cosh (t + t0) := by
      rw [lt_div_iff₀ hch]; nlinarith
    rw [abs_lt]; constructor <;> linarith
  have hW : geodesicVecField (hypWallFactor hL) (hypGeod L r yc t0 t) =
      mk3 (r * (Real.sinh (t + t0) / Real.cosh (t + t0) ^ 2)) (r * (1 / Real.cosh (t + t0) ^ 2))
        (-(1 / Real.cosh (t + t0))) := by
    rw [geodesicVecField_hyp]
    simp only [hypGeod, mk3_apply_0, mk3_apply_2]
    rw [wallHeight_eq hL hreg, deriv_wallShift_eq hL hreg, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan, sqrt_one_add_sinh_sq]
    congr 1 <;> field_simp <;> ring
  have hd0 := ((hasDerivAt_sech_shift t0 t).const_mul r).const_sub (8 * L)
  have hd1 := ((hasDerivAt_tanh_shift t0 t).const_mul r).const_add yc
  have hd2 := (hasDerivAt_arctan_sinh_shift t0 t).const_sub (π / 2)
  rw [hW, hypGeod_eq_sum]
  convert ((hd0.smul_const (b3 0)).add (hd1.smul_const (b3 1))).add (hd2.smul_const (b3 2))
    using 1
  ext j; fin_cases j <;> simp [mk3, b3]

lemma continuous_hypGeod (L r yc t0 : ℝ) : Continuous (hypGeod L r yc t0) := by
  rw [hypGeod_eq_sum]
  have hc : Continuous fun t : ℝ => Real.cosh (t + t0) := by fun_prop
  have hne : ∀ t : ℝ, Real.cosh (t + t0) ≠ 0 := fun t => (Real.cosh_pos _).ne'
  refine ((((continuous_const.sub (continuous_const.mul (continuous_const.div hc hne))).smul
    continuous_const).add
    ((continuous_const.add (continuous_const.mul ((by fun_prop : Continuous fun t : ℝ =>
      Real.sinh (t + t0)).div hc hne))).smul continuous_const)).add
    ((continuous_const.sub (Real.continuous_arctan.comp (by fun_prop))).smul continuous_const))

/-- **The flow is the half-circle** on the window `|t + t₀| ≤ 2`. -/
lemma flow_eq_hypGeod {L : ℝ} (hL : 0 < L) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (hypWallFactor hL) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (hypWallFactor hL))) {r yc t0 : ℝ}
    (hr1 : 15 * L / 2 ≤ r) (hr2 : r < 17 * L / 2) (ht0 : |t0| < 2) :
    ∀ t ∈ Icc (-2 - t0) (2 - t0),
      geodesicFlow2D hM hK t (hypGeod L r yc t0 0) = hypGeod L r yc t0 t := by
  have hwin : ∀ t ∈ Icc (-2 - t0) (2 - t0), |t + t0| ≤ 2 := fun t ht =>
    abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hflow : ∀ t, HasDerivAt (fun s => geodesicFlow2D hM hK s (hypGeod L r yc t0 0))
      (geodesicVecField (hypWallFactor hL) (geodesicFlow2D hM hK t (hypGeod L r yc t0 0))) t :=
    fun t => odeGlobalFlow_hasDerivAt hM hK _ t
  have h := ODE_solution_unique_of_mem_Icc (v := fun _ => geodesicVecField (hypWallFactor hL))
    (s := fun _ => univ) (K := K) (t₀ := 0)
    (f := fun s => geodesicFlow2D hM hK s (hypGeod L r yc t0 0)) (g := hypGeod L r yc t0)
    (a := -2 - t0) (b := 2 - t0)
    (fun _ _ => hK.lipschitzOnWith)
    ⟨by linarith [(abs_lt.mp ht0).1], by linarith [(abs_lt.mp ht0).2]⟩
    (HasDerivAt.continuousOn fun t _ => hflow t) (fun t _ => hflow t) (fun _ _ => mem_univ _)
    (continuous_hypGeod L r yc t0).continuousOn
    (fun t ht => hasDerivAt_hypGeod hL hr1 hr2 (hwin t (Ioo_subset_Icc_self ht)))
    (fun _ _ => mem_univ _)
    (by simp [geodesicFlow2D, odeGlobalFlow_zero])
  exact fun t ht => h ht

/-! ## The line density -/

/-- `h / x²` in the coordinates `(X, u) = (x² + y₁², y₁)`, `x = 8L - y₀`, extended by `0`. -/
noncomputable def lineDensity (L : ℝ) (h : R2 → ℂ) (X u : ℝ) : ℂ :=
  if 0 < X - u ^ 2 then h (mk2 (8 * L - √(X - u ^ 2)) u) / ((X - u ^ 2 : ℝ) : ℂ) else 0

lemma lineDensity_eq_zero_of_lt {L : ℝ} (hL : 0 < L) {h : R2 → ℂ}
    (hsq : ∀ y, -L / 2 < y 0 → y ∉ sq L → h y = 0) {X u : ℝ}
    (hX : X - u ^ 2 < (15 * L / 2) ^ 2) : lineDensity L h X u = 0 := by
  unfold lineDensity
  split_ifs with hp
  · have hs : √(X - u ^ 2) < 15 * L / 2 := by
      rw [Real.sqrt_lt' (by positivity)]; exact hX
    have hy : h (mk2 (8 * L - √(X - u ^ 2)) u) = 0 := by
      refine hsq _ (by simp only [mk2_apply_0]; linarith [Real.sqrt_nonneg (X - u ^ 2)])
        fun hm => ?_
      have := (abs_le.mp hm.1).2
      simp only [mk2_apply_0] at this
      linarith
    rw [hy, zero_div]
  · rfl

lemma lineDensity_eq_zero_of_far {L : ℝ} (hL : 0 < L) {h : R2 → ℂ}
    (hsq : ∀ y, -L / 2 < y 0 → y ∉ sq L → h y = 0) {X u : ℝ}
    (hX : X - u ^ 2 < (17 * L / 2) ^ 2) (hu : L / 2 < |u|) : lineDensity L h X u = 0 := by
  unfold lineDensity
  split_ifs with hp
  · have hs : √(X - u ^ 2) < 17 * L / 2 := by
      rw [Real.sqrt_lt' (by positivity)]; exact hX
    have hy : h (mk2 (8 * L - √(X - u ^ 2)) u) = 0 := by
      refine hsq _ (by simp only [mk2_apply_0]; linarith) fun hm => ?_
      have := hm.2
      simp only [mk2_apply_1] at this
      linarith
    rw [hy, zero_div]
  · rfl

lemma continuous_lineDensity {L : ℝ} (hL : 0 < L) {h : R2 → ℂ} (hh : Continuous h)
    (hsq : ∀ y, -L / 2 < y 0 → y ∉ sq L → h y = 0) :
    Continuous fun w : ℝ × ℝ => lineDensity L h w.1 w.2 := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  have hq : Continuous fun w : ℝ × ℝ => w.1 - w.2 ^ 2 := by fun_prop
  rcases lt_or_ge 0 (w.1 - w.2 ^ 2) with hw | hw
  · have hf : ContinuousAt (fun w : ℝ × ℝ =>
        h (mk2 (8 * L - √(w.1 - w.2 ^ 2)) w.2) / ((w.1 - w.2 ^ 2 : ℝ) : ℂ)) w := by
      have hmk : Continuous fun w : ℝ × ℝ => mk2 (8 * L - √(w.1 - w.2 ^ 2)) w.2 := by
        have : (fun w : ℝ × ℝ => mk2 (8 * L - √(w.1 - w.2 ^ 2)) w.2) = fun w =>
            (8 * L - √(w.1 - w.2 ^ 2)) • e2 0 + w.2 • e2 1 := by
          funext w; ext j; fin_cases j <;> simp [mk2, e2]
        rw [this]; fun_prop
      refine ((hh.comp hmk).continuousAt).div (Complex.continuous_ofReal.comp hq).continuousAt ?_
      exact_mod_cast hw.ne'
    refine hf.congr ?_
    filter_upwards [(isOpen_lt continuous_const hq).mem_nhds hw] with v hv
    simp only [lineDensity]
    rw [ite_eq_left hv]
  · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
    filter_upwards [(isOpen_lt hq continuous_const).mem_nhds
      (show w.1 - w.2 ^ 2 < (15 * L / 2) ^ 2 by nlinarith)] with v hv
    exact (lineDensity_eq_zero_of_lt hL hsq hv).symm

/-! ## The ray integral along one half-circle is a line integral -/

lemma r_tanh_two_gt {L r : ℝ} (hL : 0 < L) (hr1 : 15 * L / 2 ≤ r) :
    11 * L / 2 < r * (Real.sinh 2 / Real.cosh 2) := by
  have hch2 := Real.cosh_pos 2
  have ht := tanh_two_gt
  have hs0 : 0 ≤ Real.sinh 2 := Real.sinh_nonneg_iff.mpr (by norm_num)
  have h1 : 15 * L / 2 * Real.sinh 2 ≤ r * Real.sinh 2 := mul_le_mul_of_nonneg_right hr1 hs0
  rw [mul_div_assoc', lt_div_iff₀ hch2]
  nlinarith

/-- The window `|t + t₀| ≤ 2` carries the half-circle out of `[-L, L]` in `y₁` on both sides. -/
lemma hypGeod_window_ends {L r yc t0 : ℝ} (hL : 0 < L) (hr1 : 15 * L / 2 ≤ r)
    (hyc : |yc| < 9 * L / 2) :
    hypGeod L r yc t0 (-2 - t0) 1 < -L ∧ L < hypGeod L r yc t0 (2 - t0) 1 := by
  have h := r_tanh_two_gt hL hr1
  simp only [hypGeod, mk3_apply_1, sub_add_cancel, Real.sinh_neg, Real.cosh_neg, neg_div,
    mul_neg]
  constructor <;> linarith [(abs_lt.mp hyc).1, (abs_lt.mp hyc).2]

lemma sin_hypGeod_pos (L r yc t0 t : ℝ) : 0 < Real.sin (hypGeod L r yc t0 t 2) := by
  simp only [hypGeod, mk3_apply_2, Real.sin_pi_div_two_sub]
  exact Real.cos_arctan_pos _

/-- Outside the window the flow from the half-circle's start has `|y₁| > L`. -/
lemma flow_far {L : ℝ} (hL : 0 < L) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (hypWallFactor hL) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (hypWallFactor hL))) {r yc t0 : ℝ}
    (hr1 : 15 * L / 2 ≤ r) (hr2 : r < 17 * L / 2) (ht0 : |t0| < 2) (hyc : |yc| < 9 * L / 2) :
    ∀ t, t ∉ Ioo (-2 - t0) (2 - t0) →
      L < |geodesicFlow2D hM hK t (hypGeod L r yc t0 0) 1| := by
  have hagree := flow_eq_hypGeod (yc := yc) hL hM hK hr1 hr2 ht0
  have hmono := flow_y1_monotone hL hM hK _ (sin_hypGeod_pos L r yc t0 0)
  obtain ⟨hend1, hend2⟩ := hypGeod_window_ends (t0 := t0) hL hr1 hyc
  have hwin1 : -2 - t0 ∈ Icc (-2 - t0) (2 - t0) := ⟨le_rfl, by linarith⟩
  have hwin2 : 2 - t0 ∈ Icc (-2 - t0) (2 - t0) := ⟨by linarith, le_rfl⟩
  intro t ht
  rcases le_or_gt t (-2 - t0) with h1 | h1
  · have := hmono h1
    simp only at this
    rw [hagree _ hwin1] at this
    rw [abs_of_neg (by linarith)]; linarith
  · have h2 : 2 - t0 ≤ t := by
      by_contra hc; exact ht ⟨h1, by linarith⟩
    have := hmono h2
    simp only at this
    rw [hagree _ hwin2] at this
    rw [abs_of_pos (by linarith)]; linarith

lemma hypGeod_phys {L r yc t0 : ℝ} (hr2 : r < 17 * L / 2) (hr0 : 0 ≤ r) (t : ℝ) :
    -L / 2 < hypGeod L r yc t0 t 0 := by
  simp only [hypGeod, mk3_apply_0]
  have : r / Real.cosh (t + t0) ≤ r := div_le_self hr0 (Real.one_le_cosh _)
  linarith

/-- The half-circle through a point of `[-L, L]²` is admissible. -/
lemma admissible_hypGeod {L : ℝ} (hL : 0 < L) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (hypWallFactor hL) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (hypWallFactor hL))) {r yc t0 : ℝ}
    (hr1 : 15 * L / 2 ≤ r) (hr2 : r < 17 * L / 2) (ht0 : |t0| < 2) (hyc : |yc| < 9 * L / 2)
    (hp0 : |hypGeod L r yc t0 0 0| ≤ L) (hp1 : |hypGeod L r yc t0 0 1| ≤ L) :
    IsAdmissible L hM hK univ (hypGeod L r yc t0 0) := by
  have hagree := flow_eq_hypGeod (yc := yc) hL hM hK hr1 hr2 ht0
  have hfar := flow_far hL hM hK hr1 hr2 ht0 hyc
  refine ⟨hp0, hp1, ⟨-2 - t0, 2 - t0, fun t ht hn => ?_, fun t ht hn => ?_⟩, fun t hn => ?_,
    fun _ _ => mem_univ _⟩
  · have := hfar t (fun hm => by linarith [hm.1])
    simp only [xy2_apply_1] at hn
    linarith [hn.2]
  · have := hfar t (fun hm => by linarith [hm.2])
    simp only [xy2_apply_1] at hn
    linarith [hn.2]
  · simp only [xy2_apply_0, xy2_apply_1] at hn
    by_cases hm : t ∈ Ioo (-2 - t0) (2 - t0)
    · have h1 := hypGeod_phys (yc := yc) (t0 := t0) hr2 (by linarith) t
      rw [← hagree t (Ioo_subset_Icc_self hm), hn.1] at h1
      exact lt_irrefl _ h1
    · have := hfar t hm; linarith [hn.2]

/-- On the window, the ray integrand is `g' · F ∘ g` with `g = y₁` along the half-circle. -/
lemma phys_flow_eq {L : ℝ} (hL : 0 < L) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (hypWallFactor hL) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (hypWallFactor hL))) {h : R2 → ℂ}
    (hsq : ∀ y, -L / 2 < y 0 → y ∉ sq L → h y = 0) {r yc t0 c s : ℝ}
    (hr1 : 15 * L / 2 ≤ r) (hr2 : r < 17 * L / 2) (ht0 : |t0| < 2) (hyc : |yc| < 9 * L / 2)
    (hline : ∀ u, c + s * u - u ^ 2 = r ^ 2 - (u - yc) ^ 2) (t : ℝ) :
    phys L h (xy2 (geodesicFlow2D hM hK t (hypGeod L r yc t0 0))) =
      Set.indicator (Icc (-2 - t0) (2 - t0)) (fun t =>
        ((r * (1 / Real.cosh (t + t0) ^ 2) : ℝ) : ℂ) *
        ((r : ℂ) * lineDensity L h
          (c + s * (yc + r * (Real.sinh (t + t0) / Real.cosh (t + t0))))
          (yc + r * (Real.sinh (t + t0) / Real.cosh (t + t0))))) t := by
  by_cases ht : t ∈ Icc (-2 - t0) (2 - t0)
  · rw [Set.indicator_of_mem ht, flow_eq_hypGeod (yc := yc) hL hM hK hr1 hr2 ht0 t ht, phys,
      ite_eq_left (by simpa using hypGeod_phys (yc := yc) (t0 := t0) hr2 (by linarith) t)]
    have hcu := Real.cosh_pos (t + t0)
    set T := Real.sinh (t + t0) / Real.cosh (t + t0) with hT
    have hT2 : T ^ 2 = 1 - 1 / Real.cosh (t + t0) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (t + t0)
      rw [hT]; field_simp; linarith
    have hX : c + s * (yc + r * T) - (yc + r * T) ^ 2 = (r / Real.cosh (t + t0)) ^ 2 := by
      rw [hline, show yc + r * T - yc = r * T by ring, mul_pow, hT2]
      field_simp; ring
    have hr0 : 0 < r := by linarith
    have hXp : 0 < c + s * (yc + r * T) - (yc + r * T) ^ 2 := by
      rw [hX]; exact pow_pos (div_pos hr0 hcu) 2
    have hxy : xy2 (hypGeod L r yc t0 t) = mk2 (8 * L - r / Real.cosh (t + t0)) (yc + r * T) := by
      ext j; fin_cases j <;> rfl
    rw [hxy]
    simp only [lineDensity, ite_eq_left hXp]
    rw [hX, Real.sqrt_sq (div_pos hr0 hcu).le]
    have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hc0 : ((Real.cosh (t + t0) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcu.ne'
    have hc1 : Complex.cosh ((t : ℂ) + (t0 : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_cosh]; exact hc0
    push_cast
    field_simp
  · rw [Set.indicator_of_notMem ht]
    have h1 := flow_far hL hM hK hr1 hr2 ht0 hyc t fun hm => ht (Ioo_subset_Icc_self hm)
    unfold phys
    split_ifs with h2
    · refine hsq _ h2 fun hm => ?_
      have := hm.2; simp only [xy2_apply_1] at this; linarith
    · rfl

/-- **The ray integral along the half-circle is `r` times a line integral.** -/
lemma ray_integral_hypGeod {L : ℝ} (hL : 0 < L) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (hypWallFactor hL) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (hypWallFactor hL))) {h : R2 → ℂ}
    (hh : Continuous h) (hsq : ∀ y, -L / 2 < y 0 → y ∉ sq L → h y = 0) {r yc t0 c s : ℝ}
    (hr1 : 15 * L / 2 ≤ r) (hr2 : r < 17 * L / 2) (ht0 : |t0| < 2) (hyc : |yc| < 9 * L / 2)
    (hline : ∀ u, c + s * u - u ^ 2 = r ^ 2 - (u - yc) ^ 2) :
    ∫ t : ℝ, phys L h (xy2 (geodesicFlow2D hM hK t (hypGeod L r yc t0 0))) =
      (r : ℂ) * ∫ u in (-(L / 2))..(L / 2), lineDensity L h (c + s * u) u := by
  set g : ℝ → ℝ := fun t => yc + r * (Real.sinh (t + t0) / Real.cosh (t + t0)) with hg
  set g' : ℝ → ℝ := fun t => r * (1 / Real.cosh (t + t0) ^ 2) with hg'
  set F : ℝ → ℂ := fun u => (r : ℂ) * lineDensity L h (c + s * u) u with hF
  have hint1 : ∫ t : ℝ, phys L h (xy2 (geodesicFlow2D hM hK t (hypGeod L r yc t0 0))) =
      ∫ t in (-2 - t0)..(2 - t0), (g' t : ℂ) * F (g t) := by
    simp_rw [phys_flow_eq hL hM hK hsq hr1 hr2 ht0 hyc hline]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  have hgd : ∀ t, HasDerivAt g (g' t) t := fun t =>
    ((hasDerivAt_tanh_shift t0 t).const_mul r).const_add yc
  have hg'c : Continuous g' := by
    simp only [hg']
    exact continuous_const.mul (continuous_const.div (by fun_prop)
      fun t => (pow_pos (Real.cosh_pos _) 2).ne')
  have hFc : Continuous F :=
    continuous_const.mul ((continuous_lineDensity hL hh hsq).comp
      (by fun_prop : Continuous fun u : ℝ => (c + s * u, u)))
  have hcov := intervalIntegral.integral_deriv_smul_comp' (a := -2 - t0) (b := 2 - t0)
    (fun t _ => hgd t) hg'c.continuousOn hFc.continuousOn
  have hint2 : ∫ t in (-2 - t0)..(2 - t0), (g' t : ℂ) * F (g t) =
      ∫ u in g (-2 - t0)..g (2 - t0), F u := by
    rw [← hcov]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Complex.real_smul]
  have hF0 : ∀ u, L / 2 ≤ |u| → F u = 0 := by
    refine zero_of_zero_beyond hFc fun u hu => ?_
    simp only [hF]
    rw [lineDensity_eq_zero_of_far hL hsq (by rw [hline]; nlinarith [sq_nonneg (u - yc)]) hu,
      mul_zero]
  obtain ⟨hend1, hend2⟩ := hypGeod_window_ends (t0 := t0) hL hr1 hyc
  have hg1 : g (-2 - t0) < -(L / 2) := by
    simp only [hypGeod, mk3_apply_1] at hend1; simp only [hg]; linarith
  have hg2 : L / 2 < g (2 - t0) := by
    simp only [hypGeod, mk3_apply_1] at hend2; simp only [hg]; linarith
  have i1 := intervalIntegral.integral_add_adjacent_intervals
    (hFc.intervalIntegrable (μ := volume) (g (-2 - t0)) (-(L / 2)))
    (hFc.intervalIntegrable (μ := volume) (-(L / 2)) (g (2 - t0)))
  have i2 := intervalIntegral.integral_add_adjacent_intervals
    (hFc.intervalIntegrable (μ := volume) (-(L / 2)) (L / 2))
    (hFc.intervalIntegrable (μ := volume) (L / 2) (g (2 - t0)))
  have z1 : ∫ u in g (-2 - t0)..(-(L / 2)), F u = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun u hu => ?_).trans
      (by simp)
    rw [uIcc_of_le hg1.le] at hu
    exact hF0 u (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2])
  have z2 : ∫ u in (L / 2)..g (2 - t0), F u = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun u hu => ?_).trans
      (by simp)
    rw [uIcc_of_le hg2.le] at hu
    exact hF0 u (by rw [abs_of_pos (by linarith [hu.1])]; exact hu.1)
  rw [hint1, hint2, ← i1, ← i2, z1, z2, zero_add, add_zero]
  simp only [hF, intervalIntegral.integral_const_mul]

/-- For a line `X = c + s u` of the family that meets the region `x ≥ 15L/2` over `[-L/2, L/2]`,
there is a half-circle through a point of the cube that maps onto it. -/
lemma exists_hypGeod {L : ℝ} (hL : 0 < L) {c s : ℝ} (hcs : c + s ^ 2 / 4 < (17 * L / 2) ^ 2)
    {τ : ℝ} (hτ : |τ| ≤ L / 2) (hτ2 : (15 * L / 2) ^ 2 ≤ c + s * τ - τ ^ 2) :
    ∃ r yc t0 : ℝ, 15 * L / 2 ≤ r ∧ r < 17 * L / 2 ∧ |t0| < 2 ∧ |yc| < 9 * L / 2 ∧
      (∀ u, c + s * u - u ^ 2 = r ^ 2 - (u - yc) ^ 2) ∧
      |hypGeod L r yc t0 0 0| ≤ L ∧ |hypGeod L r yc t0 0 1| ≤ L := by
  set yc : ℝ := s / 2 with hyc
  have hR2 : 0 ≤ c + s ^ 2 / 4 := by
    have h1 := sq_nonneg (τ - yc)
    have h2 : c + s ^ 2 / 4 = (c + s * τ - τ ^ 2) + (τ - yc) ^ 2 := by rw [hyc]; ring
    nlinarith [sq_nonneg (15 * L / 2)]
  set r : ℝ := √(c + s ^ 2 / 4) with hr
  have hrr : r ^ 2 = c + s ^ 2 / 4 := Real.sq_sqrt hR2
  have hline : ∀ u, c + s * u - u ^ 2 = r ^ 2 - (u - yc) ^ 2 := fun u => by rw [hrr, hyc]; ring
  set xs : ℝ := √(c + s * τ - τ ^ 2) with hxs
  have hxs2 : xs ^ 2 = c + s * τ - τ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hxs1 : 15 * L / 2 ≤ xs := Real.le_sqrt_of_sq_le hτ2
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r < 17 * L / 2 := by
    rw [hr, Real.sqrt_lt' (by positivity)]; exact hcs
  have hτ' := hline τ
  have hxr2 : xs ^ 2 ≤ r ^ 2 := by rw [hxs2, hτ']; nlinarith [sq_nonneg (τ - yc)]
  have hxr : xs ≤ r := by nlinarith
  have hr1 : 15 * L / 2 ≤ r := hxs1.trans hxr
  have hxs0 : 0 < xs := by linarith
  have hτyc : (τ - yc) ^ 2 < (4 * L) ^ 2 := by nlinarith
  have hτyc' : |τ - yc| < 4 * L := by
    have := abs_lt_of_sq_lt_sq' hτyc (by positivity)
    exact abs_lt.mpr this
  have hyc' : |yc| < 9 * L / 2 := by
    have := abs_sub_abs_le_abs_sub yc τ
    rw [abs_sub_comm] at this
    linarith
  set w : ℝ := (τ - yc) / xs with hw
  have hw1 : |w| < 1 := by
    rw [hw, abs_div, abs_of_pos hxs0, div_lt_one hxs0]; linarith
  set t0 : ℝ := Real.arsinh w with ht0
  have hst0 : Real.sinh t0 = w := Real.sinh_arsinh w
  have hct0 : Real.cosh t0 = r / xs := by
    have h1 : 1 + w ^ 2 = (r / xs) ^ 2 := by
      rw [hw, div_pow, div_pow, eq_div_iff (by positivity)]
      field_simp
      linarith
    rw [ht0, Real.cosh_arsinh, h1, Real.sqrt_sq (div_nonneg hr0 hxs0.le)]
  have ht0' : |t0| < 2 := by
    have hs2 : 2 ≤ Real.sinh 2 := Real.self_le_sinh_iff.mpr (by norm_num)
    rw [abs_lt]; constructor
    · have : Real.sinh (-2) < Real.sinh t0 := by
        rw [Real.sinh_neg, hst0]; linarith [(abs_lt.mp hw1).1]
      exact Real.sinh_lt_sinh.mp this
    · have : Real.sinh t0 < Real.sinh 2 := by rw [hst0]; linarith [(abs_lt.mp hw1).2]
      exact Real.sinh_lt_sinh.mp this
  have hrne : r ≠ 0 := (show 0 < r by linarith).ne'
  have hp0 : hypGeod L r yc t0 0 0 = 8 * L - xs := by
    simp only [hypGeod, mk3_apply_0, zero_add, hct0]
    field_simp
  have hp1 : hypGeod L r yc t0 0 1 = τ := by
    simp only [hypGeod, mk3_apply_1, zero_add, hct0, hst0, hw]
    field_simp
    ring
  have hxs3 : xs < 17 * L / 2 := hxr.trans_lt hr2
  refine ⟨r, yc, t0, hr1, hr2, ht0', hyc', hline, ?_, ?_⟩
  · rw [hp0, abs_le]; constructor <;> linarith
  · rw [hp1]; linarith

/-- **The ray integral of `h` along the half-circle through a point of the cube** is `r` times the
integral of `lineDensity` along the corresponding line `X = c + s u`, and so vanishes. -/
lemma lineDensity_integral_eq_zero {L : ℝ} (hL : 0 < L) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (hypWallFactor hL) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (hypWallFactor hL))) {h : R2 → ℂ}
    (hh : Continuous h) (hsq : ∀ y, -L / 2 < y 0 → y ∉ sq L → h y = 0)
    (hray : ∀ p, IsAdmissible L hM hK univ p →
      ∫ t : ℝ, phys L h (xy2 (geodesicFlow2D hM hK t p)) = 0)
    {c s : ℝ} (hcs : c + s ^ 2 / 4 < (17 * L / 2) ^ 2) {τ : ℝ} (hτ : |τ| ≤ L / 2)
    (hτ2 : (15 * L / 2) ^ 2 ≤ c + s * τ - τ ^ 2) :
    ∫ u in (-(L / 2))..(L / 2), lineDensity L h (c + s * u) u = 0 := by
  obtain ⟨r, yc, t0, hr1, hr2, ht0, hyc, hline, hp0, hp1⟩ := exists_hypGeod hL hcs hτ hτ2
  have h1 := hray _ (admissible_hypGeod hL hM hK hr1 hr2 ht0 hyc hp0 hp1)
  rw [ray_integral_hypGeod hL hM hK hh hsq hr1 hr2 ht0 hyc hline] at h1
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by linarith)
  exact (mul_eq_zero.mp h1).resolve_left hr0'

/-! ## Local ray injectivity -/

/-- **Local ray injectivity over the hyperbolic transversal metric**, from the geodesics that never
meet the hidden wall, with `O` the whole plane. -/
theorem localRayInjective_hyperbolic {L : ℝ} (hL : 0 < L) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (hypWallFactor hL) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (hypWallFactor hL))) :
    LocalRayInjective L hM hK univ := by
  intro h hh hsq hray y _ hy hyw
  set S : Set (ℝ × ℝ) := {w | w.1 + w.2 ^ 2 / 4 < (17 * L / 2) ^ 2} with hS
  have hSo : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hSd : ∀ c c' s : ℝ, (c, s) ∈ S → c' ≤ c → (c', s) ∈ S := fun c c' s h1 h2 => by
    simp only [hS, mem_ofPred_eq] at h1 ⊢; linarith
  have hHc := continuous_lineDensity hL hh hsq
  have h0 : ∀ X u, X < 0 → lineDensity L h X u = 0 := fun X u hX =>
    lineDensity_eq_zero_of_lt hL hsq (by nlinarith [sq_nonneg u])
  have hlines : ∀ c s : ℝ, (c, s) ∈ S →
      ∫ u in (-(L / 2))..(L / 2), lineDensity L h (c + s * u) u = 0 := by
    intro c s hcs
    by_cases hB : ∃ τ, |τ| ≤ L / 2 ∧ (15 * L / 2) ^ 2 ≤ c + s * τ - τ ^ 2
    · obtain ⟨τ, hτ, hτ2⟩ := hB
      exact lineDensity_integral_eq_zero hL hM hK hh hsq hray hcs hτ hτ2
    · push Not at hB
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun u hu => ?_).trans
        (by simp)
      rw [uIcc_of_le (by linarith)] at hu
      exact lineDensity_eq_zero_of_lt hL hsq (hB u (abs_le.mpr hu))
  have hmom := line_moments (by positivity : 0 < L / 2) hSo hSd hHc h0 hlines
  -- the line of slope `2 y₁` through `y`
  set x : ℝ := 8 * L - y 0 with hx
  have hx1 : 15 * L / 2 ≤ x := by have := (abs_le.mp hy.1).2; rw [hx]; linarith
  have hx2 : x < 17 * L / 2 := by rw [hx]; linarith
  set c : ℝ := x ^ 2 - y 1 ^ 2 with hc
  set s : ℝ := 2 * y 1 with hs
  have hcs : (c, s) ∈ S := by
    simp only [hS, mem_ofPred_eq, hc, hs]; nlinarith
  have hfin := eq_zero_of_moments (by linarith : -(L / 2) < L / 2)
    (g := fun u => lineDensity L h (c + s * u) u)
    (hHc.comp (by fun_prop : Continuous fun u : ℝ => (c + s * u, u)))
    (fun k => hmom k c s hcs) (y 1) (abs_le.mp hy.2)
  have hX : c + s * y 1 - y 1 ^ 2 = x ^ 2 := by rw [hc, hs]; ring
  have hXp : 0 < c + s * y 1 - y 1 ^ 2 := by rw [hX]; nlinarith
  simp only [lineDensity, ite_eq_left hXp] at hfin
  rw [hX, Real.sqrt_sq (by linarith)] at hfin
  have hye : mk2 (8 * L - x) (y 1) = y := by
    ext j; fin_cases j
    · simp [hx]
    · rfl
  rw [hye] at hfin
  have hx0 : ((x ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (show (0 : ℝ) < x by linarith).ne'
  exact (div_eq_zero_iff.mp hfin).resolve_right hx0

/-! ## Curvature -/

/-- The metric has Gaussian curvature `-1` on `|y₀| < 27L/4`, which contains `[-L, L]²`. -/
theorem gaussCurv2D_hypWallFactor {L : ℝ} (hL : 0 < L) {q : R2} (hq : |q 0| < 27 * L / 4) :
    gaussCurv2D (hypWallFactor hL) q = -1 := by
  have hreg : ∀ᶠ v in 𝓝 q, |v 0| < 27 * L / 4 :=
    (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.abs)
      continuous_const).mem_nhds hq
  have hd0 : d2 0 (hypWallFactor hL) =ᶠ[𝓝 q] fun v => 1 / (8 * L - v 0) := by
    filter_upwards [hreg] with v hv
    rw [d2_hypWallFactor_0, deriv_wallShift_eq hL hv, wallHeight_eq hL hv]
  have hd1 : d2 1 (hypWallFactor hL) = fun _ => 0 := funext (d2_hypWallFactor_1 hL)
  have hpos : 0 < 8 * L - q 0 := by linarith [(abs_lt.mp hq).2]
  have hf : HasFDerivAt (fun v : R2 => 1 / (8 * L - v 0))
      ((1 / (8 * L - q 0) ^ 2) • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ)) q := by
    have h1 : HasDerivAt (fun t : ℝ => 1 / (8 * L - t)) (1 / (8 * L - q 0) ^ 2) (q 0) := by
      have := ((hasDerivAt_id (q 0)).const_sub (8 * L)).inv hpos.ne'
      convert this using 1
      · funext t; simp
      · simp
    have h2 := HasDerivAt.comp_hasFDerivAt q h1
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
    exact h2
  have h00 : d2 0 (d2 0 (hypWallFactor hL)) q = 1 / (8 * L - q 0) ^ 2 := by
    rw [d2, hd0.fderiv_eq, hf.fderiv]; simp
  have h11 : d2 1 (d2 1 (hypWallFactor hL)) q = 0 := by
    rw [hd1, d2]; simp
  have hμ : hypWallFactor hL q = -Real.log (8 * L - q 0) := by
    rw [hypWallFactor, wallHeight_eq hL hq]
  rw [gaussCurv2D, h00, h11, hμ, add_zero,
    show -2 * -Real.log (8 * L - q 0) = 2 * Real.log (8 * L - q 0) by ring,
    ← Real.log_rpow hpos, Real.exp_log (by positivity)]
  rw [show ((8 * L - q 0) ^ (2 : ℝ)) = (8 * L - q 0) ^ 2 by norm_cast]
  field_simp

/-! ## Calderón with a hidden side wall over the curved metric -/

/-- **Calderón's problem with an unmeasured face over a curved transversal metric.** For the
hyperbolic transversal metric `hypWallFactor` (curvature `-1` near the cube), let the `C²`
conductivities `c₁, c₂ > 0` equal `1` in a collar of the five accessible faces of `Q_L`, with
nothing assumed near the hidden face `{x₁ = -L/2}`. If the hidden-face DtN data agree, then
`c₁ = c₂` on `{x₁ ≥ -L/2}`, the hidden face included. No ray-transform hypothesis. -/
theorem hiddenWall_conductivity_eq_hyperbolic {R L c_min C_max : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR (hypWallFactor hL) c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR (hypWallFactor hL) c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (hypWallFactor hL) c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (hypWallFactor hL) c₂))
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂) :
    ∀ x : R3, -L / 2 ≤ x 1 → c₁ x = c₂ x := by
  obtain ⟨M, K, hM, hK⟩ := isBoundedContDiff_bounds (by norm_num) (isBoundedContDiff_hyp hL 5)
  exact hiddenWall_conductivity_eq_of_localRayInjective hL hRL hc_min
    ((contDiff_hypWallFactor hL).of_le (by exact WithTop.coe_le_coe.mpr le_top)) hM hK
    (isBoundedContDiff_hyp hL 5) hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂ hA₁ hA₂ hE₁ hE₂ hdtn
    (localRayInjective_hyperbolic hL hM hK) le_rfl fun _ _ _ => mem_univ _

end MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D
