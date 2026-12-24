/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Laplace-method limit for Gaussian tubes

For `F : ℝ × ℝ → ℂ` continuous with compact support, vanishing for `t ∉ [a, b]`, and a continuous
`c : ℝ → ℝ` with `c ≥ c₀ > 0`,
`√τ ∫ t, ∫ s, F (t, s) e^{-τ c(t) s²} → ∫ t, F (t, 0) √(π / c(t))` as `τ → ∞`.

This is the transverse integration in the leading term of a Gaussian-beam pair (DKSU rung 3b,
item (iv)): after the tube change of variables the beam product is `F (t, s) e^{-τ c(t) s²}`.

## Main results

* `sqrt_mul_integral_gaussian_eq`: the substitution `s = u / √τ`.
* `tendsto_integral_gaussian_rescale`: the inner limit for fixed `t` (dominated convergence).
* `tendsto_sqrt_mul_integral_gaussian_tube`: the iterated limit.

Known mathematics (Laplace's method); formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.GaussianLaplaceLimit

open MeasureTheory Real Set Filter Topology

/-- The substitution `s = u / √τ`:
`√τ ∫ s, F (t, s) e^{-τ c s²} = ∫ u, F (t, u / √τ) e^{-c u²}`. -/
lemma sqrt_mul_integral_gaussian_eq (F : ℝ × ℝ → ℂ) (c t : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ((Real.sqrt τ : ℝ) : ℂ) * ∫ s : ℝ, F (t, s) * ((Real.exp (-(τ * c * s ^ 2)) : ℝ) : ℂ) =
      ∫ u : ℝ, F (t, u / Real.sqrt τ) * ((Real.exp (-(c * u ^ 2)) : ℝ) : ℂ) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have key := Measure.integral_comp_div
    (fun s : ℝ => F (t, s) * ((Real.exp (-(τ * c * s ^ 2)) : ℝ) : ℂ)) (Real.sqrt τ)
  rw [abs_of_pos hs] at key
  rw [← Complex.real_smul, ← key]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have : τ * c * (u / Real.sqrt τ) ^ 2 = c * u ^ 2 := by
    rw [div_pow, hsq]; field_simp
  simp only [this]

/-- Inner limit: for fixed `t`, `∫ u, F (t, u / √τ) e^{-c u²} → F (t, 0) √(π / c)`. -/
lemma tendsto_integral_gaussian_rescale {F : ℝ × ℝ → ℂ} (hF : Continuous F) {K : ℝ}
    (hK : ∀ z, ‖F z‖ ≤ K) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Tendsto (fun τ : ℝ => ∫ u : ℝ, F (t, u / Real.sqrt τ) * ((Real.exp (-(c * u ^ 2)) : ℝ) : ℂ))
      atTop (𝓝 (F (t, 0) * ((Real.sqrt (π / c) : ℝ) : ℂ))) := by
  have hlim : (∫ u : ℝ, F (t, 0) * ((Real.exp (-(c * u ^ 2)) : ℝ) : ℂ)) =
      F (t, 0) * ((Real.sqrt (π / c) : ℝ) : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal]
    congr 2
    have := integral_gaussian c
    simpa [neg_mul] using this
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => K * Real.exp (-(c * u ^ 2))) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun τ => ?_
    exact (Continuous.mul (hF.comp (continuous_const.prodMk (continuous_id.div_const _)))
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (by fun_prop)))).aestronglyMeasurable
  · refine Eventually.of_forall fun τ => Eventually.of_forall fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hK _) (Real.exp_pos _).le
  · have := (integrable_exp_neg_mul_sq hc).const_mul K
    simpa [neg_mul] using this
  · refine Eventually.of_forall fun u => ?_
    have h0 : Tendsto (fun τ : ℝ => u / Real.sqrt τ) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul u
      simpa [div_eq_mul_inv] using this
    exact ((hF.tendsto (t, 0)).comp ((tendsto_const_nhds).prodMk_nhds h0)).mul_const _

/-- **Laplace-method limit for a Gaussian tube.** For `F` continuous with compact support,
vanishing for `t ∉ [a, b]`, and continuous `c ≥ c₀ > 0`:
`√τ ∫ t, ∫ s, F (t, s) e^{-τ c(t) s²} → ∫ t, F (t, 0) √(π / c(t))`. -/
theorem tendsto_sqrt_mul_integral_gaussian_tube {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) {a b : ℝ} (hab : ∀ t s, t ∉ Icc a b → F (t, s) = 0)
    {c : ℝ → ℝ} (hc : Continuous c) {c₀ : ℝ} (hc₀ : 0 < c₀) (hcc : ∀ t, c₀ ≤ c t) :
    Tendsto (fun τ : ℝ => ((Real.sqrt τ : ℝ) : ℂ) *
        ∫ t : ℝ, ∫ s : ℝ, F (t, s) * ((Real.exp (-(τ * c t * s ^ 2)) : ℝ) : ℂ))
      atTop (𝓝 (∫ t : ℝ, F (t, 0) * ((Real.sqrt (π / c t) : ℝ) : ℂ))) := by
  obtain ⟨K, hK⟩ := hF.bounded_above_of_compact_support hFc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set G : ℝ → ℝ → ℂ := fun τ t =>
    ∫ u : ℝ, F (t, u / Real.sqrt τ) * ((Real.exp (-(c t * u ^ 2)) : ℝ) : ℂ) with hG
  -- rewrite eventually as `∫ t, G τ t`
  have heq : ∀ᶠ τ : ℝ in atTop, ((Real.sqrt τ : ℝ) : ℂ) *
      (∫ t : ℝ, ∫ s : ℝ, F (t, s) * ((Real.exp (-(τ * c t * s ^ 2)) : ℝ) : ℂ)) =
        ∫ t : ℝ, G τ t := by
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t =>
      sqrt_mul_integral_gaussian_eq F (c t) t hτ)
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    ((Icc a b).indicator fun _ => K * Real.sqrt (π / c₀)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun τ => ?_
    have hcont : Continuous fun p : ℝ × ℝ =>
        F (p.1, p.2 / Real.sqrt τ) * ((Real.exp (-(c p.1 * p.2 ^ 2)) : ℝ) : ℂ) := by
      refine Continuous.mul (hF.comp (continuous_fst.prodMk (continuous_snd.div_const _)))
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_))
      exact ((hc.comp continuous_fst).mul (continuous_snd.pow 2)).neg
    exact (hcont.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
  · refine Eventually.of_forall fun τ => Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]
      calc ‖G τ t‖ ≤ ∫ u : ℝ, K * Real.exp (-(c₀ * u ^ 2)) := by
            refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun u => ?_)
            · have := (integrable_exp_neg_mul_sq hc₀).const_mul K
              simpa [neg_mul] using this
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul (hK _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hK0
              have := hcc t
              nlinarith [sq_nonneg u]
        _ = K * Real.sqrt (π / c₀) := by
            rw [integral_const_mul]
            have := integral_gaussian c₀
            simp only [neg_mul] at this
            rw [this]
    · rw [indicator_of_notMem ht]
      have : G τ t = 0 := by
        simp only [hG, hab t _ ht, zero_mul, integral_zero]
      rw [this, norm_zero]
  · exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  · refine Eventually.of_forall fun t => ?_
    exact tendsto_integral_gaussian_rescale hF hK (hc₀.trans_le (hcc t)) t

end MathlibExt.Analysis.Scattering.GaussianLaplaceLimit
