/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

/-!
# Global solutions of the Jacobi equation `y'' + K y = 0` (DKSU rung 3b-5)

The Gaussian-beam Riccati coefficient is `H = y' / y` for the complex Jacobi solution with
`y(0) = 1`, `y'(0) = i` (`CTAGaussianBeamEikonal2D.exists_jacobi_riccati_bounds`,
`DKSUAnisotropicCalderon3D.gaussian_beam_cross_section_cancel`). Those lemmas take `y` as a
hypothesis. This file constructs it, for a `C¹` coefficient `K` with compact support.

The linear field `(y, y') ↦ (y', -K y)` is not bounded, so the bounded global flow `odeGlobalFlow`
does not apply to it directly. The Prüfer substitution `u = ρ sin φ`, `u' = ρ cos φ` turns the real
equation into the bounded, globally Lipschitz angle equation `φ' = cos² φ + K sin² φ` (solved by
`odeGlobalFlow` on `ℝ × ℝ`, with time as the first coordinate), and an explicit amplitude
`ρ = exp ∫ (1 - K) sin φ cos φ`.

## Main results

* `exists_prufer`: for every initial angle `φ₀`, a real solution `u` with `u' ∈ C²`,
  `u'' = -K u`, `u(0) = sin φ₀`, `u'(0) = cos φ₀`.
* `exists_jacobi`: a complex solution `y ∈ C³` of `y'' + K y = 0` with `y(0) = 1`, `y'(0) = i`.

Known mathematics (linear ODE existence); formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamJacobi

open Real Set Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

/-- The Prüfer angle field `(t, φ) ↦ (1, cos² φ + K(t) sin² φ)`. -/
noncomputable def pruferField (K : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (1, Real.cos x.2 ^ 2 + K x.1 * Real.sin x.2 ^ 2)

lemma abs_cos_sq_sub_le (a b : ℝ) : |cos a ^ 2 - cos b ^ 2| ≤ |a - b| := by
  have h : cos a ^ 2 - cos b ^ 2 = -(sin (a + b) * sin (a - b)) := by
    rw [sin_add, sin_sub]
    linear_combination cos b ^ 2 * sin_sq_add_cos_sq a - cos a ^ 2 * sin_sq_add_cos_sq b
  rw [h, abs_neg, abs_mul]
  calc |sin (a + b)| * |sin (a - b)| ≤ 1 * |a - b| :=
        mul_le_mul (abs_sin_le_one _) abs_sin_le_abs (abs_nonneg _) zero_le_one
    _ = |a - b| := one_mul _

lemma abs_sin_sq_sub_le (a b : ℝ) : |sin a ^ 2 - sin b ^ 2| ≤ |a - b| := by
  have h : sin a ^ 2 - sin b ^ 2 = -(cos a ^ 2 - cos b ^ 2) := by
    linear_combination sin_sq_add_cos_sq a - sin_sq_add_cos_sq b
  rw [h, abs_neg]
  exact abs_cos_sq_sub_le a b

lemma norm_pruferField_le {K : ℝ → ℝ} {k : ℝ} (hk : ∀ t, |K t| ≤ k) (x : ℝ × ℝ) :
    ‖pruferField K x‖ ≤ 1 + k := by
  have hk0 : 0 ≤ k := (abs_nonneg _).trans (hk 0)
  have h2 : |cos x.2 ^ 2 + K x.1 * sin x.2 ^ 2| ≤ 1 + k := by
    have hc : cos x.2 ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x.2, sq_nonneg (sin x.2)]
    have hs : sin x.2 ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x.2, sq_nonneg (cos x.2)]
    calc |cos x.2 ^ 2 + K x.1 * sin x.2 ^ 2| ≤ |cos x.2 ^ 2| + |K x.1| * |sin x.2 ^ 2| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + k * 1 := by
          rw [abs_of_nonneg (sq_nonneg (cos x.2)), abs_of_nonneg (sq_nonneg (sin x.2))]
          gcongr
          exact hk _
      _ = 1 + k := by ring
  rw [Prod.norm_def]
  refine max_le ?_ (by simpa [pruferField, Real.norm_eq_abs] using h2)
  simp [pruferField]; linarith

lemma lipschitz_pruferField {K : ℝ → ℝ} {k : ℝ} {kL : ℝ≥0} (hk : ∀ t, |K t| ≤ k)
    (hL : LipschitzWith kL K) :
    LipschitzWith ⟨1 + k + kL, by have := (abs_nonneg _).trans (hk 0); positivity⟩
      (pruferField K) := by
  have hk0 : 0 ≤ k := (abs_nonneg _).trans (hk 0)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist _ _ ≤ (1 + k + kL) * dist x y
  have hd1 : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hKd : |K x.1 - K y.1| ≤ kL * dist x.1 y.1 := by
    rw [← Real.dist_eq]; exact hL.dist_le_mul _ _
  have hs : sin y.2 ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq y.2, sq_nonneg (cos y.2)]
  have hmain : |(cos x.2 ^ 2 + K x.1 * sin x.2 ^ 2) - (cos y.2 ^ 2 + K y.1 * sin y.2 ^ 2)| ≤
      (1 + k + kL) * dist x y := by
    have he : (cos x.2 ^ 2 + K x.1 * sin x.2 ^ 2) - (cos y.2 ^ 2 + K y.1 * sin y.2 ^ 2) =
        (cos x.2 ^ 2 - cos y.2 ^ 2) + K x.1 * (sin x.2 ^ 2 - sin y.2 ^ 2) +
          (K x.1 - K y.1) * sin y.2 ^ 2 := by ring
    rw [he]
    have h1 := abs_cos_sq_sub_le x.2 y.2
    have h2 := abs_sin_sq_sub_le x.2 y.2
    rw [← Real.dist_eq] at h1 h2
    calc |(cos x.2 ^ 2 - cos y.2 ^ 2) + K x.1 * (sin x.2 ^ 2 - sin y.2 ^ 2) +
          (K x.1 - K y.1) * sin y.2 ^ 2|
        ≤ |cos x.2 ^ 2 - cos y.2 ^ 2| + |K x.1| * |sin x.2 ^ 2 - sin y.2 ^ 2| +
            |K x.1 - K y.1| * |sin y.2 ^ 2| := by
          rw [← abs_mul, ← abs_mul]
          exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ dist x y + k * dist x y + (kL * dist x y) * 1 := by
          rw [abs_of_nonneg (sq_nonneg (sin y.2))]
          gcongr
          · exact h1.trans hd2
          · exact hk _
          · exact h2.trans hd2
          · exact hKd.trans (mul_le_mul_of_nonneg_left hd1 kL.2)
      _ = (1 + k + kL) * dist x y := by ring
  rw [Prod.dist_eq]
  refine max_le ?_ (by simpa [pruferField, Real.dist_eq] using hmain)
  rw [show (pruferField K x).1 = (pruferField K y).1 from rfl, dist_self]
  positivity

/-- A function whose derivative is `C^n` is `C^{n+1}`. -/
lemma contDiff_succ_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {f f' : ℝ → F} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ContDiff ℝ n f') : ContDiff ℝ (n + 1 : ℕ) f := by
  have hd : deriv f = f' := funext fun t => (hf t).deriv
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  exact ⟨fun t => (hf t).differentiableAt, fun h => absurd h (by simp), hd ▸ h⟩

/-- **Prüfer solutions.** For a `C¹` coefficient `K` with compact support and an initial angle
`φ₀`, there is `u` with `u' ∈ C²`, `u'' = -K u`, `u(0) = sin φ₀` and `u'(0) = cos φ₀`. -/
theorem exists_prufer {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) (hKc : HasCompactSupport K) (φ₀ : ℝ) :
    ∃ u u' : ℝ → ℝ, ContDiff ℝ 2 u' ∧ (∀ t, HasDerivAt u (u' t) t) ∧
      (∀ t, HasDerivAt u' (-(K t * u t)) t) ∧ u 0 = sin φ₀ ∧ u' 0 = cos φ₀ := by
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuous hK.continuous
  obtain ⟨kL, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hKc hK one_ne_zero
  set k : ℝ := max C 0 with hkdef
  have hk : ∀ t, |K t| ≤ k := fun t => (hC t).trans (le_max_left _ _)
  have hk0 : 0 ≤ k := le_max_right _ _
  set M : ℝ≥0 := ⟨1 + k, by positivity⟩ with hMdef
  have hM : ∀ x, ‖pruferField K x‖ ≤ M := fun x => norm_pruferField_le hk x
  have hLW := lipschitz_pruferField hk hL
  set F : ℝ → ℝ × ℝ := fun t => odeGlobalFlow hM hLW t ((0 : ℝ), φ₀) with hFdef
  have hF : ∀ t, HasDerivAt F (pruferField K (F t)) t := fun t =>
    odeGlobalFlow_hasDerivAt hM hLW _ t
  have hF0 : F 0 = ((0 : ℝ), φ₀) := odeGlobalFlow_zero hM hLW _
  -- the first coordinate is time
  have hfst : ∀ t, (F t).1 = t := by
    have hd : ∀ t, HasDerivAt (fun s => (F s).1 - s) 0 t := fun t => by
      have h1 : HasDerivAt (fun s => (F s).1) (pruferField K (F t)).1 t :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hF t)
      have h2 := h1.fun_sub (hasDerivAt_id' t)
      simpa [pruferField] using h2
    intro t
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simp only [hF0, sub_zero] at hc
    linarith
  set φ : ℝ → ℝ := fun t => (F t).2 with hφdef
  set dφ : ℝ → ℝ := fun t => cos (φ t) ^ 2 + K t * sin (φ t) ^ 2 with hdφdef
  have hφd : ∀ t, HasDerivAt φ (dφ t) t := fun t => by
    have h1 : HasDerivAt φ (pruferField K (F t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hF t)
    simpa [pruferField, hfst t, hdφdef] using h1
  have hφc : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t => (hφd t).continuousAt
  have hdφ0 : ContDiff ℝ 0 dφ := by
    rw [contDiff_zero]
    exact ((continuous_cos.comp hφc).pow 2).add
      (hK.continuous.mul ((continuous_sin.comp hφc).pow 2))
  have hφ1 : ContDiff ℝ 1 φ := by simpa using contDiff_succ_of_hasDerivAt hφd hdφ0
  have hdφ1 : ContDiff ℝ 1 dφ :=
    ((contDiff_cos.comp hφ1).pow 2).add (hK.mul ((contDiff_sin.comp hφ1).pow 2))
  have hφ2 : ContDiff ℝ 2 φ := by simpa using contDiff_succ_of_hasDerivAt hφd hdφ1
  -- the amplitude
  set r : ℝ → ℝ := fun t => (1 - K t) * sin (φ t) * cos (φ t) with hrdef
  have hr1 : ContDiff ℝ 1 r :=
    ((contDiff_const.sub hK).mul (contDiff_sin.comp hφ1)).mul (contDiff_cos.comp hφ1)
  set R : ℝ → ℝ := fun t => Real.exp (∫ s in (0 : ℝ)..t, r s) with hRdef
  have hRd : ∀ t, HasDerivAt R (R t * r t) t := fun t =>
    ((hr1.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).exp
  have hRc : Continuous R := continuous_iff_continuousAt.mpr fun t => (hRd t).continuousAt
  have hR1 : ContDiff ℝ 1 R := by
    simpa using contDiff_succ_of_hasDerivAt hRd
      (contDiff_zero.mpr (hRc.mul hr1.continuous))
  have hR2 : ContDiff ℝ 2 R := by
    simpa using contDiff_succ_of_hasDerivAt hRd (hR1.mul hr1)
  have hR0 : R 0 = 1 := by simp [hRdef]
  have hφ0 : φ 0 = φ₀ := by simp [hφdef, hF0]
  refine ⟨fun t => R t * sin (φ t), fun t => R t * cos (φ t),
    hR2.mul (contDiff_cos.comp hφ2), fun t => ?_, fun t => ?_, ?_, ?_⟩
  · have h := (hRd t).fun_mul ((Real.hasDerivAt_sin (φ t)).comp t (hφd t))
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, hrdef, hdφdef]
    linear_combination (R t * cos (φ t)) * sin_sq_add_cos_sq (φ t)
  · have h := (hRd t).fun_mul ((Real.hasDerivAt_cos (φ t)).comp t (hφd t))
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, hrdef, hdφdef]
    linear_combination (-(K t * R t * sin (φ t))) * sin_sq_add_cos_sq (φ t)
  · simp only [hR0, hφ0, one_mul]
  · simp only [hR0, hφ0, one_mul]

/-- **Global complex Jacobi solution.** For a `C¹` coefficient `K` with compact support there is
`y ∈ C³` with `y'' + K y = 0`, `y(0) = 1` and `y'(0) = i`. -/
theorem exists_jacobi {K : ℝ → ℝ} (hK : ContDiff ℝ 1 K) (hKc : HasCompactSupport K) :
    ∃ y : ℝ → ℂ, ContDiff ℝ 3 y ∧
      (∀ t : ℝ, deriv (deriv y) t + ((K t : ℝ) : ℂ) * y t = 0) ∧
      y 0 = 1 ∧ deriv y 0 = Complex.I := by
  obtain ⟨u, u', hu'2, hu, hu', hu0, hu'0⟩ := exists_prufer hK hKc (π / 2)
  obtain ⟨v, v', hv'2, hv, hv', hv0, hv'0⟩ := exists_prufer hK hKc 0
  have hu3 : ContDiff ℝ 3 u := by simpa using contDiff_succ_of_hasDerivAt hu hu'2
  have hv3 : ContDiff ℝ 3 v := by simpa using contDiff_succ_of_hasDerivAt hv hv'2
  set y : ℝ → ℂ := fun t => (u t : ℂ) + Complex.I * (v t : ℂ) with hydef
  have hyd : ∀ t, HasDerivAt y ((u' t : ℂ) + Complex.I * (v' t : ℂ)) t := fun t =>
    (hu t).ofReal_comp.add ((hv t).ofReal_comp.const_mul Complex.I)
  have hdy : deriv y = fun t => (u' t : ℂ) + Complex.I * (v' t : ℂ) :=
    funext fun t => (hyd t).deriv
  have hdyd : ∀ t, HasDerivAt (fun t => (u' t : ℂ) + Complex.I * (v' t : ℂ))
      (((-(K t * u t) : ℝ) : ℂ) + Complex.I * ((-(K t * v t) : ℝ) : ℂ)) t := fun t =>
    (hu' t).ofReal_comp.add ((hv' t).ofReal_comp.const_mul Complex.I)
  refine ⟨y, ?_, fun t => ?_, ?_, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp hu3).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hv3))
  · rw [hdy, (hdyd t).deriv]
    simp only [hydef]
    push_cast
    ring
  · simp [hydef, hu0, hv0]
  · rw [hdy]
    simp [hu'0, hv'0]

end MathlibExt.Analysis.Scattering.CTAGaussianBeamJacobi
