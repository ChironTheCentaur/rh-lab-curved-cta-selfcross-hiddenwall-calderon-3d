/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D

/-!
# Support and escape conditions for the Gaussian-beam pair (DKSU rung 3b-5, part)

The leading-term limit `tendsto_tube_beam_pair_xray` and its cut-off form assume that `f = q₁ - q₂`
vanishes on the `x₀`-lines over points outside the box `(-L/2, L/2]²`, and over `γ(t)` for `t`
outside `[-T, T]`. Both follow from `f = 0` outside `closedBall 0 R` with `2R < L`, the second
together with AH58's uniform escape time `HasUniformEscapeTime L T`.

The file also proves the elementary half of the injectivity input of the tube chart: a `C¹` curve
with nonvanishing velocity is injective on every sufficiently short subinterval of `[a, b]`
(`exists_injOn_short`).

## Main results

* `eq_zero_of_not_mem_square`: `f(x₀, y) = 0` when `|y₀| ≥ L/2` or `|y₁| ≥ L/2`.
* `eq_zero_of_not_mem_box`: the `hsupp` hypothesis of `tendsto_tube_beam_pair_xray`, for any chart.
* `eq_zero_of_escape`: the `hfγ` hypothesis along a trajectory of `geodesicFlow2D`, from
  `HasUniformEscapeTime`; `eq_zero_of_escape_neg` along the reversed trajectory.
* `injOn_of_deriv_close`, `exists_injOn_short`: short-segment injectivity.

Known mathematics; formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D

open Real Set Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

/-! ## Support conditions -/

lemma abs_le_norm_mk3_one (x₀ y₁ y₂ : ℝ) : |y₁| ≤ ‖mk3 x₀ y₁ y₂‖ := by
  have h := PiLp.norm_apply_le (mk3 x₀ y₁ y₂) 1
  simpa [mk3, Real.norm_eq_abs] using h

lemma abs_le_norm_mk3_two (x₀ y₁ y₂ : ℝ) : |y₂| ≤ ‖mk3 x₀ y₁ y₂‖ := by
  have h := PiLp.norm_apply_le (mk3 x₀ y₁ y₂) 2
  simpa [mk3, Real.norm_eq_abs] using h

/-- If `f = 0` outside `closedBall 0 R` and `2R < L`, then `f(x₀, y) = 0` as soon as
`|y₁| ≥ L/2` or `|y₂| ≥ L/2`. -/
lemma eq_zero_of_not_mem_square {f : R3 → ℂ} {R L : ℝ} (hfR : ∀ x : R3, R < ‖x‖ → f x = 0)
    (hRL : 2 * R < L) {y₁ y₂ : ℝ} (hy : ¬ (|y₁| < L / 2 ∧ |y₂| < L / 2)) (x₀ : ℝ) :
    f (mk3 x₀ y₁ y₂) = 0 := by
  refine hfR _ ?_
  rcases not_and_or.mp hy with h | h
  · exact lt_of_lt_of_le (by linarith) ((not_lt.mp h).trans (abs_le_norm_mk3_one x₀ y₁ y₂))
  · exact lt_of_lt_of_le (by linarith) ((not_lt.mp h).trans (abs_le_norm_mk3_two x₀ y₁ y₂))

/-- **The box-support hypothesis** of `tendsto_tube_beam_pair_xray`, for any chart `Φ`. -/
lemma eq_zero_of_not_mem_box {f : R3 → ℂ} {R L : ℝ} (hfR : ∀ x : R3, R < ‖x‖ → f x = 0)
    (hRL : 2 * R < L) {y : ℝ × ℝ} (hy : y ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2))
    (x₀ : ℝ) : f (mk3 x₀ y.1 y.2) = 0 := by
  refine eq_zero_of_not_mem_square hfR hRL (fun h => hy ⟨?_, ?_⟩) x₀
  · exact ⟨by rw [neg_div]; exact (abs_lt.mp h.1).1, (abs_lt.mp h.1).2.le⟩
  · exact ⟨by rw [neg_div]; exact (abs_lt.mp h.2).1, (abs_lt.mp h.2).2.le⟩

variable {μ : R2 → ℝ} {M K : ℝ≥0} {hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M}
  {hK : LipschitzWith K (geodesicVecField μ)}

/-- **The escape hypothesis** of `tendsto_tube_beam_pair_xray` along a trajectory
`γ(t) = xy2 (φ_t p)` with `|p₀|, |p₁| ≤ L`: for `t ∉ [-T, T]`, `f` vanishes over `γ(t)`. -/
lemma eq_zero_of_escape {L T R : ℝ} (hesc : HasUniformEscapeTime L T hM hK) {f : R3 → ℂ}
    (hfR : ∀ x : R3, R < ‖x‖ → f x = 0) (hRL : 2 * R < L) {p : R3} (hp0 : |p 0| ≤ L)
    (hp1 : |p 1| ≤ L) {t : ℝ} (ht : t ∉ Icc (-T) T) (x₀ : ℝ) :
    f (mk3 x₀ (xy2 (geodesicFlow2D hM hK t p) 0) (xy2 (geodesicFlow2D hM hK t p) 1)) = 0 := by
  have hT : T ≤ |t| := by
    by_contra h
    exact ht ⟨by linarith [neg_abs_le t, (not_le.mp h)], by linarith [le_abs_self t,
      (not_le.mp h)]⟩
  exact eq_zero_of_not_mem_square hfR hRL (hesc.2 p hp0 hp1 t hT) x₀

/-- The escape hypothesis along the reversed trajectory `t ↦ xy2 (φ_{-t} p)`. -/
lemma eq_zero_of_escape_neg {L T R : ℝ} (hesc : HasUniformEscapeTime L T hM hK) {f : R3 → ℂ}
    (hfR : ∀ x : R3, R < ‖x‖ → f x = 0) (hRL : 2 * R < L) {p : R3} (hp0 : |p 0| ≤ L)
    (hp1 : |p 1| ≤ L) {t : ℝ} (ht : t ∉ Icc (-T) T) (x₀ : ℝ) :
    f (mk3 x₀ (xy2 (geodesicFlow2D hM hK (-t) p) 0)
      (xy2 (geodesicFlow2D hM hK (-t) p) 1)) = 0 := by
  refine eq_zero_of_escape hesc hfR hRL hp0 hp1 (fun h => ht ⟨?_, ?_⟩) x₀
  · linarith [h.2]
  · linarith [h.1]

/-! ## Short-segment injectivity -/

/-- A curve whose velocity stays within `m ≤ ‖γ'‖` of itself on `[a, b]` is injective there:
`⟨γ(u), γ'(r)⟩` is strictly increasing. -/
theorem injOn_of_deriv_close {γ γ' : ℝ → R2} {a b m : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hlow : ∀ t ∈ Icc a b, m ≤ ‖γ' t‖) (hm : 0 < m)
    (hclose : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖γ' s - γ' t‖ < m) : InjOn γ (Icc a b) := by
  -- for `r ∈ [a, b]`, `u ↦ ⟨γ u, γ' r⟩` is strictly increasing on `[a, b]`
  have hmono : ∀ r ∈ Icc a b, StrictMonoOn (fun u => inner ℝ (γ u) (γ' r)) (Icc a b) := by
    intro r hr
    have hder : ∀ u ∈ Icc a b,
        HasDerivAt (fun u => inner ℝ (γ u) (γ' r)) (inner ℝ (γ' u) (γ' r)) u := fun u hu =>
      ((hd u hu).inner ℝ (hasDerivAt_const u (γ' r)) ).congr_deriv (by simp)
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) (fun u hu => (hder u hu).continuousAt
      |>.continuousWithinAt) fun u hu => ?_
    have hu' : u ∈ Icc a b := interior_subset hu
    rw [(hder u hu').deriv]
    have hsplit : inner ℝ (γ' u) (γ' r) =
        ‖γ' r‖ ^ 2 + inner ℝ (γ' u - γ' r) (γ' r) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hcs : |inner ℝ (γ' u - γ' r) (γ' r)| ≤ ‖γ' u - γ' r‖ * ‖γ' r‖ :=
      abs_real_inner_le_norm _ _
    have h1 := hclose u hu' r hr
    have h2 := hlow r hr
    have hpos : 0 < ‖γ' r‖ := hm.trans_le h2
    rw [hsplit]
    nlinarith [neg_abs_le (inner ℝ (γ' u - γ' r) (γ' r)), norm_nonneg (γ' u - γ' r)]
  intro s hs t ht hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hmono s hs hs ht h
    simp [hst] at this
  · have := hmono t ht ht hs h
    simp [hst] at this

/-- **Short-segment injectivity.** A `C¹` curve with nonvanishing velocity is injective on every
subinterval of `[a, b]` of length at most some `ε > 0`. -/
theorem exists_injOn_short {γ : ℝ → R2} (hγ : ContDiff ℝ 1 γ) (hne : ∀ t, deriv γ t ≠ 0)
    (a b : ℝ) : ∃ ε > 0, ∀ c d : ℝ, a ≤ c → d ≤ b → d - c ≤ ε → InjOn γ (Icc c d) := by
  have hcd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  -- a lower bound for the speed on `[a, b]`
  obtain ⟨m, hm, hlow⟩ : ∃ m > 0, ∀ t ∈ Icc a b, m ≤ ‖deriv γ t‖ := by
    rcases (Icc a b).eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne' hcd.norm.continuousOn
    exact ⟨‖deriv γ t₀‖, norm_pos_iff.mpr (hne t₀), fun t ht => hmin ht⟩
  -- uniform continuity of the velocity on `[a, b]`
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) hcd.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε, hε, hδ⟩ := huc m hm
  refine ⟨ε / 2, half_pos hε, fun c d hac hdb hlen => ?_⟩
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  refine injOn_of_deriv_close (γ' := deriv γ) (m := m)
    (fun t _ => (hγ.differentiable one_ne_zero t).hasDerivAt) (fun t ht => hlow t (hsub ht)) hm
    fun s hs t ht => ?_
  rw [← dist_eq_norm]
  refine hδ s (hsub hs) t (hsub ht) ?_
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

end MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D
