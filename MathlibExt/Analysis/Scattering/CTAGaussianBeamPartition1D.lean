/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A gluing partition of unity with breakpoints away from given points (DKLS gluing, G5 part B)

The glued Gaussian beam of `CTAGaussianBeamGlue3D` needs a partition `ηⱼ` of `1` on `[a', b']`
by smooth functions supported on short intervals `[taⱼ, tbⱼ]`, such that the *breakpoints* (the
points where some `ηⱼ' ≠ 0`) and the interval ends stay a fixed distance `m > 0` away from a given
finite set `Z` (the crossing parameters of the geodesic, finitely many by G3).

`exists_gluing_partition` builds one from `Real.smoothTransition`: knots `uᵢ = c + i h + θ`,
pieces `ηⱼ(t) = S((t - uⱼ)/w) - S((t - uⱼ₊₁)/w)` (a telescoping sum), and a shift `θ ∈ [0, h]`
chosen off finitely many short bad intervals (a Lebesgue-measure count). Only neighbouring pieces
overlap, neighbours span at most `3h`, and pieces two or more apart are disjoint.

Standard construction; formalization only.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D

open Set Filter Topology MeasureTheory

/-- One piece of the telescoping partition: `S((t - u)/w) - S((t - v)/w)`. -/
noncomputable def stepPiece (w u v t : ℝ) : ℝ :=
  Real.smoothTransition ((t - u) / w) - Real.smoothTransition ((t - v) / w)

lemma contDiff_stepPiece (w u v : ℝ) {n : ℕ∞} : ContDiff ℝ n (stepPiece w u v) := by
  unfold stepPiece
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const w)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const w))

lemma stepPiece_nonneg {w u v : ℝ} (hw : 0 < w) (huv : u ≤ v) (t : ℝ) :
    0 ≤ stepPiece w u v t := by
  unfold stepPiece
  have : (t - v) / w ≤ (t - u) / w := div_le_div_of_nonneg_right (by linarith) hw.le
  linarith [Real.smoothTransition.monotone this]

lemma stepPiece_eq_zero {w u v : ℝ} (hw : 0 < w) (huv : u ≤ v) {t : ℝ}
    (ht : t ∉ Icc u (v + w)) : stepPiece w u v t = 0 := by
  unfold stepPiece
  rcases not_and_or.mp ht with h | h
  · push Not at h
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le),
      sub_zero]
  · push Not at h
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith)), sub_self]

/-- Off `[u, u + w]`, `t ↦ S((t - u)/w)` is locally constant. -/
lemma step_eventuallyEq_const {w u t : ℝ} (hw : 0 < w) (ht : t ∉ Icc u (u + w)) :
    ∃ c : ℝ, (fun x => Real.smoothTransition ((x - u) / w)) =ᶠ[𝓝 t] fun _ => c := by
  rcases not_and_or.mp ht with h | h
  · push Not at h
    refine ⟨0, ?_⟩
    filter_upwards [Iio_mem_nhds h] with x hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Iio.mp hx]) hw.le)
  · push Not at h
    refine ⟨1, ?_⟩
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact Real.smoothTransition.one_of_one_le
      ((one_le_div hw).2 (by linarith [mem_Ioi.mp hx]))

/-- `stepPiece' = 0` off the two transition windows `[u, u + w]`, `[v, v + w]`. -/
lemma deriv_stepPiece_eq_zero {w u v t : ℝ} (hw : 0 < w) (hu : t ∉ Icc u (u + w))
    (hv : t ∉ Icc v (v + w)) : deriv (stepPiece w u v) t = 0 := by
  obtain ⟨c₁, h₁⟩ := step_eventuallyEq_const hw hu
  obtain ⟨c₂, h₂⟩ := step_eventuallyEq_const hw hv
  have h : stepPiece w u v =ᶠ[𝓝 t] fun _ => c₁ - c₂ := by
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    simp only [stepPiece] at *
    rw [hx₁, hx₂]
  rw [h.deriv_eq]
  simp

/-- Telescoping: `∑_{j < n} stepPiece w (u j) (u (j+1)) = S((t - u 0)/w) - S((t - u n)/w)`. -/
lemma sum_stepPiece (w : ℝ) (u : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    ∑ j : Fin n, stepPiece w (u j) (u ((j : ℕ) + 1)) t =
      Real.smoothTransition ((t - u 0) / w) - Real.smoothTransition ((t - u n) / w) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => stepPiece w (u j) (u (j + 1)) t) n]
  exact Finset.sum_range_sub' (fun i => Real.smoothTransition ((t - u i) / w)) n

/-- **Avoiding finitely many short intervals.** If `N` closed intervals of length `ℓ` have total
length `N ℓ < h`, some `θ ∈ [0, h]` lies in none of them. -/
lemma exists_mem_Icc_not_mem {ι : Type*} (S : Finset ι) (lo : ι → ℝ) {ℓ h : ℝ} (hℓ : 0 ≤ ℓ)
    (hlt : S.card * ℓ < h) : ∃ θ ∈ Icc 0 h, ∀ q ∈ S, θ ∉ Icc (lo q) (lo q + ℓ) := by
  by_contra hcon
  push Not at hcon
  have hcov : Icc 0 h ⊆ ⋃ q ∈ S, Icc (lo q) (lo q + ℓ) := fun θ hθ => by
    obtain ⟨q, hq, hm⟩ := hcon θ hθ
    exact mem_iUnion₂.2 ⟨q, hq, hm⟩
  have h1 : volume (Icc (0 : ℝ) h) ≤ ∑ q ∈ S, volume (Icc (lo q) (lo q + ℓ)) :=
    (measure_mono hcov).trans (measure_biUnion_finset_le S _)
  simp only [Real.volume_Icc, add_sub_cancel_left, sub_zero, Finset.sum_const,
    nsmul_eq_mul] at h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

/-- **The gluing partition.** For `a' ≤ b'`, `h > 0` and a finite set `Z`, there are pieces
`[taⱼ, tbⱼ]` (`j < n`) of length `≤ 2h` inside `[a' - 2h, b' + 4h]`, smooth `ηⱼ ≥ 0` vanishing off
them with `∑ⱼ ηⱼ = 1` on `[a', b']`, such that neighbours span `≤ 3h`, pieces two or more apart are
disjoint, and every breakpoint (`ηⱼ' ≠ 0`) and every interval end is farther than `m > 0` from
`Z`. -/
theorem exists_gluing_partition {a' b' h : ℝ} (hab : a' ≤ b') (hh : 0 < h) (Z : Finset ℝ) :
    ∃ (n : ℕ) (ta tb : Fin n → ℝ) (η : Fin n → ℝ → ℝ) (m : ℝ), 0 < m ∧
      (∀ j, ta j < tb j) ∧ (∀ j, tb j - ta j ≤ 2 * h) ∧
      (∀ j, a' - 2 * h ≤ ta j ∧ tb j ≤ b' + 4 * h) ∧
      (∀ j k : Fin n, (j : ℕ) + 2 ≤ k → tb j < ta k) ∧
      (∀ j k : Fin n, (k : ℕ) = j + 1 → ta j < ta k ∧ ta k < tb j ∧ tb k - ta j ≤ 3 * h) ∧
      (∀ j, ContDiff ℝ 3 (η j)) ∧
      (∀ j t, t ∉ Icc (ta j) (tb j) → η j t = 0) ∧
      (∀ j t, 0 ≤ η j t) ∧
      (∀ t ∈ Icc a' b', ∑ j, η j t = 1) ∧
      (∀ j t, deriv (η j) t ≠ 0 → ∀ z ∈ Z, m < |t - z|) ∧
      (∀ j, ∀ z ∈ Z, m < |ta j - z| ∧ m < |tb j - z|) := by
  set c : ℝ := a' - 2 * h with hc
  set n : ℕ := ⌈(b' - c) / h⌉₊ with hn
  have hnc : b' ≤ c + n * h := by
    have h1 : (b' - c) / h ≤ n := Nat.le_ceil _
    rw [div_le_iff₀ hh] at h1; linarith
  have hnc' : c + n * h ≤ b' + h := by
    have h1 : (n : ℝ) < (b' - c) / h + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hh.le)
    have h2 : (n : ℝ) * h < ((b' - c) / h + 1) * h := mul_lt_mul_of_pos_right h1 hh
    rw [add_mul, div_mul_cancel₀ _ hh.ne'] at h2; linarith
  set N : ℝ := (n + 1) * (Z.card + 1) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; nlinarith [(Nat.cast_nonneg Z.card : (0 : ℝ) ≤ Z.card),
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set w : ℝ := h / (8 * N) with hw
  have hw0 : 0 < w := div_pos hh (by linarith)
  have hwh : w ≤ h / 8 := div_le_div_of_nonneg_left hh.le (by norm_num) (by linarith)
  -- the shift `θ`
  set S : Finset (ℕ × ℝ) := Finset.range (n + 1) ×ˢ Z with hS
  set lo : ℕ × ℝ → ℝ := fun q => q.2 - c - q.1 * h - w - 2 * w with hlo
  have hcard : (S.card : ℝ) * (5 * w) < h := by
    have hSc : (S.card : ℝ) = (n + 1) * Z.card := by
      rw [hS, Finset.card_product, Finset.card_range]; push_cast; ring
    rw [hSc]
    have h5 : (n + 1 : ℝ) * Z.card * (5 * w) ≤ N * (5 * w) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hN]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : N * (5 * w) = 5 * h / 8 := by
      rw [hw]; field_simp
    linarith
  obtain ⟨θ, hθ, hθS⟩ := exists_mem_Icc_not_mem S lo (by positivity) hcard
  set u : ℕ → ℝ := fun i => c + i * h + θ with hu
  -- margins at the knots
  have hgood : ∀ i, i ≤ n → ∀ z ∈ Z, ∀ t ∈ Icc (u i) (u i + w), w < |t - z| := by
    intro i hi z hz t ht
    have hq : (i, z) ∈ S := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), hz⟩
    have hθn := hθS _ hq
    simp only [hlo, mem_Icc, not_and_or, not_le] at hθn
    simp only [hu] at ht
    rw [lt_abs]
    rcases hθn with h1 | h1
    · right; linarith [ht.2]
    · left; linarith [ht.1]
  have hgap : ∀ i, u (i + 1) = u i + h := fun i => by simp only [hu]; push_cast; ring
  refine ⟨n, fun j => u j, fun j => u ((j : ℕ) + 1) + w,
    fun j => stepPiece w (u j) (u ((j : ℕ) + 1)), w,
    hw0, fun j => ?_, fun j => ?_, fun j => ⟨?_, ?_⟩, fun j k hjk => ?_, fun j k hjk => ?_,
    fun j => contDiff_stepPiece _ _ _, fun j t ht => ?_, fun j t => ?_, fun t ht => ?_,
    fun j t hd z hz => ?_, fun j z hz => ⟨?_, ?_⟩⟩
  · dsimp only; rw [hgap]; linarith
  · dsimp only; rw [hgap]; linarith
  · simp only [hu]; nlinarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ j), hθ.1]
  · have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    simp only [hu]; push_cast; nlinarith [hθ.2]
  · have hk : ((j : ℕ) : ℝ) + 2 ≤ (k : ℕ) := by exact_mod_cast hjk
    simp only [hu]; push_cast; nlinarith
  · have hk : ((k : ℕ) : ℝ) = (j : ℕ) + 1 := by exact_mod_cast hjk
    simp only [hu]; rw [hk]; push_cast
    refine ⟨by linarith, by linarith, by nlinarith⟩
  · exact stepPiece_eq_zero hw0 (by rw [hgap]; linarith) ht
  · exact stepPiece_nonneg hw0 (by rw [hgap]; linarith) t
  · rw [sum_stepPiece]
    have h0 : 1 ≤ (t - u 0) / w := by
      rw [one_le_div hw0]; simp only [hu]; push_cast; linarith [ht.1, hθ.2]
    have hn' : (t - u n) / w ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp only [hu]; linarith [ht.2, hθ.1]) hw0.le
    rw [Real.smoothTransition.one_of_one_le h0, Real.smoothTransition.zero_of_nonpos hn', sub_zero]
  · have hj : (j : ℕ) + 1 ≤ n := j.isLt
    by_contra hm
    push Not at hm
    by_cases h1 : t ∈ Icc (u j) (u j + w)
    · exact absurd (hgood j (by omega) z hz t h1) (not_lt.2 hm)
    by_cases h2 : t ∈ Icc (u ((j : ℕ) + 1)) (u ((j : ℕ) + 1) + w)
    · exact absurd (hgood ((j : ℕ) + 1) hj z hz t h2) (not_lt.2 hm)
    exact hd (deriv_stepPiece_eq_zero hw0 h1 h2)
  · exact hgood j (by have := j.isLt; omega) z hz _ ⟨le_rfl, by linarith⟩
  · exact hgood ((j : ℕ) + 1) j.isLt z hz _ ⟨by linarith, le_rfl⟩

end MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D
