/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D

/-!
# The overlap of two thin tube pieces lies in the crossing patches (DKLS gluing, piece G5 part A)

Let `Φ : ℝ × ℝ → ℝ²` be a continuous tube chart, `γ t = Φ (t, 0)` its centre curve, and take two
parameter boxes `[a₁, b₁] × [-δ₁, δ₁]` and `[a₂, b₂] × [-δ₂, δ₂]`. If every crossing
`Φ (t₁, 0) = Φ (t₂, 0)` with `tᵢ ∈ [aᵢ, bᵢ]` lies in one of finitely many open sets `U i`, then for
`δ₁, δ₂` small enough the whole overlap `Φ(S₁) ∩ Φ(S₂)` of the two tube pieces lies in `⋃ U i`
(`exists_delta_overlap_subset`). The proof is compactness: the set of parameter pairs with equal
images outside `⋃ U i` and `|sᵢ| ≤ 1` is compact, and the transverse size `max |s₁| |s₂|` has a
positive minimum on it, because a pair with `s₁ = s₂ = 0` is a crossing, which is covered.

`exists_crossingPatches` combines this with the G4 bridge `exists_transversalPatch_of_tubeCrossing`:
for two inverse charts `Θ₁, Θ₂` of one `C¹` tube chart, finitely many crossings, all interior and
transversal, give finitely many transversal patches of `crossPair Θ₁ Θ₂` with one Jacobian bound
`κ > 0` that cover the overlap once `δ ≤ δ₀`. This is the `hcover` / `hpatch` input of
`cutBeam_cross_integral_le`. Finiteness and transversality of the crossings are G3's
`crossingSet_finite` and `crossing_transversal`.

Known mathematics (Dos Santos Ferreira-Kurylev-Lassas-Salo 2016, Sec. 4); formalization only.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D

open Set Filter Topology
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D

/-- **Thin tube pieces overlap only near the crossings.** Let `Φ` be continuous and let the open
sets `U i` (`i ∈ P`, finite) contain every crossing point `Φ (t₁, 0) = Φ (t₂, 0)`,
`tᵢ ∈ [aᵢ, bᵢ]`. Then there is `δ₀ > 0` such that for all `δ₁, δ₂ ≤ δ₀` the two tube pieces
`Φ([aᵢ, bᵢ] × [-δᵢ, δᵢ])` meet only inside `⋃ i ∈ P, U i`. -/
theorem exists_delta_overlap_subset {Φ : ℝ × ℝ → R2} (hΦ : Continuous Φ)
    {a₁ b₁ a₂ b₂ : ℝ} {ι : Type*} {P : Finset ι} {U : ι → Set R2}
    (hU : ∀ i ∈ P, IsOpen (U i))
    (hcov : ∀ t₁ ∈ Icc a₁ b₁, ∀ t₂ ∈ Icc a₂ b₂, Φ (t₁, 0) = Φ (t₂, 0) →
      Φ (t₁, 0) ∈ ⋃ i ∈ P, U i) :
    ∃ δ₀ > 0, ∀ δ₁ δ₂ : ℝ, δ₁ ≤ δ₀ → δ₂ ≤ δ₀ →
      Φ '' (Icc a₁ b₁ ×ˢ Icc (-δ₁) δ₁) ∩ Φ '' (Icc a₂ b₂ ×ˢ Icc (-δ₂) δ₂) ⊆ ⋃ i ∈ P, U i := by
  set W : Set R2 := ⋃ i ∈ P, U i with hWdef
  have hW : IsOpen W := isOpen_biUnion hU
  set S₁ : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc (-1 : ℝ) 1
  set S₂ : Set (ℝ × ℝ) := Icc a₂ b₂ ×ˢ Icc (-1 : ℝ) 1
  -- the bad set: equal images outside `W`
  set Bad : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (S₁ ×ˢ S₂) ∩ ({z | Φ z.1 = Φ z.2} ∩ {z | Φ z.1 ∈ Wᶜ}) with hBad
  have hBc : IsCompact Bad := by
    refine ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
    exact (isClosed_eq (hΦ.comp continuous_fst) (hΦ.comp continuous_snd)).inter
      (hW.isClosed_compl.preimage (hΦ.comp continuous_fst))
  set h : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => max |z.1.2| |z.2.2| with hh
  have hhc : Continuous h :=
    (continuous_snd.comp continuous_fst).abs.max (continuous_snd.comp continuous_snd).abs
  -- a point of the overlap outside `W`, with `δᵢ ≤ 1`, lies in `Bad` with `h ≤ max δ₁ δ₂`
  have hmem : ∀ δ₁ δ₂ : ℝ, δ₁ ≤ 1 → δ₂ ≤ 1 →
      ∀ y ∈ Φ '' (Icc a₁ b₁ ×ˢ Icc (-δ₁) δ₁) ∩ Φ '' (Icc a₂ b₂ ×ˢ Icc (-δ₂) δ₂), y ∉ W →
      ∃ z ∈ Bad, h z ≤ max δ₁ δ₂ := by
    rintro δ₁ δ₂ h₁ h₂ y ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, hp₂y⟩⟩ hy
    refine ⟨(p₁, p₂), ⟨⟨⟨hp₁.1, ?_, ?_⟩, ⟨hp₂.1, ?_, ?_⟩⟩, hp₂y.symm, hy⟩, ?_⟩
    · linarith [hp₁.2.1]
    · linarith [hp₁.2.2]
    · linarith [hp₂.2.1]
    · linarith [hp₂.2.2]
    · exact max_le_max (abs_le.2 hp₁.2) (abs_le.2 hp₂.2)
  by_cases hne : Bad.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hBc.exists_isMinOn hne hhc.continuousOn
    have hm : 0 < h z₀ := by
      by_contra hle
      push Not at hle
      have h1 : z₀.1.2 = 0 := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans hle)
        (abs_nonneg _))
      have h2 : z₀.2.2 = 0 := abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans hle)
        (abs_nonneg _))
      obtain ⟨⟨hz₁, hz₂⟩, heq, hout⟩ := hz₀
      have e₁ : z₀.1 = (z₀.1.1, 0) := Prod.ext rfl h1
      have e₂ : z₀.2 = (z₀.2.1, 0) := Prod.ext rfl h2
      have hc : Φ (z₀.1.1, 0) = Φ (z₀.2.1, 0) := by rw [← e₁, ← e₂]; exact heq
      have := hcov z₀.1.1 hz₁.1 z₀.2.1 hz₂.1 hc
      rw [← e₁] at this
      exact hout this
    refine ⟨min (h z₀ / 2) 1, lt_min (half_pos hm) one_pos, fun δ₁ δ₂ hδ₁ hδ₂ y hy => ?_⟩
    by_contra hyW
    obtain ⟨z, hz, hzle⟩ := hmem δ₁ δ₂ (hδ₁.trans (min_le_right _ _))
      (hδ₂.trans (min_le_right _ _)) y hy hyW
    have h3 : h z₀ ≤ h z := hmin hz
    have h4 : max δ₁ δ₂ ≤ h z₀ / 2 := max_le (hδ₁.trans (min_le_left _ _))
      (hδ₂.trans (min_le_left _ _))
    linarith
  · refine ⟨1, one_pos, fun δ₁ δ₂ hδ₁ hδ₂ y hy => ?_⟩
    by_contra hyW
    obtain ⟨z, hz, -⟩ := hmem δ₁ δ₂ hδ₁ hδ₂ y hy hyW
    exact hne ⟨z, hz⟩

/-- A transversal patch with Jacobian bound `κ'` is one for every smaller `κ`. -/
lemma isTransversalPatch_mono_kappa
    {F : R2 → R2} {F' : R2 → (R2 →L[ℝ] R2)} {κ κ' : ℝ} {U : Set R2}
    (hp : IsTransversalPatch F F' κ' U) (hκ : κ ≤ κ') :
    IsTransversalPatch F F' κ U :=
  ⟨hp.measurableSet, hp.hasFDerivWithinAt, hp.injOn, fun y hy => hκ.trans (hp.det_ge y hy)⟩

/-- **Crossing patches for two pieces of one tube (DKLS G5, part A).** Let `Θ₁, Θ₂` be inverse
charts of one `C¹` tube chart `Φ` on `[aᵢ, bᵢ] × [-δᵢ, δᵢ]`. Suppose the crossings
`Φ (t₁, 0) = Φ (t₂, 0)`, `tᵢ ∈ [aᵢ, bᵢ]`, are finitely many, all with `tᵢ ∈ (aᵢ, bᵢ)`, and
transversal. Then there are finitely many transversal patches of `crossPair Θ₁ Θ₂` with one
Jacobian bound `κ > 0`, and `δ₀ ∈ (0, min δ₁ δ₂]` such that for all `δ₁', δ₂' ≤ δ₀` the overlap of
the two thinned tube pieces lies in the union of the patches. -/
theorem exists_crossingPatches {μ₁ μ₂ : R2 → ℝ} {Φ : ℝ × ℝ → R2} (hΦ : ContDiff ℝ 1 Φ)
    {a₁ b₁ δ₁ C₁ D₁ a₂ b₂ δ₂ C₂ D₂ : ℝ} {β₁ β₂ : ℝ → ℝ} {Θ₁ Θ₂ : R2 → ℝ × ℝ}
    {V₁ V₂ : Set R2} (hT₁ : TubeInverseChart μ₁ Φ a₁ b₁ δ₁ C₁ D₁ β₁ Θ₁ V₁)
    (hT₂ : TubeInverseChart μ₂ Φ a₂ b₂ δ₂ C₂ D₂ β₂ Θ₂ V₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hfin : {q : ℝ × ℝ | q.1 ∈ Icc a₁ b₁ ∧ q.2 ∈ Icc a₂ b₂ ∧ Φ (q.1, 0) = Φ (q.2, 0)}.Finite)
    (hint : ∀ t₁ ∈ Icc a₁ b₁, ∀ t₂ ∈ Icc a₂ b₂, Φ (t₁, 0) = Φ (t₂, 0) →
      t₁ ∈ Ioo a₁ b₁ ∧ t₂ ∈ Ioo a₂ b₂)
    (htr : ∀ t₁ ∈ Icc a₁ b₁, ∀ t₂ ∈ Icc a₂ b₂, Φ (t₁, 0) = Φ (t₂, 0) →
      LinearIndependent ℝ ![fderiv ℝ Φ (t₁, 0) (1, 0), fderiv ℝ Φ (t₂, 0) (1, 0)]) :
    ∃ (P : Finset (ℝ × ℝ)) (U : ℝ × ℝ → Set R2) (κ : ℝ), 0 < κ ∧
      (∀ q ∈ P, IsTransversalPatch (crossPair Θ₁ Θ₂) (fderiv ℝ (crossPair Θ₁ Θ₂)) κ (U q)) ∧
      ∃ δ₀ > 0, δ₀ ≤ δ₁ ∧ δ₀ ≤ δ₂ ∧ ∀ δ₁' δ₂' : ℝ, δ₁' ≤ δ₀ → δ₂' ≤ δ₀ →
        Φ '' (Icc a₁ b₁ ×ˢ Icc (-δ₁') δ₁') ∩ Φ '' (Icc a₂ b₂ ×ˢ Icc (-δ₂') δ₂') ⊆
          ⋃ q ∈ P, U q := by
  set Z := hfin.toFinset with hZ
  -- one patch per crossing
  have hex : ∀ q : ℝ × ℝ, ∃ (Uq : Set R2) (κq : ℝ), q ∈ Z → IsOpen Uq ∧ Φ (q.1, 0) ∈ Uq ∧
      0 < κq ∧ IsTransversalPatch (crossPair Θ₁ Θ₂) (fderiv ℝ (crossPair Θ₁ Θ₂)) κq Uq := by
    intro q
    by_cases hq : q ∈ Z
    · rw [hZ, Set.Finite.mem_toFinset] at hq
      obtain ⟨h1, h2, hc⟩ := hq
      obtain ⟨ht₁, ht₂⟩ := hint q.1 h1 q.2 h2 hc
      obtain ⟨Uq, hUo, hUm, κq, hκq, hp⟩ := exists_transversalPatch_of_tubeCrossing hT₁ hT₂ hΦ
        ht₁ ht₂ hδ₁ hδ₂ hc (htr q.1 h1 q.2 h2 hc)
      exact ⟨Uq, κq, fun _ => ⟨hUo, hUm, hκq, hp⟩⟩
    · exact ⟨∅, 1, fun h => absurd h hq⟩
  choose U κf hUκ using hex
  -- one Jacobian bound for all patches
  obtain ⟨κ, hκ, hκle⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ q ∈ Z, κ ≤ κf q := by
    by_cases hZn : Z.Nonempty
    · refine ⟨Z.inf' hZn κf, (Finset.lt_inf'_iff hZn).2 fun q hq => (hUκ q hq).2.2.1,
        fun q hq => Finset.inf'_le _ hq⟩
    · exact ⟨1, one_pos, fun q hq => absurd ⟨q, hq⟩ hZn⟩
  -- the overlap lies in the patches once `δ` is small
  obtain ⟨δ₀, hδ₀, hsub⟩ := exists_delta_overlap_subset (P := Z) (U := U) hΦ.continuous
    (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) (fun q hq => (hUκ q hq).1)
    (fun t₁ h₁ t₂ h₂ hc => by
      have hq : (t₁, t₂) ∈ Z := by
        rw [hZ, Set.Finite.mem_toFinset]; exact ⟨h₁, h₂, hc⟩
      exact mem_iUnion₂.2 ⟨(t₁, t₂), hq, (hUκ _ hq).2.1⟩)
  refine ⟨Z, U, κ, hκ, fun q hq => isTransversalPatch_mono_kappa (hUκ q hq).2.2.2 (hκle q hq),
    min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    fun δ₁' δ₂' h₁ h₂ => hsub δ₁' δ₂' (h₁.trans (min_le_left _ _))
      (h₂.trans (min_le_left _ _))⟩

/-! ## A beam piece does not depend on the chart -/

/-- **Chart independence.** Two inverse charts of one tube chart `Φ`, the second on a larger strip
`[a', b'] × [-δ', δ'] ⊇ [a, b] × [-δ, δ]`, give the same beam profile for an amplitude vanishing
off `[a, b]` and a cutoff vanishing off `[-δ, δ]`. (Used for neighbouring pieces: both are beams of
the chart on the union of their intervals.) -/
theorem cutW_eq_of_strip_subset {μ μ' : R2 → ℝ} {Φ : ℝ × ℝ → R2}
    {a b δ C C₂ a' b' δ' C' C₂' : ℝ} {β β' : ℝ → ℝ} {Θ Θ' : R2 → ℝ × ℝ} {V V' : Set R2}
    (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hT' : TubeInverseChart μ' Φ a' b' δ' C' C₂' β' Θ' V')
    (hab : Icc a b ⊆ Icc a' b') (hδ : δ ≤ δ') {τ : ℝ} {H : ℝ → ℂ} {χ : ℝ → ℝ} {A : ℝ → ℂ}
    (hχs : ∀ s, s ∉ Icc (-δ) δ → χ s = 0) (hAs : ∀ t, t ∉ Icc a b → A t = 0) :
    cutW τ H χ A Θ V = cutW τ H χ A Θ' V' := by
  have hS : Icc a b ×ˢ Icc (-δ) δ ⊆ Icc a' b' ×ˢ Icc (-δ') δ' := fun p hp =>
    ⟨hab hp.1, by linarith [hp.2.1], hp.2.2.trans hδ⟩
  funext y
  by_cases hy : y ∈ Φ '' (Icc a b ×ˢ Icc (-δ) δ)
  · obtain ⟨p, hp, rfl⟩ := hy
    have hV : Φ p ∈ V := hT.image_subset ⟨p, hp, rfl⟩
    have hV' : Φ p ∈ V' := hT'.image_subset ⟨p, hS hp, rfl⟩
    unfold cutW
    simp only [hV, hV', ↓reduceIte, hT.left_inv p hp, hT'.left_inv p (hS hp)]
  · rw [cutW_eq_zero hT hχs hAs hy]
    unfold cutW
    split_ifs with hV'
    · have h0 : cutAmp χ A (Θ' y) = 0 := by
        by_contra hne
        unfold cutAmp at hne
        have h1 : (Θ' y).1 ∈ Icc a b := by
          by_contra h; exact hne (by rw [hAs _ h]; simp)
        have h2 : (Θ' y).2 ∈ Icc (-δ) δ := by
          by_contra h; exact hne (by rw [hχs _ h]; simp)
        exact hy ⟨Θ' y, ⟨h1, h2⟩, hT'.right_inv y hV'⟩
      rw [h0, mul_zero]
    · rfl

/-- `cutBeam` form of `cutW_eq_of_strip_subset`. -/
theorem cutBeam_eq_of_strip_subset {μ μ' : R2 → ℝ} {Φ : ℝ × ℝ → R2}
    {a b δ C C₂ a' b' δ' C' C₂' : ℝ} {β β' : ℝ → ℝ} {Θ Θ' : R2 → ℝ × ℝ} {V V' : Set R2}
    (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hT' : TubeInverseChart μ' Φ a' b' δ' C' C₂' β' Θ' V')
    (hab : Icc a b ⊆ Icc a' b') (hδ : δ ≤ δ') {τ lam : ℝ} {H : ℝ → ℂ} {χ : ℝ → ℝ}
    {A : ℝ → ℂ} (hχs : ∀ s, s ∉ Icc (-δ) δ → χ s = 0) (hAs : ∀ t, t ∉ Icc a b → A t = 0) :
    cutBeam τ lam H χ A Θ V = cutBeam τ lam H χ A Θ' V' := by
  funext x
  unfold cutBeam
  rw [cutW_eq_of_strip_subset hT hT' hab hδ hχs hAs]

end MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D
