/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamPairIntegral3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D

/-!
# Curved DKSU Calderón for non-trapping metrics with self-crossing geodesics (DKLS gluing G5)

`CTAGaussianBeamSimplePairs3D.dksu_curved_calderon_3D_simple` proves the curved 3D anisotropic
Calderón theorem for **simple** metrics: every trajectory over `[-L, L]²` is injective on a window
whose ends lie outside `[-L, L]²`. This file removes injectivity. The hypothesis is now
`HasNonTrappingExit L`: every trajectory starting over the closed square `[-L, L]²` leaves it for
good, forwards and backwards. Trajectories may cross themselves, any finite number of times, as in
Dos Santos Ferreira–Kurylev–Lassas–Salo (2016), Sec. 4.

## Construction

On the reversed trajectory `γ(t) = xy2 (φ_{-t} p)`, over a window `[a, b]` whose ends lie outside
`[-L, L]²`:

* the crossings of `γ` on `[a, b]` are finitely many and transversal (`CTAGaussianBeamCrossings3D`,
  with non-trapping excluding periods);
* `exists_gluing_partition` cuts `[a, b]` into short pieces with smooth weights `ηⱼ`, breakpoints
  and piece ends away from all crossing parameters;
* every piece, and the union of every two neighbouring pieces, is short enough for `γ` to be
  injective, so it carries an inverse tube chart (`exists_tubeInverseChart_cutoff_of_fermi`, one
  curvature coefficient `β` for all charts);
* the glued beams `∑ⱼ cutBeam(ηⱼ α)` of `CTAGaussianBeamGlue3D` give items (i)–(iii) of
  `HasCTABeamPairs`; the placement hypotheses `hwin` and `hbreak` of that file are
  `exists_glued_pieces`;
* in the pairing, neighbouring pieces are beams of one chart, so `tendsto_cutBeam_pair_integral`
  applies; pieces two or more apart meet only near transversal crossings (`exists_crossingPatches`),
  so their cross terms vanish (`tendsto_cutBeam_cross_integral`). The surviving weights add up to
  `(∑ⱼ ηⱼ)² = 1`, which gives the X-ray transform (`tendsto_gluedBeam_pair_integral`).

## Main results

* `HasNonTrappingExit`: the non-trapping hypothesis.
* `exists_glued_pieces`: pieces, charts and weights with the gluing hypotheses.
* `tendsto_gluedBeam_pair_integral`: the leading term of a glued beam pair.
* `hasCTABeamPairs_of_nonTrapping`: `HasNonTrappingExit` ⇒ `HasCTABeamPairs`.
* `dksu_curved_calderon_3D_nontrapping_selfcrossing`: the capstone.

Known mathematics (DKSU 2009, DKLS 2016); formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D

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

/-! ## The non-trapping hypothesis -/

/-- **Non-trapping over `[-L, L]²`.** Every trajectory `γ(t) = xy2 (φ_t p)` with `|p₀|, |p₁| ≤ L`
leaves the closed square `[-L, L]²` (the shadow of `Q_{2L}`) for good, forwards and backwards.
Trajectories may cross themselves. -/
def HasNonTrappingExit (L : ℝ) {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ)) : Prop :=
  ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L → ∃ a' b' : ℝ,
    (∀ t, t ≤ a' →
      ¬ (|xy2 (geodesicFlow2D hM hK t p) 0| ≤ L ∧ |xy2 (geodesicFlow2D hM hK t p) 1| ≤ L)) ∧
    (∀ t, b' ≤ t →
      ¬ (|xy2 (geodesicFlow2D hM hK t p) 0| ≤ L ∧ |xy2 (geodesicFlow2D hM hK t p) 1| ≤ L))

/-! ## Small tools -/

/-- A finite family of positive numbers has a positive lower bound. -/
lemma exists_pos_le_of_finite {ι : Type*} [Finite ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ δ > 0, ∀ i, δ ≤ d i := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty d,
      (Finset.lt_inf'_iff _).2 fun i _ => hd i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩

/-- `![v, w]` independent ⇒ `![w, v]` independent. -/
lemma linearIndependent_pair_swap {v w : R2} (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![w, v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  obtain ⟨h1, h2⟩ := h t s (by rw [add_comm]; exact hst)
  exact ⟨h2, h1⟩

/-- `![v, w]` independent ⇒ `![-v, -w]` independent. -/
lemma linearIndependent_pair_neg {v w : R2} (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![-v, -w] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  obtain ⟨h1, h2⟩ := h (-s) (-t) (by rw [neg_smul, neg_smul, ← smul_neg, ← smul_neg]; exact hst)
  exact ⟨neg_eq_zero.mp h1, neg_eq_zero.mp h2⟩

/-- **Thin tubes over non-coinciding compact sets are disjoint.** If `Φ (t₁, 0) ≠ Φ (t₂, 0)` for
all `t₁ ∈ K₁`, `t₂ ∈ K₂` (compact), then `Φ (t₁, s₁) ≠ Φ (t₂, s₂)` for all small `|s₁|, |s₂|`. -/
theorem exists_thin_ne {Φ : ℝ × ℝ → R2} (hΦ : Continuous Φ) {K₁ K₂ : Set ℝ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hne : ∀ t₁ ∈ K₁, ∀ t₂ ∈ K₂, Φ (t₁, 0) ≠ Φ (t₂, 0)) :
    ∃ δ > 0, ∀ t₁ ∈ K₁, ∀ s₁ ∈ Icc (-δ) δ, ∀ t₂ ∈ K₂, ∀ s₂ ∈ Icc (-δ) δ,
      Φ (t₁, s₁) ≠ Φ (t₂, s₂) := by
  set K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (K₁ ×ˢ ({0} : Set ℝ)) ×ˢ (K₂ ×ˢ ({0} : Set ℝ)) with hKdef
  have hKc : IsCompact K :=
    (hK₁.prod isCompact_singleton).prod (hK₂.prod isCompact_singleton)
  have hO : IsOpen {z : (ℝ × ℝ) × (ℝ × ℝ) | Φ z.1 ≠ Φ z.2} :=
    isOpen_ne_fun (hΦ.comp continuous_fst) (hΦ.comp continuous_snd)
  have hsub : K ⊆ {z : (ℝ × ℝ) × (ℝ × ℝ) | Φ z.1 ≠ Φ z.2} := by
    rintro ⟨⟨t₁, s₁⟩, ⟨t₂, s₂⟩⟩ ⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩
    have e1 : s₁ = 0 := hs1
    have e2 : s₂ = 0 := hs2
    subst e1 e2
    exact hne t₁ h1 t₂ h2
  obtain ⟨δ, hδ, hth⟩ := hKc.exists_cthickening_subset_open hO hsub
  refine ⟨δ, hδ, fun t₁ h1 s₁ hs₁ t₂ h2 s₂ hs₂ => ?_⟩
  have hmem : ((t₁, s₁), (t₂, s₂)) ∈ cthickening δ K := by
    refine mem_cthickening_of_dist_le _ ((t₁, 0), (t₂, 0)) _ _ ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩⟩ ?_
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq,
      Real.dist_eq, sub_zero, sub_zero]
    exact max_le (max_le hδ.le (abs_le.mpr ⟨hs₁.1, hs₁.2⟩))
      (max_le hδ.le (abs_le.mpr ⟨hs₂.1, hs₂.2⟩))
  exact hth hmem

/-- Along `s = 0` the tube chart has velocity `γ'`. -/
lemma fderiv_tubeChart_one_zero {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}
    (h : IsTubeGeodesic μ γ θ) (t : ℝ) :
    fderiv ℝ (tubeChart μ γ θ) (t, 0) (1, 0) = deriv γ t := by
  have hd : HasFDerivAt (tubeChart μ γ θ) (fderiv ℝ (tubeChart μ γ θ) (t, 0)) (t, 0) :=
    ((h.contDiff_tubeChart.differentiable (by norm_num)) (t, 0)).hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  have hcomp := hd.comp_hasDerivAt t hc
  have he : (tubeChart μ γ θ ∘ fun s : ℝ => (s, (0 : ℝ))) = γ := by
    funext s; simp
  rw [he] at hcomp
  exact hcomp.deriv.symm

/-! ## Pieces, charts and weights -/

/-- Coincidences of a curve at two distinct times of `[a, b]` put both times in the coordinate
set of the crossing set. -/
lemma mem_coords_of_eq {γ : ℝ → R2} {a b : ℝ} (hfin : (crossingSet γ a b).Finite) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) (hne : t₁ ≠ t₂) (heq : γ t₁ = γ t₂) :
    t₁ ∈ hfin.toFinset.image Prod.fst ∪ hfin.toFinset.image Prod.snd ∧
      t₂ ∈ hfin.toFinset.image Prod.fst ∪ hfin.toFinset.image Prod.snd := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hq : (t₁, t₂) ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨h₁, h₂, hlt, heq⟩
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hq),
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hq)⟩
  · have hq : (t₂, t₁) ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨h₂, h₁, hlt, heq.symm⟩
    exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hq),
      Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hq)⟩

/-- Coincidences at distinct times are transversal, in either order. -/
lemma linearIndependent_of_eq {γ : ℝ → R2} {a b : ℝ}
    (htrans : ∀ q ∈ crossingSet γ a b, LinearIndependent ℝ ![deriv γ q.1, deriv γ q.2])
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) (hne : t₁ ≠ t₂) (heq : γ t₁ = γ t₂) :
    LinearIndependent ℝ ![deriv γ t₁, deriv γ t₂] := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact htrans (t₁, t₂) ⟨h₁, h₂, hlt, heq⟩
  · exact linearIndependent_pair_swap (htrans (t₂, t₁) ⟨h₂, h₁, hlt, heq.symm⟩)

/-- **The gluing data (DKLS G5, steps B4-B5).** Let `γ` be a tube geodesic with non-vanishing
velocity, and `[a, b] ⊇ [u, v]` a window such that `γ` lies outside the closed set `F` on
`[a, u] ∪ [v, b]`, with finitely many crossings on `[a, b]`, all transversal. Then there are
pieces `[taⱼ, tbⱼ] ⊆ [a, b]` with inverse tube charts `Θⱼ` on one common strip width `δ` and one
common `β`, smooth weights `ηⱼ` vanishing off the pieces with `∑ⱼ ηⱼ = 1` on `[u, v]`, such that

* pieces two or more apart are disjoint;
* a tube point of a piece over `F` has time in `(u, v)` (`hwin` of `gluedBeam_beam_bounds`);
* at a breakpoint (`ηⱼ' ≠ 0`) the tube chart has no other preimage on any piece (`hbreak`);
* every two neighbouring pieces lie in one interval of `[a, b]` with an inverse chart of width `δ`;
* the tube pieces of every two pieces two or more apart meet only in finitely many transversal
  patches of `crossPair Θⱼ Θₖ` (the `hpatch` / `hcover` input of `cutBeam_cross_integral_le`). -/
theorem exists_glued_pieces {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ} (hgeo : IsTubeGeodesic μ γ θ)
    (hne : ∀ t, deriv γ t ≠ 0) {a u v b : ℝ} (hau : a < u) (huv : u ≤ v) (hvb : v < b)
    {F : Set R2} (hF : IsClosed F) (hout : ∀ t ∈ Icc a u ∪ Icc v b, γ t ∉ F)
    (hfin : (crossingSet γ a b).Finite)
    (htrans : ∀ q ∈ crossingSet γ a b, LinearIndependent ℝ ![deriv γ q.1, deriv γ q.2]) :
    ∃ (n : ℕ) (ta tb : Fin n → ℝ) (η : Fin n → ℝ → ℝ) (δ : ℝ) (C C₂ : Fin n → ℝ)
      (β : ℝ → ℝ) (Θ : Fin n → R2 → ℝ × ℝ) (V : Fin n → Set R2), 0 < δ ∧ ContDiff ℝ 1 β ∧
      (∀ j, TubeInverseChart μ (tubeChart μ γ θ) (ta j) (tb j) δ (C j) (C₂ j) β (Θ j) (V j)) ∧
      (∀ j, 0 ≤ C j) ∧ (∀ j, ta j ≤ tb j) ∧ (∀ j, Icc (ta j) (tb j) ⊆ Icc a b) ∧
      (∀ j, ContDiff ℝ 3 (η j)) ∧ (∀ j t, t ∉ Icc (ta j) (tb j) → η j t = 0) ∧
      (∀ t ∈ Icc u v, ∑ j, η j t = 1) ∧
      (∀ j k : Fin n, (j : ℕ) + 2 ≤ k → tb j < ta k) ∧
      (∀ j, ∀ p ∈ pieceStrip ta tb δ j, tubeChart μ γ θ p ∈ F → p.1 ∈ Ioo u v) ∧
      (∀ j k, ∀ p ∈ pieceStrip ta tb δ j, ∀ q ∈ pieceStrip ta tb δ k,
        tubeChart μ γ θ p = tubeChart μ γ θ q → deriv (η j) p.1 ≠ 0 → p = q) ∧
      (∀ j k : Fin n, (j : ℕ) ≤ k + 1 → (k : ℕ) ≤ j + 1 →
        ∃ (lo hi C' C₂' : ℝ) (β' : ℝ → ℝ) (Θ' : R2 → ℝ × ℝ) (V' : Set R2),
          TubeInverseChart μ (tubeChart μ γ θ) lo hi δ C' C₂' β' Θ' V' ∧ lo ≤ hi ∧
          Icc (ta j) (tb j) ⊆ Icc lo hi ∧ Icc (ta k) (tb k) ⊆ Icc lo hi ∧
          Icc lo hi ⊆ Icc a b) ∧
      (∀ j k : Fin n, (j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j →
        ∃ (P : Finset (ℝ × ℝ)) (U : ℝ × ℝ → Set R2) (κ : ℝ), 0 < κ ∧
          (∀ q ∈ P, IsTransversalPatch (crossPair (Θ j) (Θ k))
            (fderiv ℝ (crossPair (Θ j) (Θ k))) κ (U q)) ∧
          tubeChart μ γ θ '' pieceStrip ta tb δ j ∩ tubeChart μ γ θ '' pieceStrip ta tb δ k ⊆
            ⋃ q ∈ P, U q) := by
  set Φ := tubeChart μ γ θ with hΦdef
  have hΦ1 : ContDiff ℝ 1 Φ := contDiff_one_tubeChart hgeo
  have hΦc : Continuous Φ := hΦ1.continuous
  have hγ1 : ContDiff ℝ 1 γ := hgeo.contDiff_gamma.of_le (by norm_num)
  have hΦγ : ∀ t, Φ (t, 0) = γ t := fun t => by rw [hΦdef, tubeChart_zero]
  -- the injectivity scale and the piece length
  obtain ⟨ε, hε, hinj⟩ := exists_injOn_short hγ1 hne a b
  set h : ℝ := min (ε / 3) (min ((u - a) / 2) ((b - v) / 4)) with hhdef
  have hh : 0 < h := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hh1 : h ≤ ε / 3 := min_le_left _ _
  have hh2 : h ≤ (u - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hh3 : h ≤ (b - v) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- the crossing coordinates and the partition
  set Z : Finset ℝ := hfin.toFinset.image Prod.fst ∪ hfin.toFinset.image Prod.snd with hZdef
  obtain ⟨n, ta, tb, η, m, hm, htab, hlen, hbd, hfar, hnb, hη3, hηs, -, hsum, hbrk, hend⟩ :=
    exists_gluing_partition huv hh Z
  have hsub : ∀ j, Icc (ta j) (tb j) ⊆ Icc a b := fun j =>
    Icc_subset_Icc (by linarith [(hbd j).1]) (by linarith [(hbd j).2])
  -- one curvature coefficient for all charts
  obtain ⟨δ0, hδ0, C0, hC0, β, hβ, hfermi⟩ := tube_fermi_strip_bounds hgeo a b
  have hchart : ∀ lo hi : ℝ, a ≤ lo → hi ≤ b → hi - lo ≤ ε →
      ∃ δ' > 0, ∃ C' ≥ 0, ∃ C₂' ≥ 0, ∃ Θ' : R2 → ℝ × ℝ, ∃ V' : Set R2,
        TubeInverseChart μ Φ lo hi δ' C' C₂' β Θ' V' := fun lo hi hlo hhi hl =>
    exists_tubeInverseChart_cutoff_of_fermi hgeo lo hi (Icc_subset_Icc hlo hhi)
      (hinj lo hi hlo hhi hl) hδ0 hC0 hβ hfermi
  -- charts on the pieces
  have hpc : ∀ j : Fin n, ∃ δ' > 0, ∃ C' ≥ 0, ∃ C₂' ≥ 0, ∃ Θ' : R2 → ℝ × ℝ, ∃ V' : Set R2,
      TubeInverseChart μ Φ (ta j) (tb j) δ' C' C₂' β Θ' V' := fun j =>
    hchart _ _ (hsub j ⟨le_rfl, (htab j).le⟩).1 (hsub j ⟨(htab j).le, le_rfl⟩).2
      (by linarith [hlen j])
  choose δp hδp Cp hCp C₂p hC₂p Θ V hTp using hpc
  -- charts on neighbouring unions
  have hnear : ∀ j k : Fin n, ∃ δ' : ℝ, 0 < δ' ∧ ((j : ℕ) ≤ k + 1 → (k : ℕ) ≤ j + 1 →
      ∃ C' C₂' : ℝ, ∃ Θ' : R2 → ℝ × ℝ, ∃ V' : Set R2,
        TubeInverseChart μ Φ (min (ta j) (ta k)) (max (tb j) (tb k)) δ' C' C₂' β Θ' V') := by
    intro j k
    by_cases hjk : (j : ℕ) ≤ k + 1 ∧ (k : ℕ) ≤ j + 1
    · have hl : max (tb j) (tb k) - min (ta j) (ta k) ≤ 3 * h := by
        rcases lt_trichotomy (j : ℕ) k with h1 | h1 | h1
        · have hk : (k : ℕ) = j + 1 := by omega
          obtain ⟨e1, -, e3⟩ := hnb j k hk
          rw [min_eq_left e1.le]
          have := max_le (show tb j ≤ ta j + 3 * h by linarith [hlen j])
            (show tb k ≤ ta j + 3 * h by linarith [e3])
          linarith
        · have : j = k := Fin.ext h1
          subst this
          rw [min_self, max_self]; linarith [hlen j]
        · have hk : (j : ℕ) = k + 1 := by omega
          obtain ⟨e1, -, e3⟩ := hnb k j hk
          rw [min_eq_right e1.le]
          have := max_le (show tb j ≤ ta k + 3 * h by linarith [e3])
            (show tb k ≤ ta k + 3 * h by linarith [hlen k])
          linarith
      obtain ⟨δ', hδ', C', -, C₂', -, Θ', V', hT'⟩ := hchart _ _
        (le_min (hsub j ⟨le_rfl, (htab j).le⟩).1 (hsub k ⟨le_rfl, (htab k).le⟩).1)
        (max_le (hsub j ⟨(htab j).le, le_rfl⟩).2 (hsub k ⟨(htab k).le, le_rfl⟩).2)
        (by linarith)
      exact ⟨δ', hδ', fun _ _ => ⟨C', C₂', Θ', V', hT'⟩⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hjk⟩
  choose δn hδn hTn using hnear
  -- coincidences between pieces two or more apart
  have hsep : ∀ j k : Fin n, (j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j →
      ∀ t₁ ∈ Icc (ta j) (tb j), ∀ t₂ ∈ Icc (ta k) (tb k), t₁ ≠ t₂ := by
    rintro j k (hjk | hjk) t₁ h₁ t₂ h₂ he
    · have := hfar j k hjk; linarith [h₁.2, h₂.1]
    · have := hfar k j hjk; linarith [h₁.1, h₂.2]
  -- crossing patches for pieces two or more apart
  have hpatch : ∀ j k : Fin n, ∃ (P : Finset (ℝ × ℝ)) (U : ℝ × ℝ → Set R2) (κ δ' : ℝ),
      0 < δ' ∧ ((j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j → 0 < κ ∧
        (∀ q ∈ P, IsTransversalPatch (crossPair (Θ j) (Θ k))
          (fderiv ℝ (crossPair (Θ j) (Θ k))) κ (U q)) ∧
        ∀ δ₁ δ₂ : ℝ, δ₁ ≤ δ' → δ₂ ≤ δ' →
          Φ '' (Icc (ta j) (tb j) ×ˢ Icc (-δ₁) δ₁) ∩ Φ '' (Icc (ta k) (tb k) ×ˢ Icc (-δ₂) δ₂) ⊆
            ⋃ q ∈ P, U q) := by
    intro j k
    by_cases hjk : (j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j
    · have hfin' : {q : ℝ × ℝ | q.1 ∈ Icc (ta j) (tb j) ∧ q.2 ∈ Icc (ta k) (tb k) ∧
          Φ (q.1, 0) = Φ (q.2, 0)}.Finite := by
        refine (hfin.union (hfin.image Prod.swap)).subset ?_
        rintro ⟨t₁, t₂⟩ ⟨h₁, h₂, he⟩
        simp only [hΦγ] at he
        rcases lt_or_gt_of_ne (hsep j k hjk t₁ h₁ t₂ h₂) with hlt | hlt
        · exact Or.inl ⟨hsub j h₁, hsub k h₂, hlt, he⟩
        · exact Or.inr ⟨(t₂, t₁), ⟨hsub k h₂, hsub j h₁, hlt, he.symm⟩, rfl⟩
      have hint : ∀ t₁ ∈ Icc (ta j) (tb j), ∀ t₂ ∈ Icc (ta k) (tb k), Φ (t₁, 0) = Φ (t₂, 0) →
          t₁ ∈ Ioo (ta j) (tb j) ∧ t₂ ∈ Ioo (ta k) (tb k) := by
        intro t₁ h₁ t₂ h₂ he
        rw [hΦγ, hΦγ] at he
        obtain ⟨z₁, z₂⟩ := mem_coords_of_eq hfin (hsub j h₁) (hsub k h₂)
          (hsep j k hjk t₁ h₁ t₂ h₂) he
        have e1 := hend j t₁ z₁
        have e2 := hend k t₂ z₂
        refine ⟨⟨lt_of_le_of_ne h₁.1 fun hc => ?_, lt_of_le_of_ne h₁.2 fun hc => ?_⟩,
          ⟨lt_of_le_of_ne h₂.1 fun hc => ?_, lt_of_le_of_ne h₂.2 fun hc => ?_⟩⟩
        · rw [hc, sub_self, abs_zero] at e1; linarith [e1.1]
        · rw [hc, sub_self, abs_zero] at e1; linarith [e1.2]
        · rw [hc, sub_self, abs_zero] at e2; linarith [e2.1]
        · rw [hc, sub_self, abs_zero] at e2; linarith [e2.2]
      have htr : ∀ t₁ ∈ Icc (ta j) (tb j), ∀ t₂ ∈ Icc (ta k) (tb k), Φ (t₁, 0) = Φ (t₂, 0) →
          LinearIndependent ℝ ![fderiv ℝ Φ (t₁, 0) (1, 0), fderiv ℝ Φ (t₂, 0) (1, 0)] := by
        intro t₁ h₁ t₂ h₂ he
        rw [hΦγ, hΦγ] at he
        rw [hΦdef, fderiv_tubeChart_one_zero hgeo, fderiv_tubeChart_one_zero hgeo]
        exact linearIndependent_of_eq htrans (hsub j h₁) (hsub k h₂)
          (hsep j k hjk t₁ h₁ t₂ h₂) he
      obtain ⟨P, U, κ, hκ, hp, δ₀, hδ₀, -, -, hcov⟩ :=
        exists_crossingPatches hΦ1 (hTp j) (hTp k) (hδp j) (hδp k) hfin' hint htr
      exact ⟨P, U, κ, δ₀, hδ₀, fun _ => ⟨hκ, hp, hcov⟩⟩
    · exact ⟨∅, fun _ => ∅, 1, 1, one_pos, fun h' => absurd h' hjk⟩
  choose Pf Uf κf δf hδf hpf using hpatch
  -- breakpoint windows carry no coincidence with far pieces
  set Kb : Fin n → Set ℝ := fun j => Icc (ta j) (tb j) ∩ ⋂ z ∈ Z, {t | m ≤ |t - z|} with hKb
  have hKbc : ∀ j, IsCompact (Kb j) := fun j =>
    isCompact_Icc.inter_right (isClosed_biInter fun z _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hbp : ∀ j k : Fin n, ∃ δ' : ℝ, 0 < δ' ∧ ((j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j →
      ∀ t₁ ∈ Kb j, ∀ s₁ ∈ Icc (-δ') δ', ∀ t₂ ∈ Icc (ta k) (tb k), ∀ s₂ ∈ Icc (-δ') δ',
        Φ (t₁, s₁) ≠ Φ (t₂, s₂)) := by
    intro j k
    by_cases hjk : (j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j
    · obtain ⟨δ', hδ', hd⟩ := exists_thin_ne hΦc (hKbc j) isCompact_Icc
        (fun t₁ h₁ t₂ h₂ he => by
          rw [hΦγ, hΦγ] at he
          obtain ⟨z₁, -⟩ := mem_coords_of_eq hfin (hsub j h₁.1) (hsub k h₂)
            (hsep j k hjk t₁ h₁.1 t₂ h₂) he
          have := mem_iInter₂.1 h₁.2 t₁ z₁
          simp only [mem_ofPred_eq, sub_self, abs_zero] at this
          linarith)
      exact ⟨δ', hδ', fun _ => hd⟩
    · exact ⟨1, one_pos, fun h' => absurd h' hjk⟩
  choose δb hδb hbpf using hbp
  -- the exit parts of the window stay off `F`
  obtain ⟨δe, hδe, hav⟩ := exists_tube_avoids hΦc (isCompact_Icc.union isCompact_Icc) hF
    (fun t ht => by rw [hΦγ]; exact hout t ht)
  -- one strip width
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := exists_pos_le_of_finite δp hδp
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := exists_pos_le_of_finite (fun q : Fin n × Fin n =>
    min (δn q.1 q.2) (min (δf q.1 q.2) (δb q.1 q.2)))
    (fun q => lt_min (hδn _ _) (lt_min (hδf _ _) (hδb _ _)))
  set δ := min δe (min δ₁ δ₂) with hδdef
  have hδ : 0 < δ := lt_min hδe (lt_min hδ₁ hδ₂)
  have hδe' : δ ≤ δe := min_le_left _ _
  have hδp' : ∀ j, δ ≤ δp j := fun j =>
    ((min_le_right _ _).trans (min_le_left _ _)).trans (hδ₁le j)
  have hδq : ∀ j k, δ ≤ min (δn j k) (min (δf j k) (δb j k)) := fun j k =>
    ((min_le_right _ _).trans (min_le_right _ _)).trans (hδ₂le (j, k))
  have hδn' : ∀ j k, δ ≤ δn j k := fun j k => (hδq j k).trans (min_le_left _ _)
  have hδf' : ∀ j k, δ ≤ δf j k := fun j k =>
    ((hδq j k).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδb' : ∀ j k, δ ≤ δb j k := fun j k =>
    ((hδq j k).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsδ : ∀ {δ' : ℝ}, δ ≤ δ' → ∀ s ∈ Icc (-δ) δ, s ∈ Icc (-δ') δ' := fun hle s hs =>
    ⟨by linarith [hs.1], hs.2.trans hle⟩
  refine ⟨n, ta, tb, η, δ, Cp, C₂p, β, Θ, V, hδ, hβ, fun j => (hTp j).mono (hδp' j), hCp,
    fun j => (htab j).le, hsub, hη3, hηs, hsum, hfar, ?_, ?_, ?_, ?_⟩
  · -- `hwin`
    rintro j ⟨t, s⟩ ⟨ht, hs⟩ hF'
    by_contra hn
    have htJ : t ∈ Icc a u ∪ Icc v b := by
      rcases le_or_gt t u with h1 | h1
      · exact Or.inl ⟨(hsub j ht).1, h1⟩
      · refine Or.inr ⟨?_, (hsub j ht).2⟩
        by_contra h2
        exact hn ⟨h1, not_le.mp h2⟩
    exact hav t htJ s (hsδ hδe' s hs) hF'
  · -- `hbreak`
    rintro j k ⟨t₁, s₁⟩ ⟨h₁, hs₁⟩ ⟨t₂, s₂⟩ ⟨h₂, hs₂⟩ he hd
    by_cases hjk : (j : ℕ) ≤ k + 1 ∧ (k : ℕ) ≤ j + 1
    · obtain ⟨C', C₂', Θ', V', hT'⟩ := hTn j k hjk.1 hjk.2
      have hT'' := hT'.mono (hδn' j k)
      have m1 : ((t₁, s₁) : ℝ × ℝ) ∈ Icc (min (ta j) (ta k)) (max (tb j) (tb k)) ×ˢ
          Icc (-δ) δ := ⟨⟨(min_le_left _ _).trans h₁.1, h₁.2.trans (le_max_left _ _)⟩, hs₁⟩
      have m2 : ((t₂, s₂) : ℝ × ℝ) ∈ Icc (min (ta j) (ta k)) (max (tb j) (tb k)) ×ˢ
          Icc (-δ) δ := ⟨⟨(min_le_right _ _).trans h₂.1, h₂.2.trans (le_max_right _ _)⟩, hs₂⟩
      rw [← hT''.left_inv _ m1, he, hT''.left_inv _ m2]
    · have hjk' : (j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j := by omega
      have hK : t₁ ∈ Kb j := by
        refine ⟨h₁, mem_iInter₂.2 fun z hz => ?_⟩
        exact (hbrk j t₁ hd z hz).le
      exact absurd he (hbpf j k hjk' t₁ hK s₁ (hsδ (hδb' j k) s₁ hs₁) t₂ h₂ s₂
        (hsδ (hδb' j k) s₂ hs₂))
  · -- neighbouring unions
    intro j k h1 h2
    obtain ⟨C', C₂', Θ', V', hT'⟩ := hTn j k h1 h2
    refine ⟨min (ta j) (ta k), max (tb j) (tb k), C', C₂', β, Θ', V', hT'.mono (hδn' j k),
      (min_le_left _ _).trans ((htab j).le.trans (le_max_left _ _)),
      Icc_subset_Icc (min_le_left _ _) (le_max_left _ _),
      Icc_subset_Icc (min_le_right _ _) (le_max_right _ _),
      Icc_subset_Icc (le_min (hsub j ⟨le_rfl, (htab j).le⟩).1 (hsub k ⟨le_rfl, (htab k).le⟩).1)
        (max_le (hsub j ⟨(htab j).le, le_rfl⟩).2 (hsub k ⟨(htab k).le, le_rfl⟩).2)⟩
  · -- far pieces: crossing patches
    intro j k hjk
    obtain ⟨hκ, hp, hcov⟩ := hpf j k hjk
    exact ⟨Pf j k, Uf j k, κf j k, hκ, hp, hcov δ δ (hδf' j k) (hδf' j k)⟩

/-! ## The leading term of a glued beam pair -/

/-- A continuous function vanishing off `[a, b]` is bounded. -/
lemma exists_bound_of_eq_zero_off {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ}
    (hs : ∀ t, t ∉ Icc a b → f t = 0) : ∃ M, ∀ t, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_Icc hf a b
  refine ⟨max M 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc a b
  · exact (hM t ht).trans (le_max_left _ _)
  · rw [hs t ht, norm_zero]; exact le_max_right _ _

/-- The limit integrand of one pair of pieces is integrable. -/
lemma integrable_pair_limit {γ : ℝ → R2} (hγ : Continuous γ) {L : ℝ} {f : R3 → ℂ}
    (hf : Continuous f) (lam : ℝ) {H A₁ A₂ : ℝ → ℂ} {χ : ℝ → ℝ} (hH : Continuous H)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) {a b c₀ : ℝ} (hc₀ : 0 < c₀)
    (hIm : ∀ t ∈ Icc a b, c₀ ≤ (H t).im) (hA₁s : ∀ t, t ∉ Icc a b → A₁ t = 0) :
    Integrable (fun t => partialFourierX0 L f lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * A₁ t * star (A₂ t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) := by
  have hF : Continuous fun t => partialFourierX0 L f lam (γ t) := by
    unfold partialFourierX0
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t x₀ => Complex.exp (Complex.I * ((lam * x₀ : ℝ) : ℂ)) *
        f (mk3 x₀ (γ t 0) (γ t 1))) ?_ _ _
    refine (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))).mul ?_
    refine hf.comp ?_
    unfold mk3; fun_prop
  have hw : ContinuousOn (fun t => ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) (Icc a b) := by
    refine Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.div (Complex.continuous_im.comp hH).continuousOn fun t ht => ?_))
    exact (hc₀.trans_le (hIm t ht)).ne'
  have hon : ContinuousOn (fun t => partialFourierX0 L f lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * A₁ t * star (A₂ t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) (Icc a b) :=
    ((hF.mul ((continuous_const.mul hA₁).mul (continuous_star.comp hA₂))).continuousOn).mul hw
  refine hon.integrableOn_Icc.integrable_of_forall_notMem_eq_zero fun t ht => ?_
  simp [hA₁s t ht]

/-- **The leading term of a glued beam pair (DKLS G5, step B6).** With pieces as produced by
`exists_glued_pieces` (neighbours in one chart, far pieces disjoint and meeting only in transversal
patches), `b₁ = gluedBeam τ λ H χ η α₁`, `b₂ = conj (gluedBeam τ 0 H χ η α₀)`, and `f`
vanishing over `(y, z)` outside `(-L/2, L/2]²`:
`∫_{Q_L} f b₁ b₂ e^{2μ} → ∫ Q(γ t) · χ(0)² (∑ⱼ ηⱼ(t))² α₁(t) conj α₀(t) · √(π / Im H(t)) dt`.
Neighbouring pairs give the pair limit in their common chart; pairs two or more apart vanish
(cross terms at transversal crossings), and so do their weights `ηⱼ ηₖ`. -/
theorem tendsto_gluedBeam_pair_integral {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}
    (hgeo : IsTubeGeodesic μ γ θ) {n : ℕ} {ta tb : Fin n → ℝ} {η : Fin n → ℝ → ℝ} {δ : ℝ}
    {C C₂ : Fin n → ℝ} {β : ℝ → ℝ} {Θ : Fin n → R2 → ℝ × ℝ} {V : Fin n → Set R2}
    (hT : ∀ j, TubeInverseChart μ (tubeChart μ γ θ) (ta j) (tb j) δ (C j) (C₂ j) β (Θ j) (V j))
    {a b : ℝ} (hsub : ∀ j, Icc (ta j) (tb j) ⊆ Icc a b)
    (hη : ∀ j, ContDiff ℝ 2 (η j)) (hηs : ∀ j t, t ∉ Icc (ta j) (tb j) → η j t = 0)
    (hdisj : ∀ j k : Fin n, (j : ℕ) + 2 ≤ k → tb j < ta k)
    (hnear : ∀ j k : Fin n, (j : ℕ) ≤ k + 1 → (k : ℕ) ≤ j + 1 →
      ∃ (lo hi C' C₂' : ℝ) (β' : ℝ → ℝ) (Θ' : R2 → ℝ × ℝ) (V' : Set R2),
        TubeInverseChart μ (tubeChart μ γ θ) lo hi δ C' C₂' β' Θ' V' ∧ lo ≤ hi ∧
        Icc (ta j) (tb j) ⊆ Icc lo hi ∧ Icc (ta k) (tb k) ⊆ Icc lo hi ∧ Icc lo hi ⊆ Icc a b)
    (hfar : ∀ j k : Fin n, (j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j →
      ∃ (P : Finset (ℝ × ℝ)) (U : ℝ × ℝ → Set R2) (κ : ℝ), 0 < κ ∧
        (∀ q ∈ P, IsTransversalPatch (crossPair (Θ j) (Θ k))
          (fderiv ℝ (crossPair (Θ j) (Θ k))) κ (U q)) ∧
        tubeChart μ γ θ '' pieceStrip ta tb δ j ∩ tubeChart μ γ θ '' pieceStrip ta tb δ k ⊆
          ⋃ q ∈ P, U q)
    {L : ℝ} (hL : 0 < L) {f : R3 → ℂ} (hf : Continuous f)
    (hfbox : ∀ y : ℝ × ℝ, y ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2) →
      ∀ x₀, f (mk3 x₀ y.1 y.2) = 0)
    (lam : ℝ) {H α₁ α₀ : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hα₁ : ContDiff ℝ 2 α₁)
    (hα₀ : ContDiff ℝ 2 α₀) (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Icc (-δ) δ → χ s = 0)
    (hχ1 : ∀ s, |χ s| ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀) (hIm : ∀ t ∈ Icc a b, c₀ ≤ (H t).im) :
    Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
        f x * gluedBeam τ lam H χ η α₁ Θ V x * star (gluedBeam τ 0 H χ η α₀ Θ V x) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 (∫ t : ℝ, partialFourierX0 L f lam (γ t) *
        ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
          ((Real.sqrt (π / (H t).im) : ℝ) : ℂ))) := by
  set Φ := tubeChart μ γ θ with hΦdef
  have hΦc : Continuous Φ := hgeo.contDiff_tubeChart.continuous
  have hμc : Continuous μ := hgeo.contDiff_mu.continuous
  set A : Fin n → ℝ → ℂ := fun j => gluedAmp (η j) α₁ with hAdef
  set A' : Fin n → ℝ → ℂ := fun j => gluedAmp (η j) α₀ with hA'def
  have hA : ∀ j, ContDiff ℝ 2 (A j) := fun j => contDiff_gluedAmp (hη j) hα₁
  have hA' : ∀ j, ContDiff ℝ 2 (A' j) := fun j => contDiff_gluedAmp (hη j) hα₀
  have hAs : ∀ j t, t ∉ Icc (ta j) (tb j) → A j t = 0 := fun j t ht =>
    gluedAmp_eq_zero (hηs j) ht
  have hA's : ∀ j t, t ∉ Icc (ta j) (tb j) → A' j t = 0 := fun j t ht =>
    gluedAmp_eq_zero (hηs j) ht
  set e : R3 → ℂ := fun x => ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) with hedef
  have he : Continuous e :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (hμc.comp (contDiff_yz2.continuous))))
  set cb : ℝ → Fin n → R3 → ℂ := fun τ j => cutBeam τ lam H χ (A j) (Θ j) (V j) with hcbdef
  set cb' : ℝ → Fin n → R3 → ℂ := fun τ k => cutBeam τ 0 H χ (A' k) (Θ k) (V k) with hcb'def
  have hcb : ∀ τ j, Continuous (cb τ j) := fun τ j =>
    (contDiff_cutBeam (hT j) hΦc hH hχ (hA j) hχs (hAs j)).continuous
  have hcb' : ∀ τ k, Continuous (cb' τ k) := fun τ k =>
    (contDiff_cutBeam (hT k) hΦc hH hχ (hA' k) hχs (hA's k)).continuous
  set I : ℝ → Fin n → Fin n → ℂ := fun τ j k =>
    ∫ x in boxSetND b3 L, f x * cb τ j x * star (cb' τ k x) * e x with hIdef
  set Lim : Fin n → Fin n → ℂ := fun j k => ∫ t : ℝ, partialFourierX0 L f lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) with hLimdef
  -- the integral splits into pairs
  have hsplit : ∀ τ, (∫ x in boxSetND b3 L,
      f x * gluedBeam τ lam H χ η α₁ Θ V x * star (gluedBeam τ 0 H χ η α₀ Θ V x) * e x) =
      ∑ j, ∑ k, I τ j k := by
    intro τ
    have hpt : ∀ x, f x * gluedBeam τ lam H χ η α₁ Θ V x *
        star (gluedBeam τ 0 H χ η α₀ Θ V x) * e x =
        ∑ j, ∑ k, f x * cb τ j x * star (cb' τ k x) * e x := by
      intro x
      simp only [gluedBeam, star_sum, Finset.mul_sum, Finset.sum_mul, hcbdef, hcb'def, hAdef,
        hA'def]
      exact Finset.sum_comm
    simp_rw [hpt]
    have hint : ∀ j k, IntegrableOn (fun x => f x * cb τ j x * star (cb' τ k x) * e x)
        (boxSetND b3 L) volume := fun j k =>
      integrableOn_boxSetND_of_continuous b3 L
        (((hf.mul (hcb τ j)).mul (continuous_star.comp (hcb' τ k))).mul he)
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k]
  -- the bound on `f e^{2μ}` over `Q_L`
  obtain ⟨Mf0, hMf0⟩ := exists_bound_box hL (hf.mul he).norm
  set Mf := max Mf0 0 with hMfdef
  have hMf : 0 ≤ Mf := le_max_right _ _
  have hfb : ∀ x ∈ boxSetND b3 L, ‖f x * e x‖ ≤ Mf := fun x hx =>
    (le_abs_self _).trans ((hMf0 x hx).trans (le_max_left _ _))
  -- far weights vanish pointwise
  have hfar0 : ∀ j k : Fin n, (j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j → ∀ t,
      A j t * star (A' k t) = 0 := by
    rintro j k hjk t
    by_cases hj : t ∈ Icc (ta j) (tb j)
    · have hk : t ∉ Icc (ta k) (tb k) := by
        rintro hk
        rcases hjk with h1 | h1
        · have := hdisj j k h1; linarith [hj.2, hk.1]
        · have := hdisj k j h1; linarith [hj.1, hk.2]
      rw [hA's k t hk, star_zero, mul_zero]
    · rw [hAs j t hj, zero_mul]
  -- each pair converges
  have hpair : ∀ j k, Tendsto (fun τ => I τ j k) atTop (𝓝 (Lim j k)) := by
    intro j k
    by_cases hjk : (j : ℕ) ≤ k + 1 ∧ (k : ℕ) ≤ j + 1
    · obtain ⟨lo, hi, C', C₂', β', Θ', V', hT', hlh, hj, hk, hab'⟩ := hnear j k hjk.1 hjk.2
      have e1 : ∀ τ, cb τ j = cutBeam τ lam H χ (A j) Θ' V' := fun τ =>
        cutBeam_eq_of_strip_subset (hT j) hT' hj le_rfl hχs (hAs j)
      have e2 : ∀ τ, cb' τ k = cutBeam τ 0 H χ (A' k) Θ' V' := fun τ =>
        cutBeam_eq_of_strip_subset (hT k) hT' hk le_rfl hχs (hA's k)
      have hlim := tendsto_cutBeam_pair_integral hgeo hT' hL hf lam hlh hH hχ (hA j) (hA' k)
        hχs (fun t ht => hAs j t fun h' => ht (hj h'))
        (fun t ht => hA's k t fun h' => ht (hk h')) hc₀ (fun t ht => hIm t (hab' ht))
        (fun p _ hp x₀ => hfbox _ hp x₀)
      refine hlim.congr fun τ => ?_
      simp only [hIdef, e1, e2]
      rfl
    · have hjk' : (j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j := by omega
      obtain ⟨P, U, κ, hκ, hp, hcov⟩ := hfar j k hjk'
      have hL0 : Lim j k = 0 := by
        have h0 : ∀ t, partialFourierX0 L f lam (γ t) *
            ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
              ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) = 0 := fun t => by
          rw [mul_assoc (((χ 0) ^ 2 : ℝ) : ℂ), hfar0 j k hjk' t, mul_zero, mul_zero, zero_mul]
        simp only [hLimdef, h0, integral_zero]
      obtain ⟨M₁, hM₁⟩ := exists_bound_of_eq_zero_off (hA j).continuous (hAs j)
      obtain ⟨M₂, hM₂⟩ := exists_bound_of_eq_zero_off (hA' k).continuous (hA's k)
      have hlim := tendsto_cutBeam_cross_integral (hT j) (hT k) hc₀ hχs (hAs j) hχs (hA's k)
        hχ1 hχ1 hM₁ hM₂ (fun t ht => hIm t (hsub j ht)) (fun t ht => hIm t (hsub k ht)) hκ hp
        hcov hL.le hMf hfb lam 0
      rw [hL0]
      refine hlim.congr fun τ => ?_
      simp only [hIdef]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hcbdef, hcb'def]
      ring
  have hlim : Tendsto (fun τ => ∑ j, ∑ k, I τ j k) atTop (𝓝 (∑ j, ∑ k, Lim j k)) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => hpair j k
  -- the limits add up
  have hγc : Continuous γ := hgeo.contDiff_gamma.continuous
  have hLint : ∀ j k, Integrable (fun t : ℝ => partialFourierX0 L f lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) := fun j k =>
    integrable_pair_limit hγc hf lam hH.continuous (hA j).continuous (hA' k).continuous hc₀
      (fun t ht => hIm t (hsub j ht)) (hAs j)
  have hsum : ∑ j, ∑ k, Lim j k = ∫ t : ℝ, ∑ j, ∑ k, partialFourierX0 L f lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hLint j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hLint j k]
  have hpt : ∀ t, (∑ j, ∑ k, partialFourierX0 L f lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) = partialFourierX0 L f lam (γ t) *
        ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
          ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) := by
    intro t
    have h1 : ∀ j k, partialFourierX0 L f lam (γ t) *
        ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
          ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) =
        (partialFourierX0 L f lam (γ t) * (((χ 0) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t) *
          ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) * ((η j t * η k t : ℝ) : ℂ) := by
      intro j k
      simp only [hAdef, hA'def, gluedAmp, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]
      ring
    simp_rw [h1, ← Finset.mul_sum]
    have h2 : (∑ j, ∑ k, ((η j t * η k t : ℝ) : ℂ)) = (((∑ j, η j t) ^ 2 : ℝ) : ℂ) := by
      rw [sq, Finset.sum_mul_sum]; push_cast; rfl
    rw [h2]; ring
  simp_rw [hpt] at hsum
  rw [← hsum]
  exact hlim.congr fun τ => (hsplit τ).symm

/-! ## Rung 3b for non-trapping metrics -/

/-- `gbAmp H λ` is `C³` for `C²` `H`. -/
lemma contDiff_three_gbAmp {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) (lam : ℝ) :
    ContDiff ℝ 3 (gbAmp H lam) := by
  have hI : ContDiff ℝ 3 (fun t => ∫ s in (0 : ℝ)..t, H s) := by
    simpa using contDiff_succ_of_hasDerivAt (n := 2)
      (fun t => (hH.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt) hH
  have hl : ContDiff ℝ 3 (fun t : ℝ => (((-(lam * t)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).neg)
  unfold gbAmp
  exact Complex.contDiff_exp.comp (hl.sub (contDiff_const.mul hI))

/-- `gbAmp H λ` solves the transport equation `2α' + (H + 2λ) α = 0`. -/
lemma gbAmp_transport {H : ℝ → ℂ} (hH : Continuous H) (lam t : ℝ) :
    2 * deriv (gbAmp H lam) t + (H t + 2 * (lam : ℂ)) * gbAmp H lam t = 0 := by
  rw [(gbAmp_hasDerivAt hH lam t).deriv]
  ring

/-- **`HasCTABeamPairs` for non-trapping metrics, self-crossings allowed (DKLS G5).** For a `C⁵`
conformal factor whose geodesic field has bounded derivatives up to order `5`, AH58's uniform
escape time and the non-trapping hypothesis `HasNonTrappingExit`, conductivities equal to `1`
outside `closedBall 0 R` (`2R < L`) have Gaussian-beam pairs. Trajectories need not be injective:
the beams are glued from short pieces (`exists_glued_pieces`, `gluedBeam_beam_bounds`) and their
pairing is `tendsto_gluedBeam_pair_integral`. -/
theorem hasCTABeamPairs_of_nonTrapping {R L T : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ (5 : ℕ) μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hesc : HasUniformEscapeTime L T hM hK) (hnt : HasNonTrappingExit L hM hK)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R) :
    HasCTABeamPairs L T μ c₁ c₂ hM hK := by
  intro lam _ p hp0 hp1
  obtain ⟨a₀, b₀, hback, hfwd⟩ := hnt p hp0 hp1
  have hT0 : 0 < T := hesc.1
  set tr : ℝ → R2 := fun t => xy2 (geodesicFlow2D hM hK t p) with htrdef
  -- the reversed trajectory
  set γ : ℝ → R2 := fun t => xy2 (geodesicFlow2D hM hK (-t) p) with hγdef
  set θ : ℝ → ℝ := fun t => (geodesicFlow2D hM hK (-t) p) 2 + π with hθdef
  have hgeo : IsTubeGeodesic μ γ θ := (geodesicFlow2D_isTubeGeodesic hM hK hW hμ p).reverse
  have hγtr : ∀ t, γ t = tr (-t) := fun t => rfl
  set F : Set R2 := {y : R2 | |y 0| ≤ L ∧ |y 1| ≤ L} with hFdef
  -- the window
  set u : ℝ := -(max b₀ T) with hudef
  set v : ℝ := -(min a₀ (-T)) with hvdef
  have huT : u ≤ -T := by rw [hudef]; linarith [le_max_right b₀ T]
  have hvT : T ≤ v := by rw [hvdef]; linarith [min_le_right a₀ (-T)]
  have huv : u ≤ v := by linarith
  set a : ℝ := u - 1 with hadef
  set b : ℝ := v + 1 with hbdef
  have hout : ∀ t ∈ Icc a u ∪ Icc v b, γ t ∉ F := by
    rintro t (ht | ht)
    · exact hfwd (-t) (by rw [hudef] at ht; linarith [ht.2, le_max_left b₀ T])
    · exact hback (-t) (by rw [hvdef] at ht; linarith [ht.1, min_le_left a₀ (-T)])
  have hne : ∀ t, deriv γ t ≠ 0 := fun t => by
    have : deriv γ t = -deriv tr (-t) := deriv_comp_neg (f := tr) t
    rw [this, neg_ne_zero]
    exact deriv_traj_ne_zero hM hK p (-t)
  -- crossings: finite and transversal
  have h0 : tr 0 ∈ F := by
    have hp : geodesicFlow2D hM hK 0 p = p := by
      unfold geodesicFlow2D; exact odeGlobalFlow_zero hM hK p
    simp only [htrdef, hp, hFdef, mem_ofPred_eq, xy2_apply_0, xy2_apply_1]
    exact ⟨hp0, hp1⟩
  have hnp : NoShortPeriod tr (-b) (-a) :=
    noShortPeriod_of_nonTrapping (S := F) h0 (fun t ht => hfwd t ht) (-b) (-a)
  have hmap : ∀ q ∈ crossingSet γ a b, (-q.2, -q.1) ∈ crossingSet tr (-b) (-a) := by
    rintro ⟨t₁, t₂⟩ ⟨h₁, h₂, hlt, he⟩
    exact ⟨⟨by linarith [h₂.2], by linarith [h₂.1]⟩, ⟨by linarith [h₁.2], by linarith [h₁.1]⟩,
      by simp only; linarith, he.symm⟩
  have hfin : (crossingSet γ a b).Finite := by
    refine ((crossingSet_finite hM hK hnp).image fun q : ℝ × ℝ => (-q.2, -q.1)).subset ?_
    intro q hq
    exact ⟨(-q.2, -q.1), hmap q hq, by simp⟩
  have htrans : ∀ q ∈ crossingSet γ a b, LinearIndependent ℝ ![deriv γ q.1, deriv γ q.2] := by
    intro q hq
    have h := crossing_transversal hM hK hnp _ (hmap q hq)
    have hd : ∀ t, deriv γ t = -deriv tr (-t) := fun t => deriv_comp_neg (f := tr) t
    rw [hd, hd]
    exact linearIndependent_pair_neg (linearIndependent_pair_swap h)
  -- the pieces
  obtain ⟨n, ta, tb, η, δ, C, C₂, β, Θ, V, hδ, hβ, hT, hC, hab, hsub, hη3, hηs, hsum, hdisj,
    hwin, hbreak, hnear, hfar⟩ :=
    exists_glued_pieces hgeo hne (a := a) (b := b) (by linarith) huv (by linarith)
      (isClosed_square L) hout hfin htrans
  set Φ := tubeChart μ γ θ with hΦdef
  have hΦ1 : ContDiff ℝ 1 Φ := contDiff_one_tubeChart hgeo
  have hμc : Continuous μ := hgeo.contDiff_mu.continuous
  -- the Riccati coefficient on `[a, b]`
  obtain ⟨Kβ, hKβ1, hKβc, hKβeq⟩ := exists_compact_extension hβ a b
  obtain ⟨y, hy3, hode, hy0, hdy0⟩ := exists_jacobi hKβ1 hKβc
  have hy2 : ContDiff ℝ 2 y := hy3.of_le (by norm_num)
  have hdy : ContDiff ℝ 2 (deriv y) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp (show ContDiff ℝ (2 + 1) y from hy3)).2.2
  set H : ℝ → ℂ := fun s => deriv y s / y s with hHdef
  have hH : ContDiff ℝ 2 H := by
    have h := hdy.mul (hy2.inv (jacobi_ne_zero hy2 hode hy0 hdy0))
    convert h using 1
    funext s
    simp [hHdef, div_eq_mul_inv]
  have hric : ∀ t ∈ Icc a b, deriv H t = -(H t ^ 2 + β t) := fun t ht => by
    rw [(riccati_ode_of_jacobi hy2 hode hy0 hdy0 t).deriv, hKβeq t ht]
  obtain ⟨c₀, MH, hc₀, hHI⟩ := exists_jacobi_riccati_bounds hy2 hode hy0 hdy0 a b
  obtain ⟨Mβ, hMβ⟩ := exists_bound_Icc hβ.continuous a b
  obtain ⟨-, -, MH2, -, -, hH2⟩ := exists_bounds_C2 hH a b
  have hIm : ∀ t ∈ Icc a b, c₀ ≤ (H t).im := fun t ht => (hHI t ht).1
  have hHb : ∀ t ∈ Icc a b, ‖H t‖ ≤ MH := fun t ht => (hHI t ht).2
  have hβb : ∀ t ∈ Icc a b, |β t| ≤ Mβ := fun t ht => by
    simpa [Real.norm_eq_abs] using hMβ t ht
  -- amplitudes and the transverse cutoff
  set α₁ : ℝ → ℂ := gbAmp H lam with hα₁def
  set α₀ : ℝ → ℂ := gbAmp H 0 with hα₀def
  have hα₁ : ContDiff ℝ 3 α₁ := contDiff_three_gbAmp hH lam
  have hα₀ : ContDiff ℝ 3 α₀ := contDiff_three_gbAmp hH 0
  obtain ⟨χ, Kχ, Kχ2, hχ, hχs, hχ0, hχ1, hKχ, hχd1, hχd2⟩ := exists_transverse_cutoff hδ
  -- potentials
  have hq₁ := continuous_ctaPotential hμc hc₁ hc₁pos
  have hq₂ := continuous_ctaPotential hμc hc₂ hc₂pos
  obtain ⟨Mq, hMq, hq₁b, hq₂b⟩ := exists_bound_potential hL hq₁ hq₂
  -- the gluing hypotheses
  have hsum' : ∀ t ∈ Ioo u v, ∑ j, η j t = 1 := fun t ht => hsum t (Ioo_subset_Icc_self ht)
  have hwin' : ∀ x ∈ boxSetND b3 (2 * L), ∀ j, ∀ q ∈ pieceStrip ta tb δ j, Φ q = yz2 x →
      q.1 ∈ Ioo u v := fun x hx j q hq hqx =>
    hwin j q hq (by rw [hqx]; exact abs_le_of_mem_box hx)
  obtain ⟨B₁, C₁', hB₁, hC₁, h₁⟩ := gluedBeam_beam_bounds (lam := lam) hT hΦ1 hμc hL hab hδ hC
    hH hα₁ hη3 hχ hχs hηs hsub hc₀ hric hHb hβb hH2 hIm hKχ hχ1 hχd1 hχd2
    (fun t _ => gbAmp_transport hH.continuous lam t) hsum' hwin' hbreak hq₁ hMq hq₁b
  obtain ⟨B₂, C₂', hB₂, hC₂', h₂⟩ := star_gluedBeam_beam_bounds hT hΦ1 hμc hL hab hδ hC
    hH hα₀ hη3 hχ hχs hηs hsub hc₀ hric hHb hβb hH2 hIm hKχ hχ1 hχd1 hχd2
    (fun t _ => gbAmp_transport hH.continuous 0 t) hsum' hwin' hbreak hq₂ hMq hq₂b
  -- the leading term
  have hfR : ∀ x : R3, R < ‖x‖ → ctaPotential μ c₁ x - ctaPotential μ c₂ x = 0 :=
    potential_sub_eq_zero hsupp₁ hsupp₂
  have hlim := tendsto_gluedBeam_pair_integral hgeo hT hsub (fun j => (hη3 j).of_le (by norm_num))
    hηs hdisj hnear hfar hL (hq₁.sub hq₂) (fun y hy x₀ => eq_zero_of_not_mem_box hfR hRL hy x₀)
    lam hH (hα₁.of_le (by norm_num)) (hα₀.of_le (by norm_num)) hχ hχs hχ1 hc₀ hIm
  have hval : (∫ t : ℝ, partialFourierX0 L
      (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam (γ t) *
        ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
          ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) =
      ((Real.sqrt π : ℝ) : ℂ) * 1 * ctaXRay L T μ c₁ c₂ hM hK lam p := by
    have hpt : ∀ t : ℝ, partialFourierX0 L
        (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam (γ t) *
          ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
            ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) = (Icc (-T) T).indicator (fun t =>
          ((Real.sqrt π : ℝ) : ℂ) * (((Real.exp (-lam * t) : ℝ) : ℂ) * partialFourierX0 L
            (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam (γ t))) t := by
      intro t
      by_cases ht : t ∈ Icc (-T) T
      · rw [indicator_of_mem ht]
        have htuv : t ∈ Icc u v := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have htab : t ∈ Icc a b := ⟨by linarith [htuv.1], by linarith [htuv.2]⟩
        have hw := (gbAmp_norm_sq_eq hy2 hode hy0 hdy0 lam t).2
        have hct : 0 < (H t).im := hc₀.trans_le (hIm t htab)
        have hsq : Real.sqrt (H t).im * Real.sqrt (π / (H t).im) = Real.sqrt π := by
          rw [← Real.sqrt_mul hct.le, mul_div_cancel₀ _ hct.ne']
        have hα : α₁ t * star (α₀ t) =
            ((Real.exp (-lam * t) * Real.sqrt (H t).im : ℝ) : ℂ) := hw
        rw [hsum t htuv, hχ0]
        simp only [one_pow, Complex.ofReal_one, one_mul, mul_assoc, hα]
        rw [← hsq]
        push_cast
        ring
      · rw [indicator_of_notMem ht]
        have hQ : partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
            (γ t) = 0 := by
          unfold partialFourierX0
          refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans
            (by simp)
          simp only
          rw [eq_zero_of_escape_neg hesc hfR hRL hp0 hp1 ht x₀, mul_zero]
        rw [hQ]; ring
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Icc, integral_const_mul, mul_one,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    congr 1
    unfold ctaXRay
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (fun t => ((Real.exp (lam * t) : ℝ) : ℂ) *
        partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
          (xy2 (geodesicFlow2D hM hK t p)))
    rw [neg_neg] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hγdef, mul_neg, neg_mul]
  refine ⟨max B₁ B₂, max C₁' C₂', 1, fun τ => gluedBeam τ lam H χ η α₁ Θ V,
    fun τ x => star (gluedBeam τ 0 H χ η α₀ Θ V x), le_max_of_le_left hB₁,
    le_max_of_le_left hC₁, one_ne_zero, fun τ hτ => ⟨(h₁ τ hτ).1, (h₂ τ hτ).1⟩,
    fun τ hτ => ⟨(h₁ τ hτ).2.1.trans (le_max_left _ _), (h₂ τ hτ).2.1.trans (le_max_right _ _)⟩,
    fun τ hτ => ⟨(h₁ τ hτ).2.2.trans (by gcongr; exact le_max_left _ _),
      (h₂ τ hτ).2.2.trans (by gcongr; exact le_max_right _ _)⟩, ?_⟩
  rw [← hval]
  exact hlim

/-! ## The capstone -/

/-- **Curved 3D anisotropic Calderón for non-trapping metrics, self-crossing geodesics allowed
(DKSU 2009, DKLS 2016).** For a `C⁵` conformal factor `μ` with `K ≤ 0` on `[-L/2, L/2]²`, a
geodesic field with bounded derivatives up to order `5`, AH58's convexity and uniform escape time,
and the non-trapping hypothesis `HasNonTrappingExit` (every trajectory over `[-L, L]²` leaves it
for good both ways; trajectories may cross themselves), positive `C⁵` conductivities equal to `1`
outside `closedBall 0 R` (`2R < L`) with equal weak `H¹(Q_L)` DtN maps agree on `Q_L`. This is
`dksu_curved_calderon_3D_simple` with the simple-metric hypothesis `HasSimpleExitSegments` replaced
by `HasNonTrappingExit`. -/
theorem dksu_curved_calderon_3D_nontrapping_selfcrossing {R L T c_min C_max : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ (5 : ℕ) μ)
    (hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK) (hnt : HasNonTrappingExit L hM hK)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 5 c₁) (hc₂ : ContDiff ℝ 5 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₁.continuous) i k).continuous)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₂.continuous) i k).continuous)
      hE₁ hE₂) :
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x :=
  dksu_curved_calderon_3D_of_beams hL hRL hc_min (hμ.of_le (by norm_num)) hK_curv hM hK
    (isBoundedContDiff_of_le (by norm_num) hW) hconv hesc hc₁ hc₂ hc₁pos hc₂pos hsupp₁ hsupp₂
    hE₁ hE₂ hdtn
    (hasCTABeamPairs_of_nonTrapping hL hRL hμ hM hK hW hesc hnt (hc₁.of_le (by norm_num))
      (hc₂.of_le (by norm_num)) hc₁pos hc₂pos hsupp₁ hsupp₂)

end MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D
