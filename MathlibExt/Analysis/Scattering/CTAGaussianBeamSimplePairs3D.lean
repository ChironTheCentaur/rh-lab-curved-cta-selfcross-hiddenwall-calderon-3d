/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamJacobi
public import MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D

/-!
# Gaussian-beam pairs for simple metrics, and curved DKSU Calderón (DKSU rung 3b-5)

`DKSUCurvedCalderonNoXray3D.dksu_curved_calderon_3D_of_beams` proves the curved 3D anisotropic
Calderón theorem from the named hypothesis `HasCTABeamPairs`. This file proves
`HasCTABeamPairs` for **simple** metrics, in the sense of Dos Santos Ferreira–Kenig–Salo–Uhlmann
(2009), stated as the named hypothesis `HasSimpleExitSegments`, and assembles the capstone
`dksu_curved_calderon_3D_simple` without `HasCTABeamPairs`.

## Scope: simple metrics only

`HasSimpleExitSegments L T` asks, for every trajectory `γ(t) = xy2 (φ_t p)` with
`|p₀|, |p₁| ≤ L`, for times `a < a' ≤ -T`, `T ≤ b' < b` such that

* `γ` is **injective** on `[a, b]` (no self-crossing), and
* `γ(t)` lies **outside the closed square `[-L, L]²`** for `t ∈ [a, a'] ∪ [b', b]`. This square is
  the `(y, z)`-shadow of the doubled box `Q_{2L}` on which rung 3a builds the CGO solutions.

Neither half follows from AH58's hypotheses (`hconv`, `hesc` and `K ≤ 0` only concern
`(-L/2, L/2)²`). Both hold for a simple metric (DKSU 2009 work on simple transversal manifolds).
Self-crossing geodesics (Dos Santos Ferreira–Kurylev–Lassas–Salo 2016) need beams glued along
short pieces and a bound on the cross terms at crossings; that is a later rung. Cutting a beam
inside `Q_{2L}` instead does not work: the cut-off derivative leaves a Carleman residual of size
`τ`, not `√τ` (the hypothesis `htr` of `cutBeam_beam_bounds`).

## Construction

On the reversed trajectory `γ̃(t) = γ(-t)` (so that the transport weight `e^{-λt}` becomes the
`e^{λt}` of `ctaXRay`): the inverse tube chart of `exists_tubeInverseChart_cutoff` on `[-b, -a]`,
shrunk so that the tube over the end pieces stays outside `[-L, L]²`; the Riccati coefficient
`H = y'/y` from the global Jacobi solution of `CTAGaussianBeamJacobi`; amplitudes
`A₁ = η · gbAmp H λ`, `A₂ = η · gbAmp H 0` with an end cutoff `η` equal to `1` near `[-b', -a']`;
a transverse cutoff `χ`. Items (i)–(iii) are `cutBeam_beam_bounds` and `star_cutBeam_beam_bounds`,
item (iv) is `tendsto_cutBeam_pair_xray` with `κ = 1`.

## Main results

* `IsTubeGeodesic.reverse`: `t ↦ γ(-t)` with angle `θ(-t) + π` is a tube geodesic.
* `HasSimpleExitSegments`: the simple-metric hypothesis.
* `hasCTABeamPairs_of_simple`: `HasSimpleExitSegments` ⇒ `HasCTABeamPairs`.
* `dksu_curved_calderon_3D_simple`: equal weak `H¹(Q_L)` DtN maps give `c₁ = c₂` on `Q_L`, for
  simple metrics, with `C⁵` data.

Known mathematics (DKSU 2009); formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D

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

/-! ## Reversed tube geodesics -/

/-- **Reversal.** If `γ` is a tube geodesic with angle `θ`, so is `t ↦ γ(-t)` with angle
`θ(-t) + π`. -/
theorem _root_.MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.reverse
    {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}
    (h : IsTubeGeodesic μ γ θ) :
    IsTubeGeodesic μ (fun t => γ (-t)) (fun t => θ (-t) + π) := by
  have hγ : ContDiff ℝ (5 : ℕ) (fun t => γ (-t)) := h.contDiff_gamma.comp contDiff_neg
  have hθ : ContDiff ℝ (5 : ℕ) (fun t => θ (-t) + π) :=
    (h.contDiff_theta.comp contDiff_neg).add contDiff_const
  refine ⟨h.contDiff_mu, hγ, hθ, fun a b => ⟨hγ.of_le (by norm_num), hθ.of_le (by norm_num),
    fun t ht => ?_⟩⟩
  have hmem : -t ∈ Icc (-b) (-a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨h0, h1, h2⟩ := (h.geo (-b) (-a)).2.2 (-t) hmem
  have hd : ∀ j : Fin 2, deriv (fun s => γ (-s) j) t = -deriv (fun s => γ s j) (-t) := fun j =>
    deriv_comp_neg (f := fun s => γ s j) t
  refine ⟨?_, ?_, ?_⟩
  · rw [hd 0, h0, cos_add_pi]; ring
  · rw [hd 1, h1, sin_add_pi]; ring
  · have : deriv (fun s => θ (-s) + π) t = -deriv θ (-t) := by
      rw [deriv_add_const]; exact deriv_comp_neg (f := θ) t
    rw [this, h2, sin_add_pi, cos_add_pi]; ring

/-! ## Shrinking the strip of an inverse chart -/

/-- An inverse chart on `[a, b] × [-δ, δ]` is one on every thinner strip. -/
theorem _root_.MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D.TubeInverseChart.mono
    {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2} {a b δ C C₂ : ℝ} {β : ℝ → ℝ}
    {Θ : R2 → ℝ × ℝ} {V : Set R2} (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) {δ' : ℝ}
    (hδ : δ' ≤ δ) : TubeInverseChart μ Φ a b δ' C C₂ β Θ V := by
  have hs : ∀ s ∈ Icc (-δ') δ', s ∈ Icc (-δ) δ := fun s hs => ⟨by linarith [hs.1], hs.2.trans hδ⟩
  exact
    { isOpen := hT.isOpen
      image_subset := (image_mono (prod_mono subset_rfl fun s hs' => hs s hs')).trans
        hT.image_subset
      contDiffOn := hT.contDiffOn
      left_inv := fun p hp => hT.left_inv p ⟨hp.1, hs _ hp.2⟩
      right_inv := hT.right_inv
      g11 := fun t ht s hs' => hT.g11 t ht s (hs s hs')
      g12 := fun t ht s hs' => hT.g12 t ht s (hs s hs')
      g22 := fun t ht s hs' => hT.g22 t ht s (hs s hs')
      lap1 := fun t ht s hs' => hT.lap1 t ht s (hs s hs')
      lap2 := fun t ht s hs' => hT.lap2 t ht s (hs s hs') }

/-- A tube over a compact set of times whose centre line avoids a closed set avoids it for all
small `|s|`. -/
theorem exists_tube_avoids {Φ : ℝ × ℝ → R2} (hΦ : Continuous Φ) {J : Set ℝ} (hJ : IsCompact J)
    {F : Set R2} (hF : IsClosed F) (hout : ∀ t ∈ J, Φ (t, 0) ∉ F) :
    ∃ δ > 0, ∀ t ∈ J, ∀ s ∈ Icc (-δ) δ, Φ (t, s) ∉ F := by
  have hK : IsCompact (J ×ˢ ({0} : Set ℝ)) := hJ.prod isCompact_singleton
  have hsub : J ×ˢ ({0} : Set ℝ) ⊆ Φ ⁻¹' Fᶜ := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have hs0 : s = 0 := hs
    subst hs0; exact hout t ht
  obtain ⟨δ, hδ, hth⟩ := hK.exists_cthickening_subset_open (hF.isOpen_compl.preimage hΦ) hsub
  refine ⟨δ, hδ, fun t ht s hs => ?_⟩
  have hmem : (t, s) ∈ cthickening δ (J ×ˢ ({0} : Set ℝ)) := by
    refine mem_cthickening_of_dist_le (t, s) (t, 0) _ _ ⟨ht, rfl⟩ ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    exact max_le hδ.le (abs_le.mpr ⟨hs.1, hs.2⟩)
  exact hth hmem

/-! ## Cutoffs -/

/-- An end cutoff: `η ∈ C²`, `η = 0` off `[a, b]`, `|η| ≤ 1`, and `η = 1`, `η' = 0` on
`[a', b']`. -/
theorem exists_end_cutoff {a a' b' b : ℝ} (h1 : a < a') (h2 : a' < b') (h3 : b' < b) :
    ∃ η : ℝ → ℝ, ContDiff ℝ 2 η ∧ (∀ t, t ∉ Icc a b → η t = 0) ∧ (∀ t, |η t| ≤ 1) ∧
      ∀ t ∈ Icc a' b', η t = 1 ∧ deriv η t = 0 := by
  set m := min (a' - a) (b - b') with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hma : m ≤ a' - a := min_le_left _ _
  have hmb : m ≤ b - b' := min_le_right _ _
  let e : ContDiffBump ((a' + b') / 2) :=
    ⟨(b' - a') / 2 + m / 2, (b' - a') / 2 + m, by linarith, by linarith⟩
  refine ⟨e, e.contDiff, fun t ht => ?_, fun t => ?_, fun t ht => ?_⟩
  · refine e.zero_of_le_dist ?_
    change (b' - a') / 2 + m ≤ dist t ((a' + b') / 2)
    rw [Real.dist_eq]
    rcases not_and_or.mp ht with h | h
    · rw [abs_of_neg (by linarith [not_le.mp h])]; linarith [not_le.mp h]
    · rw [abs_of_pos (by linarith [not_le.mp h])]; linarith [not_le.mp h]
  · rw [abs_of_nonneg e.nonneg]; exact e.le_one
  · have hb : t ∈ ball ((a' + b') / 2) e.rIn := by
      change dist t ((a' + b') / 2) < (b' - a') / 2 + m / 2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hev := e.eventuallyEq_one_of_mem_ball hb
    refine ⟨e.one_of_mem_closedBall (ball_subset_closedBall hb), ?_⟩
    rw [hev.deriv_eq]; simp

/-- A transverse cutoff for `cutBeam_beam_bounds`: `χ ∈ C²`, `χ = 0` off `[-δ, δ]`, `χ(0) = 1`,
`|χ| ≤ 1`, `|χ'(s)| ≤ K |s|`, `|χ''| ≤ K₂`. -/
theorem exists_transverse_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : ℝ → ℝ, ∃ Kχ Kχ2 : ℝ, ContDiff ℝ 2 χ ∧ (∀ s, s ∉ Icc (-δ) δ → χ s = 0) ∧ χ 0 = 1 ∧
      (∀ s, |χ s| ≤ 1) ∧ 0 ≤ Kχ ∧ (∀ s, |deriv χ s| ≤ Kχ * |s|) ∧
      ∀ s, |deriv (deriv χ) s| ≤ Kχ2 := by
  let e : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  have he : ContDiff ℝ 2 (e : ℝ → ℝ) := e.contDiff
  have he1 : ContDiff ℝ 1 (deriv (e : ℝ → ℝ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) (e : ℝ → ℝ) from he)).2.2
  obtain ⟨C₁, hC₁⟩ := (e.hasCompactSupport.deriv).exists_bound_of_continuous he1.continuous
  obtain ⟨C₂, hC₂⟩ := (e.hasCompactSupport.deriv.deriv).exists_bound_of_continuous
    (he1.continuous_deriv le_rfl)
  set K₁ := max C₁ 0 * (2 / δ) with hK₁
  refine ⟨e, K₁, C₂, he, fun s hs => ?_, ?_, fun s => ?_, by positivity, fun s => ?_,
    fun s => (hC₂ s)⟩
  · refine e.zero_of_le_dist ?_
    change δ ≤ dist s 0
    rw [Real.dist_eq, sub_zero]
    rcases not_and_or.mp hs with h | h
    · rw [abs_of_neg (by linarith [not_le.mp h])]; linarith [not_le.mp h]
    · rw [abs_of_pos (by linarith [not_le.mp h])]; linarith [not_le.mp h]
  · exact e.one_of_mem_closedBall (mem_closedBall_self (by change (0 : ℝ) ≤ δ / 2; linarith))
  · rw [abs_of_nonneg e.nonneg]; exact e.le_one
  · by_cases hs : |s| < δ / 2
    · have hb : s ∈ ball (0 : ℝ) e.rIn := by
        change dist s 0 < δ / 2; rwa [Real.dist_eq, sub_zero]
      have h0 : deriv (1 : ℝ → ℝ) s = 0 := by simp
      rw [(e.eventuallyEq_one_of_mem_ball hb).deriv_eq, h0, abs_zero]
      positivity
    · have h1 : ‖deriv (e : ℝ → ℝ) s‖ ≤ max C₁ 0 := (hC₁ s).trans (le_max_left _ _)
      rw [Real.norm_eq_abs] at h1
      refine h1.trans ?_
      rw [hK₁, mul_assoc]
      have : 1 ≤ 2 / δ * |s| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith [not_lt.mp hs]
      nlinarith [le_max_right C₁ 0]

/-- A compactly supported `C¹` coefficient equal to a given `C¹` function on `[a, b]`. -/
theorem exists_compact_extension {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (a b : ℝ) :
    ∃ K : ℝ → ℝ, ContDiff ℝ 1 K ∧ HasCompactSupport K ∧ ∀ t ∈ Icc a b, K t = β t := by
  let e : ContDiffBump ((a + b) / 2) := ⟨|b - a| / 2 + 1, |b - a| / 2 + 2, by positivity,
    by linarith⟩
  refine ⟨fun t => β t * e t, hβ.mul e.contDiff, e.hasCompactSupport.mul_left,
    fun t ht => ?_⟩
  have hb : t ∈ closedBall ((a + b) / 2) e.rIn := by
    change dist t ((a + b) / 2) ≤ |b - a| / 2 + 1
    rw [Real.dist_eq, abs_le]
    have hab : a ≤ b := ht.1.trans ht.2
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith [ht.1, ht.2]
  simp [e.one_of_mem_closedBall hb]

/-! ## The simple-metric hypothesis -/

/-- **DKSU's simplicity, in the form the beams use.** Every trajectory `γ(t) = xy2 (φ_t p)` with
`|p₀|, |p₁| ≤ L` is injective on some `[a, b]` with `a < a' ≤ -T`, `T ≤ b' < b`, and lies
outside the closed square `[-L, L]²` (the shadow of `Q_{2L}`) for `t ∈ [a, a'] ∪ [b', b]`. -/
def HasSimpleExitSegments (L T : ℝ) {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ)) : Prop :=
  ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L → ∃ a a' b' b : ℝ, a < a' ∧ a' ≤ -T ∧ T ≤ b' ∧ b' < b ∧
    InjOn (fun t => xy2 (geodesicFlow2D hM hK t p)) (Icc a b) ∧
    ∀ t ∈ Icc a a' ∪ Icc b' b,
      ¬ (|xy2 (geodesicFlow2D hM hK t p) 0| ≤ L ∧ |xy2 (geodesicFlow2D hM hK t p) 1| ≤ L)


/-! ## Small analytic facts -/

/-- `q_c(x) = 0` where `c ≡ 1` near `x`. -/
lemma ctaPotential_eq_zero_of_eventually_one {μ : R2 → ℝ} {c : R3 → ℝ} {x : R3}
    (h : c =ᶠ[𝓝 x] fun _ => 1) : ctaPotential μ c x = 0 := by
  have hs : realCondSqrt c =ᶠ[𝓝 x] fun _ => (1 : ℂ) :=
    h.mono fun y hy => by simp [realCondSqrt, hy]
  have h0 : ∀ j : Fin 3, dirDeriv b3 j (dirDeriv b3 j (realCondSqrt c)) x = 0 := fun j => by
    change fderiv ℝ (dirDeriv b3 j (realCondSqrt c)) x (b3 j) = 0
    have hc : dirDeriv b3 j (fun _ : R3 => (1 : ℂ)) = fun _ => 0 :=
      funext fun y => by simp [dirDeriv]
    rw [(dirDeriv_eventuallyEq hs j).fderiv_eq, hc]
    simp
  unfold ctaPotential ctaLaplacian
  rw [h0 0, h0 1, h0 2]
  simp

/-- `q₁ - q₂ = 0` outside `closedBall 0 R` when both conductivities are `1` there. -/
lemma potential_sub_eq_zero {μ : R2 → ℝ} {c₁ c₂ : R3 → ℝ} {R : ℝ}
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R) (x : R3)
    (hx : R < ‖x‖) : ctaPotential μ c₁ x - ctaPotential μ c₂ x = 0 := by
  have hU : {y : R3 | R < ‖y‖} ∈ 𝓝 x := (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  rw [ctaPotential_eq_zero_of_eventually_one
      (Filter.eventually_of_mem hU fun y hy => eq_one_of_tsupport hsupp₁ hy),
    ctaPotential_eq_zero_of_eventually_one
      (Filter.eventually_of_mem hU fun y hy => eq_one_of_tsupport hsupp₂ hy), sub_zero]

/-- A continuous function is bounded on `[a, b]`. -/
lemma exists_bound_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (a b : ℝ) : ∃ M, ∀ t ∈ Icc a b, ‖f t‖ ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn

/-- A `C²` function and its first two derivatives are bounded on `[a, b]`. -/
lemma exists_bounds_C2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (a b : ℝ) :
    ∃ M₀ M₁ M₂ : ℝ, (∀ t ∈ Icc a b, ‖f t‖ ≤ M₀) ∧ (∀ t ∈ Icc a b, ‖deriv f t‖ ≤ M₁) ∧
      ∀ t ∈ Icc a b, ‖deriv (deriv f) t‖ ≤ M₂ := by
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  obtain ⟨M₀, h₀⟩ := exists_bound_Icc hf.continuous a b
  obtain ⟨M₁, h₁⟩ := exists_bound_Icc hf1.continuous a b
  obtain ⟨M₂, h₂⟩ := exists_bound_Icc (hf1.continuous_deriv le_rfl) a b
  exact ⟨M₀, M₁, M₂, h₀, h₁, h₂⟩

/-- `gbAmp H λ` is `C²` for `C¹` `H`. -/
lemma contDiff_gbAmp {H : ℝ → ℂ} (hH : ContDiff ℝ 1 H) (lam : ℝ) :
    ContDiff ℝ 2 (gbAmp H lam) := by
  have hI : ContDiff ℝ 2 (fun t => ∫ s in (0 : ℝ)..t, H s) := by
    simpa using contDiff_succ_of_hasDerivAt (n := 1)
      (fun t => (hH.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt) hH
  have hl : ContDiff ℝ 2 (fun t : ℝ => (((-(lam * t)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).neg)
  unfold gbAmp
  exact Complex.contDiff_exp.comp (hl.sub (contDiff_const.mul hI))

/-- The amplitude `η · gbAmp H λ` solves the transport equation where `η = 1`, `η' = 0`. -/
lemma transport_cut {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) {H : ℝ → ℂ} (hH : Continuous H) (lam : ℝ)
    {t : ℝ} (h1 : η t = 1) (h0 : deriv η t = 0) :
    2 * deriv (fun u => (η u : ℂ) * gbAmp H lam u) t +
      (H t + 2 * (lam : ℂ)) * ((η t : ℂ) * gbAmp H lam t) = 0 := by
  have hd := (((hη.differentiable (by norm_num)) t).hasDerivAt.ofReal_comp).fun_mul
    (gbAmp_hasDerivAt hH lam t)
  rw [hd.deriv, h0, h1]
  push_cast
  ring

/-- Points of `Q_{2L}` have `(y, z)` in the closed square `[-L, L]²`. -/
lemma abs_le_of_mem_box {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 (2 * L)) :
    |yz2 x 0| ≤ L ∧ |yz2 x 1| ≤ L := by
  have h1 : x 1 ∈ Ioc (-(2 * L) / 2) (2 * L / 2) := by
    simpa [b3, EuclideanSpace.inner_single_left] using hx 1
  have h2 : x 2 ∈ Ioc (-(2 * L) / 2) (2 * L / 2) := by
    simpa [b3, EuclideanSpace.inner_single_left] using hx 2
  simp only [yz2_apply_0, yz2_apply_1]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma isClosed_square (L : ℝ) : IsClosed {y : R2 | |y 0| ≤ L ∧ |y 1| ≤ L} :=
  (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs) continuous_const).inter
    (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const)

/-! ## Rung 3b for simple metrics -/

/-- **`HasCTABeamPairs` for simple metrics (DKSU rung 3b).** For a `C⁵` conformal factor whose
geodesic field has bounded derivatives up to order `5`, AH58's uniform escape time, and the
simple-metric hypothesis `HasSimpleExitSegments`, conductivities equal to `1` outside
`closedBall 0 R` (`2R < L`) have Gaussian-beam pairs. **Simple metrics only**: injectivity of the
trajectories and their exit from `[-L, L]²` are assumed, not derived. -/
theorem hasCTABeamPairs_of_simple {R L T : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ (5 : ℕ) μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hesc : HasUniformEscapeTime L T hM hK) (hsimple : HasSimpleExitSegments L T hM hK)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R) :
    HasCTABeamPairs L T μ c₁ c₂ hM hK := by
  intro lam _ p hp0 hp1
  obtain ⟨a, a', b', b, ha, ha', hb', hb, hinj, hexit⟩ := hsimple p hp0 hp1
  have hT0 : 0 < T := hesc.1
  -- the reversed trajectory
  set γ : ℝ → R2 := fun t => xy2 (geodesicFlow2D hM hK (-t) p) with hγdef
  set θ : ℝ → ℝ := fun t => (geodesicFlow2D hM hK (-t) p) 2 + π with hθdef
  have hgeo : IsTubeGeodesic μ γ θ := (geodesicFlow2D_isTubeGeodesic hM hK hW hμ p).reverse
  have hinj' : InjOn γ (Icc (-b) (-a)) := fun s hs t ht hst =>
    neg_injective (hinj ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ hst)
  set Φ := tubeChart μ γ θ with hΦdef
  obtain ⟨δ₀, hδ₀, C, hC, C₂, _, β, hβ, Θ, V, hT⟩ :=
    exists_tubeInverseChart_cutoff hgeo (-b) (-a) hinj'
  -- the tube over the end pieces stays outside `[-L, L]²`
  set F : Set R2 := {y : R2 | |y 0| ≤ L ∧ |y 1| ≤ L} with hFdef
  set J : Set ℝ := Icc (-b) (-b') ∪ Icc (-a') (-a) with hJdef
  have hout : ∀ t ∈ J, Φ (t, 0) ∉ F := fun t ht => by
    rw [hΦdef, tubeChart_zero]
    refine hexit (-t) ?_
    rcases ht with ht | ht
    · exact Or.inr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact Or.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨δ₁, hδ₁, hav⟩ := exists_tube_avoids hgeo.contDiff_tubeChart.continuous
    (isCompact_Icc.union isCompact_Icc) (isClosed_square L) hout
  set δ := min δ₀ δ₁ with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hT' := hT.mono (min_le_left δ₀ δ₁)
  have hab : -b ≤ -a := by linarith
  have hTab : Icc (-T) T ⊆ Icc (-b) (-a) := Icc_subset_Icc (by linarith) (by linarith)
  -- the Riccati coefficient
  obtain ⟨Kβ, hKβ1, hKβc, hKβeq⟩ := exists_compact_extension hβ (-b) (-a)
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
  have hric : ∀ t ∈ Icc (-b) (-a), deriv H t = -(H t ^ 2 + β t) := fun t ht => by
    rw [(riccati_ode_of_jacobi hy2 hode hy0 hdy0 t).deriv, hKβeq t ht]
  obtain ⟨c₀, MH, hc₀, hHI⟩ := exists_jacobi_riccati_bounds hy2 hode hy0 hdy0 (-b) (-a)
  obtain ⟨Mβ, hMβ⟩ := exists_bound_Icc hβ.continuous (-b) (-a)
  obtain ⟨-, -, MH2, -, -, hH2⟩ := exists_bounds_C2 hH (-b) (-a)
  -- cutoffs and amplitudes
  obtain ⟨η, hη2, hηs, -, hηc⟩ := exists_end_cutoff (a := -b) (a' := -b') (b' := -a') (b := -a)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨χ, Kχ, Kχ2, hχ, hχs, hχ0, hχ1, hKχ, hχd1, hχd2⟩ := exists_transverse_cutoff hδ
  have hH1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  set A₁ : ℝ → ℂ := fun t => (η t : ℂ) * gbAmp H lam t with hA₁def
  set A₂ : ℝ → ℂ := fun t => (η t : ℂ) * gbAmp H 0 t with hA₂def
  have hηC : ContDiff ℝ 2 (fun t => (η t : ℂ)) := Complex.ofRealCLM.contDiff.comp hη2
  have hA₁ : ContDiff ℝ 2 A₁ := hηC.mul (contDiff_gbAmp hH1 lam)
  have hA₂ : ContDiff ℝ 2 A₂ := hηC.mul (contDiff_gbAmp hH1 0)
  have hA₁s : ∀ t, t ∉ Icc (-b) (-a) → A₁ t = 0 := fun t ht => by simp [hA₁def, hηs t ht]
  have hA₂s : ∀ t, t ∉ Icc (-b) (-a) → A₂ t = 0 := fun t ht => by simp [hA₂def, hηs t ht]
  obtain ⟨Mα₁, Mα₁', Mα₁'', hα₁, hα₁', hα₁''⟩ := exists_bounds_C2 hA₁ (-b) (-a)
  obtain ⟨Mα₂, Mα₂', Mα₂'', hα₂, hα₂', hα₂''⟩ := exists_bounds_C2 hA₂ (-b) (-a)
  -- the transport equation at every tube point of `Q_{2L}`
  have hmid : ∀ x ∈ boxSetND b3 (2 * L), yz2 x ∈ Φ '' (Icc (-b) (-a) ×ˢ Icc (-δ) δ) →
      (Θ (yz2 x)).1 ∈ Icc (-b') (-a') := by
    rintro x hx ⟨⟨t, s⟩, ⟨ht, hs⟩, hΦ⟩
    rw [← hΦ, hT'.left_inv _ ⟨ht, hs⟩]
    by_contra hn
    have htJ : t ∈ J := by
      rcases le_or_gt t (-b') with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · refine Or.inr ⟨?_, ht.2⟩
        by_contra h'
        exact hn ⟨h.le, (not_le.mp h').le⟩
    have hs' : s ∈ Icc (-δ₁) δ₁ :=
      ⟨by linarith [hs.1, min_le_right δ₀ δ₁], hs.2.trans (min_le_right δ₀ δ₁)⟩
    have hF : yz2 x ∈ F := abs_le_of_mem_box hx
    rw [← hΦ] at hF
    exact hav t htJ s hs' hF
  have htr₁ : ∀ x ∈ boxSetND b3 (2 * L), yz2 x ∈ Φ '' (Icc (-b) (-a) ×ˢ Icc (-δ) δ) →
      2 * deriv A₁ (Θ (yz2 x)).1 + (H (Θ (yz2 x)).1 + 2 * (lam : ℂ)) * A₁ (Θ (yz2 x)).1 = 0 :=
    fun x hx hy => by
      obtain ⟨h1, h0⟩ := hηc _ (hmid x hx hy)
      exact transport_cut hη2 hH.continuous lam h1 h0
  have htr₂ : ∀ x ∈ boxSetND b3 (2 * L), yz2 x ∈ Φ '' (Icc (-b) (-a) ×ˢ Icc (-δ) δ) →
      2 * deriv A₂ (Θ (yz2 x)).1 + (H (Θ (yz2 x)).1 + 2 * ((0 : ℝ) : ℂ)) *
        A₂ (Θ (yz2 x)).1 = 0 :=
    fun x hx hy => by
      obtain ⟨h1, h0⟩ := hηc _ (hmid x hx hy)
      exact transport_cut hη2 hH.continuous 0 h1 h0
  -- potentials
  have hq₁ := continuous_ctaPotential hgeo.contDiff_mu.continuous hc₁ hc₁pos
  have hq₂ := continuous_ctaPotential hgeo.contDiff_mu.continuous hc₂ hc₂pos
  obtain ⟨Mq, hMq, hq₁b, hq₂b⟩ := exists_bound_potential hL hq₁ hq₂
  have hΦ1 : ContDiff ℝ 1 Φ := contDiff_one_tubeChart hgeo
  have hIm : ∀ t ∈ Icc (-b) (-a), c₀ ≤ (H t).im := fun t ht => (hHI t ht).1
  have hHb : ∀ t ∈ Icc (-b) (-a), ‖H t‖ ≤ MH := fun t ht => (hHI t ht).2
  have hβb : ∀ t ∈ Icc (-b) (-a), |β t| ≤ Mβ := fun t ht => by
    simpa [Real.norm_eq_abs] using hMβ t ht
  obtain ⟨B₁, C₁, hB₁, hC₁, h₁⟩ := cutBeam_beam_bounds hT' hΦ1 hgeo.contDiff_mu.continuous hL hab
    hδ hC hH hA₁ hχ hχs hA₁s hc₀ hric hHb hβb hH2 hIm hα₁ hα₁' hα₁'' hKχ hχ1 hχd1 hχd2 hq₁ hMq
    hq₁b htr₁
  obtain ⟨B₂, C₂', hB₂, hC₂', h₂⟩ := star_cutBeam_beam_bounds hT' hΦ1
    hgeo.contDiff_mu.continuous hL hab hδ hC hH hA₂ hχ hχs hA₂s hc₀ hric hHb hβb hH2 hIm hα₂
    hα₂' hα₂'' hKχ hχ1 hχd1 hχd2 hq₂ hMq hq₂b htr₂
  -- the leading term
  have hfR : ∀ x : R3, R < ‖x‖ → ctaPotential μ c₁ x - ctaPotential μ c₂ x = 0 :=
    potential_sub_eq_zero hsupp₁ hsupp₂
  have hGt : ∀ t ∈ Icc (-T) T, ((((χ 0) ^ 2 : ℝ) : ℂ) * A₁ t * star (A₂ t)) =
      1 * ((Real.exp (-lam * t) * Real.sqrt (H t).im : ℝ) : ℂ) := fun t ht => by
    have hη1 : η t = 1 := (hηc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have hw := (gbAmp_norm_sq_eq hy2 hode hy0 hdy0 lam t).2
    simp only [hA₁def, hA₂def, hη1, hχ0]
    rw [← hw]
    simp
    ring
  have hlim := tendsto_cutBeam_pair_xray hgeo hT' hL (hq₁.sub hq₂) lam (-lam) hab hT0.le hTab hH
    hχ hA₁ hA₂ hχs hA₁s hA₂s hc₀ hIm hGt
    (fun t _ ht x₀ => eq_zero_of_escape_neg hesc hfR hRL hp0 hp1 ht x₀)
    (fun q _ hq x₀ => eq_zero_of_not_mem_box hfR hRL hq x₀)
  have hX : (∫ t in (-T)..T, ((Real.exp (-lam * t) : ℝ) : ℂ) *
      partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam (γ t)) =
      ctaXRay L T μ c₁ c₂ hM hK lam p := by
    unfold ctaXRay
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (fun t => ((Real.exp (lam * t) : ℝ) : ℂ) *
        partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
          (xy2 (geodesicFlow2D hM hK t p)))
    rw [neg_neg] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hγdef, mul_neg, neg_mul]
  refine ⟨max B₁ B₂, max C₁ C₂', 1, fun τ => cutBeam τ lam H χ A₁ Θ V,
    fun τ x => star (cutBeam τ 0 H χ A₂ Θ V x), le_max_of_le_left hB₁, le_max_of_le_left hC₁,
    one_ne_zero, fun τ hτ => ⟨(h₁ τ hτ).1, (h₂ τ hτ).1⟩,
    fun τ hτ => ⟨(h₁ τ hτ).2.1.trans (le_max_left _ _), (h₂ τ hτ).2.1.trans (le_max_right _ _)⟩,
    fun τ hτ => ⟨(h₁ τ hτ).2.2.trans (by gcongr; exact le_max_left _ _),
      (h₂ τ hτ).2.2.trans (by gcongr; exact le_max_right _ _)⟩, ?_⟩
  rw [← hX]
  exact hlim

/-! ## The capstone -/

/-- **Curved 3D anisotropic Calderón for simple metrics (DKSU 2009).** For a `C⁵` conformal
factor `μ` with `K ≤ 0` on `[-L/2, L/2]²`, a geodesic field with bounded derivatives up to order
`5`, AH58's convexity and uniform escape time, and the simple-metric hypothesis
`HasSimpleExitSegments` (injective trajectories that leave `[-L, L]²`), positive `C⁵`
conductivities equal to `1` outside `closedBall 0 R` (`2R < L`) with equal weak `H¹(Q_L)` DtN maps
agree on `Q_L`. This is `dksu_curved_calderon_3D_of_beams` with `HasCTABeamPairs` proved by
`hasCTABeamPairs_of_simple`. **Simple metrics only**: self-crossing geodesics are not covered. -/
theorem dksu_curved_calderon_3D_simple {R L T c_min C_max : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ (5 : ℕ) μ)
    (hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK) (hsimple : HasSimpleExitSegments L T hM hK)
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
    (hasCTABeamPairs_of_simple hL hRL hμ hM hK hW hesc hsimple (hc₁.of_le (by norm_num))
      (hc₂.of_le (by norm_num)) hc₁pos hc₂pos hsupp₁ hsupp₂)

end MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D
