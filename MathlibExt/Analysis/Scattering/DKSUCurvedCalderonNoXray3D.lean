/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D
public import MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D

/-!
# Curved DKSU 3D Calderón without the X-ray hypothesis (DKSU rung 4)

AH58's `nonvacuous_dksu_curved_anisotropic_calderon_3D_H1` proves `c₁ = c₂` on `Q_L` from equal
weak `H¹` DtN maps, `K ≤ 0`, a regular geodesic flow, and `hxray`: vanishing attenuated geodesic
X-ray integrals of `partialFourierX0 L (q₁ - q₂) λ` for `|λ| < 1 / T`. This file derives
`hxray` from the DtN data, so that the only remaining input is the existence of Gaussian-beam
amplitude pairs (rung 3b), stated as the single named hypothesis `HasCTABeamPairs`.

## Main definitions

* `ctaXRay`: the attenuated geodesic X-ray integral of AH58's `hxray`.
* `HasCTABeamPairs`: for each admissible `λ` and starting point `p`, `C²` amplitude families
  `b₁ τ, b₂ τ` with bounded weighted `L²` norm, `O(√τ)` Carleman residual, and leading term
  tending to `√π κ · ctaXRay` for some `κ ≠ 0`. Rung 3b's job is to prove it.

## Main results

* `ctaXRay_eq_zero_of_beams`: equal weak DtN maps + `HasCTABeamPairs` ⇒ every such X-ray
  integral vanishes (via rung 3a's `cta_dtn_leading_limit_eq_zero`).
* `dksu_curved_calderon_3D_of_beams`: AH58's conclusion `c₁ = c₂` on `Q_L` with `hxray`
  replaced by `HasCTABeamPairs`, for conductivities equal to `1` outside `closedBall 0 R`,
  `2R < L` (the known-collar class; AH58's `hext_trans` follows from it).

## Honest scope

Known mathematics (Dos Santos Ferreira–Kenig–Salo–Uhlmann 2009); formalization only. The
Gaussian beams themselves are not constructed here.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D

open MeasureTheory Metric Real Set Topology Filter
open scoped NNReal
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D

/-- The attenuated geodesic X-ray integral of AH58's `hxray`:
`∫_{-T}^{T} e^{λ t} (partialFourierX0 L (q₁ - q₂) λ)(xy2 (φ_t p)) dt`. -/
noncomputable def ctaXRay (L T : ℝ) (μ : R2 → ℝ) (c₁ c₂ : R3 → ℝ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (lam : ℝ) (p : R3) : ℂ :=
  ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
    partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
      (xy2 (geodesicFlow2D hM hK t p))

/-- **Rung 3b's target.** For every `|λ| < 1 / T` and every `p` with `|p₀|, |p₁| ≤ L`, there are
`C²` amplitude families `b₁ τ, b₂ τ` (`τ ≥ 1`) with weighted norms `‖b_j τ‖_{L²(Q_L, e^{2μ})} ≤ B`,
Carleman residuals `‖P_τ b₁ - q₁ b₁‖, ‖P_{-τ} b₂ - q₂ b₂‖ ≤ C √τ` in `L²(Q_{2L}, e^{2μ})`, and
leading term `∫_{Q_L} (q₁ - q₂) b₁ b₂ e^{2μ} → √π κ · ctaXRay` for some `κ ≠ 0`. -/
def HasCTABeamPairs (L T : ℝ) (μ : R2 → ℝ) (c₁ c₂ : R3 → ℝ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ)) : Prop :=
  ∀ lam : ℝ, |lam| < 1 / T → ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
    ∃ (B C : ℝ) (κ : ℂ) (b₁ b₂ : ℝ → R3 → ℂ), 0 ≤ B ∧ 0 ≤ C ∧ κ ≠ 0 ∧
      (∀ τ ≥ 1, ContDiff ℝ 2 (b₁ τ) ∧ ContDiff ℝ 2 (b₂ τ)) ∧
      (∀ τ ≥ 1, wNorm L μ (b₁ τ) ≤ B ∧ wNorm L μ (b₂ τ) ≤ B) ∧
      (∀ τ ≥ 1,
        wNorm (2 * L) μ (fun x => ctaCarlemanOp μ τ (b₁ τ) x - ctaPotential μ c₁ x * b₁ τ x) ≤
          C * Real.sqrt τ ∧
        wNorm (2 * L) μ (fun x => ctaCarlemanOp μ (-τ) (b₂ τ) x - ctaPotential μ c₂ x * b₂ τ x) ≤
          C * Real.sqrt τ) ∧
      Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
          (ctaPotential μ c₁ x - ctaPotential μ c₂ x) * b₁ τ x * b₂ τ x *
            ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
        atTop (𝓝 (((Real.sqrt Real.pi : ℝ) : ℂ) * κ * ctaXRay L T μ c₁ c₂ hM hK lam p))

/-- `q_c = Δ_g √c / √c` is continuous for positive `C²` `c`. -/
lemma continuous_ctaPotential {μ : R2 → ℝ} (hμ : Continuous μ) {c : R3 → ℝ}
    (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x) : Continuous (ctaPotential μ c) := by
  have hs : ContDiff ℝ 2 (realCondSqrt c) :=
    Complex.ofRealCLM.contDiff.comp (hc.sqrt fun x => (hcpos x).ne')
  exact (continuous_ctaLaplacian hμ hs).div hs.continuous (realCondSqrt_ne_zero hcpos)

/-- A continuous potential is bounded on `Q_{2L}` by some `M ≥ 0`. -/
lemma exists_bound_potential {L : ℝ} (hL : 0 < L) {q₁ q₂ : R3 → ℂ} (hq₁ : Continuous q₁)
    (hq₂ : Continuous q₂) : ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ boxSetND b3 (2 * L), ‖q₁ x‖ ≤ M) ∧
      ∀ x ∈ boxSetND b3 (2 * L), ‖q₂ x‖ ≤ M := by
  obtain ⟨M₁, hM₁⟩ := exists_bound_box (by positivity : 0 < 2 * L) hq₁.norm
  obtain ⟨M₂, hM₂⟩ := exists_bound_box (by positivity : 0 < 2 * L) hq₂.norm
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun x hx => ?_, fun x hx => ?_⟩
  · exact (le_abs_self _).trans ((hM₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (le_abs_self _).trans ((hM₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- **`hxray` from the DtN data.** Under rung 2's hypotheses and `HasCTABeamPairs`, every
attenuated geodesic X-ray integral `ctaXRay … λ p` with `|λ| < 1 / T`, `|p₀|, |p₁| ≤ L` vanishes. -/
theorem ctaXRay_eq_zero_of_beams {R L T c_min C_max : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hbeam : HasCTABeamPairs L T μ c₁ c₂ hM hK) :
    ∀ lam : ℝ, |lam| < 1 / T → ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ctaXRay L T μ c₁ c₂ hM hK lam p = 0 := by
  intro lam hlam p hp0 hp1
  obtain ⟨B, C, κ, b₁, b₂, hB, hC, hκ, hbc, hbb, hres, hlim⟩ := hbeam lam hlam p hp0 hp1
  have hq₁ := continuous_ctaPotential hμ.continuous hc₁ hc₁pos
  have hq₂ := continuous_ctaPotential hμ.continuous hc₂ hc₂pos
  obtain ⟨Mq, hMq, hq₁b, hq₂b⟩ := exists_bound_potential hL hq₁ hq₂
  have h0 := cta_dtn_leading_limit_eq_zero hL hRL hc_min hMq hB hC hμ hc₁ hc₂ hc₁pos hc₂pos
    hsupp₁ hsupp₂ hA₁ hA₂ hE₁ hE₂ hdtn hq₁ hq₂ hq₁b hq₂b hbc hbb hres hlim
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (mul_ne_zero hpi hκ)
  · exact h

/-- A conductivity equal to `1` outside `closedBall 0 R` is `1` at `x` when `R < ‖x‖`. -/
lemma eq_one_of_tsupport {c : R3 → ℝ} {R : ℝ}
    (hsupp : tsupport (fun x => c x - 1) ⊆ Metric.closedBall (0 : R3) R) {x : R3}
    (hx : R < ‖x‖) : c x = 1 := by
  have hn : x ∉ tsupport (fun x => c x - 1) := fun h => by
    have := hsupp h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have h0 : c x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => c x - 1) hn
  linarith

/-- **DKSU rung 4: curved 3D anisotropic Calderón from DtN data and Gaussian beams.**
AH58's `nonvacuous_dksu_curved_anisotropic_calderon_3D_H1` with its `hxray` hypothesis replaced by
`HasCTABeamPairs` (rung 3b's construction), for positive `C⁵` conformal factors equal to `1`
outside `closedBall 0 R`, `2R < L`: equal weak `H¹(Q_L)` DtN maps give `c₁ = c₂` on `Q_L`. -/
theorem dksu_curved_calderon_3D_of_beams {R L T c_min C_max : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK)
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
      hE₁ hE₂)
    (hbeam : HasCTABeamPairs L T μ c₁ c₂ hM hK) :
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x := by
  have hext : ∀ x : R3, (L / 2 < |x 1| ∨ L / 2 < |x 2|) → c₁ x = c₂ x := fun x hx => by
    have hRx : R < ‖x‖ := by
      have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
      have h2 : |x 2| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 2
      rcases hx with hx | hx <;> linarith
    rw [eq_one_of_tsupport hsupp₁ hRx, eq_one_of_tsupport hsupp₂ hRx]
  have hxray := ctaXRay_eq_zero_of_beams hL hRL hc_min (hμ.of_le (by norm_num))
    (hc₁.of_le (by norm_num)) (hc₂.of_le (by norm_num)) hc₁pos hc₂pos hsupp₁ hsupp₂ _ _ hE₁ hE₂
    hdtn hM hK hbeam
  exact nonvacuous_dksu_curved_anisotropic_calderon_3D_H1 hL hc_min hμ hK_curv hM hK hW_c3 hconv
    hesc hc₁ hc₂ hc₁pos hc₂pos hext hE₁ hE₂ hdtn hxray

end MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D
