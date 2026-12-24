/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D

/-!
# Leading term of the cut-off Gaussian-beam pair (DKSU rungs 3b-3b + 3b-4)

Item (iv) of `HasCTABeamPairs` for the cut-off beams of `CTAGaussianBeamCutoff3D`:
`b₁ = cutBeam τ λ H χ A₁ Θ V` and `b₂ = conj (cutBeam τ 0 H χ A₂ Θ V)`, built on the tube chart
`Φ = tubeChart μ γ θ` of an `IsTubeGeodesic` with an inverse chart `TubeInverseChart`.

## Main results

* `cutW_mul_star_cutW`: on the tube, `W₁ · conj W₂ = χ(s)² A₁(t) conj A₂(t) e^{-τ Im H(t) s²}`.
* `tendsto_cutBeam_pair_xray`: if `χ(0)² A₁(t) conj A₂(t) = κ e^{ωt} √(Im H(t))` on
  `[-T, T] ⊆ [a, b]`, `f` vanishes over `γ(t)` for the other `t ∈ [a, b]` and over tube points
  outside the box, then `∫_{Q_L} f b₁ b₂ e^{2μ} → √π κ ∫_{-T}^{T} e^{ωt} Q(γ(t)) dt`.

Known mathematics (Dos Santos Ferreira–Kenig–Salo–Uhlmann 2009); formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D

open MeasureTheory Real Set Filter Topology
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D

variable {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2} {a b δ C C₂ : ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ}
  {V : Set R2}

/-- **The transverse profiles on the tube:**
`W₁(Φ p) conj W₂(Φ p) = χ(s)² A₁(t) conj A₂(t) e^{-τ Im H(t) s²}` for `p = (t, s) ∈ S`. -/
lemma cutW_mul_star_cutW (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) (τ : ℝ) (H : ℝ → ℂ)
    (χ : ℝ → ℝ) (A₁ A₂ : ℝ → ℂ) {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc (-δ) δ) :
    cutW τ H χ A₁ Θ V (Φ p) * star (cutW τ H χ A₂ Θ V (Φ p)) =
      ((((χ p.2) ^ 2 : ℝ) : ℂ) * A₁ p.1 * star (A₂ p.1)) *
        ((Real.exp (-(τ * (H p.1).im * p.2 ^ 2)) : ℝ) : ℂ) := by
  have hV : Φ p ∈ V := hT.image_subset ⟨p, hp, rfl⟩
  have hΘ : Θ (Φ p) = p := hT.left_inv p hp
  set E := Complex.exp (Complex.I * (τ : ℂ) * tubeF H p) with hEdef
  have hE : E * star E = ((Real.exp (-(τ * (H p.1).im * p.2 ^ 2)) : ℝ) : ℂ) := by
    have hn : ‖E‖ = Real.exp (-(τ * (H p.1).im * p.2 ^ 2 / 2)) := norm_cexp_tubePhase τ H _ _
    rw [Complex.star_def, Complex.mul_conj', hn, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  have hc : ((χ p.2 : ℝ) : ℂ) * star ((χ p.2 : ℝ) : ℂ) = (((χ p.2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  simp only [cutW, cutAmp, hV, ↓reduceIte, hΘ]
  rw [← hE, ← hc]
  simp only [star_mul']
  ring

/-- The tube chart in coordinates is injective on `S` when it has an inverse chart there. -/
lemma injOn_tubeChartR {γ : ℝ → R2} {θ : ℝ → ℝ}
    (hT : TubeInverseChart μ (tubeChart μ γ θ) a b δ C C₂ β Θ V) :
    InjOn (tubeChartR μ γ θ) (Icc a b ×ˢ Icc (-δ) δ) := fun p hp q hq hpq => by
  have h : tubeChart μ γ θ p = tubeChart μ γ θ q := by
    rw [← mk2_tubeChartR, ← mk2_tubeChartR, hpq]
  rw [← hT.left_inv p hp, ← hT.left_inv q hq, h]

lemma xPhase_mk3 (lam x₀ y₁ y₂ : ℝ) :
    xPhase lam (mk3 x₀ y₁ y₂) = Complex.exp (Complex.I * ((lam * x₀ : ℝ) : ℂ)) := by
  have h0 : (mk3 x₀ y₁ y₂) 0 = x₀ := by simp [mk3]
  simp only [xPhase, h0]
  congr 1
  push_cast
  ring

/-- **Item (iv) for the cut-off beam pair.** With `b₁ = cutBeam τ λ H χ A₁ Θ V`,
`b₂ = conj (cutBeam τ 0 H χ A₂ Θ V)` on the tube chart of an `IsTubeGeodesic`, if
`χ(0)² A₁(t) conj A₂(t) = κ e^{ωt} √(Im H(t))` on `[-T, T] ⊆ [a, b]`, `c₀ ≤ Im H` on `[a, b]`,
and `f` vanishes over `γ(t)` for `t ∈ [a, b] \ [-T, T]` and over tube points outside the box, then
`∫_{Q_L} f b₁ b₂ e^{2μ} → √π κ ∫_{-T}^{T} e^{ωt} Q(γ(t)) dt`. -/
theorem tendsto_cutBeam_pair_xray {γ : ℝ → R2} {θ : ℝ → ℝ} (h : IsTubeGeodesic μ γ θ)
    (hT : TubeInverseChart μ (tubeChart μ γ θ) a b δ C C₂ β Θ V) {L : ℝ} (hL : 0 < L)
    {f : R3 → ℂ} (hf : Continuous f) (lam ω : ℝ) {T : ℝ} (hab : a ≤ b) (hT0 : 0 ≤ T)
    (hTab : Icc (-T) T ⊆ Icc a b) {H : ℝ → ℂ} {χ : ℝ → ℝ} {A₁ A₂ : ℝ → ℂ}
    (hH : ContDiff ℝ 2 H) (hχ : ContDiff ℝ 2 χ) (hA₁ : ContDiff ℝ 2 A₁) (hA₂ : ContDiff ℝ 2 A₂)
    (hχs : ∀ s, s ∉ Icc (-δ) δ → χ s = 0) (hA₁s : ∀ t, t ∉ Icc a b → A₁ t = 0)
    (hA₂s : ∀ t, t ∉ Icc a b → A₂ t = 0) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hIm : ∀ t ∈ Icc a b, c₀ ≤ (H t).im) {κ : ℂ}
    (hGt : ∀ t ∈ Icc (-T) T, ((((χ 0) ^ 2 : ℝ) : ℂ) * A₁ t * star (A₂ t)) =
      κ * ((Real.exp (ω * t) * Real.sqrt (H t).im : ℝ) : ℂ))
    (hfγ : ∀ t ∈ Icc a b, t ∉ Icc (-T) T → ∀ x₀, f (mk3 x₀ (γ t 0) (γ t 1)) = 0)
    (hsupp : ∀ p ∈ Icc a b ×ˢ Icc (-δ) δ,
      tubeChartR μ γ θ p ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2) →
      ∀ x₀, f (mk3 x₀ (tubeChartR μ γ θ p).1 (tubeChartR μ γ θ p).2) = 0) :
    Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
        f x * cutBeam τ lam H χ A₁ Θ V x * star (cutBeam τ 0 H χ A₂ Θ V x) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 (((Real.sqrt π : ℝ) : ℂ) * κ *
        ∫ t in (-T)..T, ((Real.exp (ω * t) : ℝ) : ℂ) * partialFourierX0 L f lam (γ t))) := by
  set S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-δ) δ with hS
  have hΦc : Continuous (tubeChart μ γ θ) := h.contDiff_tubeChart.continuous
  set G : ℝ × ℝ → ℂ := fun p => (((χ p.2) ^ 2 : ℝ) : ℂ) * A₁ p.1 * star (A₂ p.1) with hG
  set W : ℝ → ℝ × ℝ → ℂ := fun τ y =>
    cutW τ H χ A₁ Θ V (mk2 y.1 y.2) * star (cutW τ H χ A₂ Θ V (mk2 y.1 y.2)) with hW
  have hGc : Continuous G := by
    refine ((Complex.continuous_ofReal.comp ((hχ.continuous.comp continuous_snd).pow 2)).mul
      (hA₁.continuous.comp continuous_fst)).mul ?_
    exact continuous_star.comp (hA₂.continuous.comp continuous_fst)
  have hG0 : ∀ p ∉ S, G p = 0 := fun p hp => by
    by_cases h1 : p.1 ∈ Icc a b
    · have h2 : p.2 ∉ Icc (-δ) δ := fun h2 => hp ⟨h1, h2⟩
      simp [hG, hχs _ h2]
    · simp [hG, hA₁s _ h1]
  have hcon : ContinuousOn (fun t => (H t).im) (Icc a b) :=
    (Complex.continuous_im.comp hH.continuous).continuousOn
  refine tendsto_tube_beam_pair_xray h hL hf lam ω hab hT0 hTab (injOn_tubeChartR hT) hGc hG0
    hcon hc₀ hIm (fun t ht => ?_) hfγ hsupp (fun τ _ => ?_) (fun τ _ => ?_) W
    (fun τ hτ x₀ y₁ y₂ => ?_) (fun τ _ p hp => ?_) (fun τ _ y hy => ?_)
  · simpa [hG] using hGt t ht
  · exact (contDiff_cutBeam hT hΦc hH hχ hA₁ hχs hA₁s).continuous
  · exact continuous_star.comp (contDiff_cutBeam hT hΦc hH hχ hA₂ hχs hA₂s).continuous
  · -- the product
    have hτ0 : (0 : ℝ) ≤ τ := by linarith
    have hr : ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * star ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
        ((Real.sqrt τ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add' hτ0
        (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    have h0 : xPhase 0 (mk3 x₀ y₁ y₂) = 1 := by simp [xPhase]
    have hyz : yz2 (mk3 x₀ y₁ y₂) = mk2 y₁ y₂ := rfl
    simp only [cutBeam, hyz, h0, xPhase_mk3, hW]
    rw [← hr]
    simp only [star_mul', star_one]
    ring
  · -- the profile on the tube
    have hmk : mk2 (tubeChartR μ γ θ p).1 (tubeChartR μ γ θ p).2 = tubeChart μ γ θ p :=
      mk2_tubeChartR μ γ θ p
    simp only [hW, hmk]
    rw [cutW_mul_star_cutW hT τ H χ A₁ A₂ hp]
  · -- the profile vanishes off the tube
    have hy' : mk2 y.1 y.2 ∉ tubeChart μ γ θ '' S := by
      rintro ⟨p, hp, hpy⟩
      refine hy ⟨p, hp, ?_⟩
      have h1 := congrArg (fun z : R2 => z 0) hpy
      have h2 := congrArg (fun z : R2 => z 1) hpy
      simp only [tubeChart, mk2] at h1 h2
      simp only [tubeChartR]
      ext
      · simpa using h1
      · simpa using h2
    simp only [hW, cutW_eq_zero hT hχs hA₁s hy', zero_mul]

end MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D
