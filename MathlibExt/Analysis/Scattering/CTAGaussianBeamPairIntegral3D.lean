/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D

/-!
# Leading term of a beam pair with a general amplitude product (DKLS gluing, G5 part B)

`CTAGaussianBeamPairLimit3D.tendsto_cutBeam_pair_xray` needs the amplitude product
`χ(0)² A₁(t) conj A₂(t)` to be `κ e^{ωt} √(Im H(t))` on `[-T, T]` with ONE constant `κ`. For two
neighbouring pieces of a glued beam, `A₁ = ηⱼ α_λ` and `A₂ = ηₖ α₀`, the product carries the
varying factor `ηⱼ ηₖ`, so that form does not apply. `tendsto_cutBeam_pair_integral` keeps the
limit in the general form of `tendsto_beam_pair_integral`:
`∫_{Q_L} f b₁ b₂ e^{2μ} → ∫ Q(γ t) · χ(0)² A₁(t) conj A₂(t) · √(π / Im H(t)) dt`.
The sum over neighbouring pairs then reassembles `(∑ⱼ ηⱼ)² = 1`.

Known mathematics (Dos Santos Ferreira–Kenig–Salo–Uhlmann 2009); formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamPairIntegral3D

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
open MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D

variable {μ : R2 → ℝ} {a b δ C C₂ : ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ} {V : Set R2}

/-- **Leading term of a cut-off beam pair, general amplitudes.** With `b₁ = cutBeam τ λ H χ A₁ Θ V`,
`b₂ = conj (cutBeam τ 0 H χ A₂ Θ V)` on the tube chart of an `IsTubeGeodesic`, `c₀ ≤ Im H` on
`[a, b]`, and `f` vanishing over tube points outside the box,
`∫_{Q_L} f b₁ b₂ e^{2μ} → ∫ Q(γ t) · χ(0)² A₁(t) conj A₂(t) · √(π / Im H(t)) dt`. -/
theorem tendsto_cutBeam_pair_integral {γ : ℝ → R2} {θ : ℝ → ℝ} (h : IsTubeGeodesic μ γ θ)
    (hT : TubeInverseChart μ (tubeChart μ γ θ) a b δ C C₂ β Θ V) {L : ℝ} (hL : 0 < L)
    {f : R3 → ℂ} (hf : Continuous f) (lam : ℝ) (hab : a ≤ b) {H : ℝ → ℂ} {χ : ℝ → ℝ}
    {A₁ A₂ : ℝ → ℂ} (hH : ContDiff ℝ 2 H) (hχ : ContDiff ℝ 2 χ) (hA₁ : ContDiff ℝ 2 A₁)
    (hA₂ : ContDiff ℝ 2 A₂) (hχs : ∀ s, s ∉ Icc (-δ) δ → χ s = 0)
    (hA₁s : ∀ t, t ∉ Icc a b → A₁ t = 0) (hA₂s : ∀ t, t ∉ Icc a b → A₂ t = 0) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hIm : ∀ t ∈ Icc a b, c₀ ≤ (H t).im)
    (hsupp : ∀ p ∈ Icc a b ×ˢ Icc (-δ) δ,
      tubeChartR μ γ θ p ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2) →
      ∀ x₀, f (mk3 x₀ (tubeChartR μ γ θ p).1 (tubeChartR μ γ θ p).2) = 0) :
    Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
        f x * cutBeam τ lam H χ A₁ Θ V x * star (cutBeam τ 0 H χ A₂ Θ V x) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 (∫ t : ℝ, partialFourierX0 L f lam (γ t) *
        ((((χ 0) ^ 2 : ℝ) : ℂ) * A₁ t * star (A₂ t)) *
          ((Real.sqrt (π / (H t).im) : ℝ) : ℂ))) := by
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
  have hlim := tendsto_beam_pair_integral hL h.contDiff_mu.continuous hf lam
    (contDiff_tubeChartR h) hab (injOn_tubeChartR hT) hGc hG0 hcon hc₀ hIm hsupp
    (b₁ := fun τ => cutBeam τ lam H χ A₁ Θ V)
    (b₂ := fun τ x => star (cutBeam τ 0 H χ A₂ Θ V x))
    (fun τ _ => (contDiff_cutBeam hT hΦc hH hχ hA₁ hχs hA₁s).continuous)
    (fun τ _ => continuous_star.comp (contDiff_cutBeam hT hΦc hH hχ hA₂ hχs hA₂s).continuous) W
    (fun τ hτ x₀ y₁ y₂ => ?_) (fun τ _ p hp => ?_) (fun τ _ y hy => ?_)
  · convert hlim using 2
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [limitAmp_tubeChartR_zero h, hG]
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

end MathlibExt.Analysis.Scattering.CTAGaussianBeamPairIntegral3D
