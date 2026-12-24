/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D

/-!
# Cut-off curved CTA Gaussian beams (DKSU rung 3b-3b)

The beam of rung 3b-2d, `e^{iτΨ} e^{iλx₀} α(t)`, is generalised to an arbitrary `C²` amplitude
`G(t, s)` in tube coordinates (`ctaCarlemanOp_tubeBeamG`), and then specialised to the cut-off
amplitude `G(t, s) = χ(s) A(t)` (`cutAmp`), where `χ` is a transverse cutoff and `A = η α` carries
the longitudinal cutoff `η`. The pointwise residual bound `norm_ctaCarlemanOp_cutBeam_le` keeps
the shape `(M₂ τ² |s|³ + M₁ τ |s| + M₀) e^{−(c₀/2) τ s²}`: the `χ'` terms are `O(|s|)` because
`|χ'(s)| ≤ K_χ |s|` (true for `χ(s) = ρ(s/δ)` with `ρ' = 0` near `0`), and the `η'` terms are
excluded by asking the transport equation for `A` itself at the point.

The global beam `cutBeam` is built from an inverse chart `Θ` of the tube chart `Φ`, taken as the
hypothesis `TubeInverseChart` (its fields are projections of the chart-inverse rung 3b-3a):
`W = e^{iτψ(Θ)} χ A` on the open set `V`, `0` off `V`. It is `C²`
(`contDiff_cutBeam`), vanishes off `Φ(S)` (`cutBeam_eq_zero`), and on the tube its residual obeys
the bound above (`norm_ctaCarlemanOp_cutBeam_tube_le`, via a bump-localised global chart and germ
locality `ctaCarlemanOp_congr_nhds`). For `λ = 0`, `conj b_τ` is a beam for `P_{−τ}`
(`ctaCarlemanOp_neg_star_cutBeam`), and `cutBeam_mul_star_cutBeam` gives the product of the two
beams on the tube.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D

open Real
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3 e2)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D

/-! ## The beam with a general amplitude -/

private lemma contDiff_comp_yz2' {f : R2 → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun y => f (yz2 y)) :=
  hf.comp (contDiff_yz2.of_le le_top)

/-- **Exact residual of the curved CTA beam with a general amplitude** `G(t, s)`:
`b = e^{iτΨ} e^{iλx₀} G(θ(yz2 x))`. With `(t, s) = θ(yz2 x)`, `ψ_t = 1 + H' s²/2`, `ψ_s = H s`:
`P_τ b = e^{iτΨ} e^{iλx₀} (τ² (1 − eik) G + τ (2iλG + i (2 ⟨∇ψ, ∇G⟩_g + Δ_gΨ G))
  + (iλ)² G + Δ_g G)`.
-/
theorem ctaCarlemanOp_tubeBeamG (μ : R2 → ℝ) {H : ℝ → ℂ} {G : ℝ × ℝ → ℂ} {θ : R2 → ℝ × ℝ}
    (hH : ContDiff ℝ 2 H) (hG : ContDiff ℝ 2 G) (hθ : ContDiff ℝ 2 θ) (lam τ : ℝ) (x : R3) :
    ctaCarlemanOp μ τ
        (fun y => beamExp τ (tubePsi H θ) y * (xPhase lam y * G (θ (yz2 y)))) x =
      beamExp τ (tubePsi H θ) x * xPhase lam x *
        ((τ : ℂ) ^ 2 * (1 - tubeEikonal (chartInvMetric11 μ θ (yz2 x))
            (chartInvMetric12 μ θ (yz2 x)) (chartInvMetric22 μ θ (yz2 x)) (θ (yz2 x)).2
            (H (θ (yz2 x)).1) (deriv H (θ (yz2 x)).1)) * G (θ (yz2 x)) +
          (τ : ℂ) * (2 * Complex.I * (lam : ℂ) * G (θ (yz2 x)) +
            Complex.I * (2 * ((chartInvMetric11 μ θ (yz2 x) : ℂ) *
                (1 + deriv H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) ^ 2 / 2) *
                  pd1 G (θ (yz2 x)) +
              (chartInvMetric12 μ θ (yz2 x) : ℂ) *
                ((1 + deriv H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) ^ 2 / 2) *
                    pd2 G (θ (yz2 x)) +
                  H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) * pd1 G (θ (yz2 x))) +
              (chartInvMetric22 μ θ (yz2 x) : ℂ) *
                (H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ)) * pd2 G (θ (yz2 x))) +
              ctaLaplacian μ (tubePsi H θ) x * G (θ (yz2 x)))) +
          ((Complex.I * (lam : ℂ)) ^ 2 * G (θ (yz2 x)) +
            ((chartInvMetric11 μ θ (yz2 x) : ℂ) * pd1 (pd1 G) (θ (yz2 x)) +
              (chartInvMetric12 μ θ (yz2 x) : ℂ) *
                (pd2 (pd1 G) (θ (yz2 x)) + pd1 (pd2 G) (θ (yz2 x))) +
              (chartInvMetric22 μ θ (yz2 x) : ℂ) * pd2 (pd2 G) (θ (yz2 x)) +
              (chartLap1 μ θ (yz2 x) : ℂ) * pd1 G (θ (yz2 x)) +
              (chartLap2 μ θ (yz2 x) : ℂ) * pd2 G (θ (yz2 x))))) := by
  have hF := contDiff_tubeF hH
  have hFd : Differentiable ℝ (tubeF H) := hF.differentiable (by norm_num)
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hθd : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  have hFθ : Differentiable ℝ (fun y => tubeF H (θ y)) := fun y => (hFd _).comp y (hθd y)
  have hGθ : Differentiable ℝ (fun y => G (θ y)) := fun y => (hGd _).comp y (hθd y)
  have hGθ2 : ContDiff ℝ 2 (fun y => G (θ y)) := hG.comp hθ
  have ha : ContDiff ℝ 2 (fun y => xPhase lam y * G (θ (yz2 y))) :=
    (contDiff_xPhase lam).mul (contDiff_comp_yz2' hGθ2)
  rw [ctaCarlemanOp_beam μ (contDiff_tubePsi hH hθ) ha x]
  have hΨ0 : dirDeriv b3 0 (tubePsi H θ) x = 0 := dirDeriv_zero_comp_yz2 hFθ x
  have hpair : ctaGradPair μ (tubePsi H θ) (tubePsi H θ) x =
      tubeEikonal (chartInvMetric11 μ θ (yz2 x)) (chartInvMetric12 μ θ (yz2 x))
        (chartInvMetric22 μ θ (yz2 x)) (θ (yz2 x)).2 (H (θ (yz2 x)).1)
        (deriv H (θ (yz2 x)).1) := by
    change ctaGradPair μ (fun z => tubeF H (θ (yz2 z))) (fun z => tubeF H (θ (yz2 z))) x = _
    rw [ctaGradPair_comp_chart μ hFd hFd hθd x, pd1_tubeF hH, pd2_tubeF hH]
    unfold tubeEikonal
    ring
  have hpairA : ctaGradPair μ (tubePsi H θ) (fun y => xPhase lam y * G (θ (yz2 y))) x =
      xPhase lam x * ((chartInvMetric11 μ θ (yz2 x) : ℂ) *
          (1 + deriv H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) ^ 2 / 2) *
            pd1 G (θ (yz2 x)) +
        (chartInvMetric12 μ θ (yz2 x) : ℂ) *
          ((1 + deriv H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) ^ 2 / 2) *
              pd2 G (θ (yz2 x)) +
            H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) * pd1 G (θ (yz2 x))) +
        (chartInvMetric22 μ θ (yz2 x) : ℂ) *
          (H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ)) * pd2 G (θ (yz2 x))) := by
    change ctaGradPair μ (fun z => tubeF H (θ (yz2 z)))
      (fun y => xPhase lam y * G (θ (yz2 y))) x = _
    rw [ctaGradPair_xPhase_mul μ lam hFθ hGθ x, ctaGradPair_comp_chart μ hFd hGd hθd x,
      pd1_tubeF hH, pd2_tubeF hH]
  have hlapA : ctaLaplacian μ (fun y => xPhase lam y * G (θ (yz2 y))) x =
      xPhase lam x * ((Complex.I * (lam : ℂ)) ^ 2 * G (θ (yz2 x)) +
        ((chartInvMetric11 μ θ (yz2 x) : ℂ) * pd1 (pd1 G) (θ (yz2 x)) +
          (chartInvMetric12 μ θ (yz2 x) : ℂ) *
            (pd2 (pd1 G) (θ (yz2 x)) + pd1 (pd2 G) (θ (yz2 x))) +
          (chartInvMetric22 μ θ (yz2 x) : ℂ) * pd2 (pd2 G) (θ (yz2 x)) +
          (chartLap1 μ θ (yz2 x) : ℂ) * pd1 G (θ (yz2 x)) +
          (chartLap2 μ θ (yz2 x) : ℂ) * pd2 G (θ (yz2 x)))) := by
    rw [ctaLaplacian_xPhase_mul μ lam hGθ2 x, ctaLaplacian_comp_chart μ hG hθ x]
  rw [hΨ0, hpair, hpairA, hlapA, dirDeriv_xPhase_mul_zero lam hGθ x]
  ring

/-! ## The cut-off amplitude `G(t, s) = χ(s) A(t)` -/

/-- The cut-off amplitude in tube coordinates, `G(t, s) = χ(s) A(t)`. -/
noncomputable def cutAmp (χ : ℝ → ℝ) (A : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := ((χ p.2 : ℝ) : ℂ) * A p.1

private lemma contDiff_ofReal_comp {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun r => ((f r : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private lemma contDiff_deriv_one' {𝕜F : Type*} [NormedAddCommGroup 𝕜F] [NormedSpace ℝ 𝕜F]
    {f : ℝ → 𝕜F} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf)).2.2

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {r : ℝ} (hf : DifferentiableAt ℝ f r) :
    HasDerivAt (fun u => ((f u : ℝ) : ℂ)) ((deriv f r : ℝ) : ℂ) r :=
  hf.hasDerivAt.ofReal_comp

lemma contDiff_cutAmp {χ : ℝ → ℝ} {A : ℝ → ℂ} (hχ : ContDiff ℝ 2 χ) (hA : ContDiff ℝ 2 A) :
    ContDiff ℝ 2 (cutAmp χ A) :=
  ((contDiff_ofReal_comp hχ).comp contDiff_snd).mul (hA.comp contDiff_fst)

/-- Generic product rule for `(t, s) ↦ f(s) g(t)` in tube coordinates. -/
private lemma pd_prod {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    pd1 (fun p : ℝ × ℝ => f p.2 * g p.1) = (fun p => f p.2 * deriv g p.1) ∧
      pd2 (fun p : ℝ × ℝ => f p.2 * g p.1) = (fun p => deriv f p.2 * g p.1) := by
  have hd : Differentiable ℝ (fun p : ℝ × ℝ => f p.2 * g p.1) :=
    ((hf.comp contDiff_snd).mul (hg.comp contDiff_fst)).differentiable (by norm_num)
  refine ⟨funext fun p => pd1_eq (hd p) ?_, funext fun p => pd2_eq (hd p) ?_⟩
  · exact ((hg.differentiable (by norm_num) p.1).hasDerivAt.const_mul (f p.2))
  · exact ((hf.differentiable (by norm_num) p.2).hasDerivAt.mul_const (g p.1))

private lemma cutAmp_eq (χ : ℝ → ℝ) (A : ℝ → ℂ) :
    cutAmp χ A = fun p : ℝ × ℝ => (fun r => ((χ r : ℝ) : ℂ)) p.2 * A p.1 := rfl

private lemma deriv_ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun r => ((f r : ℝ) : ℂ)) = fun r => ((deriv f r : ℝ) : ℂ) :=
  funext fun r => (hasDerivAt_ofReal_comp (hf r)).deriv

/-- All first and second tube partials of `χ(s) A(t)`. -/
lemma pd_cutAmp {χ : ℝ → ℝ} {A : ℝ → ℂ} (hχ : ContDiff ℝ 2 χ) (hA : ContDiff ℝ 2 A)
    (p : ℝ × ℝ) :
    pd1 (cutAmp χ A) p = ((χ p.2 : ℝ) : ℂ) * deriv A p.1 ∧
      pd2 (cutAmp χ A) p = ((deriv χ p.2 : ℝ) : ℂ) * A p.1 ∧
      pd1 (pd1 (cutAmp χ A)) p = ((χ p.2 : ℝ) : ℂ) * deriv (deriv A) p.1 ∧
      pd2 (pd1 (cutAmp χ A)) p = ((deriv χ p.2 : ℝ) : ℂ) * deriv A p.1 ∧
      pd1 (pd2 (cutAmp χ A)) p = ((deriv χ p.2 : ℝ) : ℂ) * deriv A p.1 ∧
      pd2 (pd2 (cutAmp χ A)) p = ((deriv (deriv χ) p.2 : ℝ) : ℂ) * A p.1 := by
  have hc : ContDiff ℝ 2 (fun r => ((χ r : ℝ) : ℂ)) := contDiff_ofReal_comp hχ
  have hχd : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hχ1 : ContDiff ℝ 1 (deriv χ) := contDiff_deriv_one' hχ
  have hA1 : ContDiff ℝ 1 (deriv A) := contDiff_deriv_one' hA
  have hdc : deriv (fun r => ((χ r : ℝ) : ℂ)) = fun r => ((deriv χ r : ℝ) : ℂ) :=
    deriv_ofReal_comp hχd
  have h0 := pd_prod (hc.of_le (by norm_num)) (hA.of_le (by norm_num))
  rw [← cutAmp_eq] at h0
  rw [hdc] at h0
  have h1 := pd_prod (hc.of_le (by norm_num)) hA1
  have h2 := pd_prod (contDiff_ofReal_comp hχ1) (hA.of_le (by norm_num))
  rw [hdc] at h1
  rw [deriv_ofReal_comp (hχ1.differentiable (by norm_num))] at h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0.1]
  · rw [h0.2]
  · rw [h0.1, h1.1]
  · rw [h0.1, h1.2]
  · rw [h0.2, h2.1]
  · rw [h0.2, h2.2]

/-! ## The pointwise bound for the cut-off beam -/

/-- Bound on `|g¹² ψ_t + g²² ψ_s|` on the strip. -/
noncomputable def sGradConst (C δ MH Mβ : ℝ) : ℝ :=
  C * δ ^ 2 * (1 + (MH ^ 2 + Mβ) / 2 * δ ^ 2) + (1 + C * δ) * (MH * δ)

/-- The extra `τ⁰` constant from the transverse cutoff. -/
noncomputable def cutConst0 (C C₂ δ Kχ Kχ2 Mα Mα' : ℝ) : ℝ :=
  2 * (C * δ ^ 2) * (Kχ * δ) * Mα' + (1 + C * δ) * Kχ2 * Mα + C₂ * (Kχ * δ) * Mα

private lemma abs_g11_le' {g₁₁ s β C δ Mβ : ℝ} (hs : |s| ≤ δ) (hβ : |β| ≤ Mβ)
    (h₁₁ : |g₁₁ - 1 - β * s ^ 2| ≤ C * |s| ^ 3) (hC : 0 ≤ C) :
    |g₁₁| ≤ g11Const C δ Mβ := by
  have has : 0 ≤ |s| := abs_nonneg s
  have h2 : s ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ has hs 2
  have h3 : |s| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ has hs 3
  have hb : |β * s ^ 2| ≤ Mβ * δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul hβ h2 (sq_nonneg s) ((abs_nonneg β).trans hβ)
  have htri : |g₁₁| ≤ |g₁₁ - 1 - β * s ^ 2| + 1 + |β * s ^ 2| := by
    have e : g₁₁ = (g₁₁ - 1 - β * s ^ 2) + 1 + β * s ^ 2 := by ring
    calc |g₁₁| = |(g₁₁ - 1 - β * s ^ 2) + 1 + β * s ^ 2| := by rw [← e]
      _ ≤ |(g₁₁ - 1 - β * s ^ 2) + 1| + |β * s ^ 2| := abs_add_le _ _
      _ ≤ |g₁₁ - 1 - β * s ^ 2| + |(1 : ℝ)| + |β * s ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_one]
  unfold g11Const
  nlinarith [mul_le_mul_of_nonneg_left h3 hC]

private lemma norm_ofReal' (r : ℝ) : ‖((r : ℝ) : ℂ)‖ = |r| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- **Pointwise residual bound of the cut-off curved CTA Gaussian beam**
`b = e^{iτΨ} e^{iλx₀} χ(s) A(t)`. Same hypotheses as `norm_ctaCarlemanOp_tubeBeam_le` for `A`
(in particular the transport equation for `A` at `t`, which holds wherever the longitudinal cutoff
is locally constant), plus `|χ(s)| ≤ 1`, `|χ'(s)| ≤ K_χ |s|`, `|χ''(s)| ≤ K_χ₂`. Then
`‖P_τ b(x)‖ ≤ (M₂ τ² |s|³ + M₁ τ |s| + M₀) e^{−(c₀/2) τ s²}`. -/
theorem norm_ctaCarlemanOp_cutBeam_le (μ : R2 → ℝ) {H A : ℝ → ℂ} {χ : ℝ → ℝ}
    {θ : R2 → ℝ × ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A) (hχ : ContDiff ℝ 2 χ)
    (hθ : ContDiff ℝ 2 θ) {lam τ : ℝ} (hτ : 0 ≤ τ)
    {x : R3} {β C C₂ δ MH Mβ MH2 c₀ Mα Mα' Mα'' Kχ Kχ2 : ℝ} (hC : 0 ≤ C)
    (hs : |(θ (yz2 x)).2| ≤ δ)
    (hric : deriv H (θ (yz2 x)).1 = -(H (θ (yz2 x)).1 ^ 2 + β))
    (htr : 2 * deriv A (θ (yz2 x)).1 + (H (θ (yz2 x)).1 + 2 * (lam : ℂ)) * A (θ (yz2 x)).1 = 0)
    (hHb : ‖H (θ (yz2 x)).1‖ ≤ MH) (hβ : |β| ≤ Mβ)
    (hH2 : ‖deriv (deriv H) (θ (yz2 x)).1‖ ≤ MH2) (hIm : c₀ ≤ (H (θ (yz2 x)).1).im)
    (hαb : ‖A (θ (yz2 x)).1‖ ≤ Mα) (hα1 : ‖deriv A (θ (yz2 x)).1‖ ≤ Mα')
    (hα2 : ‖deriv (deriv A) (θ (yz2 x)).1‖ ≤ Mα'') (hKχ : 0 ≤ Kχ)
    (hχ0 : |χ (θ (yz2 x)).2| ≤ 1) (hχ1 : |deriv χ (θ (yz2 x)).2| ≤ Kχ * |(θ (yz2 x)).2|)
    (hχ2 : |deriv (deriv χ) (θ (yz2 x)).2| ≤ Kχ2)
    (h₁₁ : |chartInvMetric11 μ θ (yz2 x) - 1 - β * (θ (yz2 x)).2 ^ 2| ≤
      C * |(θ (yz2 x)).2| ^ 3)
    (h₁₂ : |chartInvMetric12 μ θ (yz2 x)| ≤ C * (θ (yz2 x)).2 ^ 2)
    (h₂₂ : |chartInvMetric22 μ θ (yz2 x) - 1| ≤ C * |(θ (yz2 x)).2|)
    (hL₁ : |chartLap1 μ θ (yz2 x)| ≤ C * |(θ (yz2 x)).2|)
    (hL₂ : |chartLap2 μ θ (yz2 x)| ≤ C₂) :
    ‖ctaCarlemanOp μ τ
        (fun y => beamExp τ (tubePsi H θ) y * (xPhase lam y * cutAmp χ A (θ (yz2 y)))) x‖ ≤
      (eikConst C δ MH Mβ * Mα * τ ^ 2 * |(θ (yz2 x)).2| ^ 3 +
          (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα +
            2 * sGradConst C δ MH Mβ * Kχ * Mα) * τ * |(θ (yz2 x)).2| +
          (resConst0 C δ Mβ lam Mα Mα' Mα'' + cutConst0 C C₂ δ Kχ Kχ2 Mα Mα')) *
        Real.exp (-(c₀ / 2) * τ * (θ (yz2 x)).2 ^ 2) := by
  obtain ⟨e1, e2', e11, e21, e12, e22⟩ := pd_cutAmp hχ hA (θ (yz2 x))
  rw [ctaCarlemanOp_tubeBeamG μ hH (contDiff_cutAmp hχ hA) hθ lam τ x, e1, e2', e11, e21, e12,
    e22]
  set t := (θ (yz2 x)).1 with ht
  set s := (θ (yz2 x)).2 with hs_def
  set g₁₁ := chartInvMetric11 μ θ (yz2 x)
  set g₁₂ := chartInvMetric12 μ θ (yz2 x)
  set g₂₂ := chartInvMetric22 μ θ (yz2 x)
  set L₁ := chartLap1 μ θ (yz2 x)
  set L₂ := chartLap2 μ θ (yz2 x)
  set c := χ s
  set c' := deriv χ s
  set c'' := deriv (deriv χ) s
  have hcutA : cutAmp χ A (θ (yz2 x)) = ((c : ℝ) : ℂ) * A t := rfl
  rw [hcutA]
  have has : 0 ≤ |s| := abs_nonneg s
  have hδ : 0 ≤ δ := has.trans hs
  have hMα : 0 ≤ Mα := (norm_nonneg _).trans hαb
  have hMα' : 0 ≤ Mα' := (norm_nonneg _).trans hα1
  have hMα'' : 0 ≤ Mα'' := (norm_nonneg _).trans hα2
  have hMH : 0 ≤ MH := (norm_nonneg _).trans hHb
  have hMβ : 0 ≤ Mβ := (abs_nonneg β).trans hβ
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans hL₂
  have hKχ2 : 0 ≤ Kχ2 := (abs_nonneg _).trans hχ2
  have hc' : |c'| ≤ Kχ * δ := hχ1.trans (by gcongr)
  have hcs : |c'| ≤ Kχ * |s| := hχ1
  -- the phase factors
  have hE : ‖beamExp τ (tubePsi H θ) x‖ = Real.exp (-(τ * (H t).im * s ^ 2 / 2)) := by
    unfold beamExp
    exact norm_cexp_tubePhase τ H t s
  have hexp : Real.exp (-(τ * (H t).im * s ^ 2 / 2)) ≤ Real.exp (-(c₀ / 2) * τ * s ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ τ * s ^ 2 := mul_nonneg hτ (sq_nonneg s)
    nlinarith
  -- the old coefficients, for `A`
  have heik := tubeEikonal_sub_one_le hC hs hric hHb hβ h₁₁ h₁₂ h₂₂
  have hlap : ‖ctaLaplacian μ (tubePsi H θ) x - H t‖ ≤ lapConst C C₂ δ MH Mβ MH2 * |s| := by
    rw [ctaLaplacian_tubePsi μ hH hθ x]
    exact norm_tubeLap_sub_le hC hs hric hHb hβ hH2 h₁₁ h₁₂ h₂₂ hL₁ hL₂
  have htrans := tubeTransport_le hC hs hric hHb hβ h₁₁ h₁₂ htr hlap hαb hα1
  have hg11 := abs_g11_le' hs hβ h₁₁ hC
  have hG0 : 0 ≤ g11Const C δ Mβ := (abs_nonneg _).trans hg11
  have hL₁' : |L₁| ≤ C * δ := hL₁.trans (by gcongr)
  have hzero : ‖(Complex.I * (lam : ℂ)) ^ 2 * A t + (g₁₁ : ℂ) * deriv (deriv A) t +
      (L₁ : ℂ) * deriv A t‖ ≤ resConst0 C δ Mβ lam Mα Mα' Mα'' := by
    calc ‖(Complex.I * (lam : ℂ)) ^ 2 * A t + (g₁₁ : ℂ) * deriv (deriv A) t +
          (L₁ : ℂ) * deriv A t‖
        ≤ lam ^ 2 * ‖A t‖ + |g₁₁| * ‖deriv (deriv A) t‖ + |L₁| * ‖deriv A t‖ := by
          refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
            (le_of_eq ?_)
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ lam ^ 2 * Mα + g11Const C δ Mβ * Mα'' + (C * δ) * Mα' := by gcongr
      _ = _ := by unfold resConst0; ring
  have heik' : ‖(1 : ℂ) - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)‖ ≤
      eikConst C δ MH Mβ * |s| ^ 3 := by rw [norm_sub_rev]; exact heik
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]
  have hold : ‖(τ : ℂ) ^ 2 * (1 - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)) * A t +
        (τ : ℂ) * (2 * Complex.I * (lam : ℂ) * A t +
          Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
            (g₁₂ : ℂ) * (H t * s)) * deriv A t + ctaLaplacian μ (tubePsi H θ) x * A t)) +
        ((Complex.I * (lam : ℂ)) ^ 2 * A t + (g₁₁ : ℂ) * deriv (deriv A) t +
          (L₁ : ℂ) * deriv A t)‖ ≤
      eikConst C δ MH Mβ * Mα * τ ^ 2 * |s| ^ 3 +
        (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * τ * |s| +
        resConst0 C δ Mβ lam Mα Mα' Mα'' := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      hzero)
    · have he0 : 0 ≤ eikConst C δ MH Mβ * |s| ^ 3 := (norm_nonneg _).trans heik'
      rw [norm_mul, norm_mul, norm_pow, hτn]
      calc τ ^ 2 * ‖(1 : ℂ) - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)‖ * ‖A t‖
          ≤ τ ^ 2 * (eikConst C δ MH Mβ * |s| ^ 3) * Mα := by gcongr
        _ = _ := by ring
    · rw [norm_mul, hτn]
      calc τ * ‖2 * Complex.I * (lam : ℂ) * A t +
            Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
              (g₁₂ : ℂ) * (H t * s)) * deriv A t + ctaLaplacian μ (tubePsi H θ) x * A t)‖
          ≤ τ * ((2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * |s|) := by
            gcongr
        _ = _ := by ring
  -- the new cutoff terms
  have hsn : ‖(s : ℂ)‖ = |s| := norm_ofReal' s
  have hs2 : s ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ has hs 2
  have hH' : ‖deriv H t‖ ≤ MH ^ 2 + Mβ := by
    rw [hric, norm_neg]
    calc ‖H t ^ 2 + (β : ℂ)‖ ≤ ‖H t ^ 2‖ + ‖(β : ℂ)‖ := norm_add_le _ _
      _ = ‖H t‖ ^ 2 + |β| := by rw [norm_pow, norm_ofReal']
      _ ≤ MH ^ 2 + Mβ := by gcongr
  have hψt : ‖1 + deriv H t * (s : ℂ) ^ 2 / 2‖ ≤ 1 + (MH ^ 2 + Mβ) / 2 * δ ^ 2 := by
    calc ‖1 + deriv H t * (s : ℂ) ^ 2 / 2‖ ≤ ‖(1 : ℂ)‖ + ‖deriv H t * (s : ℂ) ^ 2 / 2‖ :=
          norm_add_le _ _
      _ = 1 + ‖deriv H t‖ * |s| ^ 2 / 2 := by
          rw [norm_one, norm_div, norm_mul, norm_pow, hsn, Complex.norm_two]
      _ ≤ 1 + (MH ^ 2 + Mβ) * δ ^ 2 / 2 := by
          have : |s| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ has hs 2
          gcongr
      _ = _ := by ring
  have hg12 : |g₁₂| ≤ C * δ ^ 2 := h₁₂.trans (by gcongr)
  have hg22 : |g₂₂| ≤ 1 + C * δ := by
    have : |g₂₂| ≤ |g₂₂ - 1| + 1 := by
      calc |g₂₂| = |(g₂₂ - 1) + 1| := by ring_nf
        _ ≤ |g₂₂ - 1| + |(1 : ℝ)| := abs_add_le _ _
        _ = _ := by rw [abs_one]
    linarith [h₂₂, mul_le_mul_of_nonneg_left hs hC]
  have hsg : ‖(g₁₂ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) + (g₂₂ : ℂ) * (H t * s)‖ ≤
      sGradConst C δ MH Mβ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_ofReal', norm_ofReal', hsn]
    unfold sGradConst
    gcongr
  have hKG : 0 ≤ sGradConst C δ MH Mβ := (norm_nonneg _).trans hsg
  have hextra1 : ‖Complex.I * (2 * ((g₁₂ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
        (g₂₂ : ℂ) * (H t * s)) * ((c' : ℝ) : ℂ) * A t)‖ ≤
      2 * sGradConst C δ MH Mβ * Kχ * Mα * |s| := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two,
      norm_ofReal']
    calc 2 * ‖(g₁₂ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) + (g₂₂ : ℂ) * (H t * s)‖ * |c'| *
          ‖A t‖ ≤ 2 * sGradConst C δ MH Mβ * (Kχ * |s|) * Mα := by gcongr
      _ = _ := by ring
  have hextra0 : ‖(g₁₂ : ℂ) * (((c' : ℝ) : ℂ) * deriv A t + ((c' : ℝ) : ℂ) * deriv A t) +
        (g₂₂ : ℂ) * (((c'' : ℝ) : ℂ) * A t) + (L₂ : ℂ) * (((c' : ℝ) : ℂ) * A t)‖ ≤
      cutConst0 C C₂ δ Kχ Kχ2 Mα Mα' := by
    have hKδ : 0 ≤ Kχ * δ := (abs_nonneg _).trans hc'
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have e : ((c' : ℝ) : ℂ) * deriv A t + ((c' : ℝ) : ℂ) * deriv A t =
        2 * (((c' : ℝ) : ℂ) * deriv A t) := by ring
    rw [e, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_two, norm_ofReal', norm_ofReal', norm_ofReal', norm_ofReal', norm_ofReal']
    unfold cutConst0
    calc |g₁₂| * (2 * (|c'| * ‖deriv A t‖)) + |g₂₂| * (|c''| * ‖A t‖) + |L₂| * (|c'| * ‖A t‖)
        ≤ (C * δ ^ 2) * (2 * ((Kχ * δ) * Mα')) + (1 + C * δ) * (Kχ2 * Mα) +
            C₂ * ((Kχ * δ) * Mα) := by gcongr
      _ = _ := by ring
  -- assemble
  have hsplit : (τ : ℂ) ^ 2 * (1 - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)) *
        (((c : ℝ) : ℂ) * A t) +
      (τ : ℂ) * (2 * Complex.I * (lam : ℂ) * (((c : ℝ) : ℂ) * A t) +
        Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) *
            (((c : ℝ) : ℂ) * deriv A t) +
          (g₁₂ : ℂ) * ((1 + deriv H t * (s : ℂ) ^ 2 / 2) * (((c' : ℝ) : ℂ) * A t) +
            H t * (s : ℂ) * (((c : ℝ) : ℂ) * deriv A t)) +
          (g₂₂ : ℂ) * (H t * (s : ℂ)) * (((c' : ℝ) : ℂ) * A t)) +
          ctaLaplacian μ (tubePsi H θ) x * (((c : ℝ) : ℂ) * A t))) +
      ((Complex.I * (lam : ℂ)) ^ 2 * (((c : ℝ) : ℂ) * A t) +
        ((g₁₁ : ℂ) * (((c : ℝ) : ℂ) * deriv (deriv A) t) +
          (g₁₂ : ℂ) * (((c' : ℝ) : ℂ) * deriv A t + ((c' : ℝ) : ℂ) * deriv A t) +
          (g₂₂ : ℂ) * (((c'' : ℝ) : ℂ) * A t) + (L₁ : ℂ) * (((c : ℝ) : ℂ) * deriv A t) +
          (L₂ : ℂ) * (((c' : ℝ) : ℂ) * A t))) =
      ((c : ℝ) : ℂ) * ((τ : ℂ) ^ 2 * (1 - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)) * A t +
        (τ : ℂ) * (2 * Complex.I * (lam : ℂ) * A t +
          Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
            (g₁₂ : ℂ) * (H t * s)) * deriv A t + ctaLaplacian μ (tubePsi H θ) x * A t)) +
        ((Complex.I * (lam : ℂ)) ^ 2 * A t + (g₁₁ : ℂ) * deriv (deriv A) t +
          (L₁ : ℂ) * deriv A t)) +
      (τ : ℂ) * (Complex.I * (2 * ((g₁₂ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
        (g₂₂ : ℂ) * (H t * s)) * ((c' : ℝ) : ℂ) * A t)) +
      ((g₁₂ : ℂ) * (((c' : ℝ) : ℂ) * deriv A t + ((c' : ℝ) : ℂ) * deriv A t) +
        (g₂₂ : ℂ) * (((c'' : ℝ) : ℂ) * A t) + (L₂ : ℂ) * (((c' : ℝ) : ℂ) * A t)) := by ring
  rw [hsplit]
  have hT : 0 ≤ eikConst C δ MH Mβ * Mα * τ ^ 2 * |s| ^ 3 +
      (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * τ * |s| +
      resConst0 C δ Mβ lam Mα Mα' Mα'' := (norm_nonneg _).trans hold
  set O := (τ : ℂ) ^ 2 * (1 - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)) * A t +
        (τ : ℂ) * (2 * Complex.I * (lam : ℂ) * A t +
          Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
            (g₁₂ : ℂ) * (H t * s)) * deriv A t + ctaLaplacian μ (tubePsi H θ) x * A t)) +
        ((Complex.I * (lam : ℂ)) ^ 2 * A t + (g₁₁ : ℂ) * deriv (deriv A) t +
          (L₁ : ℂ) * deriv A t) with hO
  set X1 := Complex.I * (2 * ((g₁₂ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
        (g₂₂ : ℂ) * (H t * s)) * ((c' : ℝ) : ℂ) * A t) with hX1
  set X0 := (g₁₂ : ℂ) * (((c' : ℝ) : ℂ) * deriv A t + ((c' : ℝ) : ℂ) * deriv A t) +
        (g₂₂ : ℂ) * (((c'' : ℝ) : ℂ) * A t) + (L₂ : ℂ) * (((c' : ℝ) : ℂ) * A t) with hX0
  have hb1 : ‖((c : ℝ) : ℂ) * O‖ ≤ 1 * (eikConst C δ MH Mβ * Mα * τ ^ 2 * |s| ^ 3 +
      (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * τ * |s| +
      resConst0 C δ Mβ lam Mα Mα' Mα'') := by
    rw [norm_mul, norm_ofReal']; exact mul_le_mul hχ0 hold (norm_nonneg _) zero_le_one
  have hb2 : ‖(τ : ℂ) * X1‖ ≤ τ * (2 * sGradConst C δ MH Mβ * Kχ * Mα * |s|) := by
    rw [norm_mul, hτn]; exact mul_le_mul_of_nonneg_left hextra1 hτ
  have hbody : ‖((c : ℝ) : ℂ) * O + (τ : ℂ) * X1 + X0‖ ≤ _ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hextra0)
  have hK0 : 0 ≤ cutConst0 C C₂ δ Kχ Kχ2 Mα Mα' := (norm_nonneg _).trans hextra0
  have hK1 : 0 ≤ 2 * sGradConst C δ MH Mβ * Kχ * Mα * |s| := (norm_nonneg _).trans hextra1
  have hbody' : ‖((c : ℝ) : ℂ) * O + (τ : ℂ) * X1 + X0‖ ≤
      eikConst C δ MH Mβ * Mα * τ ^ 2 * |s| ^ 3 +
        (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα +
          2 * sGradConst C δ MH Mβ * Kχ * Mα) * τ * |s| +
        (resConst0 C δ Mβ lam Mα Mα' Mα'' + cutConst0 C C₂ δ Kχ Kχ2 Mα Mα') :=
    hbody.trans (le_of_eq (by ring))
  have hR : 0 ≤ eikConst C δ MH Mβ * Mα * τ ^ 2 * |s| ^ 3 +
        (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα +
          2 * sGradConst C δ MH Mβ * Kχ * Mα) * τ * |s| +
        (resConst0 C δ Mβ lam Mα Mα' Mα'' + cutConst0 C C₂ δ Kχ Kχ2 Mα Mα') :=
    (norm_nonneg _).trans hbody'
  rw [norm_mul, norm_mul, hE, norm_xPhase, mul_one]
  calc Real.exp (-(τ * (H t).im * s ^ 2 / 2)) * ‖((c : ℝ) : ℂ) * O + (τ : ℂ) * X1 + X0‖
      ≤ Real.exp (-(c₀ / 2) * τ * s ^ 2) *
          (eikConst C δ MH Mβ * Mα * τ ^ 2 * |s| ^ 3 +
            (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα +
              2 * sGradConst C δ MH Mβ * Kχ * Mα) * τ * |s| +
            (resConst0 C δ Mβ lam Mα Mα' Mα'' + cutConst0 C C₂ δ Kχ Kχ2 Mα Mα')) :=
        mul_le_mul hexp hbody' (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-! ## Locality: everything here only sees germs -/

open Filter Topology in
lemma dirDeriv_eventuallyEq {w₁ w₂ : R3 → ℂ} {x : R3} (h : w₁ =ᶠ[𝓝 x] w₂) (j : Fin 3) :
    dirDeriv b3 j w₁ =ᶠ[𝓝 x] dirDeriv b3 j w₂ :=
  h.fderiv.mono fun y hy => by unfold dirDeriv; rw [hy]

open Filter Topology in
/-- `P_τ w(x)` depends only on the germ of `w` at `x`. -/
theorem ctaCarlemanOp_congr_nhds (μ : R2 → ℝ) (τ : ℝ) {w₁ w₂ : R3 → ℂ} {x : R3}
    (h : w₁ =ᶠ[𝓝 x] w₂) : ctaCarlemanOp μ τ w₁ x = ctaCarlemanOp μ τ w₂ x := by
  have hd : ∀ j : Fin 3, dirDeriv b3 j w₁ x = dirDeriv b3 j w₂ x := fun j => by
    unfold dirDeriv; rw [h.fderiv_eq]
  have hdd : ∀ j : Fin 3, dirDeriv b3 j (dirDeriv b3 j w₁) x =
      dirDeriv b3 j (dirDeriv b3 j w₂) x := fun j => by
    change fderiv ℝ (dirDeriv b3 j w₁) x (b3 j) = fderiv ℝ (dirDeriv b3 j w₂) x (b3 j)
    rw [(dirDeriv_eventuallyEq h j).fderiv_eq]
  unfold ctaCarlemanOp ctaLaplacian
  rw [hd 0, hdd 0, hdd 1, hdd 2, h.eq_of_nhds]

/-- `P_τ 0 = 0`. -/
lemma ctaCarlemanOp_zero (μ : R2 → ℝ) (τ : ℝ) (x : R3) :
    ctaCarlemanOp μ τ (fun _ => 0) x = 0 := by
  unfold ctaCarlemanOp ctaLaplacian dirDeriv
  simp

open Filter Topology in
lemma dT_eventuallyEq {θ₁ θ₂ : R2 → ℝ × ℝ} {y : R2} (h : θ₁ =ᶠ[𝓝 y] θ₂) (k : Fin 2) :
    dT k θ₁ =ᶠ[𝓝 y] dT k θ₂ :=
  h.fderiv.mono fun z hz => by unfold dT; rw [hz]

open Filter Topology in
/-- The chart coefficients `gⁱˡ`, `Lⁱ` at `y` depend only on the germ of `θ` at `y`. -/
theorem chart_congr_nhds (μ : R2 → ℝ) {θ₁ θ₂ : R2 → ℝ × ℝ} {y : R2} (h : θ₁ =ᶠ[𝓝 y] θ₂) :
    chartInvMetric11 μ θ₁ y = chartInvMetric11 μ θ₂ y ∧
      chartInvMetric12 μ θ₁ y = chartInvMetric12 μ θ₂ y ∧
      chartInvMetric22 μ θ₁ y = chartInvMetric22 μ θ₂ y ∧
      chartLap1 μ θ₁ y = chartLap1 μ θ₂ y ∧ chartLap2 μ θ₁ y = chartLap2 μ θ₂ y := by
  have h1 : ∀ k : Fin 2, dT k θ₁ y = dT k θ₂ y := fun k => (dT_eventuallyEq h k).eq_of_nhds
  have h2 : ∀ k : Fin 2, dTT k θ₁ y = dTT k θ₂ y := fun k => by
    unfold dTT; exact (dT_eventuallyEq (dT_eventuallyEq h k) k).eq_of_nhds
  unfold chartInvMetric11 chartInvMetric12 chartInvMetric22 chartLap1 chartLap2
  rw [h1 0, h1 1, h2 0, h2 1]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open Filter Topology in
/-- **Bump localisation:** a map that is `C²` on an open `V` agrees, near any point of `V`, with a
globally `C²` map. -/
theorem exists_contDiff_eventuallyEq {V : Set R2} (hV : IsOpen V) {Θ : R2 → ℝ × ℝ}
    (hΘ : ContDiffOn ℝ 2 Θ V) {y₀ : R2} (hy₀ : y₀ ∈ V) :
    ∃ θ : R2 → ℝ × ℝ, ContDiff ℝ 2 θ ∧ θ =ᶠ[𝓝 y₀] Θ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV y₀ hy₀
  let ρ : ContDiffBump y₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun y => ρ y • Θ y, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ V
    · exact (ρ.contDiff.contDiffAt).smul (hΘ.contDiffAt (hV.mem_nhds hy))
    · have hyc : y ∉ Metric.closedBall y₀ (ε / 2) := fun h =>
        hy (hball (Metric.closedBall_subset_ball (by linarith) h))
      have hev : (fun y => ρ y • Θ y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hyc] with z hz
        have : ρ z = 0 := by
          by_contra hne
          exact hz (Metric.ball_subset_closedBall
            (by rw [← ρ.support_eq]; exact hne))
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [Metric.ball_mem_nhds y₀ (by positivity : 0 < ε / 4)] with z hz
    rw [ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_smul]

/-- `P_τ w` is continuous for `C²` `w`. -/
lemma continuous_ctaCarlemanOp {μ : R2 → ℝ} (hμ : Continuous μ) (τ : ℝ) {w : R3 → ℂ}
    (hw : ContDiff ℝ 2 w) : Continuous (ctaCarlemanOp μ τ w) := by
  have h1 : ∀ j : Fin 3, ContDiff ℝ 1 (dirDeriv b3 j w) := fun j => contDiff_dirDeriv b3 j hw
  have hdd : ∀ j : Fin 3, Continuous (dirDeriv b3 j (dirDeriv b3 j w)) := fun j =>
    ((h1 j).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hE : Continuous fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (hμ.comp contDiff_yz2.continuous)))
  unfold ctaCarlemanOp ctaLaplacian
  exact (((hdd 0).add (hE.mul ((hdd 1).add (hdd 2)))).add
    (continuous_const.mul hw.continuous)).add (continuous_const.mul (h1 0).continuous)

/-! ## The inverse tube chart, as a hypothesis (rung 3b-3a supplies it) -/

/-- **The inverse tube chart on the strip `S = [a, b] × [−δ, δ]`** (the deliverable of rung 3b-3a,
`exists_tubeInverseChart`, in projected form): `Θ` is `C²` on an open `V ⊇ Φ(S)`, inverts `Φ` on
`S` and `V`, and the chart coefficients obey the first-order Fermi Taylor bounds at `Φ(t, s)`. -/
structure TubeInverseChart (μ : R2 → ℝ) (Φ : ℝ × ℝ → R2) (a b δ C C₂ : ℝ) (β : ℝ → ℝ)
    (Θ : R2 → ℝ × ℝ) (V : Set R2) : Prop where
  isOpen : IsOpen V
  image_subset : Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ) ⊆ V
  contDiffOn : ContDiffOn ℝ 2 Θ V
  left_inv : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (-δ) δ, Θ (Φ p) = p
  right_inv : ∀ y ∈ V, Φ (Θ y) = y
  g11 : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc (-δ) δ,
    |chartInvMetric11 μ Θ (Φ (t, s)) - 1 - β t * s ^ 2| ≤ C * |s| ^ 3
  g12 : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc (-δ) δ, |chartInvMetric12 μ Θ (Φ (t, s))| ≤ C * s ^ 2
  g22 : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc (-δ) δ, |chartInvMetric22 μ Θ (Φ (t, s)) - 1| ≤ C * |s|
  lap1 : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc (-δ) δ, |chartLap1 μ Θ (Φ (t, s))| ≤ C * |s|
  lap2 : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc (-δ) δ, |chartLap2 μ Θ (Φ (t, s))| ≤ C₂

/-! ## The global cut-off beam -/

open Classical in
/-- The transverse profile of the cut-off beam, extended by `0` off `V`:
`W(y) = e^{iτψ(Θ y)} χ(s) A(t)` with `(t, s) = Θ(y)`. -/
noncomputable def cutW (τ : ℝ) (H : ℝ → ℂ) (χ : ℝ → ℝ) (A : ℝ → ℂ) (Θ : R2 → ℝ × ℝ)
    (V : Set R2) (y : R2) : ℂ :=
  if y ∈ V then Complex.exp (Complex.I * (τ : ℂ) * tubeF H (Θ y)) * cutAmp χ A (Θ y) else 0

/-- **The cut-off curved CTA Gaussian beam** `b_τ(x) = τ^{1/4} e^{iλx₀} W(yz2 x)`. -/
noncomputable def cutBeam (τ lam : ℝ) (H : ℝ → ℂ) (χ : ℝ → ℝ) (A : ℝ → ℂ)
    (Θ : R2 → ℝ × ℝ) (V : Set R2) (x : R3) : ℂ :=
  ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (xPhase lam x * cutW τ H χ A Θ V (yz2 x))

section Global

variable {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2} {a b δ C C₂ : ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ}
  {V : Set R2}

lemma cutW_eq_zero (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) {τ : ℝ} {H : ℝ → ℂ}
    {χ : ℝ → ℝ} {A : ℝ → ℂ} (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) {y : R2}
    (hy : y ∉ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) : cutW τ H χ A Θ V y = 0 := by
  unfold cutW
  split_ifs with hV
  · have hnot : Θ y ∉ Set.Icc a b ×ˢ Set.Icc (-δ) δ := fun hm =>
      hy ⟨Θ y, hm, hT.right_inv y hV⟩
    have h0 : cutAmp χ A (Θ y) = 0 := by
      unfold cutAmp
      by_cases h1 : (Θ y).1 ∈ Set.Icc a b
      · have h2 : (Θ y).2 ∉ Set.Icc (-δ) δ := fun h2 => hnot ⟨h1, h2⟩
        rw [hχs _ h2]; simp
      · rw [hAs _ h1]; simp
    rw [h0, mul_zero]
  · rfl

lemma contDiff_cutW (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) (hΦ : Continuous Φ)
    {τ : ℝ} {H : ℝ → ℂ} {χ : ℝ → ℝ} {A : ℝ → ℂ} (hH : ContDiff ℝ 2 H) (hχ : ContDiff ℝ 2 χ)
    (hA : ContDiff ℝ 2 A) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) : ContDiff ℝ 2 (cutW τ H χ A Θ V) := by
  set K := Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)
  have hK : IsClosed K :=
    ((isCompact_Icc.prod isCompact_Icc).image hΦ).isClosed
  have hg : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * (τ : ℂ) * tubeF H p) * cutAmp χ A p) :=
    (contDiff_const.mul (contDiff_tubeF hH)).cexp.mul (contDiff_cutAmp hχ hA)
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y ∈ V
  · have hgo : ContDiffAt ℝ 2 (fun z => Complex.exp (Complex.I * (τ : ℂ) * tubeF H (Θ z)) *
        cutAmp χ A (Θ z)) y :=
      (hg.comp_contDiffOn hT.contDiffOn).contDiffAt (hT.isOpen.mem_nhds hy)
    refine hgo.congr_of_eventuallyEq ?_
    filter_upwards [hT.isOpen.mem_nhds hy] with z hz
    simp [cutW, hz]
  · have hyK : y ∉ K := fun h => hy (hT.image_subset h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hyK] with z hz
    exact cutW_eq_zero hT hχs hAs hz

lemma contDiff_cutBeam (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) (hΦ : Continuous Φ)
    {τ lam : ℝ} {H : ℝ → ℂ} {χ : ℝ → ℝ} {A : ℝ → ℂ} (hH : ContDiff ℝ 2 H)
    (hχ : ContDiff ℝ 2 χ) (hA : ContDiff ℝ 2 A) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) :
    ContDiff ℝ 2 (cutBeam τ lam H χ A Θ V) :=
  contDiff_const.mul ((contDiff_xPhase lam).mul
    (contDiff_comp_yz2' (contDiff_cutW hT hΦ hH hχ hA hχs hAs)))

open Filter Topology in
/-- Off the tube `Φ(S)`, `P_τ b_τ = 0`. -/
lemma ctaCarlemanOp_cutBeam_eq_zero (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hΦ : Continuous Φ) {τ lam : ℝ} {H : ℝ → ℂ} {χ : ℝ → ℝ} {A : ℝ → ℂ}
    (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0) (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0)
    {x : R3} (hx : yz2 x ∉ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) :
    ctaCarlemanOp μ τ (cutBeam τ lam H χ A Θ V) x = 0 := by
  have hK : IsClosed (Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) :=
    ((isCompact_Icc.prod isCompact_Icc).image hΦ).isClosed
  have hev : cutBeam τ lam H χ A Θ V =ᶠ[𝓝 x] fun _ => 0 := by
    have hpre := (contDiff_yz2.continuous.tendsto x).eventually
      (hK.isOpen_compl.mem_nhds hx)
    filter_upwards [hpre] with z hz
    simp [cutBeam, cutW_eq_zero hT hχs hAs hz]
  rw [ctaCarlemanOp_congr_nhds μ τ hev, ctaCarlemanOp_zero]

lemma cutBeam_eq_zero (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) {τ lam : ℝ} {H : ℝ → ℂ}
    {χ : ℝ → ℝ} {A : ℝ → ℂ} (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) {x : R3}
    (hx : yz2 x ∉ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) : cutBeam τ lam H χ A Θ V x = 0 := by
  simp [cutBeam, cutW_eq_zero hT hχs hAs hx]

/-- On the tube, `|b_τ(x)| = τ^{1/4} |χ(s)| |A(t)| e^{−τ Im H(t) s² / 2}`
with `(t, s) = Θ(yz2 x)`. -/
lemma norm_cutBeam (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) {τ lam : ℝ} (hτ : 0 ≤ τ)
    {H : ℝ → ℂ} {χ : ℝ → ℝ} {A : ℝ → ℂ} {x : R3}
    (hx : yz2 x ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) :
    ‖cutBeam τ lam H χ A Θ V x‖ = τ ^ (1 / 4 : ℝ) * (|χ (Θ (yz2 x)).2| * ‖A (Θ (yz2 x)).1‖ *
      Real.exp (-(τ * (H (Θ (yz2 x)).1).im * (Θ (yz2 x)).2 ^ 2 / 2))) := by
  have hV := hT.image_subset hx
  unfold cutBeam cutW
  simp only [hV, ↓reduceIte]
  rw [norm_mul, norm_mul, norm_mul, norm_xPhase, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hτ _), one_mul]
  have he : ‖Complex.exp (Complex.I * (τ : ℂ) * tubeF H (Θ (yz2 x)))‖ =
      Real.exp (-(τ * (H (Θ (yz2 x)).1).im * (Θ (yz2 x)).2 ^ 2 / 2)) :=
    norm_cexp_tubePhase τ H _ _
  rw [he]
  unfold cutAmp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  ring

open Filter Topology in
/-- **Pointwise residual of the global cut-off beam on the tube.** At `x` with
`yz2 x = Φ(t, s)`, `(t, s) ∈ S`, under the Riccati and transport equations at `t` and the amplitude
and cutoff bounds there, `‖P_τ b_τ(x)‖ ≤ τ^{1/4} (M₂ τ² |s|³ + M₁ τ |s| + M₀) e^{−(c₀/2) τ s²}`. -/
theorem norm_ctaCarlemanOp_cutBeam_tube_le (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
    (hχ : ContDiff ℝ 2 χ) {lam τ : ℝ} (hτ : 0 ≤ τ) {x : R3}
    (hx : yz2 x ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ))
    {MH Mβ MH2 c₀ Mα Mα' Mα'' Kχ Kχ2 : ℝ} (hC : 0 ≤ C)
    (hric : deriv H (Θ (yz2 x)).1 = -(H (Θ (yz2 x)).1 ^ 2 + β (Θ (yz2 x)).1))
    (htr : 2 * deriv A (Θ (yz2 x)).1 + (H (Θ (yz2 x)).1 + 2 * (lam : ℂ)) * A (Θ (yz2 x)).1 = 0)
    (hHb : ‖H (Θ (yz2 x)).1‖ ≤ MH) (hβ : |β (Θ (yz2 x)).1| ≤ Mβ)
    (hH2 : ‖deriv (deriv H) (Θ (yz2 x)).1‖ ≤ MH2) (hIm : c₀ ≤ (H (Θ (yz2 x)).1).im)
    (hαb : ‖A (Θ (yz2 x)).1‖ ≤ Mα) (hα1 : ‖deriv A (Θ (yz2 x)).1‖ ≤ Mα')
    (hα2 : ‖deriv (deriv A) (Θ (yz2 x)).1‖ ≤ Mα'') (hKχ : 0 ≤ Kχ)
    (hχ0 : |χ (Θ (yz2 x)).2| ≤ 1) (hχ1 : |deriv χ (Θ (yz2 x)).2| ≤ Kχ * |(Θ (yz2 x)).2|)
    (hχ2 : |deriv (deriv χ) (Θ (yz2 x)).2| ≤ Kχ2) :
    ‖ctaCarlemanOp μ τ (cutBeam τ lam H χ A Θ V) x‖ ≤
      τ ^ (1 / 4 : ℝ) *
        (eikConst C δ MH Mβ * Mα * τ ^ 2 * |(Θ (yz2 x)).2| ^ 3 +
          (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα +
            2 * sGradConst C δ MH Mβ * Kχ * Mα) * τ * |(Θ (yz2 x)).2| +
          (resConst0 C δ Mβ lam Mα Mα' Mα'' + cutConst0 C C₂ δ Kχ Kχ2 Mα Mα')) *
        Real.exp (-(c₀ / 2) * τ * (Θ (yz2 x)).2 ^ 2) := by
  obtain ⟨p, hpS, hpx⟩ := hx
  have hV : yz2 x ∈ V := hT.image_subset ⟨p, hpS, hpx⟩
  have hΘx : Θ (yz2 x) = p := by rw [← hpx]; exact hT.left_inv p hpS
  obtain ⟨θ, hθ, hθe⟩ := exists_contDiff_eventuallyEq hT.isOpen hT.contDiffOn hV
  have hθx : θ (yz2 x) = Θ (yz2 x) := hθe.eq_of_nhds
  obtain ⟨c11, c12, c22, cl1, cl2⟩ := chart_congr_nhds μ hθe
  -- `b_τ` agrees near `x` with the beam built from the global chart `θ`
  have hev : cutBeam τ lam H χ A Θ V =ᶠ[𝓝 x] fun y => ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (beamExp τ (tubePsi H θ) y * (xPhase lam y * cutAmp χ A (θ (yz2 y)))) := by
    have h2 : ∀ᶠ z in 𝓝 (yz2 x), θ z = Θ z ∧ z ∈ V :=
      hθe.and (hT.isOpen.mem_nhds hV)
    filter_upwards [(contDiff_yz2.continuous.tendsto x).eventually h2] with y hy
    unfold cutBeam cutW beamExp tubePsi
    simp only [hy.2, ↓reduceIte]
    rw [← hy.1]
    ring
  rw [ctaCarlemanOp_congr_nhds μ τ hev]
  have hb : ContDiff ℝ 2
      (fun y => beamExp τ (tubePsi H θ) y * (xPhase lam y * cutAmp χ A (θ (yz2 y)))) :=
    ((contDiff_const.mul (contDiff_tubePsi hH hθ)).cexp).mul
      ((contDiff_xPhase lam).mul (contDiff_comp_yz2' ((contDiff_cutAmp hχ hA).comp hθ)))
  rw [ctaCarlemanOp_const_mul μ τ _ hb x, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hτ _), mul_assoc (τ ^ (1 / 4 : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ _)
  have hpt : p.1 ∈ Set.Icc a b := hpS.1
  have hps : p.2 ∈ Set.Icc (-δ) δ := hpS.2
  have hpx' : yz2 x = Φ (p.1, p.2) := by rw [← hpx]
  have hθp : θ (yz2 x) = p := hθx.trans hΘx
  rw [hΘx] at hric htr hHb hβ hH2 hIm hαb hα1 hα2 hχ0 hχ1 hχ2 ⊢
  have key := norm_ctaCarlemanOp_cutBeam_le μ hH hA hχ hθ hτ (lam := lam) (x := x)
    (β := β p.1) (C := C) (C₂ := C₂) (δ := δ) (MH := MH) (Mβ := Mβ) (MH2 := MH2) (c₀ := c₀)
    (Mα := Mα) (Mα' := Mα') (Mα'' := Mα'') (Kχ := Kχ) (Kχ2 := Kχ2) hC
    (by rw [hθp]; exact abs_le.mpr hps) (by rw [hθp]; exact hric) (by rw [hθp]; exact htr)
    (by rw [hθp]; exact hHb) hβ (by rw [hθp]; exact hH2) (by rw [hθp]; exact hIm)
    (by rw [hθp]; exact hαb) (by rw [hθp]; exact hα1) (by rw [hθp]; exact hα2)
    hKχ (by rw [hθp]; exact hχ0) (by rw [hθp]; exact hχ1) (by rw [hθp]; exact hχ2)
    (by rw [c11, hθp, hpx']; exact hT.g11 _ hpt _ hps)
    (by rw [c12, hθp, hpx']; exact hT.g12 _ hpt _ hps)
    (by rw [c22, hθp, hpx']; exact hT.g22 _ hpt _ hps)
    (by rw [cl1, hθp, hpx']; exact hT.lap1 _ hpt _ hps)
    (by rw [cl2, hpx']; exact hT.lap2 _ hpt _ hps)
  rwa [hθp] at key

/-- With `λ = 0` the cut beam is a function of the transversal variable alone. -/
lemma cutBeam_zero_eq (τ : ℝ) (H : ℝ → ℂ) (χ : ℝ → ℝ) (A : ℝ → ℂ) (Θ : R2 → ℝ × ℝ)
    (V : Set R2) :
    cutBeam τ 0 H χ A Θ V =
      fun x => (fun q : R2 => ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cutW τ H χ A Θ V q) (yz2 x) := by
  funext x
  simp [cutBeam, xPhase]

/-- **Second beam:** for `λ = 0`, `conj b_τ` is a beam for `P_{-τ}` with residual the
conjugate of the `P_τ` residual: `P_{-τ} (conj b_τ) = conj (P_τ b_τ)`. -/
theorem ctaCarlemanOp_neg_star_cutBeam (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hΦ : Continuous Φ) {τ : ℝ} {H : ℝ → ℂ} {χ : ℝ → ℝ} {A : ℝ → ℂ}
    (hH : ContDiff ℝ 2 H) (hχ : ContDiff ℝ 2 χ) (hA : ContDiff ℝ 2 A)
    (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0) (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0)
    (x : R3) :
    ctaCarlemanOp μ (-τ) (fun y => star (cutBeam τ 0 H χ A Θ V y)) x =
      star (ctaCarlemanOp μ τ (cutBeam τ 0 H χ A Θ V) x) := by
  have hW := contDiff_cutW (τ := τ) hT hΦ hH hχ hA hχs hAs
  have hb := contDiff_cutBeam (τ := τ) (lam := 0) hT hΦ hH hχ hA hχs hAs
  have hdiff : Differentiable ℝ
      (fun q : R2 => star (((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cutW τ H χ A Θ V q)) :=
    fun q => (Complex.conjCLE.differentiableAt).comp q
      ((differentiableAt_const _).mul (hW.differentiable (by norm_num) q))
  have hfac : (fun y => star (cutBeam τ 0 H χ A Θ V y)) = fun y =>
      (fun q : R2 => star (((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cutW τ H χ A Θ V q)) (yz2 y) := by
    rw [cutBeam_zero_eq]
  rw [ctaCarlemanOp_neg_of_dx0_eq_zero μ τ x
    (by rw [hfac]; exact dirDeriv_zero_comp_yz2 hdiff x)]
  exact ctaCarlemanOp_star μ τ hb x

/-- **Product of the two beams on the tube:** for `(t, s) ∈ S` and `yz2 x = Φ(t, s)`,
`b₁ · conj b₂ = √τ e^{iλx₀} χ(s)² A₁(t) conj (A₂ t) e^{−τ Im H(t) s²}`, where
`b₁ = cutBeam τ λ H χ A₁` and `b₂ = cutBeam τ 0 H χ A₂`. -/
theorem cutBeam_mul_star_cutBeam (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) {τ lam : ℝ}
    (hτ : 0 ≤ τ) {H : ℝ → ℂ} {χ : ℝ → ℝ} {A₁ A₂ : ℝ → ℂ} {x : R3} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc a b ×ˢ Set.Icc (-δ) δ) (hx : yz2 x = Φ p) :
    cutBeam τ lam H χ A₁ Θ V x * star (cutBeam τ 0 H χ A₂ Θ V x) =
      ((Real.sqrt τ : ℝ) : ℂ) * xPhase lam x *
        ((((χ p.2) ^ 2 : ℝ) : ℂ) * A₁ p.1 * star (A₂ p.1) *
          ((Real.exp (-(τ * (H p.1).im * p.2 ^ 2)) : ℝ) : ℂ)) := by
  have hV : yz2 x ∈ V := hT.image_subset ⟨p, hp, hx.symm⟩
  have hΘ : Θ (yz2 x) = p := by rw [hx]; exact hT.left_inv p hp
  have h0 : xPhase 0 x = 1 := by simp [xPhase]
  set E := Complex.exp (Complex.I * (τ : ℂ) * tubeF H p) with hEdef
  have hE : E * star E = ((Real.exp (-(τ * (H p.1).im * p.2 ^ 2)) : ℝ) : ℂ) := by
    have hn : ‖E‖ = Real.exp (-(τ * (H p.1).im * p.2 ^ 2 / 2)) := norm_cexp_tubePhase τ H _ _
    rw [Complex.star_def, Complex.mul_conj', hn, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  have hr : ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * star ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt τ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add' hτ
      (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have hc : ((χ p.2 : ℝ) : ℂ) * star ((χ p.2 : ℝ) : ℂ) = (((χ p.2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have key : ∀ r xp c a₁ a₂ : ℂ, r * (xp * (E * (c * a₁))) * star (r * (1 * (E * (c * a₂)))) =
      (r * star r) * xp * ((c * star c) * a₁ * star a₂ * (E * star E)) := by
    intro r xp c a₁ a₂
    simp only [star_mul', star_one]
    ring
  simp only [cutBeam, cutW, cutAmp, hV, ↓reduceIte, hΘ, h0]
  rw [key, hr, hc, hE]

end Global

end MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
