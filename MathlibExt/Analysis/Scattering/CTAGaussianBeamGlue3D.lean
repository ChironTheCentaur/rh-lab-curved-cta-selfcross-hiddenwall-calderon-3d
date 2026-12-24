/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D

/-!
# Glued Gaussian beams: the residual of `∑ⱼ cutBeam (ηⱼ α)` (DKLS gluing, piece G2)

`cutBeam_L2_bounds` needs the transport equation for the amplitude `A` itself at every tube
point seen from `Q_{2L}`, which fails for `A = η α` where `η' ≠ 0`. Here the transport term is
split off instead of assumed zero, and then cancelled in the sum over pieces.

* `trDefect H λ A = 2 A' + (H + 2λ) A`, the transport defect of an amplitude.
* `norm_ctaCarlemanOp_cutBeam_sub_tube_le`: on the tube, with NO transport hypothesis,
  `‖P_τ cutBeam(A) − τ i · cutBeam(trDefect A)‖ ≤ τ^{1/4} (M₂ τ² |s|³ + M₁ τ |s| + M₀) e^{−c τ s²}`.
* `cutBeam_residual_sub_L2_le`: the weighted `L²(Q_{2L})` norm of that difference is `≤ C' √τ`.
* `sum_cutBeam_trDefect_eq_zero`: for `Aⱼ = ηⱼ α` (`α` solving transport), the transport terms
  of all pieces cancel at every point of `Q_{2L}`, if `∑ⱼ ηⱼ = 1` on `(a', b')`, every tube point
  seen from `Q_{2L}` has `t ∈ (a', b')`, and at a breakpoint (`ηⱼ'(t) ≠ 0`) the tube point is not
  also on another pass (`hbreak`, the condition "breakpoints away from crossings").
* `gluedBeam_L2_bounds`, `gluedBeam_beam_bounds`: items (i)–(iii) of `HasCTABeamPairs` for the
  glued beam `b = ∑ⱼ cutBeam τ λ H χ (ηⱼ α) Θⱼ Vⱼ`, one global `H` and `α`, charts of one `Φ`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D

open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3 e2)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D

/-! ## The transport defect -/

/-- The transport defect `2 A'(t) + (H(t) + 2λ) A(t)` of an amplitude `A`. -/
noncomputable def trDefect (H : ℝ → ℂ) (lam : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  2 * deriv A t + (H t + 2 * (lam : ℂ)) * A t

/-- **Transport coefficient minus the transport defect is `O(|s|)`**, with no transport
hypothesis: the `τ`-coefficient of the beam residual equals `i · trDefect + O(|s|)`. -/
theorem tubeTransport_sub_le {g₁₁ g₁₂ s β C δ MH Mβ lam CL Mα Mα' : ℝ} {H H' α α' Lap : ℂ}
    (hC : 0 ≤ C) (hs : |s| ≤ δ) (hric : H' = -(H ^ 2 + β))
    (hH : ‖H‖ ≤ MH) (hβ : |β| ≤ Mβ)
    (h₁₁ : |g₁₁ - 1 - β * s ^ 2| ≤ C * |s| ^ 3) (h₁₂ : |g₁₂| ≤ C * s ^ 2)
    (hLap : ‖Lap - H‖ ≤ CL * |s|) (hα : ‖α‖ ≤ Mα) (hα' : ‖α'‖ ≤ Mα') :
    ‖2 * Complex.I * (lam : ℂ) * α +
        Complex.I * (2 * ((g₁₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) + (g₁₂ : ℂ) * (H * s)) * α' +
          Lap * α) - Complex.I * (2 * α' + (H + 2 * (lam : ℂ)) * α)‖ ≤
      (2 * gradConst C δ MH Mβ * Mα' + CL * Mα) * |s| := by
  set G : ℂ := (g₁₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) + (g₁₂ : ℂ) * (H * s)
  have hG := tubeGrad_sub_one_le (g₁₁ := g₁₁) (g₁₂ := g₁₂) hC hs hric hH hβ h₁₁ h₁₂
  have hid : 2 * Complex.I * (lam : ℂ) * α + Complex.I * (2 * G * α' + Lap * α) -
        Complex.I * (2 * α' + (H + 2 * (lam : ℂ)) * α) =
      Complex.I * (2 * (G - 1) * α' + (Lap - H) * α) := by ring
  rw [hid, norm_mul, Complex.norm_I, one_mul]
  have hMα' : 0 ≤ Mα' := (norm_nonneg _).trans hα'
  have hMα : 0 ≤ Mα := (norm_nonneg _).trans hα
  have hgc : 0 ≤ gradConst C δ MH Mβ * |s| := (norm_nonneg _).trans hG
  have hcl : 0 ≤ CL * |s| := (norm_nonneg _).trans hLap
  calc ‖2 * (G - 1) * α' + (Lap - H) * α‖
      ≤ 2 * ‖G - 1‖ * ‖α'‖ + ‖Lap - H‖ * ‖α‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_two]
    _ ≤ 2 * (gradConst C δ MH Mβ * |s|) * Mα' + (CL * |s|) * Mα := by gcongr
    _ = (2 * gradConst C δ MH Mβ * Mα' + CL * Mα) * |s| := by ring

/-! ## The pointwise bound, transport term split off -/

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
theorem norm_ctaCarlemanOp_cutBeam_sub_le (μ : R2 → ℝ) {H A : ℝ → ℂ} {χ : ℝ → ℝ}
    {θ : R2 → ℝ × ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A) (hχ : ContDiff ℝ 2 χ)
    (hθ : ContDiff ℝ 2 θ) {lam τ : ℝ} (hτ : 0 ≤ τ)
    {x : R3} {β C C₂ δ MH Mβ MH2 c₀ Mα Mα' Mα'' Kχ Kχ2 : ℝ} (hC : 0 ≤ C)
    (hs : |(θ (yz2 x)).2| ≤ δ)
    (hric : deriv H (θ (yz2 x)).1 = -(H (θ (yz2 x)).1 ^ 2 + β))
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
        (fun y => beamExp τ (tubePsi H θ) y * (xPhase lam y * cutAmp χ A (θ (yz2 y)))) x -
      (τ : ℂ) * Complex.I * (beamExp τ (tubePsi H θ) x *
        (xPhase lam x * cutAmp χ (trDefect H lam A) (θ (yz2 x))))‖ ≤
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
  have hcutT : cutAmp χ (trDefect H lam A) (θ (yz2 x)) = ((c : ℝ) : ℂ) * trDefect H lam A t :=
    rfl
  rw [hcutA, hcutT]
  set T := trDefect H lam A t with hTdef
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
  have htrans := tubeTransport_sub_le (lam := lam) hC hs hric hHb hβ h₁₁ h₁₂ hlap hαb hα1
  have htrans' : ‖2 * Complex.I * (lam : ℂ) * A t +
      Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
        (g₁₂ : ℂ) * (H t * s)) * deriv A t + ctaLaplacian μ (tubePsi H θ) x * A t) -
      Complex.I * T‖ ≤
      (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * |s| := htrans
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
            (g₁₂ : ℂ) * (H t * s)) * deriv A t + ctaLaplacian μ (tubePsi H θ) x * A t) -
          Complex.I * T) +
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
              (g₁₂ : ℂ) * (H t * s)) * deriv A t + ctaLaplacian μ (tubePsi H θ) x * A t) -
              Complex.I * T‖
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
          (L₂ : ℂ) * (((c' : ℝ) : ℂ) * A t))) - (τ : ℂ) * Complex.I * (((c : ℝ) : ℂ) * T) =
      ((c : ℝ) : ℂ) * ((τ : ℂ) ^ 2 * (1 - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)) * A t +
        (τ : ℂ) * (2 * Complex.I * (lam : ℂ) * A t +
          Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
            (g₁₂ : ℂ) * (H t * s)) * deriv A t + ctaLaplacian μ (tubePsi H θ) x * A t) -
          Complex.I * T) +
        ((Complex.I * (lam : ℂ)) ^ 2 * A t + (g₁₁ : ℂ) * deriv (deriv A) t +
          (L₁ : ℂ) * deriv A t)) +
      (τ : ℂ) * (Complex.I * (2 * ((g₁₂ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
        (g₂₂ : ℂ) * (H t * s)) * ((c' : ℝ) : ℂ) * A t)) +
      ((g₁₂ : ℂ) * (((c' : ℝ) : ℂ) * deriv A t + ((c' : ℝ) : ℂ) * deriv A t) +
        (g₂₂ : ℂ) * (((c'' : ℝ) : ℂ) * A t) + (L₂ : ℂ) * (((c' : ℝ) : ℂ) * A t)) := by ring
  rw [show ∀ E P Z W : ℂ, E * P * Z - (τ : ℂ) * Complex.I * (E * (P * W)) =
      E * P * (Z - (τ : ℂ) * Complex.I * W) from fun E P Z W => by ring, hsplit]
  have hT : 0 ≤ eikConst C δ MH Mβ * Mα * τ ^ 2 * |s| ^ 3 +
      (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * τ * |s| +
      resConst0 C δ Mβ lam Mα Mα' Mα'' := (norm_nonneg _).trans hold
  set O := (τ : ℂ) ^ 2 * (1 - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)) * A t +
        (τ : ℂ) * (2 * Complex.I * (lam : ℂ) * A t +
          Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
            (g₁₂ : ℂ) * (H t * s)) * deriv A t + ctaLaplacian μ (tubePsi H θ) x * A t) -
          Complex.I * T) +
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

/-! ## The global cut beam: transport term split off on the tube -/

section Global

variable {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2} {a b δ C C₂ : ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ}
  {V : Set R2}

private lemma contDiff_comp_yz2'' {f : R2 → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun y => f (yz2 y)) :=
  hf.comp (contDiff_yz2.of_le le_top)

open Filter Topology in
/-- **Pointwise residual of the cut beam on the tube, transport term split off.** At `x` with
`yz2 x = Φ(t, s)`, `(t, s) ∈ S`, under the Riccati equation at `t` and the amplitude and cutoff
bounds there, but with no transport equation: `‖P_τ b_τ(x) − τ i · cutBeam(trDefect A)(x)‖`
is at most `τ^{1/4} (M₂ τ² |s|³ + M₁ τ |s| + M₀) e^{−(c₀/2) τ s²}`. -/
theorem norm_ctaCarlemanOp_cutBeam_sub_tube_le (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
    (hχ : ContDiff ℝ 2 χ) {lam τ : ℝ} (hτ : 0 ≤ τ) {x : R3}
    (hx : yz2 x ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ))
    {MH Mβ MH2 c₀ Mα Mα' Mα'' Kχ Kχ2 : ℝ} (hC : 0 ≤ C)
    (hric : deriv H (Θ (yz2 x)).1 = -(H (Θ (yz2 x)).1 ^ 2 + β (Θ (yz2 x)).1))
    (hHb : ‖H (Θ (yz2 x)).1‖ ≤ MH) (hβ : |β (Θ (yz2 x)).1| ≤ Mβ)
    (hH2 : ‖deriv (deriv H) (Θ (yz2 x)).1‖ ≤ MH2) (hIm : c₀ ≤ (H (Θ (yz2 x)).1).im)
    (hαb : ‖A (Θ (yz2 x)).1‖ ≤ Mα) (hα1 : ‖deriv A (Θ (yz2 x)).1‖ ≤ Mα')
    (hα2 : ‖deriv (deriv A) (Θ (yz2 x)).1‖ ≤ Mα'') (hKχ : 0 ≤ Kχ)
    (hχ0 : |χ (Θ (yz2 x)).2| ≤ 1) (hχ1 : |deriv χ (Θ (yz2 x)).2| ≤ Kχ * |(Θ (yz2 x)).2|)
    (hχ2 : |deriv (deriv χ) (Θ (yz2 x)).2| ≤ Kχ2) :
    ‖ctaCarlemanOp μ τ (cutBeam τ lam H χ A Θ V) x -
        (τ : ℂ) * Complex.I * cutBeam τ lam H χ (trDefect H lam A) Θ V x‖ ≤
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
  have hev : cutBeam τ lam H χ A Θ V =ᶠ[𝓝 x] fun y => ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (beamExp τ (tubePsi H θ) y * (xPhase lam y * cutAmp χ A (θ (yz2 y)))) := by
    have h2 : ∀ᶠ z in 𝓝 (yz2 x), θ z = Θ z ∧ z ∈ V :=
      hθe.and (hT.isOpen.mem_nhds hV)
    filter_upwards [(contDiff_yz2.continuous.tendsto x).eventually h2] with y hy
    unfold cutBeam cutW beamExp tubePsi
    simp only [hy.2, ↓reduceIte]
    rw [← hy.1]
    ring
  have hevT : cutBeam τ lam H χ (trDefect H lam A) Θ V x = ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (beamExp τ (tubePsi H θ) x * (xPhase lam x * cutAmp χ (trDefect H lam A) (θ (yz2 x)))) := by
    unfold cutBeam cutW beamExp tubePsi
    simp only [hV, ↓reduceIte]
    rw [hθx]
    ring
  have hb : ContDiff ℝ 2
      (fun y => beamExp τ (tubePsi H θ) y * (xPhase lam y * cutAmp χ A (θ (yz2 y)))) :=
    ((contDiff_const.mul (contDiff_tubePsi hH hθ)).cexp).mul
      ((contDiff_xPhase lam).mul (contDiff_comp_yz2'' ((contDiff_cutAmp hχ hA).comp hθ)))
  rw [ctaCarlemanOp_congr_nhds μ τ hev, hevT, ctaCarlemanOp_const_mul μ τ _ hb x]
  rw [show ∀ q P W : ℂ, q * P - (τ : ℂ) * Complex.I * (q * W) =
      q * (P - (τ : ℂ) * Complex.I * W) from fun q P W => by ring]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hτ _), mul_assoc (τ ^ (1 / 4 : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ _)
  have hpt : p.1 ∈ Set.Icc a b := hpS.1
  have hps : p.2 ∈ Set.Icc (-δ) δ := hpS.2
  have hpx' : yz2 x = Φ (p.1, p.2) := by rw [← hpx]
  have hθp : θ (yz2 x) = p := hθx.trans hΘx
  rw [hΘx] at hric hHb hβ hH2 hIm hαb hα1 hα2 hχ0 hχ1 hχ2 ⊢
  have key := norm_ctaCarlemanOp_cutBeam_sub_le μ hH hA hχ hθ hτ (lam := lam) (x := x)
    (β := β p.1) (C := C) (C₂ := C₂) (δ := δ) (MH := MH) (Mβ := Mβ) (MH2 := MH2) (c₀ := c₀)
    (Mα := Mα) (Mα' := Mα') (Mα'' := Mα'') (Kχ := Kχ) (Kχ2 := Kχ2) hC
    (by rw [hθp]; exact abs_le.mpr hps) (by rw [hθp]; exact hric)
    (by rw [hθp]; exact hHb) hβ (by rw [hθp]; exact hH2) (by rw [hθp]; exact hIm)
    (by rw [hθp]; exact hαb) (by rw [hθp]; exact hα1) (by rw [hθp]; exact hα2)
    hKχ (by rw [hθp]; exact hχ0) (by rw [hθp]; exact hχ1) (by rw [hθp]; exact hχ2)
    (by rw [c11, hθp, hpx']; exact hT.g11 _ hpt _ hps)
    (by rw [c12, hθp, hpx']; exact hT.g12 _ hpt _ hps)
    (by rw [c22, hθp, hpx']; exact hT.g22 _ hpt _ hps)
    (by rw [cl1, hθp, hpx']; exact hT.lap1 _ hpt _ hps)
    (by rw [cl2, hpx']; exact hT.lap2 _ hpt _ hps)
  rw [hθp] at key ⊢
  exact key

/-! ## Regularity and support of the transport defect -/

lemma contDiff_trDefect {H A : ℝ → ℂ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 3 A) (lam : ℝ) :
    ContDiff ℝ 2 (trDefect H lam A) := by
  have hA' : ContDiff ℝ 2 (deriv A) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp (show ContDiff ℝ (2 + 1) A from hA)).2.2
  exact (contDiff_const.mul hA').add ((hH.add contDiff_const).mul (hA.of_le (by norm_num)))

lemma trDefect_eq_zero {H A : ℝ → ℂ} {lam : ℝ} (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) {t : ℝ}
    (ht : t ∉ Set.Icc a b) : trDefect H lam A t = 0 := by
  have hev : A =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
    exact hAs u hu
  unfold trDefect
  rw [hev.deriv_eq, hAs t ht]
  simp

private lemma injOn_of_left_inv' (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) :
    Set.InjOn Φ (Set.Icc a b ×ˢ Set.Icc (-δ) δ) := fun p hp q hq h => by
  rw [← hT.left_inv p hp, ← hT.left_inv q hq, h]

private lemma continuousOn_inv' (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) :
    ContinuousOn Θ (Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) :=
  hT.contDiffOn.continuousOn.mono hT.image_subset

private lemma mem_strip_of_mem_image' (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) {y : R2}
    (hy : y ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) :
    Θ y ∈ Set.Icc a b ×ˢ Set.Icc (-δ) δ := by
  obtain ⟨p, hp, rfl⟩ := hy
  rw [hT.left_inv p hp]; exact hp

/-! ## The `L²` bound, transport term split off -/

/-- **`cutBeam_L2_bounds` item (iii) without the transport hypothesis:** the residual minus the
transport term, `P_τ b_τ − τ i · cutBeam(trDefect A)`, is `≤ C' √τ` in `L²(Q_{2L}, e^{2μ})`. -/
theorem cutBeam_residual_sub_L2_le (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hΦ : ContDiff ℝ 1 Φ) (hμ : Continuous μ) {L : ℝ} (hL : 0 < L) (hab : a ≤ b) (hδ : 0 < δ)
    (hC : 0 ≤ C) {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 3 A)
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) {lam : ℝ}
    {MH Mβ MH2 c₀ Mα Mα' Mα'' Kχ Kχ2 : ℝ} (hc₀ : 0 < c₀)
    (hric : ∀ t ∈ Set.Icc a b, deriv H t = -(H t ^ 2 + β t))
    (hHb : ∀ t ∈ Set.Icc a b, ‖H t‖ ≤ MH) (hβ : ∀ t ∈ Set.Icc a b, |β t| ≤ Mβ)
    (hH2 : ∀ t ∈ Set.Icc a b, ‖deriv (deriv H) t‖ ≤ MH2)
    (hIm : ∀ t ∈ Set.Icc a b, c₀ ≤ (H t).im)
    (hαb : ∀ t ∈ Set.Icc a b, ‖A t‖ ≤ Mα) (hα1 : ∀ t ∈ Set.Icc a b, ‖deriv A t‖ ≤ Mα')
    (hα2 : ∀ t ∈ Set.Icc a b, ‖deriv (deriv A) t‖ ≤ Mα'') (hKχ : 0 ≤ Kχ)
    (hχ0 : ∀ s, |χ s| ≤ 1) (hχ1 : ∀ s, |deriv χ s| ≤ Kχ * |s|)
    (hχ2 : ∀ s, |deriv (deriv χ) s| ≤ Kχ2) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ τ : ℝ, 1 ≤ τ →
      Real.sqrt (∫ x in boxSetND b3 (2 * L),
        ‖ctaCarlemanOp μ τ (cutBeam τ lam H χ A Θ V) x -
          (τ : ℂ) * Complex.I * cutBeam τ lam H χ (trDefect H lam A) Θ V x‖ ^ 2 *
            Real.exp (2 * μ (yz2 x))) ≤ C' * Real.sqrt τ := by
  set S := Set.Icc a b ×ˢ Set.Icc (-δ) δ with hSdef
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨K₂, hK₂, hK₂b⟩ := weighted_integral_le_of_tube (by linarith : (0 : ℝ) ≤ 2 * L) hμ hΦ
    hSc hSm (injOn_of_left_inv' hT) (continuousOn_inv' hT) hT.left_inv
  have hA2 : ContDiff ℝ 2 A := hA.of_le (by norm_num)
  set M₂ := eikConst C δ MH Mβ * Mα
  set M₁ := 2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα +
    2 * sGradConst C δ MH Mβ * Kχ * Mα
  set M₀ := resConst0 C δ Mβ lam Mα Mα' Mα'' + cutConst0 C C₂ δ Kχ Kχ2 Mα Mα'
  set c := c₀ / 2
  have hc : 0 < c := by positivity
  set K₀ := (3 * M₂ ^ 2 * (6 / c ^ 3) + 3 * M₁ ^ 2 * (1 / c) + 3 * M₀ ^ 2) *
    Real.sqrt (Real.pi / c)
  have hK₀ : 0 ≤ K₀ := by positivity
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hMα : 0 ≤ Mα := (norm_nonneg _).trans (hαb a ha)
  have hMα' : 0 ≤ Mα' := (norm_nonneg _).trans (hα1 a ha)
  have hMα'' : 0 ≤ Mα'' := (norm_nonneg _).trans (hα2 a ha)
  have hMH : 0 ≤ MH := (norm_nonneg _).trans (hHb a ha)
  have hMβ : 0 ≤ Mβ := (abs_nonneg _).trans (hβ a ha)
  have hMH2 : 0 ≤ MH2 := (norm_nonneg _).trans (hH2 a ha)
  have hKχ2 : 0 ≤ Kχ2 := (abs_nonneg _).trans (hχ2 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (hT.lap2 a ha 0 ⟨by linarith, hδ.le⟩)
  have hδ0 : 0 ≤ δ := hδ.le
  have hM₂ : 0 ≤ M₂ := by simp only [M₂]; unfold eikConst; positivity
  have hM₁ : 0 ≤ M₁ := by simp only [M₁]; unfold gradConst lapConst g11Const sGradConst; positivity
  have hM₀ : 0 ≤ M₀ := by
    simp only [M₀]; unfold resConst0 cutConst0 g11Const; positivity
  set C' := Real.sqrt (K₂ * (2 * L) * ((b - a) * K₀))
  refine ⟨C', Real.sqrt_nonneg _, fun τ hτ1 => ?_⟩
  have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hcont := contDiff_cutBeam hT hΦ.continuous (τ := τ) (lam := lam) hH hχ hA2 hχs hAs
  have hcontT := contDiff_cutBeam hT hΦ.continuous (τ := τ) (lam := lam) hH hχ
    (contDiff_trDefect hH hA lam) hχs (fun t ht => trDefect_eq_zero hAs ht)
  obtain ⟨Cf, _, hfermi⟩ := fermi_gaussian_beam_L2_residual (a := a) (b := b) (c := c)
    (M₂ := M₂) (M₁ := M₁) (M₀ := M₀) hab hc hM₂ hM₁ hM₀
  set g : ℝ → ℝ := fun s => τ ^ (1 / 4 : ℝ) * (M₂ * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀) *
    Real.exp (-c * τ * s ^ 2)
  set f : ℝ × ℝ → ℝ := fun p => g p.2
  have hgc : Continuous g := by fun_prop
  have hfc : ContinuousOn f S := (hgc.comp continuous_snd).continuousOn
  have hPc : Continuous (fun x => ctaCarlemanOp μ τ (cutBeam τ lam H χ A Θ V) x -
      (τ : ℂ) * Complex.I * cutBeam τ lam H χ (trDefect H lam A) Θ V x) :=
    (continuous_ctaCarlemanOp hμ τ hcont).sub (continuous_const.mul hcontT.continuous)
  have hb := hK₂b _ f hPc hfc
    (fun x _ hx => by
      rw [ctaCarlemanOp_cutBeam_eq_zero hT hΦ.continuous hχs hAs hx,
        cutBeam_eq_zero hT hχs (fun t ht => trDefect_eq_zero hAs ht) hx]
      simp)
    (fun x _ hx => by
      have hp := mem_strip_of_mem_image' hT hx
      have h := norm_ctaCarlemanOp_cutBeam_sub_tube_le hT hH hA2 hχ hτ.le hx hC
        (hric _ hp.1) (hHb _ hp.1) (hβ _ hp.1) (hH2 _ hp.1) (hIm _ hp.1)
        (hαb _ hp.1) (hα1 _ hp.1) (hα2 _ hp.1) hKχ (hχ0 _) (hχ1 _) (hχ2 _) (lam := lam)
      refine h.trans (le_of_eq ?_)
      simp only [f, g, M₂, M₁, M₀, c])
  have hint : ∫ p in S, f p ^ 2 ≤ (b - a) * (K₀ * τ) := by
    have hg2 : Integrable fun s => g s ^ 2 := integrable_sq_residual_profile hc hτ
    refine (setIntegral_strip_le hab hg2 (fun s => sq_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h := (hfermi hτ1 (fun _ s => ((g s : ℝ) : ℂ)) (fun _ _ =>
      Complex.continuous_ofReal.comp hgc) (fun _ _ s => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_of_eq (abs_of_nonneg (by
          have : 0 ≤ M₂ * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀ := by positivity
          positivity)))).1 a ⟨le_rfl, hab⟩
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  refine (Real.sqrt_le_sqrt (hb.trans (mul_le_mul_of_nonneg_left hint (by positivity)))).trans
    (le_of_eq ?_)
  rw [show K₂ * (2 * L) * ((b - a) * (K₀ * τ)) = K₂ * (2 * L) * ((b - a) * K₀) * τ by ring,
    Real.sqrt_mul (by
      have : 0 ≤ b - a := by linarith
      positivity)]

end Global

/-! ## Linearity of `P_τ` and Minkowski over finite sums -/

section Sums

lemma dirDeriv_finset_sum {ι : Type*} (s : Finset ι) {w : ι → R3 → ℂ}
    (hw : ∀ i, Differentiable ℝ (w i)) (j : Fin 3) :
    dirDeriv b3 j (fun y => ∑ i ∈ s, w i y) = fun y => ∑ i ∈ s, dirDeriv b3 j (w i) y := by
  funext y
  unfold dirDeriv
  rw [fderiv_fun_sum (fun i _ => (hw i y))]
  simp

/-- `P_τ` is additive over finite sums of `C²` functions. -/
theorem ctaCarlemanOp_finset_sum (μ : R2 → ℝ) (τ : ℝ) {ι : Type*} (s : Finset ι)
    {w : ι → R3 → ℂ} (hw : ∀ i, ContDiff ℝ 2 (w i)) (x : R3) :
    ctaCarlemanOp μ τ (fun y => ∑ i ∈ s, w i y) x = ∑ i ∈ s, ctaCarlemanOp μ τ (w i) x := by
  have hd : ∀ i, Differentiable ℝ (w i) := fun i => (hw i).differentiable (by norm_num)
  have hd2 : ∀ (j : Fin 3) i, Differentiable ℝ (dirDeriv b3 j (w i)) := fun j i =>
    (contDiff_dirDeriv b3 j (hw i)).differentiable one_ne_zero
  have h1 : ∀ j : Fin 3, dirDeriv b3 j (fun y => ∑ i ∈ s, w i y) =
      fun y => ∑ i ∈ s, dirDeriv b3 j (w i) y := fun j => dirDeriv_finset_sum s hd j
  have h2 : ∀ j : Fin 3, dirDeriv b3 j (fun y => ∑ i ∈ s, dirDeriv b3 j (w i) y) =
      fun y => ∑ i ∈ s, dirDeriv b3 j (dirDeriv b3 j (w i)) y := fun j =>
    dirDeriv_finset_sum s (hd2 j) j
  unfold ctaCarlemanOp ctaLaplacian
  rw [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **Minkowski over a finite sum** in `L²(Q_L, e^{2μ} dx)`. -/
theorem sqrt_weighted_integral_finset_sum_le (L : ℝ) {μ : R2 → ℝ} (hμ : Continuous μ)
    {ι : Type*} (s : Finset ι) {f : ι → R3 → ℂ} (hf : ∀ i, Continuous (f i)) :
    Real.sqrt (∫ x in boxSetND b3 L, ‖∑ i ∈ s, f i x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
      ∑ i ∈ s, Real.sqrt (∫ x in boxSetND b3 L, ‖f i x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine (sqrt_weighted_integral_add_le L hμ (hf i)
      (continuous_finsetSum s fun k _ => hf k)).trans ?_
    gcongr

end Sums

/-! ## The glued amplitude and the cancellation of transport terms -/

/-- The amplitude of piece `j`: `ηⱼ(t) α(t)`. -/
noncomputable def gluedAmp (η : ℝ → ℝ) (α : ℝ → ℂ) (t : ℝ) : ℂ := ((η t : ℝ) : ℂ) * α t

lemma contDiff_gluedAmp {η : ℝ → ℝ} {α : ℝ → ℂ} {n : WithTop ℕ∞} (hη : ContDiff ℝ n η)
    (hα : ContDiff ℝ n α) : ContDiff ℝ n (gluedAmp η α) :=
  (Complex.ofRealCLM.contDiff.comp hη).mul hα

lemma gluedAmp_eq_zero {η : ℝ → ℝ} {α : ℝ → ℂ} {a b : ℝ}
    (hηs : ∀ t, t ∉ Set.Icc a b → η t = 0) {t : ℝ} (ht : t ∉ Set.Icc a b) :
    gluedAmp η α t = 0 := by
  simp [gluedAmp, hηs t ht]

/-- If `α` solves the transport equation at `t`, the transport defect of `η α` there is
`2 η'(t) α(t)`. -/
lemma trDefect_gluedAmp {H α : ℝ → ℂ} {η : ℝ → ℝ} {lam t : ℝ} (hη : DifferentiableAt ℝ η t)
    (hα : DifferentiableAt ℝ α t)
    (htr : 2 * deriv α t + (H t + 2 * (lam : ℂ)) * α t = 0) :
    trDefect H lam (gluedAmp η α) t = 2 * ((deriv η t : ℝ) : ℂ) * α t := by
  have hd : HasDerivAt (gluedAmp η α) (((deriv η t : ℝ) : ℂ) * α t +
      ((η t : ℝ) : ℂ) * deriv α t) t :=
    hη.hasDerivAt.ofReal_comp.mul hα.hasDerivAt
  unfold trDefect
  rw [hd.deriv]
  unfold gluedAmp
  linear_combination ((η t : ℝ) : ℂ) * htr

section Glue

variable {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2} {δ : ℝ} {β : ℝ → ℝ} {n : ℕ} {ta tb C C₂ : Fin n → ℝ}
  {Θ : Fin n → R2 → ℝ × ℝ} {V : Fin n → Set R2}

/-- The strip of piece `j`. -/
abbrev pieceStrip (ta tb : Fin n → ℝ) (δ : ℝ) (j : Fin n) : Set (ℝ × ℝ) :=
  Set.Icc (ta j) (tb j) ×ˢ Set.Icc (-δ) δ

/-- **The glued beam** `b = ∑ⱼ cutBeam τ λ H χ (ηⱼ α) Θⱼ Vⱼ`: one Riccati `H`, one transport
amplitude `α`, one transverse cutoff `χ`, and a partition `ηⱼ` subordinate to the pieces. -/
noncomputable def gluedBeam (τ lam : ℝ) (H : ℝ → ℂ) (χ : ℝ → ℝ) (η : Fin n → ℝ → ℝ)
    (α : ℝ → ℂ) (Θ : Fin n → R2 → ℝ × ℝ) (V : Fin n → Set R2) (x : R3) : ℂ :=
  ∑ j, cutBeam τ lam H χ (gluedAmp (η j) α) (Θ j) (V j) x

open Classical in
/-- **The transport terms of the pieces cancel.** At `x`, let every tube point `p = (t, s)` with
`Φ p = yz2 x` have `t ∈ (a', b')`, where `∑ⱼ ηⱼ = 1`, and let a breakpoint (`ηⱼ'(t) ≠ 0`) carry
no second preimage of `yz2 x` on any piece (`hbreak`). Then
`∑ⱼ cutBeam(trDefect (ηⱼ α))(x) = 0`. -/
theorem sum_cutBeam_trDefect_eq_zero
    (hT : ∀ j, TubeInverseChart μ Φ (ta j) (tb j) δ (C j) (C₂ j) β (Θ j) (V j))
    {η : Fin n → ℝ → ℝ} (hη : ∀ j, Differentiable ℝ (η j))
    (hηs : ∀ j t, t ∉ Set.Icc (ta j) (tb j) → η j t = 0) {χ : ℝ → ℝ}
    (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0) {H α : ℝ → ℂ} (hα : Differentiable ℝ α)
    {lam : ℝ} {a b : ℝ} (hsub : ∀ j, Set.Icc (ta j) (tb j) ⊆ Set.Icc a b)
    (htr : ∀ t ∈ Set.Icc a b, 2 * deriv α t + (H t + 2 * (lam : ℂ)) * α t = 0)
    {a' b' : ℝ} (hsum : ∀ t ∈ Set.Ioo a' b', ∑ j, η j t = 1) {x : R3}
    (hwin : ∀ j, ∀ p ∈ pieceStrip ta tb δ j, Φ p = yz2 x → p.1 ∈ Set.Ioo a' b')
    (hbreak : ∀ j k, ∀ p ∈ pieceStrip ta tb δ j, ∀ q ∈ pieceStrip ta tb δ k, Φ p = Φ q →
      deriv (η j) p.1 ≠ 0 → p = q) (τ : ℝ) :
    ∑ j, cutBeam τ lam H χ (trDefect H lam (gluedAmp (η j) α)) (Θ j) (V j) x = 0 := by
  -- the common factor of piece `j` at its preimage `p`
  set G : ℝ × ℝ → ℂ := fun p => ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (xPhase lam x *
    (Complex.exp (Complex.I * (τ : ℂ) * tubeF H p) * (((χ p.2 : ℝ) : ℂ) * (2 * α p.1))))
  have hterm_in : ∀ j, (yz2 x) ∈ Φ '' pieceStrip ta tb δ j →
      cutBeam τ lam H χ (trDefect H lam (gluedAmp (η j) α)) (Θ j) (V j) x =
        G (Θ j (yz2 x)) * ((deriv (η j) (Θ j (yz2 x)).1 : ℝ) : ℂ) := fun j hy => by
    have hV := (hT j).image_subset hy
    have hp := mem_strip_of_mem_image' (hT j) hy
    have hd := trDefect_gluedAmp (H := H) (lam := lam) ((hη j) (Θ j (yz2 x)).1) (hα (Θ j (yz2 x)).1)
      (htr _ (hsub j hp.1))
    unfold cutBeam cutW cutAmp
    simp only [hV, ↓reduceIte]
    rw [hd]
    simp only [G]
    ring
  have hterm_out : ∀ j, (yz2 x) ∉ Φ '' pieceStrip ta tb δ j →
      cutBeam τ lam H χ (trDefect H lam (gluedAmp (η j) α)) (Θ j) (V j) x = 0 := fun j hy =>
    cutBeam_eq_zero (hT j) hχs
      (fun t ht => trDefect_eq_zero (fun u hu => gluedAmp_eq_zero (hηs j) hu) ht) hy
  by_cases hall : ∀ j, cutBeam τ lam H χ (trDefect H lam (gluedAmp (η j) α)) (Θ j) (V j) x = 0
  · exact Finset.sum_eq_zero fun j _ => hall j
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  have hy₀ : (yz2 x) ∈ Φ '' pieceStrip ta tb δ j₀ := by
    by_contra h; exact hj₀ (hterm_out j₀ h)
  set p := Θ j₀ (yz2 x) with hpdef
  have hpS : p ∈ pieceStrip ta tb δ j₀ := mem_strip_of_mem_image' (hT j₀) hy₀
  have hΦp : Φ p = (yz2 x) := (hT j₀).right_inv (yz2 x) ((hT j₀).image_subset hy₀)
  have hne : deriv (η j₀) p.1 ≠ 0 := by
    intro h0; apply hj₀; rw [hterm_in j₀ hy₀, ← hpdef, h0]; simp
  -- every piece contributes `G p · ηₖ'(p.1)`
  have hk : ∀ k, cutBeam τ lam H χ (trDefect H lam (gluedAmp (η k) α)) (Θ k) (V k) x =
      G p * ((deriv (η k) p.1 : ℝ) : ℂ) := fun k => by
    by_cases hyk : (yz2 x) ∈ Φ '' pieceStrip ta tb δ k
    · have hqS := mem_strip_of_mem_image' (hT k) hyk
      have hΦq : Φ (Θ k (yz2 x)) = (yz2 x) := (hT k).right_inv (yz2 x) ((hT k).image_subset hyk)
      have hpq : p = Θ k (yz2 x) := hbreak j₀ k p hpS (Θ k (yz2 x)) hqS (hΦp.trans hΦq.symm) hne
      rw [hterm_in k hyk, ← hpq]
    · rw [hterm_out k hyk]
      have hpt : p.1 ∉ Set.Icc (ta k) (tb k) := fun h =>
        hyk ⟨p, ⟨h, hpS.2⟩, hΦp⟩
      have hev : η k =ᶠ[𝓝 p.1] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hpt] with u hu
        exact hηs k u hu
      rw [hev.deriv_eq]
      simp
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.mul_sum]
  -- `∑ₖ ηₖ' = (∑ₖ ηₖ)' = 0` near `p.1 ∈ (a', b')`
  have hpw : p.1 ∈ Set.Ioo a' b' := hwin j₀ p hpS hΦp
  have h1 : HasDerivAt (fun t => ∑ k, η k t) (∑ k, deriv (η k) p.1) p.1 :=
    HasDerivAt.fun_sum fun k _ => ((hη k) p.1).hasDerivAt
  have h2 : HasDerivAt (fun t => ∑ k, η k t) 0 p.1 := by
    refine (hasDerivAt_const p.1 (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hpw] with u hu
    exact hsum u hu
  have h0 : ∑ k, deriv (η k) p.1 = 0 := h1.unique h2
  have h0c : ∑ k, ((deriv (η k) p.1 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, h0, Complex.ofReal_zero]
  rw [h0c, mul_zero]

private lemma exists_bound_Icc {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    ∃ M, ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn

private lemma contDiff_deriv_two {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 2)).mp (show ContDiff ℝ (2 + 1) f from hf)).2.2

/-- **Item (ii) for the glued beam:** `‖b_τ‖_{L²(Q_L, e^{2μ})} ≤ B` uniformly in `τ ≥ 1`. -/
theorem gluedBeam_L2_le
    (hT : ∀ j, TubeInverseChart μ Φ (ta j) (tb j) δ (C j) (C₂ j) β (Θ j) (V j))
    (hΦ : ContDiff ℝ 1 Φ) (hμ : Continuous μ) {L : ℝ} (hL : 0 ≤ L)
    (hab : ∀ j, ta j ≤ tb j) {H α : ℝ → ℂ} {χ : ℝ → ℝ} {η : Fin n → ℝ → ℝ}
    (hH : ContDiff ℝ 2 H) (hα : ContDiff ℝ 2 α) (hη : ∀ j, ContDiff ℝ 2 (η j))
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hηs : ∀ j t, t ∉ Set.Icc (ta j) (tb j) → η j t = 0) {a b : ℝ}
    (hsub : ∀ j, Set.Icc (ta j) (tb j) ⊆ Set.Icc a b) {lam c₀ : ℝ} (hc₀ : 0 < c₀)
    (hIm : ∀ t ∈ Set.Icc a b, c₀ ≤ (H t).im) (hχ0 : ∀ s, |χ s| ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, 1 ≤ τ →
      Real.sqrt (∫ x in boxSetND b3 L,
        ‖gluedBeam τ lam H χ η α Θ V x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B := by
  have hA : ∀ j, ContDiff ℝ 2 (gluedAmp (η j) α) := fun j => contDiff_gluedAmp (hη j) hα
  have hAs : ∀ j t, t ∉ Set.Icc (ta j) (tb j) → gluedAmp (η j) α t = 0 := fun j t ht =>
    gluedAmp_eq_zero (hηs j) ht
  have hM := fun j => exists_bound_Icc (hA j).continuous (ta j) (tb j)
  choose M hM using hM
  have hB := fun j => cutBeam_L2_le (lam := lam) (hT j) hΦ hμ hL (hab j) hH (hA j) hχ hχs
    (hAs j) hc₀ (fun t ht => hIm t (hsub j ht)) (hM j) hχ0
  choose B hB0 hB using hB
  refine ⟨∑ j, B j, Finset.sum_nonneg fun j _ => hB0 j, fun τ hτ => ?_⟩
  exact (sqrt_weighted_integral_finset_sum_le L hμ Finset.univ fun j =>
    (contDiff_cutBeam (hT j) hΦ.continuous (τ := τ) (lam := lam) hH hχ (hA j) hχs
      (hAs j)).continuous).trans (Finset.sum_le_sum fun j _ => hB j τ hτ)

/-- **DKLS gluing, piece G2: items (i)–(iii) for the glued beam.** Pieces `j : Fin n` carry inverse
charts `(Θⱼ, Vⱼ)` of ONE tube chart `Φ` on `[taⱼ, tbⱼ] ⊆ [a, b]`, all with the same width `δ`,
the same `β` and the same cutoff `χ`; `H` solves the Riccati equation and `α` the transport
equation on `[a, b]`; `ηⱼ` is supported in `[taⱼ, tbⱼ]` and `∑ⱼ ηⱼ = 1` on `(a', b')`. If every
tube point seen from `Q_{2L}` has `t ∈ (a', b')` (`hwin`, the exit condition) and no breakpoint
point of the tube is a second preimage (`hbreak`, breakpoints away from crossings), then for the
glued beam `b_τ = ∑ⱼ cutBeam τ λ H χ (ηⱼ α) Θⱼ Vⱼ` and `τ ≥ 1`:
`b_τ ∈ C²`, `‖b_τ‖_{L²(Q_L, e^{2μ})} ≤ B` and `‖P_τ b_τ‖_{L²(Q_{2L}, e^{2μ})} ≤ C' √τ`. -/
theorem gluedBeam_L2_bounds
    (hT : ∀ j, TubeInverseChart μ Φ (ta j) (tb j) δ (C j) (C₂ j) β (Θ j) (V j))
    (hΦ : ContDiff ℝ 1 Φ) (hμ : Continuous μ) {L : ℝ} (hL : 0 < L)
    (hab : ∀ j, ta j ≤ tb j) (hδ : 0 < δ) (hC : ∀ j, 0 ≤ C j)
    {H α : ℝ → ℂ} {χ : ℝ → ℝ} {η : Fin n → ℝ → ℝ}
    (hH : ContDiff ℝ 2 H) (hα : ContDiff ℝ 3 α) (hη : ∀ j, ContDiff ℝ 3 (η j))
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hηs : ∀ j t, t ∉ Set.Icc (ta j) (tb j) → η j t = 0) {a b : ℝ}
    (hsub : ∀ j, Set.Icc (ta j) (tb j) ⊆ Set.Icc a b) {lam : ℝ}
    {MH Mβ MH2 c₀ Kχ Kχ2 : ℝ} (hc₀ : 0 < c₀)
    (hric : ∀ t ∈ Set.Icc a b, deriv H t = -(H t ^ 2 + β t))
    (hHb : ∀ t ∈ Set.Icc a b, ‖H t‖ ≤ MH) (hβ : ∀ t ∈ Set.Icc a b, |β t| ≤ Mβ)
    (hH2 : ∀ t ∈ Set.Icc a b, ‖deriv (deriv H) t‖ ≤ MH2)
    (hIm : ∀ t ∈ Set.Icc a b, c₀ ≤ (H t).im) (hKχ : 0 ≤ Kχ)
    (hχ0 : ∀ s, |χ s| ≤ 1) (hχ1 : ∀ s, |deriv χ s| ≤ Kχ * |s|)
    (hχ2 : ∀ s, |deriv (deriv χ) s| ≤ Kχ2)
    (htr : ∀ t ∈ Set.Icc a b, 2 * deriv α t + (H t + 2 * (lam : ℂ)) * α t = 0)
    {a' b' : ℝ} (hsum : ∀ t ∈ Set.Ioo a' b', ∑ j, η j t = 1)
    (hwin : ∀ x ∈ boxSetND b3 (2 * L), ∀ j, ∀ p ∈ pieceStrip ta tb δ j, Φ p = yz2 x →
      p.1 ∈ Set.Ioo a' b')
    (hbreak : ∀ j k, ∀ p ∈ pieceStrip ta tb δ j, ∀ q ∈ pieceStrip ta tb δ k, Φ p = Φ q →
      deriv (η j) p.1 ≠ 0 → p = q) :
    ∃ B C' : ℝ, 0 ≤ B ∧ 0 ≤ C' ∧ ∀ τ : ℝ, 1 ≤ τ →
      ContDiff ℝ 2 (gluedBeam τ lam H χ η α Θ V) ∧
      Real.sqrt (∫ x in boxSetND b3 L,
        ‖gluedBeam τ lam H χ η α Θ V x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B ∧
      Real.sqrt (∫ x in boxSetND b3 (2 * L),
        ‖ctaCarlemanOp μ τ (gluedBeam τ lam H χ η α Θ V) x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
          C' * Real.sqrt τ := by
  have hA : ∀ j, ContDiff ℝ 3 (gluedAmp (η j) α) := fun j => contDiff_gluedAmp (hη j) hα
  have hA2 : ∀ j, ContDiff ℝ 2 (gluedAmp (η j) α) := fun j => (hA j).of_le (by norm_num)
  have hAs : ∀ j t, t ∉ Set.Icc (ta j) (tb j) → gluedAmp (η j) α t = 0 := fun j t ht =>
    gluedAmp_eq_zero (hηs j) ht
  have hM0 := fun j => exists_bound_Icc (hA j).continuous (ta j) (tb j)
  have hM1 := fun j => exists_bound_Icc ((hA j).continuous_deriv (by norm_num)) (ta j) (tb j)
  have hM2 := fun j => exists_bound_Icc ((contDiff_deriv_two (hA j)).continuous_deriv
    (by norm_num)) (ta j) (tb j)
  choose M0 hM0 using hM0
  choose M1 hM1 using hM1
  choose M2 hM2 using hM2
  have hR := fun j => cutBeam_residual_sub_L2_le (lam := lam) (hT j) hΦ hμ hL (hab j) hδ (hC j)
    hH (hA j) hχ hχs (hAs j) hc₀ (fun t ht => hric t (hsub j ht))
    (fun t ht => hHb t (hsub j ht)) (fun t ht => hβ t (hsub j ht))
    (fun t ht => hH2 t (hsub j ht)) (fun t ht => hIm t (hsub j ht)) (hM0 j) (hM1 j) (hM2 j)
    hKχ hχ0 hχ1 hχ2
  choose CR hCR0 hCR using hR
  obtain ⟨B, hB0, hB⟩ := gluedBeam_L2_le (lam := lam) hT hΦ hμ hL.le hab hH
    (hα.of_le (by norm_num)) (fun j => (hη j).of_le (by norm_num)) hχ hχs hηs hsub hc₀ hIm hχ0
  refine ⟨B, ∑ j, CR j, hB0, Finset.sum_nonneg fun j _ => hCR0 j, fun τ hτ => ?_⟩
  have hw : ∀ j, ContDiff ℝ 2 (cutBeam τ lam H χ (gluedAmp (η j) α) (Θ j) (V j)) := fun j =>
    contDiff_cutBeam (hT j) hΦ.continuous hH hχ (hA2 j) hχs (hAs j)
  have hwT : ∀ j, ContDiff ℝ 2
      (cutBeam τ lam H χ (trDefect H lam (gluedAmp (η j) α)) (Θ j) (V j)) := fun j =>
    contDiff_cutBeam (hT j) hΦ.continuous hH hχ (contDiff_trDefect hH (hA j) lam) hχs
      (fun t ht => trDefect_eq_zero (hAs j) ht)
  have hbeq : gluedBeam τ lam H χ η α Θ V =
      fun y => ∑ j, cutBeam τ lam H χ (gluedAmp (η j) α) (Θ j) (V j) y := rfl
  set R : Fin n → R3 → ℂ := fun j x =>
    ctaCarlemanOp μ τ (cutBeam τ lam H χ (gluedAmp (η j) α) (Θ j) (V j)) x -
      (τ : ℂ) * Complex.I * cutBeam τ lam H χ (trDefect H lam (gluedAmp (η j) α)) (Θ j) (V j) x
  have hRc : ∀ j, Continuous (R j) := fun j =>
    (continuous_ctaCarlemanOp hμ τ (hw j)).sub (continuous_const.mul (hwT j).continuous)
  have hPx : ∀ x ∈ boxSetND b3 (2 * L),
      ctaCarlemanOp μ τ (gluedBeam τ lam H χ η α Θ V) x = ∑ j, R j x := fun x hx => by
    have h0 := sum_cutBeam_trDefect_eq_zero hT (fun j => (hη j).differentiable (by norm_num))
      hηs hχs (hα.differentiable (by norm_num)) hsub htr hsum (hwin x hx) hbreak τ
    simp only [R]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero, hbeq,
      ctaCarlemanOp_finset_sum μ τ Finset.univ hw x]
  refine ⟨?_, hB τ hτ, ?_⟩
  · rw [hbeq]; exact ContDiff.sum fun j _ => hw j
  · rw [setIntegral_congr_fun (measurableSet_boxSetND b3 (2 * L)) (fun x hx => by
      rw [hPx x hx])]
    refine (sqrt_weighted_integral_finset_sum_le (2 * L) hμ Finset.univ hRc).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hCR j τ hτ

/-- **Items (i)–(iii) of `HasCTABeamPairs` for the glued beam, potential included.** -/
theorem gluedBeam_beam_bounds
    (hT : ∀ j, TubeInverseChart μ Φ (ta j) (tb j) δ (C j) (C₂ j) β (Θ j) (V j))
    (hΦ : ContDiff ℝ 1 Φ) (hμ : Continuous μ) {L : ℝ} (hL : 0 < L)
    (hab : ∀ j, ta j ≤ tb j) (hδ : 0 < δ) (hC : ∀ j, 0 ≤ C j)
    {H α : ℝ → ℂ} {χ : ℝ → ℝ} {η : Fin n → ℝ → ℝ}
    (hH : ContDiff ℝ 2 H) (hα : ContDiff ℝ 3 α) (hη : ∀ j, ContDiff ℝ 3 (η j))
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hηs : ∀ j t, t ∉ Set.Icc (ta j) (tb j) → η j t = 0) {a b : ℝ}
    (hsub : ∀ j, Set.Icc (ta j) (tb j) ⊆ Set.Icc a b) {lam : ℝ}
    {MH Mβ MH2 c₀ Kχ Kχ2 : ℝ} (hc₀ : 0 < c₀)
    (hric : ∀ t ∈ Set.Icc a b, deriv H t = -(H t ^ 2 + β t))
    (hHb : ∀ t ∈ Set.Icc a b, ‖H t‖ ≤ MH) (hβ : ∀ t ∈ Set.Icc a b, |β t| ≤ Mβ)
    (hH2 : ∀ t ∈ Set.Icc a b, ‖deriv (deriv H) t‖ ≤ MH2)
    (hIm : ∀ t ∈ Set.Icc a b, c₀ ≤ (H t).im) (hKχ : 0 ≤ Kχ)
    (hχ0 : ∀ s, |χ s| ≤ 1) (hχ1 : ∀ s, |deriv χ s| ≤ Kχ * |s|)
    (hχ2 : ∀ s, |deriv (deriv χ) s| ≤ Kχ2)
    (htr : ∀ t ∈ Set.Icc a b, 2 * deriv α t + (H t + 2 * (lam : ℂ)) * α t = 0)
    {a' b' : ℝ} (hsum : ∀ t ∈ Set.Ioo a' b', ∑ j, η j t = 1)
    (hwin : ∀ x ∈ boxSetND b3 (2 * L), ∀ j, ∀ p ∈ pieceStrip ta tb δ j, Φ p = yz2 x →
      p.1 ∈ Set.Ioo a' b')
    (hbreak : ∀ j k, ∀ p ∈ pieceStrip ta tb δ j, ∀ q ∈ pieceStrip ta tb δ k, Φ p = Φ q →
      deriv (η j) p.1 ≠ 0 → p = q)
    {q : R3 → ℂ} (hq : Continuous q) {Mq : ℝ} (hMq : 0 ≤ Mq)
    (hqb : ∀ x ∈ boxSetND b3 (2 * L), ‖q x‖ ≤ Mq) :
    ∃ B C' : ℝ, 0 ≤ B ∧ 0 ≤ C' ∧ ∀ τ : ℝ, 1 ≤ τ →
      ContDiff ℝ 2 (gluedBeam τ lam H χ η α Θ V) ∧
      Real.sqrt (∫ x in boxSetND b3 L,
        ‖gluedBeam τ lam H χ η α Θ V x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B ∧
      Real.sqrt (∫ x in boxSetND b3 (2 * L),
        ‖ctaCarlemanOp μ τ (gluedBeam τ lam H χ η α Θ V) x -
            q x * gluedBeam τ lam H χ η α Θ V x‖ ^ 2 *
          Real.exp (2 * μ (yz2 x))) ≤ C' * Real.sqrt τ := by
  obtain ⟨B, C', hB0, hC'0, h⟩ := gluedBeam_L2_bounds hT hΦ hμ hL hab hδ hC hH hα hη hχ hχs
    hηs hsub hc₀ hric hHb hβ hH2 hIm hKχ hχ0 hχ1 hχ2 htr hsum hwin hbreak
  obtain ⟨B₂, hB₂0, hB₂⟩ := gluedBeam_L2_le (lam := lam) hT hΦ hμ
    (by linarith : (0 : ℝ) ≤ 2 * L) hab hH (hα.of_le (by norm_num))
    (fun j => (hη j).of_le (by norm_num)) hχ hχs hηs hsub hc₀ hIm hχ0
  refine ⟨B, C' + Mq * B₂, hB0, by positivity, fun τ hτ => ⟨(h τ hτ).1, (h τ hτ).2.1, ?_⟩⟩
  exact wNorm_sub_potential_le hMq hτ hμ (continuous_ctaCarlemanOp hμ τ (h τ hτ).1) hq
    (h τ hτ).1.continuous hqb (h τ hτ).2.2 (hB₂ τ hτ)

/-- `P_{-τ} (conj b_τ) = conj (P_τ b_τ)` for the glued beam with `λ = 0`, piece by piece. -/
theorem ctaCarlemanOp_neg_star_gluedBeam
    (hT : ∀ j, TubeInverseChart μ Φ (ta j) (tb j) δ (C j) (C₂ j) β (Θ j) (V j))
    (hΦ : Continuous Φ) {τ : ℝ} {H α : ℝ → ℂ} {χ : ℝ → ℝ} {η : Fin n → ℝ → ℝ}
    (hH : ContDiff ℝ 2 H) (hα : ContDiff ℝ 2 α) (hη : ∀ j, ContDiff ℝ 2 (η j))
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hηs : ∀ j t, t ∉ Set.Icc (ta j) (tb j) → η j t = 0) (x : R3) :
    ctaCarlemanOp μ (-τ) (fun y => star (gluedBeam τ 0 H χ η α Θ V y)) x =
      star (ctaCarlemanOp μ τ (gluedBeam τ 0 H χ η α Θ V) x) := by
  have hA : ∀ j, ContDiff ℝ 2 (gluedAmp (η j) α) := fun j => contDiff_gluedAmp (hη j) hα
  have hAs : ∀ j t, t ∉ Set.Icc (ta j) (tb j) → gluedAmp (η j) α t = 0 := fun j t ht =>
    gluedAmp_eq_zero (hηs j) ht
  have hw : ∀ j, ContDiff ℝ 2 (cutBeam τ 0 H χ (gluedAmp (η j) α) (Θ j) (V j)) := fun j =>
    contDiff_cutBeam (hT j) hΦ hH hχ (hA j) hχs (hAs j)
  have hws : ∀ j, ContDiff ℝ 2
      (fun y => star (cutBeam τ 0 H χ (gluedAmp (η j) α) (Θ j) (V j) y)) := fun j =>
    Complex.conjCLE.contDiff.comp (hw j)
  have hfun : (fun y => star (gluedBeam τ 0 H χ η α Θ V y)) =
      fun y => ∑ j, star (cutBeam τ 0 H χ (gluedAmp (η j) α) (Θ j) (V j) y) := by
    funext y; simp [gluedBeam, star_sum]
  have hbeq : gluedBeam τ 0 H χ η α Θ V =
      fun y => ∑ j, cutBeam τ 0 H χ (gluedAmp (η j) α) (Θ j) (V j) y := rfl
  rw [hfun, ctaCarlemanOp_finset_sum μ (-τ) Finset.univ hws x, hbeq,
    ctaCarlemanOp_finset_sum μ τ Finset.univ hw x, star_sum]
  exact Finset.sum_congr rfl fun j _ =>
    ctaCarlemanOp_neg_star_cutBeam (hT j) hΦ hH hχ (hA j) hχs (hAs j) x

/-- **Items (i)–(iii) for the second glued beam** `b₂ = conj (gluedBeam τ 0 …)`, a beam for
`P_{−τ}`: `α` now solves the `λ = 0` transport equation. -/
theorem star_gluedBeam_beam_bounds
    (hT : ∀ j, TubeInverseChart μ Φ (ta j) (tb j) δ (C j) (C₂ j) β (Θ j) (V j))
    (hΦ : ContDiff ℝ 1 Φ) (hμ : Continuous μ) {L : ℝ} (hL : 0 < L)
    (hab : ∀ j, ta j ≤ tb j) (hδ : 0 < δ) (hC : ∀ j, 0 ≤ C j)
    {H α : ℝ → ℂ} {χ : ℝ → ℝ} {η : Fin n → ℝ → ℝ}
    (hH : ContDiff ℝ 2 H) (hα : ContDiff ℝ 3 α) (hη : ∀ j, ContDiff ℝ 3 (η j))
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hηs : ∀ j t, t ∉ Set.Icc (ta j) (tb j) → η j t = 0) {a b : ℝ}
    (hsub : ∀ j, Set.Icc (ta j) (tb j) ⊆ Set.Icc a b)
    {MH Mβ MH2 c₀ Kχ Kχ2 : ℝ} (hc₀ : 0 < c₀)
    (hric : ∀ t ∈ Set.Icc a b, deriv H t = -(H t ^ 2 + β t))
    (hHb : ∀ t ∈ Set.Icc a b, ‖H t‖ ≤ MH) (hβ : ∀ t ∈ Set.Icc a b, |β t| ≤ Mβ)
    (hH2 : ∀ t ∈ Set.Icc a b, ‖deriv (deriv H) t‖ ≤ MH2)
    (hIm : ∀ t ∈ Set.Icc a b, c₀ ≤ (H t).im) (hKχ : 0 ≤ Kχ)
    (hχ0 : ∀ s, |χ s| ≤ 1) (hχ1 : ∀ s, |deriv χ s| ≤ Kχ * |s|)
    (hχ2 : ∀ s, |deriv (deriv χ) s| ≤ Kχ2)
    (htr : ∀ t ∈ Set.Icc a b, 2 * deriv α t + (H t + 2 * ((0 : ℝ) : ℂ)) * α t = 0)
    {a' b' : ℝ} (hsum : ∀ t ∈ Set.Ioo a' b', ∑ j, η j t = 1)
    (hwin : ∀ x ∈ boxSetND b3 (2 * L), ∀ j, ∀ p ∈ pieceStrip ta tb δ j, Φ p = yz2 x →
      p.1 ∈ Set.Ioo a' b')
    (hbreak : ∀ j k, ∀ p ∈ pieceStrip ta tb δ j, ∀ q ∈ pieceStrip ta tb δ k, Φ p = Φ q →
      deriv (η j) p.1 ≠ 0 → p = q)
    {q : R3 → ℂ} (hq : Continuous q) {Mq : ℝ} (hMq : 0 ≤ Mq)
    (hqb : ∀ x ∈ boxSetND b3 (2 * L), ‖q x‖ ≤ Mq) :
    ∃ B C' : ℝ, 0 ≤ B ∧ 0 ≤ C' ∧ ∀ τ : ℝ, 1 ≤ τ →
      ContDiff ℝ 2 (fun x => star (gluedBeam τ 0 H χ η α Θ V x)) ∧
      Real.sqrt (∫ x in boxSetND b3 L,
        ‖star (gluedBeam τ 0 H χ η α Θ V x)‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B ∧
      Real.sqrt (∫ x in boxSetND b3 (2 * L),
        ‖ctaCarlemanOp μ (-τ) (fun y => star (gluedBeam τ 0 H χ η α Θ V y)) x -
            q x * star (gluedBeam τ 0 H χ η α Θ V x)‖ ^ 2 *
          Real.exp (2 * μ (yz2 x))) ≤ C' * Real.sqrt τ := by
  obtain ⟨B, C', hB0, hC'0, h⟩ := gluedBeam_beam_bounds (q := fun x => star (q x)) (lam := 0)
    hT hΦ hμ hL hab hδ hC hH hα hη hχ hχs hηs hsub hc₀ hric hHb hβ hH2 hIm hKχ hχ0 hχ1 hχ2
    htr hsum hwin hbreak (continuous_star.comp hq) hMq (fun x hx => by
      rw [norm_star]; exact hqb x hx)
  refine ⟨B, C', hB0, hC'0, fun τ hτ => ⟨?_, ?_, ?_⟩⟩
  · exact Complex.conjCLE.contDiff.comp (h τ hτ).1
  · simpa only [norm_star] using (h τ hτ).2.1
  · have he : ∀ x, ‖ctaCarlemanOp μ (-τ) (fun y => star (gluedBeam τ 0 H χ η α Θ V y)) x -
        q x * star (gluedBeam τ 0 H χ η α Θ V x)‖ =
        ‖ctaCarlemanOp μ τ (gluedBeam τ 0 H χ η α Θ V) x -
          star (q x) * gluedBeam τ 0 H χ η α Θ V x‖ := fun x => by
      rw [ctaCarlemanOp_neg_star_gluedBeam hT hΦ.continuous hH (hα.of_le (by norm_num))
        (fun j => (hη j).of_le (by norm_num)) hχ hχs hηs x, ← norm_star]
      simp only [star_sub, star_mul', star_star]
    simp only [he]
    exact (h τ hτ).2.2

end Glue

end MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D
