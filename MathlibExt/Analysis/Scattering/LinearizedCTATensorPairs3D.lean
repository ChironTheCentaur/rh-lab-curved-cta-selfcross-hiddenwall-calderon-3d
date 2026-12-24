/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTABeamPairs3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D
public import MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D

/-!
# Gaussian beam pairs tested against a matrix field (`AH103`, part 8)

* `dT_inverse_on_curve`: on the central geodesic the phase covector is `e^{μ}(cos θ, sin θ)`.
* `tendsto_gluedBeam_pair_weights`: limit of the glued beam pair integral with weights that depend
  on the two pieces and agree, after Fourier transform in `x₀`, on the curve.
* `complexCovec`, `raySymbol`: the null covector `ζ = dx₀ - i e^{μ}(cos φ dx₁ + sin φ dx₂)` and the
  symbol `e^{-2μ} ∑ S_{il} ζ_i ζ_l`.
* `exists_tensor_beam_pair`: amplitudes `b₁, b₂` with `∇b₁ + τ b₁ dx₀ = τ G₁ + O(√τ)`,
  `∇b₂ - τ b₂ dx₀ = -τ G₂ + O(√τ)`, and `∫ ∑ S_{il} G₁ᵢ G₂ₗ` tending to `√π` times the attenuated
  ray integral of `raySymbol μ S`. The trajectory may cross itself.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D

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

open MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D
open MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D

/-! ## The direction covector on the curve -/

/-- On the central geodesic, `∇Θ₁ = e^{μ} (cos θ, sin θ)`: the covector dual to the unit
tangent. -/
theorem dT_inverse_on_curve {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ} (h : IsTubeGeodesic μ γ θ)
    {a b δ C C₂ : ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ} {V : Set R2}
    (hT : TubeInverseChart μ (tubeChart μ γ θ) a b δ C C₂ β Θ V) (hδ : 0 ≤ δ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    (CTAGaussianBeamChain3D.dT 0 Θ (γ t)).1 = Real.exp (μ (γ t)) * Real.cos (θ t) ∧
      (CTAGaussianBeamChain3D.dT 1 Θ (γ t)).1 = Real.exp (μ (γ t)) * Real.sin (θ t) := by
  have hp : (t, (0 : ℝ)) ∈ Icc a b ×ˢ Icc (-δ) δ := ⟨ht, by linarith, hδ⟩
  have hγ : tubeChart μ γ θ (t, 0) = γ t := tubeChart_zero t
  have hV : γ t ∈ V := hT.image_subset ⟨_, hp, hγ⟩
  have hΘ : Θ (γ t) = (t, 0) := by rw [← hγ]; exact hT.left_inv _ hp
  have hd : HasFDerivAt Θ (fderiv ℝ Θ (γ t)) (γ t) :=
    ((hT.contDiffOn.contDiffAt (hT.isOpen.mem_nhds hV)).differentiableAt (by norm_num)).hasFDerivAt
  have hΦ : HasFDerivAt (tubeChart μ γ θ) (fderiv ℝ (tubeChart μ γ θ) (t, 0)) (Θ (γ t)) := by
    rw [hΘ]; exact (h.differentiable_tubeChart _).hasFDerivAt
  have hid : (fderiv ℝ (tubeChart μ γ θ) (t, 0)).comp (fderiv ℝ Θ (γ t)) =
      ContinuousLinearMap.id ℝ R2 := by
    refine (hΦ.comp (γ t) hd).unique ((hasFDerivAt_id (γ t)).congr_of_eventuallyEq ?_)
    filter_upwards [hT.isOpen.mem_nhds hV] with y hy using hT.right_inv y hy
  have key : ∀ k : Fin 2, (CTAGaussianBeamChain3D.dT k Θ (γ t)).1 • tubeJt μ γ θ (t, 0) +
      (CTAGaussianBeamChain3D.dT k Θ (γ t)).2 • tubeJs μ γ θ (t, 0) = e2 k := fun k => by
    rw [← h.fderiv_tubeChart_apply]
    exact congrArg (fun l : R2 →L[ℝ] R2 => l (e2 k)) hid
  have hE : Real.exp (μ (γ t)) * Real.exp (-μ (γ t)) = 1 := by rw [← Real.exp_add]; simp
  have hsc := Real.sin_sq_add_cos_sq (θ t)
  have c := fun k (j : Fin 2) => congrArg (fun z : R2 => z j) (key k)
  have c00 := c 0 0
  have c01 := c 0 1
  have c10 := c 1 0
  have c11 := c 1 1
  simp [tubeJt, tubeJs, h.tubeDt0_zero, h.tubeDt1_zero, tubeDs0_zero, tubeDs1_zero, e2]
    at c00 c01 c10 c11
  set E := Real.exp (μ (γ t))
  set E' := Real.exp (-μ (γ t))
  constructor
  · linear_combination (E * Real.cos (θ t)) * c00 + (E * Real.sin (θ t)) * c01 -
      (CTAGaussianBeamChain3D.dT 0 Θ (γ t)).1 * hE -
      (CTAGaussianBeamChain3D.dT 0 Θ (γ t)).1 * E * E' * hsc
  · linear_combination (E * Real.cos (θ t)) * c10 + (E * Real.sin (θ t)) * c11 -
      (CTAGaussianBeamChain3D.dT 1 Θ (γ t)).1 * hE -
      (CTAGaussianBeamChain3D.dT 1 Θ (γ t)).1 * E * E' * hsc

/-! ## The pairing of glued beams with weights depending on the pieces -/

/-- **Leading term with piece-dependent weights.** As `tendsto_gluedBeam_pair_integral`, but the
weight `f j k` may depend on the pair of pieces. Only its values on the common part of the two
pieces enter the limit, through `P₀`. -/
theorem tendsto_gluedBeam_pair_weights {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}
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
    {L : ℝ} (hL : 0 < L) {f : Fin n → Fin n → R3 → ℂ} (hf : ∀ j k, Continuous (f j k))
    (hfbox : ∀ j k, ∀ y : ℝ × ℝ, y ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2) →
      ∀ x₀, f j k (mk3 x₀ y.1 y.2) = 0)
    (lam : ℝ) {P₀ : ℝ → ℂ} (hP₀ : ∀ j k t, t ∈ Icc (ta j) (tb j) → t ∈ Icc (ta k) (tb k) →
      partialFourierX0 L (f j k) lam (γ t) = P₀ t)
     {H α₁ α₀ : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hα₁ : ContDiff ℝ 2 α₁)
    (hα₀ : ContDiff ℝ 2 α₀) (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Icc (-δ) δ → χ s = 0)
    (hχ1 : ∀ s, |χ s| ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀) (hIm : ∀ t ∈ Icc a b, c₀ ≤ (H t).im) :
    Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
        (∑ j, ∑ k, f j k x * cutBeam τ lam H χ (gluedAmp (η j) α₁) (Θ j) (V j) x *
          star (cutBeam τ 0 H χ (gluedAmp (η k) α₀) (Θ k) (V k) x)) *
          ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 (∫ t : ℝ, P₀ t *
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
    ∫ x in boxSetND b3 L, f j k x * cb τ j x * star (cb' τ k x) * e x with hIdef
  set Lim : Fin n → Fin n → ℂ := fun j k => ∫ t : ℝ, partialFourierX0 L (f j k) lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) with hLimdef
  -- the integral splits into pairs
  have hsplit : ∀ τ, (∫ x in boxSetND b3 L,
      (∑ j, ∑ k, f j k x * cb τ j x * star (cb' τ k x)) * e x) = ∑ j, ∑ k, I τ j k := by
    intro τ
    simp_rw [Finset.sum_mul]
    have hint : ∀ j k, IntegrableOn (fun x => f j k x * cb τ j x * star (cb' τ k x) * e x)
        (boxSetND b3 L) volume := fun j k =>
      integrableOn_boxSetND_of_continuous b3 L
        ((((hf j k).mul (hcb τ j)).mul (continuous_star.comp (hcb' τ k))).mul he)
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k]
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
      have hlim := tendsto_cutBeam_pair_integral hgeo hT' hL (hf j k) lam hlh hH hχ (hA j) (hA' k)
        hχs (fun t ht => hAs j t fun h' => ht (hj h'))
        (fun t ht => hA's k t fun h' => ht (hk h')) hc₀ (fun t ht => hIm t (hab' ht))
        (fun p _ hp x₀ => hfbox j k _ hp x₀)
      refine hlim.congr fun τ => ?_
      simp only [hIdef, e1, e2]
      rfl
    · have hjk' : (j : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ j := by omega
      obtain ⟨P, U, κ, hκ, hp, hcov⟩ := hfar j k hjk'
      have hL0 : Lim j k = 0 := by
        have h0 : ∀ t, partialFourierX0 L (f j k) lam (γ t) *
            ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
              ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) = 0 := fun t => by
          rw [mul_assoc (((χ 0) ^ 2 : ℝ) : ℂ), hfar0 j k hjk' t, mul_zero, mul_zero, zero_mul]
        simp only [hLimdef, h0, integral_zero]
      obtain ⟨Mf0, hMf0⟩ := exists_bound_box hL ((hf j k).mul he).norm
      set Mf := max Mf0 0 with hMfdef
      have hMf : 0 ≤ Mf := le_max_right _ _
      have hfb : ∀ x ∈ boxSetND b3 L, ‖f j k x * e x‖ ≤ Mf := fun x hx =>
        (le_abs_self _).trans ((hMf0 x hx).trans (le_max_left _ _))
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
  have hLint : ∀ j k, Integrable (fun t : ℝ => partialFourierX0 L (f j k) lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) := fun j k =>
    integrable_pair_limit hγc (hf j k) lam hH.continuous (hA j).continuous (hA' k).continuous hc₀
      (fun t ht => hIm t (hsub j ht)) (hAs j)
  have hw : ∀ j k t, partialFourierX0 L (f j k) lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) =
      (P₀ t * (((χ 0) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) * ((η j t * η k t : ℝ) : ℂ) := by
    intro j k t
    have hAA : A j t * star (A' k t) = α₁ t * star (α₀ t) * ((η j t * η k t : ℝ) : ℂ) := by
      simp only [hAdef, hA'def, gluedAmp, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]
      ring
    by_cases hjt : t ∈ Icc (ta j) (tb j)
    · by_cases hkt : t ∈ Icc (ta k) (tb k)
      · rw [hP₀ j k t hjt hkt, mul_assoc (((χ 0) ^ 2 : ℝ) : ℂ), hAA]
        ring
      · rw [hA's k t hkt, hηs k t hkt]; simp
    · rw [hAs j t hjt, hηs j t hjt]; simp
  have hsum : ∑ j, ∑ k, Lim j k = ∫ t : ℝ, P₀ t *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) := by
    have h1 : ∑ j, ∑ k, Lim j k = ∫ t : ℝ, ∑ j, ∑ k, partialFourierX0 L (f j k) lam (γ t) *
        ((((χ 0) ^ 2 : ℝ) : ℂ) * A j t * star (A' k t)) *
          ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hLint j k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => hLint j k]
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hw, ← Finset.mul_sum]
    have h2 : (∑ j, ∑ k, ((η j t * η k t : ℝ) : ℂ)) = (((∑ j, η j t) ^ 2 : ℝ) : ℂ) := by
      rw [sq, Finset.sum_mul_sum]; push_cast; rfl
    simp only [Finset.mul_sum] at h2 ⊢
    simp only [← Finset.mul_sum]
    rw [h2]; ring
  rw [← hsum]
  exact hlim.congr fun τ => (hsplit τ).symm

/-! ## Weighted norms -/

lemma wNorm_sum_le {μ : R2 → ℝ} (hμ : Continuous μ) {L : ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → R3 → ℂ} (hf : ∀ i, Continuous (f i)) :
    wNorm L μ (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, wNorm L μ (f i) :=
  sqrt_weighted_integral_finset_sum_le L hμ s hf

lemma wNorm_mul_le {μ : R2 → ℝ} (hμ : Continuous μ) {L Z : ℝ} {z f : R3 → ℂ} (hz : Continuous z)
    (hf : Continuous f) (hZ : 0 ≤ Z) (hb : ∀ x ∈ boxSetND b3 L, ‖z x‖ ≤ Z) :
    wNorm L μ (fun x => z x * f x) ≤ Z * wNorm L μ f := by
  have hE : Continuous fun x : R3 => Real.exp (2 * μ (yz2 x)) :=
    Real.continuous_exp.comp (continuous_const.mul (hμ.comp contDiff_yz2.continuous))
  have hi : ∀ {g : R3 → ℝ}, Continuous g → IntegrableOn g (boxSetND b3 L) volume := fun hg =>
    (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hg)).re
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hZ (wNorm_nonneg _)) |>.2
  rw [mul_pow, wNorm_sq, wNorm_sq, ← integral_const_mul]
  refine setIntegral_mono_on (hi (((hz.mul hf).norm.pow 2).mul hE))
    ((hi ((hf.norm.pow 2).mul hE)).const_mul _) (measurableSet_boxSetND b3 L) fun x hx => ?_
  rw [norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2) (by positivity)

/-! ## The mixed ray symbol -/

/-- `(1, 0, 0)`, the covector `dx₀`. -/
def delta0 (i : Fin 3) : ℂ := if i = 0 then 1 else 0

/-- The complex null covector `dx₀ - i e^{μ} (cos φ dx₁ + sin φ dx₂)` at a point of `R3` over which
the unit direction has angle `φ`. -/
noncomputable def complexCovec (μ : R2 → ℝ) (φ : ℝ) (x : R3) : Fin 3 → ℂ :=
  ![1, -(Complex.I * ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ)),
    -(Complex.I * ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * ((Real.sin φ : ℝ) : ℂ))]

/-- **The symbol of a perturbation `S` in direction `φ`:** `e^{-2μ} ∑ S_{il} ζ_i ζ_l` with
`ζ = complexCovec μ φ`. -/
noncomputable def raySymbol (μ : R2 → ℝ) (S : Fin 3 → Fin 3 → R3 → ℂ) (φ : ℝ) (x : R3) : ℂ :=
  (∑ i, ∑ l, S i l x * complexCovec μ φ x i * complexCovec μ φ x l) *
    ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ)

lemma raySymbol_eq_zero {μ : R2 → ℝ} {S : Fin 3 → Fin 3 → R3 → ℂ} {R : ℝ}
    (hSR : ∀ i l, ∀ x : R3, R < ‖x‖ → S i l x = 0) (φ : ℝ) (x : R3) (hx : R < ‖x‖) :
    raySymbol μ S φ x = 0 := by
  simp [raySymbol, hSR _ _ x hx]

lemma yz2_mk3_eta (x₀ : ℝ) (y : R2) : yz2 (mk3 x₀ (y 0) (y 1)) = y := by
  ext j
  fin_cases j <;> simp [yz2, mk2, mk3]

/-- Reordering of the double sum over components and pieces. -/
lemma sum_tensor_sum {n : ℕ} (S : Fin 3 → Fin 3 → ℂ) (z : Fin n → Fin 3 → ℂ) (a b : Fin n → ℂ) :
    ∑ i, ∑ l, S i l * (∑ j, z j i * a j) * (∑ k, z k l * b k) =
      ∑ j, ∑ k, (∑ i, ∑ l, S i l * z j i * z k l) * (a j * b k) := by
  have h : ∀ i l, S i l * (∑ j, z j i * a j) * (∑ k, z k l * b k) =
      ∑ j, ∑ k, S i l * z j i * z k l * (a j * b k) := fun i l => by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [h, Finset.sum_mul]
  calc ∑ i, ∑ l, ∑ j, ∑ k, S i l * z j i * z k l * (a j * b k)
      = ∑ i, ∑ j, ∑ l, ∑ k, S i l * z j i * z k l * (a j * b k) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, S i l * z j i * z k l * (a j * b k) := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ l, S i l * z j i * z k l * (a j * b k) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-! ## Beam pairs for a tensor weight -/

/-- **Gaussian beam pairs with gradients.** For the free operator `Δ_g` and a continuous matrix
field `S` vanishing outside `closedBall 0 R`, `2R < L`, there are amplitude families `b₁, b₂` with
bounded norm and Carleman residual `O(√τ)`, and bounded fields `G₁, G₂` with
`∇b₁ + τ b₁ dx₀ = τ G₁ + O(√τ)`, `∇b₂ - τ b₂ dx₀ = -τ G₂ + O(√τ)` in `L²(Q_L, e^{2μ})`, such that
`∫ ∑ S_{il} G₁ᵢ G₂ₗ` tends to `√π` times the attenuated ray integral of `raySymbol μ S`. The
trajectory may cross itself. -/
theorem exists_tensor_beam_pair {R L T : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ (5 : ℕ) μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hesc : HasUniformEscapeTime L T hM hK) (hnt : HasNonTrappingExit L hM hK)
    {S : Fin 3 → Fin 3 → R3 → ℂ} (hS : ∀ i l, Continuous (S i l))
    (hSR : ∀ i l, ∀ x : R3, R < ‖x‖ → S i l x = 0)
    (lam : ℝ) (p : R3) (hp0 : |p 0| ≤ L) (hp1 : |p 1| ≤ L) :
    ∃ (B C : ℝ) (b₁ b₂ : ℝ → R3 → ℂ) (G₁ G₂ : ℝ → Fin 3 → R3 → ℂ), 0 ≤ B ∧ 0 ≤ C ∧
      (∀ τ ≥ 1, ContDiff ℝ 2 (b₁ τ) ∧ ContDiff ℝ 2 (b₂ τ)) ∧
      (∀ τ ≥ 1, wNorm L μ (b₁ τ) ≤ B ∧ wNorm L μ (b₂ τ) ≤ B) ∧
      (∀ τ ≥ 1, wNorm (2 * L) μ (ctaCarlemanOp μ τ (b₁ τ)) ≤ C * √τ ∧
        wNorm (2 * L) μ (ctaCarlemanOp μ (-τ) (b₂ τ)) ≤ C * √τ) ∧
      (∀ τ ≥ 1, ∀ i, Continuous (G₁ τ i) ∧ Continuous (G₂ τ i) ∧ wNorm L μ (G₁ τ i) ≤ B ∧
        wNorm L μ (G₂ τ i) ≤ B) ∧
      (∀ τ ≥ 1, ∀ i, wNorm L μ (fun x => dirDeriv b3 i (b₁ τ) x + (τ : ℂ) * delta0 i * b₁ τ x -
          (τ : ℂ) * G₁ τ i x) ≤ C * √τ ∧
        wNorm L μ (fun x => dirDeriv b3 i (b₂ τ) x - (τ : ℂ) * delta0 i * b₂ τ x +
          (τ : ℂ) * G₂ τ i x) ≤ C * √τ) ∧
      Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L, ∑ i, ∑ l, S i l x * G₁ τ i x * G₂ τ l x)
        atTop (𝓝 (((√π : ℝ) : ℂ) * ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
          partialFourierX0 L (raySymbol μ S ((geodesicFlow2D hM hK t p) 2)) lam
            (xy2 (geodesicFlow2D hM hK t p)))) := by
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
  have hq₁ : Continuous (fun _ : R3 => (0 : ℂ)) := continuous_const
  have hq₁b : ∀ x ∈ boxSetND b3 (2 * L), ‖(fun _ : R3 => (0 : ℂ)) x‖ ≤ 0 := fun x _ => by simp
  -- the gluing hypotheses
  have hsum' : ∀ t ∈ Ioo u v, ∑ j, η j t = 1 := fun t ht => hsum t (Ioo_subset_Icc_self ht)
  have hwin' : ∀ x ∈ boxSetND b3 (2 * L), ∀ j, ∀ q ∈ pieceStrip ta tb δ j, Φ q = yz2 x →
      q.1 ∈ Ioo u v := fun x hx j q hq hqx =>
    hwin j q hq (by rw [hqx]; exact abs_le_of_mem_box hx)
  obtain ⟨B₁, C₁', hB₁, hC₁, h₁⟩ := gluedBeam_beam_bounds (lam := lam) hT hΦ1 hμc hL hab hδ hC
    hH hα₁ hη3 hχ hχs hηs hsub hc₀ hric hHb hβb hH2 hIm hKχ hχ1 hχd1 hχd2
    (fun t _ => gbAmp_transport hH.continuous lam t) hsum' hwin' hbreak hq₁ le_rfl hq₁b
  obtain ⟨B₂, C₂', hB₂, hC₂', h₂⟩ := star_gluedBeam_beam_bounds hT hΦ1 hμc hL hab hδ hC
    hH hα₀ hη3 hχ hχs hηs hsub hc₀ hric hHb hβb hH2 hIm hKχ hχ1 hχd1 hχd2
    (fun t _ => gbAmp_transport hH.continuous 0 t) hsum' hwin' hbreak hq₁ le_rfl hq₁b
  -- directions and complex covectors of the pieces
  have hη2 : ∀ j, ContDiff ℝ 2 (η j) := fun j => (hη3 j).of_le (by norm_num)
  have hα₁2 : ContDiff ℝ 2 α₁ := hα₁.of_le (by norm_num)
  have hα₀2 : ContDiff ℝ 2 α₀ := hα₀.of_le (by norm_num)
  have hA₁ : ∀ j, ContDiff ℝ 2 (gluedAmp (η j) α₁) := fun j => contDiff_gluedAmp (hη2 j) hα₁2
  have hA₀ : ∀ j, ContDiff ℝ 2 (gluedAmp (η j) α₀) := fun j => contDiff_gluedAmp (hη2 j) hα₀2
  have hA₁s : ∀ j t, t ∉ Icc (ta j) (tb j) → gluedAmp (η j) α₁ t = 0 := fun j t ht =>
    gluedAmp_eq_zero (hηs j) ht
  have hA₀s : ∀ j t, t ∉ Icc (ta j) (tb j) → gluedAmp (η j) α₀ t = 0 := fun j t ht =>
    gluedAmp_eq_zero (hηs j) ht
  choose d hdc hd using fun j => exists_continuous_direction (hT j) hΦ1.continuous
  set z : Fin n → Fin 3 → R3 → ℂ := fun j i x =>
    delta0 i + Complex.I * ((liftDir (d j) i x : ℝ) : ℂ) with hzdef
  have hzc : ∀ j i, Continuous (z j i) := fun j i => continuous_const.add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_liftDir (hdc j) i)))
  set c₁ : ℝ → Fin n → R3 → ℂ := fun τ j => cutBeam τ lam H χ (gluedAmp (η j) α₁) (Θ j) (V j)
    with hc₁def
  set c₂ : ℝ → Fin n → R3 → ℂ := fun τ j => cutBeam τ 0 H χ (gluedAmp (η j) α₀) (Θ j) (V j)
    with hc₂def
  have hc₁2 : ∀ τ j, ContDiff ℝ 2 (c₁ τ j) := fun τ j =>
    contDiff_cutBeam (hT j) hΦ1.continuous hH hχ (hA₁ j) hχs (hA₁s j)
  have hc₂2 : ∀ τ j, ContDiff ℝ 2 (c₂ τ j) := fun τ j =>
    contDiff_cutBeam (hT j) hΦ1.continuous hH hχ (hA₀ j) hχs (hA₀s j)
  have hc₂s : ∀ τ j, ContDiff ℝ 2 (fun x => star (c₂ τ j x)) := fun τ j =>
    Complex.conjCLE.contDiff.comp (hc₂2 τ j)
  -- `L²` bounds of the pieces
  choose Ma₁ hMa₁ using fun j => exists_bound_Icc (hA₁ j).continuous (ta j) (tb j)
  choose Ma₀ hMa₀ using fun j => exists_bound_Icc (hA₀ j).continuous (ta j) (tb j)
  choose N₁ hN₁0 hN₁ using fun j => cutBeam_L2_le (lam := lam) (hT j) hΦ1 hμc hL.le (hab j) hH
    (hA₁ j) hχ hχs (hA₁s j) hc₀ (fun t ht => hIm t (hsub j ht)) (hMa₁ j) hχ1
  choose N₂ hN₂0 hN₂ using fun j => cutBeam_L2_le (lam := 0) (hT j) hΦ1 hμc hL.le (hab j) hH
    (hA₀ j) hχ hχs (hA₀s j) hc₀ (fun t ht => hIm t (hsub j ht)) (hMa₀ j) hχ1
  choose Z hZ using fun j i => exists_bound_box hL (hzc j i).norm
  have hZ' : ∀ j i, ∀ x ∈ boxSetND b3 L, ‖z j i x‖ ≤ max (Z j i) 0 := fun j i x hx =>
    (le_abs_self _).trans ((hZ j i x hx).trans (le_max_left _ _))
  -- gradient bounds of the pieces
  choose D₁ hD₁0 hD₁ using fun j => cutBeam_gradient_L2_le (hT j) hΦ1 hμc hL.le (hab j) hH
    (hA₁ j) hχ hχs (hA₁s j) lam hc₀ (fun t ht => hIm t (hsub j ht)) hχ1 (hdc j) (hd j)
  choose D₂ hD₂0 hD₂ using fun j => cutBeam_gradient_L2_le (hT j) hΦ1 hμc hL.le (hab j) hH
    (hA₀ j) hχ hχs (hA₀s j) 0 hc₀ (fun t ht => hIm t (hsub j ht)) hχ1 (hdc j) (hd j)
  -- the weights
  set f : Fin n → Fin n → R3 → ℂ := fun j k x =>
    (∑ i, ∑ l, S i l x * z j i x * z k l x) * ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) with hfdef
  have hEn : Continuous fun x : R3 => ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (hμc.comp contDiff_yz2.continuous)).neg)
  have hfc : ∀ j k, Continuous (f j k) := fun j k =>
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
      ((hS i l).mul (hzc j i)).mul (hzc k l)).mul hEn
  have hfR : ∀ j k, ∀ x : R3, R < ‖x‖ → f j k x = 0 := fun j k x hx => by
    simp [hfdef, hSR _ _ x hx]
  set P₀ : ℝ → ℂ := fun t =>
    partialFourierX0 L (raySymbol μ S ((geodesicFlow2D hM hK (-t) p) 2)) lam (γ t) with hP₀def
  have hP₀ : ∀ j k t, t ∈ Icc (ta j) (tb j) → t ∈ Icc (ta k) (tb k) →
      partialFourierX0 L (f j k) lam (γ t) = P₀ t := by
    intro j k t hjt hkt
    have hzt : ∀ j, t ∈ Icc (ta j) (tb j) → ∀ x₀ i, z j i (mk3 x₀ (γ t 0) (γ t 1)) =
        complexCovec μ ((geodesicFlow2D hM hK (-t) p) 2) (mk3 x₀ (γ t 0) (γ t 1)) i := by
      intro j hj x₀ i
      obtain ⟨e0, e1⟩ := dT_inverse_on_curve hgeo (hT j) hδ.le hj
      have hy : yz2 (mk3 x₀ (γ t 0) (γ t 1)) = γ t := yz2_mk3_eta x₀ (γ t)
      have hm : γ t ∈ Φ '' (Icc (ta j) (tb j) ×ˢ Icc (-δ) δ) :=
        ⟨(t, 0), ⟨hj, by linarith, hδ.le⟩, tubeChart_zero t⟩
      have g0 := (hd j _ hm 0).trans e0
      have g1 := (hd j _ hm 1).trans e1
      have hθt : θ t = (geodesicFlow2D hM hK (-t) p) 2 + π := rfl
      rw [hθt, Real.cos_add_pi] at g0
      rw [hθt, Real.sin_add_pi] at g1
      fin_cases i
      · simp [hzdef, delta0, complexCovec]
      · change delta0 1 + Complex.I * ((liftDir (d j) (Fin.succ 0) _ : ℝ) : ℂ) = _
        rw [liftDir_succ, hy, g0]
        simp [delta0, complexCovec, hy, mul_assoc]
      · change delta0 2 + Complex.I * ((liftDir (d j) (Fin.succ 1) _ : ℝ) : ℂ) = _
        rw [liftDir_succ, hy, g1]
        simp [delta0, complexCovec, hy, mul_assoc]
    rw [hP₀def]
    unfold partialFourierX0
    refine intervalIntegral.integral_congr fun x₀ _ => ?_
    simp only [hfdef, raySymbol, hzt j hjt, hzt k hkt]
  -- the leading term
  have hlim := tendsto_gluedBeam_pair_weights hgeo hT hsub hη2 hηs hdisj hnear hfar hL hfc
    (fun j k y hy x₀ => eq_zero_of_not_mem_box (hfR j k) hRL hy x₀)
    lam hP₀ hH hα₁2 hα₀2 hχ hχs hχ1 hc₀ hIm
  have hval : (∫ t : ℝ, P₀ t *
        ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
          ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) =
      ((Real.sqrt π : ℝ) : ℂ) * ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
          partialFourierX0 L (raySymbol μ S ((geodesicFlow2D hM hK t p) 2)) lam
            (xy2 (geodesicFlow2D hM hK t p)) := by
    have hpt : ∀ t : ℝ, P₀ t *
          ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
            ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) = (Icc (-T) T).indicator (fun t =>
          ((Real.sqrt π : ℝ) : ℂ) * (((Real.exp (-lam * t) : ℝ) : ℂ) * P₀ t)) t := by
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
        have hQ : P₀ t = 0 := by
          rw [hP₀def]
          unfold partialFourierX0
          refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans
            (by simp)
          simp only
          rw [eq_zero_of_escape_neg hesc (raySymbol_eq_zero hSR _) hRL hp0 hp1 ht x₀, mul_zero]
        rw [hQ]; ring
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Icc, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    congr 1
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (fun t => ((Real.exp (lam * t) : ℝ) : ℂ) *
        partialFourierX0 L (raySymbol μ S ((geodesicFlow2D hM hK t p) 2)) lam
          (xy2 (geodesicFlow2D hM hK t p)))
    rw [neg_neg] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hP₀def, hγdef, mul_neg, neg_mul]
  set BG : ℝ := ∑ i : Fin 3, ∑ j, max (Z j i) 0 * (N₁ j + N₂ j) with hBG
  set CG : ℝ := ∑ j, (D₁ j + D₂ j) with hCG
  have hBGi : ∀ i, ∑ j, max (Z j i) 0 * (N₁ j + N₂ j) ≤ BG := fun i =>
    Finset.single_le_sum (f := fun i => ∑ j, max (Z j i) 0 * (N₁ j + N₂ j))
      (fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (le_max_right _ _) (add_nonneg (hN₁0 j) (hN₂0 j))) (Finset.mem_univ i)
  have hBG0 : 0 ≤ BG := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (le_max_right _ _) (add_nonneg (hN₁0 j) (hN₂0 j))
  have hCG0 : 0 ≤ CG := Finset.sum_nonneg fun j _ => add_nonneg (hD₁0 j) (hD₂0 j)
  refine ⟨max (max B₁ B₂) BG, max (max C₁' C₂') CG, fun τ => gluedBeam τ lam H χ η α₁ Θ V,
    fun τ x => star (gluedBeam τ 0 H χ η α₀ Θ V x), fun τ i x => ∑ j, z j i x * c₁ τ j x,
    fun τ i x => ∑ j, z j i x * star (c₂ τ j x),
    le_max_of_le_left (le_max_of_le_left hB₁), le_max_of_le_left (le_max_of_le_left hC₁),
    fun τ hτ => ⟨(h₁ τ hτ).1, (h₂ τ hτ).1⟩,
    fun τ hτ => ⟨(h₁ τ hτ).2.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      (h₂ τ hτ).2.1.trans ((le_max_right _ _).trans (le_max_left _ _))⟩,
    fun τ hτ => ⟨?_, ?_⟩, fun τ hτ i => ⟨?_, ?_, ?_, ?_⟩, fun τ hτ i => ⟨?_, ?_⟩, ?_⟩
  · have h := (h₁ τ hτ).2.2
    simp only [zero_mul, sub_zero] at h
    exact h.trans (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
  · have h := (h₂ τ hτ).2.2
    simp only [zero_mul, sub_zero] at h
    exact h.trans (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _))
  · exact continuous_finsetSum _ fun j _ => (hzc j i).mul (hc₁2 τ j).continuous
  · exact continuous_finsetSum _ fun j _ => (hzc j i).mul (hc₂s τ j).continuous
  · refine (wNorm_sum_le hμc _ fun j => (hzc j i).mul (hc₁2 τ j).continuous).trans
      ((Finset.sum_le_sum fun j _ => ?_).trans ((hBGi i).trans (le_max_right _ _)))
    refine (wNorm_mul_le hμc (hzc j i) (hc₁2 τ j).continuous (le_max_right _ _) (hZ' j i)).trans ?_
    exact mul_le_mul_of_nonneg_left ((hN₁ j τ hτ).trans (le_add_of_nonneg_right (hN₂0 j)))
      (le_max_right _ _)
  · refine (wNorm_sum_le hμc _ fun j => (hzc j i).mul (hc₂s τ j).continuous).trans
      ((Finset.sum_le_sum fun j _ => ?_).trans ((hBGi i).trans (le_max_right _ _)))
    refine (wNorm_mul_le hμc (hzc j i) (hc₂s τ j).continuous (le_max_right _ _) (hZ' j i)).trans ?_
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      ((hN₂ j τ hτ).trans (le_add_of_nonneg_left (hN₁0 j)))) (le_max_right _ _)
    simp only [wNorm, norm_star, hc₂def]
  · have e : (fun x => dirDeriv b3 i (gluedBeam τ lam H χ η α₁ Θ V) x +
        (τ : ℂ) * delta0 i * gluedBeam τ lam H χ η α₁ Θ V x -
        (τ : ℂ) * ∑ j, z j i x * c₁ τ j x) = fun x => ∑ j, (dirDeriv b3 i (c₁ τ j) x -
          Complex.I * (τ : ℂ) * ((liftDir (d j) i x : ℝ) : ℂ) * c₁ τ j x) := by
      funext x
      have h := dirDeriv_finset_sum Finset.univ (w := c₁ τ)
        (fun j => (hc₁2 τ j).differentiable (by norm_num)) i
      have h' : dirDeriv b3 i (gluedBeam τ lam H χ η α₁ Θ V) x =
          ∑ j, dirDeriv b3 i (c₁ τ j) x := by
        exact congrFun h x
      rw [h']
      simp only [gluedBeam, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hzdef, hc₁def]
      ring
    rw [e]
    refine (wNorm_sum_le hμc _ fun j => ((continuous_dirDeriv b3 i (hc₁2 τ j)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_liftDir (hdc j) i))).mul (hc₁2 τ j).continuous))).trans ?_
    refine (Finset.sum_le_sum fun j _ => (hD₁ j τ hτ i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hD₂0 j)) (Real.sqrt_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    gcongr
    exact le_max_right _ _
  · have e : (fun x => dirDeriv b3 i (fun x => star (gluedBeam τ 0 H χ η α₀ Θ V x)) x -
        (τ : ℂ) * delta0 i * star (gluedBeam τ 0 H χ η α₀ Θ V x) +
        (τ : ℂ) * ∑ j, z j i x * star (c₂ τ j x)) = fun x => ∑ j,
          (dirDeriv b3 i (fun y => star (c₂ τ j y)) x +
          Complex.I * (τ : ℂ) * ((liftDir (d j) i x : ℝ) : ℂ) * star (c₂ τ j x)) := by
      funext x
      have h := dirDeriv_finset_sum Finset.univ (w := fun j y => star (c₂ τ j y))
        (fun j => (hc₂s τ j).differentiable (by norm_num)) i
      have hs : (fun x => star (gluedBeam τ 0 H χ η α₀ Θ V x)) = fun x => ∑ j, star (c₂ τ j x) := by
        funext x; simp only [gluedBeam, star_sum, hc₂def]
      have h' : dirDeriv b3 i (fun x => star (gluedBeam τ 0 H χ η α₀ Θ V x)) x =
          ∑ j, dirDeriv b3 i (fun y => star (c₂ τ j y)) x := by
        rw [hs]
        exact congrFun h x
      rw [h', congrFun hs x]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hzdef]
      ring
    rw [e]
    refine (wNorm_sum_le hμc _ fun j => ((continuous_dirDeriv b3 i (hc₂s τ j)).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_liftDir (hdc j) i))).mul (hc₂s τ j).continuous))).trans ?_
    refine (Finset.sum_le_sum fun j _ => (le_of_eq ?_).trans ((hD₂ j τ hτ i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hD₁0 j)) (Real.sqrt_nonneg _)))).trans ?_
    · unfold wNorm
      refine congrArg Real.sqrt (integral_congr_ae (Eventually.of_forall fun x => ?_))
      have h := star_cutBeam_gradient_sub (hT j) hΦ1.continuous hH (hA₀ j) hχ hχs
        (hA₀s j) 0 τ (d j) i x
      exact congrArg (fun r : ℝ => r ^ 2 * Real.exp (2 * μ (yz2 x))) h
    rw [← Finset.sum_mul]
    gcongr
    exact le_max_right _ _
  rw [← hval]
  refine hlim.congr fun τ => ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hE1 : ((Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) =
      1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  beta_reduce
  rw [sum_tensor_sum (fun i l => S i l x) (fun j i => z j i x) (fun j => c₁ τ j x)
    (fun j => star (c₂ τ j x)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hfdef]
  linear_combination ((∑ i, ∑ l, S i l x * z j i x * z k l x) * c₁ τ j x * star (c₂ τ k x)) * hE1

end MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D
