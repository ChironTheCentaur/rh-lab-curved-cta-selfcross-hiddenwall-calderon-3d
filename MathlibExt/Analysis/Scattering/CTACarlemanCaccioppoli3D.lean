/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D

/-!
# Gradient bound for the conjugated operator `P_τ` (`AH103`, second half, part 2)

For `P_τ ρ = Δ_g ρ + τ² ρ + 2τ ∂₀ρ`, the operator `e^{-τx₀} Δ_g e^{τx₀}` on
`g = dx₀² + e^{2μ}|dx'|²`, a cutoff `χ` supported in `closedBall 0 R`, `2R < L`, and `|τ| ≥ 1`:

`‖χ ∂_j ρ‖ ≤ C (|τ| ‖ρ‖ + ‖P_τ ρ‖)` in `L²(Q_L, e^{2μ})`, with `C` independent of `τ` and `ρ`.

With `‖ρ‖ = O(τ^{-1/2})` and `‖P_τ ρ‖ = O(τ^{1/2})` this gives `‖χ ∇ρ‖ = O(τ^{1/2})`, one power of
`τ^{1/2}` below the size `τ` of the gradient of a Gaussian beam.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D

open MeasureTheory Metric Real Set Topology Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D (dirDeriv_star')
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
open MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D
open MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D
open MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D

/-- `2uv ≤ u²/4 + 4v²`. -/
private lemma young4 (u v : ℝ) : 2 * u * v ≤ u ^ 2 / 4 + 4 * v ^ 2 := by
  nlinarith [sq_nonneg (u / 2 - 2 * v)]

/-- The scalar inequality behind the absorption step. -/
private lemma absorb {c a p g₀ g₁ g₂ k T E m : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hT : 1 ≤ T) (hm : 0 < m) (hE : m ≤ E) :
    c ^ 2 * a * (E * (p + T ^ 2 * a + 2 * T * g₀)) + 2 * c * a * (E * (k * g₀) + k * g₁ + k * g₂) ≤
      1 / 2 * (c ^ 2 * (E * g₀ ^ 2 + g₁ ^ 2 + g₂ ^ 2)) +
        (6 + 4 * k ^ 2 + 8 * k ^ 2 / m) * (E * (T ^ 2 * a ^ 2 + p ^ 2)) := by
  have hE0 : 0 < E := hm.trans_le hE
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have haT : a ^ 2 ≤ T ^ 2 * a ^ 2 := le_mul_of_one_le_left (sq_nonneg a) hT2
  have h1 : c ^ 2 * a * (E * p) ≤ E * (T ^ 2 * a ^ 2 + p ^ 2) := by
    have : c ^ 2 * (a * p) ≤ 1 * (a * p) := mul_le_mul_of_nonneg_right hc2 (mul_nonneg ha hp)
    have h' : a * p ≤ T ^ 2 * a ^ 2 + p ^ 2 := by nlinarith [sq_nonneg (a - p), sq_nonneg p]
    calc c ^ 2 * a * (E * p) = E * (c ^ 2 * (a * p)) := by ring
      _ ≤ E * (T ^ 2 * a ^ 2 + p ^ 2) := by gcongr; linarith
  have h2 : c ^ 2 * a * (E * (T ^ 2 * a)) ≤ E * (T ^ 2 * a ^ 2) := by
    calc c ^ 2 * a * (E * (T ^ 2 * a)) = c ^ 2 * (E * (T ^ 2 * a ^ 2)) := by ring
      _ ≤ 1 * (E * (T ^ 2 * a ^ 2)) := by gcongr
      _ = _ := one_mul _
  have h3 : c ^ 2 * a * (E * (2 * T * g₀)) ≤
      c ^ 2 * (E * g₀ ^ 2) / 4 + 4 * (E * (T ^ 2 * a ^ 2)) := by
    have := young4 g₀ (T * a)
    calc c ^ 2 * a * (E * (2 * T * g₀)) = c ^ 2 * (E * (2 * g₀ * (T * a))) := by ring
      _ ≤ c ^ 2 * (E * (g₀ ^ 2 / 4 + 4 * (T * a) ^ 2)) := by gcongr
      _ = c ^ 2 * (E * g₀ ^ 2) / 4 + c ^ 2 * (4 * (E * (T ^ 2 * a ^ 2))) := by ring
      _ ≤ c ^ 2 * (E * g₀ ^ 2) / 4 + 1 * (4 * (E * (T ^ 2 * a ^ 2))) := by gcongr
      _ = _ := by ring
  have h4 : ∀ g : ℝ, 2 * c * a * (k * g) ≤ c ^ 2 * g ^ 2 / 4 + 4 * k ^ 2 * a ^ 2 := fun g => by
    have := young4 (c * g) (k * a)
    nlinarith
  have h5 : 2 * c * a * (E * (k * g₀)) ≤ c ^ 2 * (E * g₀ ^ 2) / 4 +
      4 * k ^ 2 * (E * (T ^ 2 * a ^ 2)) := by
    calc 2 * c * a * (E * (k * g₀)) = E * (2 * c * a * (k * g₀)) := by ring
      _ ≤ E * (c ^ 2 * g₀ ^ 2 / 4 + 4 * k ^ 2 * a ^ 2) := by gcongr; exact h4 g₀
      _ ≤ E * (c ^ 2 * g₀ ^ 2 / 4 + 4 * k ^ 2 * (T ^ 2 * a ^ 2)) := by gcongr
      _ = _ := by ring
  have h6 : 4 * k ^ 2 * a ^ 2 ≤ 4 * k ^ 2 / m * (E * (T ^ 2 * a ^ 2)) := by
    have : a ^ 2 ≤ E / m * (T ^ 2 * a ^ 2) := by
      have h1E : 1 ≤ E / m := (one_le_div hm).mpr hE
      exact haT.trans (le_mul_of_one_le_left (by positivity) h1E)
    calc 4 * k ^ 2 * a ^ 2 ≤ 4 * k ^ 2 * (E / m * (T ^ 2 * a ^ 2)) := by gcongr
      _ = _ := by ring
  have h7 := h4 g₁
  have h8 := h4 g₂
  have hx : 0 ≤ E * p ^ 2 := by positivity
  have hy : 0 ≤ (4 * k ^ 2 + 8 * k ^ 2 / m) * (E * p ^ 2) := by positivity
  have hg1 : 0 ≤ c ^ 2 * g₁ ^ 2 := by positivity
  have hg2 : 0 ≤ c ^ 2 * g₂ ^ 2 := by positivity
  have e : 8 * k ^ 2 / m = 2 * (4 * k ^ 2 / m) := by ring
  rw [e] at hy ⊢
  nlinarith

variable {μ : R2 → ℝ} {R L : ℝ}

lemma wNorm_sq {f : R3 → ℂ} :
    wNorm L μ f ^ 2 = ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
  Real.sq_sqrt (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => by positivity)

lemma wNorm_nonneg (f : R3 → ℂ) : 0 ≤ wNorm L μ f := Real.sqrt_nonneg _

private lemma integrableOn_box_real {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) volume := by
  have h := (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hf)).re
  exact h

/-- **Conjugated Caccioppoli estimate.** -/
theorem wNorm_cutoff_dirDeriv_le (hL : 0 < L) (hRL : 2 * R < L) (hμ : ContDiff ℝ 2 μ)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ 2 χ) (hs : tsupport χ ⊆ closedBall (0 : R3) R)
    (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ), 1 ≤ |τ| → ∀ ρ : R3 → ℂ, ContDiff ℝ 2 ρ → ∀ j : Fin 3,
      wNorm L μ (fun x => toC χ x * dirDeriv b3 j ρ x) ≤
        C * (|τ| * wNorm L μ ρ + wNorm L μ (ctaCarlemanOp μ τ ρ)) := by
  set Q : Set R3 := boxSetND b3 L with hQ
  have hQm : MeasurableSet Q := measurableSet_boxSetND b3 L
  set E : R3 → ℝ := fun x => Real.exp (2 * μ (yz2 x)) with hEdef
  have hEc : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous))
  have hEpos : ∀ x, 0 < E x := fun x => Real.exp_pos _
  have hKc : IsCompact (closedBall (0 : R3) (22 * L / 25)) := isCompact_closedBall _ _
  have hQK : Q ⊆ closedBall (0 : R3) (22 * L / 25) := boxSetND_subset_closedBall hL
  have hne : (closedBall (0 : R3) (22 * L / 25)).Nonempty :=
    ⟨0, mem_closedBall_self (by positivity)⟩
  obtain ⟨xm, -, hxm⟩ := hKc.exists_isMinOn hne hEc.continuousOn
  obtain ⟨X, hX⟩ := hKc.exists_bound_of_continuousOn hEc.continuousOn
  set m := E xm
  have hm : 0 < m := hEpos _
  have hmE : ∀ x ∈ Q, m ≤ E x := fun x hx => hxm (hQK hx)
  have hEX : ∀ x ∈ Q, E x ≤ X := fun x hx => (le_abs_self _).trans (hX x (hQK hx))
  have hF : ContDiff ℝ 2 (toC χ) := contDiff_toC hχ
  have hFc : HasCompactSupport (toC χ) := HasCompactSupport.intro
    (isCompact_closedBall (0 : R3) R) fun x hx => toC_eq_zero hs hx
  have hdFb : ∀ j, ∃ k, ∀ x, ‖dirDeriv b3 j (toC χ) x‖ ≤ k := fun j => by
    refine (continuous_dirDeriv b3 j hF).bounded_above_of_compact_support ?_
    exact (hFc.fderiv (𝕜 := ℝ)).comp_left (g := fun l : R3 →L[ℝ] ℂ => l (b3 j)) (by simp)
  choose k' hk' using hdFb
  set k := max (k' 0) (max (k' 1) (k' 2))
  have hk : ∀ x j, ‖dirDeriv b3 j (toC χ) x‖ ≤ k := fun x j => by
    fin_cases j
    · exact (hk' 0 x).trans (le_max_left _ _)
    · exact (hk' 1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hk' 2 x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hX0 : 0 ≤ X := by
    obtain ⟨z, hz⟩ := hne
    exact (norm_nonneg _).trans (hX z hz)
  set N := 6 + 4 * k ^ 2 + 8 * k ^ 2 / m
  have hN : 0 ≤ N := by positivity
  refine ⟨√((1 + X) * (2 * N)), Real.sqrt_nonneg _, fun τ hτ ρ hρ j => ?_⟩
  set P := ctaCarlemanOp μ τ ρ with hPdef
  have hPc : Continuous P := continuous_ctaCarlemanOp hμ.continuous τ hρ
  have hdc : ∀ i, Continuous (dirDeriv b3 i ρ) := fun i => continuous_dirDeriv b3 i hρ
  set M : AnisoMat 3 := anisoRealToC (ctaUnit μ) with hMdef
  have hM : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => M x i j) :=
    contDiff_anisoRealToC (contDiff_ctaAnisoMatR_unit hμ)
  set w : R3 → ℂ := (toC χ * toC χ) * fun y => star (ρ y) with hwdef
  have hρs : ContDiff ℝ 2 (fun y => star (ρ y)) := Complex.conjCLE.contDiff.comp hρ
  have hw : ContDiff ℝ 2 w := (hF.mul hF).mul hρs
  have hdw : ∀ i x, dirDeriv b3 i w x =
      2 * toC χ x * dirDeriv b3 i (toC χ) x * star (ρ x) +
        toC χ x ^ 2 * star (dirDeriv b3 i ρ x) := fun i x => by
    have dF := hF.differentiable (by norm_num) x
    rw [hwdef, dirDeriv_mul_of_diff i (dF.mul dF) (hρs.differentiable (by norm_num) x),
      dirDeriv_mul_of_diff i dF dF, dirDeriv_star' (hρ.differentiable (by norm_num) x)]
    simp only [Pi.mul_apply]
    ring
  have hdiv : ∀ x, divAnisoOpND b3 M ρ x = (E x : ℂ) * ctaLaplacian μ ρ x := fun x =>
    divAnisoOpND_cta_unit_eq (hμ.of_le (by norm_num)) hρ x
  have hgreen := box_aniso_greens_first_identity_ND b3 hL hM hw hρ
  rw [flux_eq_zero_of_left hL fun x hx => by
    have : toC χ x = 0 := (toC_eventually_zero hRL hs hx).self_of_nhds
    simp [hwdef, this]] at hgreen
  set g : R3 → ℝ := fun x => χ x ^ 2 * (E x * ‖dirDeriv b3 0 ρ x‖ ^ 2 +
    ‖dirDeriv b3 1 ρ x‖ ^ 2 + ‖dirDeriv b3 2 ρ x‖ ^ 2) with hgdef
  have hgc : Continuous g := (hχ.continuous.pow 2).mul
    (((hEc.mul ((hdc 0).norm.pow 2)).add ((hdc 1).norm.pow 2)).add ((hdc 2).norm.pow 2))
  set h : R3 → ℂ := fun x => toC χ x ^ 2 * star (ρ x) * ((E x : ℂ) *
      (P x - (τ : ℂ) ^ 2 * ρ x - 2 * (τ : ℂ) * dirDeriv b3 0 ρ x)) +
    2 * toC χ x * star (ρ x) * ((E x : ℂ) * (dirDeriv b3 0 (toC χ) x * dirDeriv b3 0 ρ x) +
      dirDeriv b3 1 (toC χ) x * dirDeriv b3 1 ρ x +
      dirDeriv b3 2 (toC χ) x * dirDeriv b3 2 ρ x) with hhdef
  have hEcC : Continuous (fun x => (E x : ℂ)) := Complex.continuous_ofReal.comp hEc
  have hFco := hF.continuous
  have hρc := hρ.continuous
  have hρsc := hρs.continuous
  have hdFc : ∀ i, Continuous (dirDeriv b3 i (toC χ)) := fun i => continuous_dirDeriv b3 i hF
  have hhc : Continuous h := by
    have a0 := hdc 0
    have a1 := hdc 1
    have a2 := hdc 2
    have b0 := hdFc 0
    have b1 := hdFc 1
    have b2 := hdFc 2
    exact (((hFco.pow 2).mul hρsc).mul (hEcC.mul ((hPc.sub (continuous_const.mul hρc)).sub
      (continuous_const.mul a0)))).add (((continuous_const.mul hFco).mul hρsc).mul
        (((hEcC.mul (b0.mul a0)).add (b1.mul a1)).add (b2.mul a2)))
  have hsplit : ∀ x, w x * divAnisoOpND b3 M ρ x + ∑ i : Fin 3, ∑ j : Fin 3,
      M x i j * dirDeriv b3 i w x * dirDeriv b3 j ρ x = ((g x : ℝ) : ℂ) + h x := fun x => by
    have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
    have hP : (E x : ℂ) * ctaLaplacian μ ρ x =
        (E x : ℂ) * (P x - (τ : ℂ) ^ 2 * ρ x - 2 * (τ : ℂ) * dirDeriv b3 0 ρ x) := by
      rw [hPdef, ctaCarlemanOp]; push_cast; ring
    have hg : ((g x : ℝ) : ℂ) = toC χ x ^ 2 * ((E x : ℂ) *
        (star (dirDeriv b3 0 ρ x) * dirDeriv b3 0 ρ x) +
        star (dirDeriv b3 1 ρ x) * dirDeriv b3 1 ρ x +
        star (dirDeriv b3 2 ρ x) * dirDeriv b3 2 ρ x) := by
      rw [← hn, ← hn, ← hn, hgdef]; push_cast; rfl
    rw [hdiv, hP, hg, hhdef]
    simp only [hdw, Fin.sum_univ_three, hMdef, anisoRealToC, ctaUnit, ctaAnisoMatR,
      Matrix.of_apply]
    simp [hwdef, hEdef]
    ring
  have hzero : (∫ x in Q, ((g x : ℝ) : ℂ)) = -∫ x in Q, h x := by
    have ig : IntegrableOn (fun x => ((g x : ℝ) : ℂ)) Q :=
      integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hgc)
    rw [eq_neg_iff_add_eq_zero, ← integral_add ig
      (integrableOn_boxSetND_of_continuous b3 L hhc), ← hgreen]
    exact integral_congr_ae (Eventually.of_forall fun x => (hsplit x).symm)
  -- the pointwise bound on `h`
  have hχn : ∀ x, ‖toC χ x‖ = χ x := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
  have hEn : ∀ x, ‖(E x : ℂ)‖ = E x := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hEpos x)]
  have hhb : ∀ x ∈ Q, ‖h x‖ ≤ 1 / 2 * g x +
      N * (|τ| ^ 2 * (‖ρ x‖ ^ 2 * E x) + ‖P x‖ ^ 2 * E x) := fun x hx => by
    have ha := absorb (g₀ := ‖dirDeriv b3 0 ρ x‖) (g₁ := ‖dirDeriv b3 1 ρ x‖)
      (g₂ := ‖dirDeriv b3 2 ρ x‖) (k := k) (h0 x) (h1 x) (norm_nonneg (ρ x)) (norm_nonneg (P x))
      hτ hm (hmE x hx)
    refine le_trans ?_ (ha.trans (le_of_eq (by ring)))
    have hτn : ‖(τ : ℂ)‖ = |τ| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hEx := (hEpos x).le
    have hχx := h0 x
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_pow, hχn, norm_star, norm_mul, hEn]
      gcongr
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_))
        ?_)
      · rw [norm_mul, norm_pow, hτn]
      · rw [norm_mul, norm_mul, hτn, Complex.norm_two]
    · rw [norm_mul, norm_mul, norm_mul, hχn, norm_star, Complex.norm_two]
      gcongr
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul, norm_mul, hEn]
        gcongr; exact hk x 0
      · rw [norm_mul]; gcongr; exact hk x 1
      · rw [norm_mul]; gcongr; exact hk x 2
  have hg0 : ∀ x, 0 ≤ g x := fun x => by have := hEpos x; positivity
  have iρ : IntegrableOn (fun x => ‖ρ x‖ ^ 2 * E x) Q :=
    integrableOn_box_real ((hρc.norm.pow 2).mul hEc)
  have iP : IntegrableOn (fun x => ‖P x‖ ^ 2 * E x) Q :=
    integrableOn_box_real ((hPc.norm.pow 2).mul hEc)
  have ig : IntegrableOn g Q := integrableOn_box_real hgc
  have iB : IntegrableOn (fun x => |τ| ^ 2 * (‖ρ x‖ ^ 2 * E x) + ‖P x‖ ^ 2 * E x) Q :=
    Integrable.add (iρ.const_mul _) iP
  have iS : IntegrableOn (fun x => 1 / 2 * g x +
      N * (|τ| ^ 2 * (‖ρ x‖ ^ 2 * E x) + ‖P x‖ ^ 2 * E x)) Q :=
    Integrable.add (ig.const_mul _) (iB.const_mul _)
  have hgI : ∫ x in Q, g x ≤ 1 / 2 * (∫ x in Q, g x) +
      N * (|τ| ^ 2 * wNorm L μ ρ ^ 2 + wNorm L μ P ^ 2) := by
    calc ∫ x in Q, g x = ‖∫ x in Q, ((g x : ℝ) : ℂ)‖ := by
          rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (setIntegral_nonneg hQm fun x _ => hg0 x)]
      _ ≤ ∫ x in Q, ‖h x‖ := by rw [hzero, norm_neg]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in Q, (1 / 2 * g x +
            N * (|τ| ^ 2 * (‖ρ x‖ ^ 2 * E x) + ‖P x‖ ^ 2 * E x)) :=
          setIntegral_mono_on (integrableOn_box_real hhc.norm) iS hQm hhb
      _ = _ := by
          rw [integral_add (ig.const_mul _) (iB.const_mul _),
            integral_const_mul, integral_const_mul, integral_add (iρ.const_mul _) iP,
            integral_const_mul, wNorm_sq, wNorm_sq]
  have hgI' : ∫ x in Q, g x ≤ 2 * N * (|τ| ^ 2 * wNorm L μ ρ ^ 2 + wNorm L μ P ^ 2) := by linarith
  have hfin : wNorm L μ (fun x => toC χ x * dirDeriv b3 j ρ x) ^ 2 ≤ (1 + X) * ∫ x in Q, g x := by
    rw [wNorm_sq, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_box_real
      (((hFco.mul (hdc j)).norm.pow 2).mul hEc)) (ig.const_mul _) hQm fun x hx => ?_
    have hEx := hEpos x
    have hE1 := hEX x hx
    have hc2 : 0 ≤ χ x ^ 2 := sq_nonneg _
    rw [norm_mul, hχn, mul_pow]
    change χ x ^ 2 * ‖dirDeriv b3 j ρ x‖ ^ 2 * E x ≤ (1 + X) * g x
    have key : ‖dirDeriv b3 j ρ x‖ ^ 2 * E x ≤ (1 + X) * (E x * ‖dirDeriv b3 0 ρ x‖ ^ 2 +
        ‖dirDeriv b3 1 ρ x‖ ^ 2 + ‖dirDeriv b3 2 ρ x‖ ^ 2) := by
      have s0 := sq_nonneg ‖dirDeriv b3 0 ρ x‖
      have s1 := sq_nonneg ‖dirDeriv b3 1 ρ x‖
      have s2 := sq_nonneg ‖dirDeriv b3 2 ρ x‖
      have r0 : 0 ≤ X * (E x * ‖dirDeriv b3 0 ρ x‖ ^ 2) := by positivity
      have r0' : 0 ≤ E x * ‖dirDeriv b3 0 ρ x‖ ^ 2 := by positivity
      have r1 := mul_le_mul_of_nonneg_left hE1 s1
      have r2 := mul_le_mul_of_nonneg_left hE1 s2
      have r1' := mul_nonneg hX0 s1
      have r2' := mul_nonneg hX0 s2
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith
    calc _ = χ x ^ 2 * (‖dirDeriv b3 j ρ x‖ ^ 2 * E x) := by ring
      _ ≤ χ x ^ 2 * _ := mul_le_mul_of_nonneg_left key hc2
      _ = _ := by rw [hgdef]; ring
  have hnn : 0 ≤ |τ| * wNorm L μ ρ + wNorm L μ P :=
    add_nonneg (mul_nonneg (abs_nonneg _) (wNorm_nonneg _)) (wNorm_nonneg _)
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) hnn) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hcross : |τ| ^ 2 * wNorm L μ ρ ^ 2 + wNorm L μ P ^ 2 ≤
      (|τ| * wNorm L μ ρ + wNorm L μ P) ^ 2 := by
    have := mul_nonneg (mul_nonneg (abs_nonneg τ) (wNorm_nonneg (L := L) (μ := μ) ρ))
      (wNorm_nonneg (L := L) (μ := μ) P)
    nlinarith
  calc _ ≤ (1 + X) * ∫ x in Q, g x := hfin
    _ ≤ (1 + X) * (2 * N * (|τ| * wNorm L μ ρ + wNorm L μ P) ^ 2) := by
        gcongr
        exact hgI'.trans (by gcongr)
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D
