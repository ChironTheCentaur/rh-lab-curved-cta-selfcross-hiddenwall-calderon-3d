/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D

/-!
# Gaussian beam pairs for the free operator and a general weight (`AH103`, part 2)

`exists_beam_pair_of_nonTrapping` is the beam construction of `CTAGaussianBeamSelfCross3D` with
zero potentials and an arbitrary continuous weight in the pairing. It serves linearized problems,
where the weight is not a difference of two conformal potentials.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.LinearizedCTABeamPairs3D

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

/-- **Gaussian beam pairs for a general weight.** For the free operator `Δ_g` (zero potential) and
every continuous `F` vanishing outside `closedBall 0 R`, `2R < L`, there are amplitude families with
bounded weighted norm and Carleman residual `O(√τ)`, such that `∫_{Q_L} F b₁ b₂ e^{2μ}` tends to
`√π κ` times the attenuated geodesic X-ray integral of the `x₀`-Fourier transform of `F`. The proof
is that of `hasCTABeamPairs_of_nonTrapping` with zero potentials and `F` in place of `q₁ - q₂`. -/
theorem exists_beam_pair_of_nonTrapping {R L T : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ (5 : ℕ) μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hesc : HasUniformEscapeTime L T hM hK) (hnt : HasNonTrappingExit L hM hK)
    {F₀ : R3 → ℂ} (hF₀ : Continuous F₀) (hfR : ∀ x : R3, R < ‖x‖ → F₀ x = 0)
    (lam : ℝ) (p : R3) (hp0 : |p 0| ≤ L) (hp1 : |p 1| ≤ L) :
    ∃ (B C : ℝ) (b₁ b₂ : ℝ → R3 → ℂ), 0 ≤ B ∧ 0 ≤ C ∧
      (∀ τ ≥ 1, ContDiff ℝ 2 (b₁ τ) ∧ ContDiff ℝ 2 (b₂ τ)) ∧
      (∀ τ ≥ 1, wNorm L μ (b₁ τ) ≤ B ∧ wNorm L μ (b₂ τ) ≤ B) ∧
      (∀ τ ≥ 1, wNorm (2 * L) μ (ctaCarlemanOp μ τ (b₁ τ)) ≤ C * √τ ∧
        wNorm (2 * L) μ (ctaCarlemanOp μ (-τ) (b₂ τ)) ≤ C * √τ) ∧
      Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
          F₀ x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
        atTop (𝓝 (((√π : ℝ) : ℂ) * ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
          partialFourierX0 L F₀ lam (xy2 (geodesicFlow2D hM hK t p)))) := by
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
  -- the leading term
  have hlim := tendsto_gluedBeam_pair_integral hgeo hT hsub (fun j => (hη3 j).of_le (by norm_num))
    hηs hdisj hnear hfar hL hF₀ (fun y hy x₀ => eq_zero_of_not_mem_box hfR hRL hy x₀)
    lam hH (hα₁.of_le (by norm_num)) (hα₀.of_le (by norm_num)) hχ hχs hχ1 hc₀ hIm
  have hval : (∫ t : ℝ, partialFourierX0 L
      F₀ lam (γ t) *
        ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
          ((Real.sqrt (π / (H t).im) : ℝ) : ℂ)) =
      ((Real.sqrt π : ℝ) : ℂ) * ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
          partialFourierX0 L F₀ lam (xy2 (geodesicFlow2D hM hK t p)) := by
    have hpt : ∀ t : ℝ, partialFourierX0 L
        F₀ lam (γ t) *
          ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
            ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) = (Icc (-T) T).indicator (fun t =>
          ((Real.sqrt π : ℝ) : ℂ) * (((Real.exp (-lam * t) : ℝ) : ℂ) * partialFourierX0 L
            F₀ lam (γ t))) t := by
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
        have hQ : partialFourierX0 L F₀ lam
            (γ t) = 0 := by
          unfold partialFourierX0
          refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans
            (by simp)
          simp only
          rw [eq_zero_of_escape_neg hesc hfR hRL hp0 hp1 ht x₀, mul_zero]
        rw [hQ]; ring
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Icc, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    congr 1
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (fun t => ((Real.exp (lam * t) : ℝ) : ℂ) *
        partialFourierX0 L F₀ lam
          (xy2 (geodesicFlow2D hM hK t p)))
    rw [neg_neg] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hγdef, mul_neg, neg_mul]
  refine ⟨max B₁ B₂, max C₁' C₂', fun τ => gluedBeam τ lam H χ η α₁ Θ V,
    fun τ x => star (gluedBeam τ 0 H χ η α₀ Θ V x), le_max_of_le_left hB₁,
    le_max_of_le_left hC₁, fun τ hτ => ⟨(h₁ τ hτ).1, (h₂ τ hτ).1⟩,
    fun τ hτ => ⟨(h₁ τ hτ).2.1.trans (le_max_left _ _), (h₂ τ hτ).2.1.trans (le_max_right _ _)⟩,
    fun τ hτ => ⟨?_, ?_⟩, ?_⟩
  · have h := (h₁ τ hτ).2.2
    simp only [zero_mul, sub_zero] at h
    exact h.trans (by gcongr; exact le_max_left _ _)
  · have h := (h₂ τ hτ).2.2
    simp only [zero_mul, sub_zero] at h
    exact h.trans (by gcongr; exact le_max_right _ _)
  rw [← hval]
  exact hlim

end MathlibExt.Analysis.Scattering.LinearizedCTABeamPairs3D
