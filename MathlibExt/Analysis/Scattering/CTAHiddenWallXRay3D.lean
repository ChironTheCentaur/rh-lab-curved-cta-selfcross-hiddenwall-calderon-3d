/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D

/-!
# Curved Calderón with an inaccessible side wall: the ray integrals (Kenig–Salo, Theorem 2.1)

`M = [-L/2, L/2] × M₀` with `M₀ = [-L/2, L/2]²` and `g = dx₀² + e^{2μ(x₁,x₂)}(dx₁² + dx₂²)`. The
side wall `{x₁ = -L/2}` is never measured: Dirichlet data vanish there, and the DtN pairing is only
known against tests that vanish there (`HasEqualHiddenFaceDtN`). No collar is assumed on it
(`KnownOffHiddenFace`).

`hiddenWall_xray_eq_zero`: for every real `λ` and every geodesic of the transversal metric that
leaves `[-L, L]²` in both time directions and never meets the hidden wall, the attenuated ray
integral `∫ e^{λt} (q₁ - q₂)^(λ, γ(t)) dt` vanishes. Geodesics may cross themselves and `λ` is not
restricted to a small interval.

This is Theorem 2.1 of Kenig–Salo, *The Calderón problem with partial data on manifolds and
applications*, arXiv:1211.1054, for this class of metrics, with the inaccessible part a flat face.
It is not a uniqueness theorem for `c`: that needs injectivity of the local attenuated ray
transform (their Theorem 2.2), which is a separate hypothesis.

Known mathematics; formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D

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
open MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D

/-- `q_{c₁} - q_{c₂}` on the physical side `x₁ > -L/2` of the hidden wall, `0` behind it. -/
noncomputable def physDq (L : ℝ) (μ : R2 → ℝ) (c₁ c₂ : R3 → ℝ) (x : R3) : ℂ :=
  if -L / 2 < x 1 then ctaPotential μ c₁ x - ctaPotential μ c₂ x else 0

/-- The curve never meets the hidden wall `{-L/2} × [-L/2, L/2]`. -/
def AvoidsHiddenWall (L : ℝ) (tr : ℝ → R2) : Prop :=
  ∀ t, ¬ (tr t 0 = -L / 2 ∧ |tr t 1| ≤ L / 2)

/-- The curve is outside `[-L, L]²` for all early and all late times. -/
def ExitsBothWays (L : ℝ) (tr : ℝ → R2) : Prop :=
  ∃ a' b' : ℝ, (∀ t, t ≤ a' → ¬ (|tr t 0| ≤ L ∧ |tr t 1| ≤ L)) ∧
    ∀ t, b' ≤ t → ¬ (|tr t 0| ≤ L ∧ |tr t 1| ≤ L)

/-- A thin tube over a compact time window stays a definite distance off the wall. -/
lemma exists_tube_off_wall {L : ℝ} (hL : 0 < L) {Φ : ℝ × ℝ → R2} (hΦ : Continuous Φ) {a b : ℝ}
    (h : ∀ t ∈ Icc a b, ¬ (Φ (t, 0) 0 = -L / 2 ∧ |Φ (t, 0) 1| ≤ L / 2)) :
    ∃ d > 0, d ≤ L / 2 ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc (-d) d,
      ¬ (|Φ (t, s) 0 - -L / 2| ≤ d ∧ |Φ (t, s) 1| ≤ L / 2 + d) := by
  have hc : ∀ i : Fin 2, Continuous fun y : R2 => y i := fun i =>
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous
  have hF : IsClosed {y : R2 | y 0 = -L / 2 ∧ |y 1| ≤ L / 2} :=
    (isClosed_eq (hc 0) continuous_const).inter (isClosed_le (hc 1).abs continuous_const)
  obtain ⟨δ, hδ, hav⟩ := exists_tube_avoids hΦ isCompact_Icc hF h
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-δ) δ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set g : ℝ × ℝ → ℝ := fun p => max |Φ p 0 - -L / 2| (|Φ p 1| - L / 2)
  have hg : Continuous g :=
    (((hc 0).comp hΦ).sub continuous_const).abs.max
      (((hc 1).comp hΦ).abs.sub continuous_const)
  have hpos : ∀ p ∈ K, 0 < g p := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    by_contra hn
    have h1 := max_le_iff.mp (not_lt.mp hn)
    exact hav t ht s hs ⟨by linarith [abs_nonpos_iff.mp h1.1], by linarith [h1.2]⟩
  obtain ⟨g₀, hg₀, hle⟩ : ∃ g₀ > 0, ∀ p ∈ K, g₀ ≤ g p := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he] at hp; exact hp.elim⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
      exact ⟨g p₀, hpos p₀ hp₀, fun p hp => hmin hp⟩
  refine ⟨min δ (min (g₀ / 2) (L / 2)), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), fun t ht s hs hn => ?_⟩
  have h1 : min δ (min (g₀ / 2) (L / 2)) ≤ δ := min_le_left _ _
  have h2 : min δ (min (g₀ / 2) (L / 2)) ≤ g₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 := hle (t, s) ⟨ht, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have h4 : g (t, s) ≤ g₀ / 2 := max_le (hn.1.trans h2) (by linarith [hn.2])
  linarith

/-- A glued beam vanishes off the tube carrying its cutoff. -/
lemma gluedBeam_eq_zero {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2} {n : ℕ} {ta tb : Fin n → ℝ} {δ δ' : ℝ}
    {C C₂ : Fin n → ℝ} {β : ℝ → ℝ} {Θ : Fin n → R2 → ℝ × ℝ} {V : Fin n → Set R2}
    (hT : ∀ j, TubeInverseChart μ Φ (ta j) (tb j) δ (C j) (C₂ j) β (Θ j) (V j)) (hδ : δ' ≤ δ)
    {χ : ℝ → ℝ} (hχ : ∀ s, s ∉ Icc (-δ') δ' → χ s = 0) {η : Fin n → ℝ → ℝ}
    (hη : ∀ j t, t ∉ Icc (ta j) (tb j) → η j t = 0) {τ l : ℝ} {H α : ℝ → ℂ} {x : R3}
    (hx : ∀ j, yz2 x ∉ Φ '' (Icc (ta j) (tb j) ×ˢ Icc (-δ') δ')) :
    gluedBeam τ l H χ η α Θ V x = 0 := by
  unfold gluedBeam
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold cutBeam
  rw [cutW_eq_zero ((hT j).mono hδ) hχ (fun t ht => gluedAmp_eq_zero (hη j) ht) (hx j), mul_zero,
    mul_zero]

/-- The potential vanishes in the open collar of the accessible faces. -/
lemma ctaPotential_eq_zero_of_collar {R : ℝ} {μ : R2 → ℝ} {c : R3 → ℝ}
    (hc : KnownOffHiddenFace R c) {x : R3} (hx : R < |x 0| ∨ R < |x 2| ∨ R < x 1) :
    ctaPotential μ c x = 0 := by
  have hev : realCondSqrt c =ᶠ[𝓝 x] fun _ => 1 := by
    have h1 : ∀ᶠ z in 𝓝 x, R < |z 0| ∨ R < |z 2| ∨ R < z 1 := by
      rcases hx with h | h | h
      · exact ((continuous_coord 0).abs.continuousAt.eventually_const_lt h).mono
          fun z hz => Or.inl hz
      · exact ((continuous_coord 2).abs.continuousAt.eventually_const_lt h).mono
          fun z hz => Or.inr (Or.inl hz)
      · exact ((continuous_coord 1).continuousAt.eventually_const_lt h).mono
          fun z hz => Or.inr (Or.inr hz)
    filter_upwards [h1] with z hz
    simp [realCondSqrt, hc z hz]
  have h := ctaCarlemanOp_congr (m := μ) (m' := μ) 0 rfl hev
  have h0 : ctaLaplacian μ (realCondSqrt c) x = 0 := by
    have hd : ∀ j, dirDeriv b3 j (fun _ : R3 => (1 : ℂ)) = fun _ => 0 := fun j => by
      funext y; simp [dirDeriv]
    have hd0 : ∀ j, dirDeriv b3 j (fun _ : R3 => (0 : ℂ)) x = 0 := fun j => by simp [dirDeriv]
    simpa [ctaCarlemanOp, ctaLaplacian, hd, hd0] using h
  unfold ctaPotential
  rw [h0, zero_div]

/-- **Kenig–Salo Theorem 2.1 with a hidden side wall, curved CTA metrics in 3D.** Let `μ` be `C⁵`
with a geodesic field of bounded derivatives up to order `5`, and let the `C²` conductivities
`c₁, c₂ > 0` equal `1` in a collar of the five accessible faces of `Q_L`; nothing is assumed near
the hidden wall `{x₁ = -L/2}`. If the weak DtN pairings of `c_j diag(e^{2μ}, 1, 1)` agree on data
and tests vanishing on the hidden wall, then for every real `λ` and every transversal geodesic that
leaves `[-L, L]²` both ways and never meets the hidden wall, the attenuated ray integral of
`q₁ - q₂` vanishes. -/
theorem hiddenWall_xray_eq_zero {R L c_min C_max : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) {μ : R2 → ℝ} (hμ : ContDiff ℝ (5 : ℕ) μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    (lam : ℝ) {p : R3} (hp0 : |p 0| ≤ L) (hp1 : |p 1| ≤ L)
    (hexit : ExitsBothWays L fun t => xy2 (geodesicFlow2D hM hK t p))
    (havoid : AvoidsHiddenWall L fun t => xy2 (geodesicFlow2D hM hK t p)) :
    ∫ t : ℝ, ((Real.exp (lam * t) : ℝ) : ℂ) * partialFourierX0 L (physDq L μ c₁ c₂) lam
      (xy2 (geodesicFlow2D hM hK t p)) = 0 := by
  obtain ⟨a₀, b₀, hback, hfwd⟩ := hexit
  set tr : ℝ → R2 := fun t => xy2 (geodesicFlow2D hM hK t p) with htrdef
  -- the reversed trajectory
  set γ : ℝ → R2 := fun t => xy2 (geodesicFlow2D hM hK (-t) p) with hγdef
  set θ : ℝ → ℝ := fun t => (geodesicFlow2D hM hK (-t) p) 2 + π with hθdef
  have hgeo : IsTubeGeodesic μ γ θ := (geodesicFlow2D_isTubeGeodesic hM hK hW hμ p).reverse
  have hγtr : ∀ t, γ t = tr (-t) := fun t => rfl
  set F : Set R2 := {y : R2 | |y 0| ≤ L ∧ |y 1| ≤ L} with hFdef
  -- the window
  set u : ℝ := -(max b₀ 1) with hudef
  set v : ℝ := -(min a₀ (-1)) with hvdef
  have huT : u ≤ -1 := by rw [hudef]; linarith [le_max_right b₀ 1]
  have hvT : 1 ≤ v := by rw [hvdef]; linarith [min_le_right a₀ (-1)]
  have huv : u ≤ v := by linarith
  set a : ℝ := u - 1 with hadef
  set b : ℝ := v + 1 with hbdef
  have hout : ∀ t ∈ Icc a u ∪ Icc v b, γ t ∉ F := by
    rintro t (ht | ht)
    · exact hfwd (-t) (by rw [hudef] at ht; linarith [ht.2, le_max_left b₀ 1])
    · exact hback (-t) (by rw [hvdef] at ht; linarith [ht.1, min_le_left a₀ (-1)])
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
  -- the tube stays off a neighbourhood of the hidden wall
  obtain ⟨d, hd, hdL, hdav⟩ := exists_tube_off_wall hL hΦ1.continuous (a := a) (b := b)
    (fun t _ => by rw [hΦdef, tubeChart_zero]; exact havoid (-t))
  obtain ⟨χ, Kχ, Kχ2, hχ, hχs', hχ0, hχ1, hKχ, hχd1, hχd2⟩ :=
    exists_transverse_cutoff (lt_min hδ hd)
  have hχs : ∀ s, s ∉ Icc (-δ) δ → χ s = 0 := fun s hs => hχs' s fun h => hs
    ⟨by linarith [h.1, min_le_left δ d], h.2.trans (min_le_left _ _)⟩
  have hzero : ∀ (τ l : ℝ) (α : ℝ → ℂ) (x : R3), |x 1 - -L / 2| ≤ d → |x 2| ≤ L / 2 + d →
      gluedBeam τ l H χ η α Θ V x = 0 := fun τ l α x h1 h2 => by
    refine gluedBeam_eq_zero (δ' := min δ d) hT (min_le_left _ _) hχs' hηs fun j => ?_
    rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, he⟩
    refine hdav t (hsub j ht) s ⟨by linarith [hs.1, min_le_right δ d],
      hs.2.trans (min_le_right _ _)⟩ ?_
    rw [show Φ (t, s) = yz2 x from he]
    exact ⟨h1, h2⟩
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
  -- the cut-off potential difference
  set f : R3 → ℂ := fun x => ((max 0 (min 1 ((x 1 - -L / 2) / d)) : ℝ) : ℂ) *
    (ctaPotential μ c₁ x - ctaPotential μ c₂ x) with hfdef
  have hfc : Continuous f := (Complex.continuous_ofReal.comp (continuous_const.max
    (continuous_const.min (((continuous_coord 1).sub continuous_const).div_const _)))).mul
      (hq₁.sub hq₂)
  have hq0 : ∀ x : R3, (R < |x 0| ∨ R < |x 2| ∨ R < x 1) →
      ctaPotential μ c₁ x - ctaPotential μ c₂ x = 0 := fun x hx => by
    rw [ctaPotential_eq_zero_of_collar hcol₁ hx, ctaPotential_eq_zero_of_collar hcol₂ hx, sub_zero]
  have hf0 : ∀ x : R3, x 1 ≤ -L / 2 → f x = 0 := fun x hx => by
    have h1 : (x 1 - -L / 2) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    simp only [hfdef]
    rw [min_eq_right (by linarith), max_eq_left h1, Complex.ofReal_zero, zero_mul]
  have hf1 : ∀ x : R3, d ≤ x 1 - -L / 2 → f x = ctaPotential μ c₁ x - ctaPotential μ c₂ x :=
    fun x hx => by
      have h1 : 1 ≤ (x 1 - -L / 2) / d := by rwa [le_div_iff₀ hd, one_mul]
      simp only [hfdef]
      rw [min_eq_left h1, max_eq_right zero_le_one, Complex.ofReal_one, one_mul]
  have hfbox : ∀ y : ℝ × ℝ, y ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2) →
      ∀ x₀, f (mk3 x₀ y.1 y.2) = 0 := by
    intro y hy x₀
    by_cases h1 : y.1 ≤ -L / 2
    · exact hf0 _ h1
    · have h2 : R < |y.2| ∨ R < y.1 := by
        by_contra hn
        rw [not_or, not_lt, not_lt] at hn
        have := abs_le.mp hn.1
        exact hy ⟨⟨not_le.mp h1, by linarith [hn.2]⟩, ⟨by linarith, by linarith⟩⟩
      simp only [hfdef]
      rw [hq0 _ (Or.inr h2), mul_zero]
  have hlim := tendsto_gluedBeam_pair_integral hgeo hT hsub (fun j => (hη3 j).of_le (by norm_num))
    hηs hdisj hnear hfar hL hfc hfbox lam hH (hα₁.of_le (by norm_num)) (hα₀.of_le (by norm_num))
    hχ hχs hχ1 hc₀ hIm
  -- it does not change the leading term
  have hlead := hlim.congr fun τ => setIntegral_congr_fun (g := fun x =>
      (ctaPotential μ c₁ x - ctaPotential μ c₂ x) * gluedBeam τ lam H χ η α₁ Θ V x *
        star (gluedBeam τ 0 H χ η α₀ Θ V x) * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      (measurableSet_boxSetND b3 L) fun x hx => by
    have hx1 := hx 1; have hx2 := hx 2
    rw [← coord_eq_inner] at hx1 hx2
    simp only
    rcases le_total d (x 1 - -L / 2) with h | h
    · rw [hf1 x h]
    · rw [hzero τ lam α₁ x (abs_le.mpr ⟨by linarith [hx1.1], h⟩)
        (abs_le.mpr ⟨by linarith [hx2.1], by linarith [hx2.2]⟩)]
      simp
  have hℓ := hiddenWall_leading_limit_eq_zero hL hRL hc_min (hB₁.trans (le_max_left B₁ B₂))
    (hC₁.trans (le_max_left C₁' C₂')) hd hdL (hμ.of_le (by norm_num)) hc₁ hc₂ hc₁pos hc₂pos
    hcol₁ hcol₂ hA₁ hA₂ hE₁ hE₂ hdtn hq₁ hq₂
    (b₁ := fun τ => gluedBeam τ lam H χ η α₁ Θ V)
    (b₂ := fun τ x => star (gluedBeam τ 0 H χ η α₀ Θ V x))
    (fun τ hτ => ⟨(h₁ τ hτ).1, (h₂ τ hτ).1⟩)
    (fun τ x h1 h2 => ⟨hzero τ lam α₁ x h1 h2, by
      simp only [hzero τ 0 α₀ x h1 h2, star_zero]⟩)
    (fun τ hτ => ⟨(h₁ τ hτ).2.1.trans (le_max_left B₁ B₂),
      (h₂ τ hτ).2.1.trans (le_max_right B₁ B₂)⟩)
    (fun τ hτ => ⟨(h₁ τ hτ).2.2.trans (by gcongr; exact le_max_left C₁' C₂'),
      (h₂ τ hτ).2.2.trans (by gcongr; exact le_max_right C₁' C₂')⟩) hlead
  -- the limit is the ray integral
  have hpt : ∀ t : ℝ, partialFourierX0 L f lam (γ t) *
      ((((χ 0) ^ 2 : ℝ) : ℂ) * (((∑ j, η j t) ^ 2 : ℝ) : ℂ) * α₁ t * star (α₀ t)) *
        ((Real.sqrt (π / (H t).im) : ℝ) : ℂ) =
      ((Real.sqrt π : ℝ) : ℂ) * (((Real.exp (lam * -t) : ℝ) : ℂ) *
        partialFourierX0 L (physDq L μ c₁ c₂) lam (tr (-t))) := by
    intro t
    rw [← hγtr t]
    by_cases ht : t ∈ Icc u v
    · have htab : t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hPF : partialFourierX0 L f lam (γ t) =
          partialFourierX0 L (physDq L μ c₁ c₂) lam (γ t) := by
        unfold partialFourierX0
        refine intervalIntegral.integral_congr fun x₀ _ => ?_
        simp only
        congr 1
        unfold physDq
        split_ifs with h1
        · rw [mk3_apply_1] at h1
          rcases le_total d (γ t 0 - -L / 2) with h | h
          · exact hf1 _ h
          · have h2 : ¬ |γ t 1| ≤ L / 2 + d := fun h2 => by
              have h3 := hdav t htab 0 ⟨by linarith, hd.le⟩
              rw [hΦdef, tubeChart_zero] at h3
              exact h3 ⟨abs_le.mpr ⟨by linarith, h⟩, h2⟩
            have h3 := hq0 (mk3 x₀ (γ t 0) (γ t 1))
              (Or.inr (Or.inl (by rw [mk3_apply_2]; linarith [not_le.mp h2])))
            simp only [hfdef]
            rw [h3, mul_zero]
        · exact hf0 _ (not_lt.mp h1)
      have hw := (gbAmp_norm_sq_eq hy2 hode hy0 hdy0 lam t).2
      have hct : 0 < (H t).im := hc₀.trans_le (hIm t htab)
      have hsq : Real.sqrt (H t).im * Real.sqrt (π / (H t).im) = Real.sqrt π := by
        rw [← Real.sqrt_mul hct.le, mul_div_cancel₀ _ hct.ne']
      have hα : α₁ t * star (α₀ t) =
          ((Real.exp (-lam * t) * Real.sqrt (H t).im : ℝ) : ℂ) := hw
      rw [hsum t ht, hχ0, hPF]
      simp only [one_pow, Complex.ofReal_one, one_mul, mul_assoc, hα]
      rw [← hsq, show lam * -t = -lam * t by ring]
      push_cast
      ring
    · have hoff : ¬ (|γ t 0| ≤ L ∧ |γ t 1| ≤ L) := by
        by_cases h1 : t ≤ u
        · exact hfwd (-t) (by rw [hudef] at h1; linarith [le_max_left b₀ 1])
        · refine hback (-t) ?_
          have h2 : v < t := by
            by_contra h2
            exact ht ⟨(not_le.mp h1).le, not_lt.mp h2⟩
          rw [hvdef] at h2; linarith [min_le_left a₀ (-1)]
      have hz : ∀ x₀, -L / 2 < γ t 0 →
          ctaPotential μ c₁ (mk3 x₀ (γ t 0) (γ t 1)) -
            ctaPotential μ c₂ (mk3 x₀ (γ t 0) (γ t 1)) = 0 := fun x₀ h => by
        refine hq0 _ (Or.inr ?_)
        rw [mk3_apply_1, mk3_apply_2]
        by_contra hn
        rw [not_or, not_lt, not_lt] at hn
        exact hoff ⟨abs_le.mpr ⟨by linarith, by linarith [hn.2]⟩, by linarith [hn.1]⟩
      have e1 : partialFourierX0 L f lam (γ t) = 0 := by
        unfold partialFourierX0
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans
          (by simp)
        simp only
        rcases le_or_gt (γ t 0) (-L / 2) with h | h
        · rw [hf0 _ h, mul_zero]
        · simp only [hfdef]; rw [hz x₀ h, mul_zero, mul_zero]
      have e2 : partialFourierX0 L (physDq L μ c₁ c₂) lam (γ t) = 0 := by
        unfold partialFourierX0
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans
          (by simp)
        simp only
        unfold physDq
        split_ifs with h
        · rw [hz x₀ h, mul_zero]
        · rw [mul_zero]
      rw [e1, e2]; ring
  simp_rw [hpt] at hℓ
  rw [integral_const_mul, integral_neg_eq_self (fun t : ℝ => ((Real.exp (lam * t) : ℝ) : ℂ) *
    partialFourierX0 L (physDq L μ c₁ c₂) lam (tr t)) volume] at hℓ
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact (mul_eq_zero.mp hℓ).resolve_left hpi

end MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D
