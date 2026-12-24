/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D
public import MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D

/-!
# From potentials to conductivities with a hidden side wall

`CTAHiddenWallLocal3D` recovers the potentials `q_c = Δ_g √c / √c`. Here the conductivities
themselves are recovered, although nothing is known about them on the hidden face `{x₁ = -L/2}`:
`√c₁ - √c₂` solves `Δ_g w = q w`, vanishes near the five accessible faces, and
`CTAHiddenWallCarleman3D.wall_unique_continuation` continues the zero up to the hidden face.

## Main results

* `conductivity_eq_of_potential_eq`: if `q_{c₁} = q_{c₂}` in the part `{x₁ > s}` of the open cube,
  then `c₁ = c₂` on `{x₁ ≥ s}`, for any `s ≥ -L/2`.
* `hiddenWall_conductivity_eq_of_localRayInjective`: equal hidden-face DtN data give `c₁ = c₂` on
  `{x₁ ≥ s}` when the local ray transform is injective on a set containing `{y₀ > s}`.
* `hiddenWall_conductivity_eq_flat`: for `μ = 0` equal hidden-face DtN data give `c₁ = c₂` on
  `{x₁ ≥ -L/2}`, the hidden face included, with no ray-transform hypothesis.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D

open MeasureTheory Real Set Filter Topology Metric
open scoped NNReal
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D
open MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D
open MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D

lemma dirDeriv_ofReal {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    dirDeriv b3 j (fun y => ((f y : ℝ) : ℂ)) = fun y => ((pd j f y : ℝ) : ℂ) := by
  funext y
  have h : HasFDerivAt (fun y => ((f y : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y (hf.differentiable one_ne_zero y).hasFDerivAt
  unfold dirDeriv pd
  rw [h.fderiv]; rfl

/-- On real functions `e^{2μ} Δ_g` is the real operator `e^{2μ} ∂₀² + ∂₁² + ∂₂²`. -/
lemma wt_mul_ctaLaplacian_ofReal (μ : R2 → ℝ) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (x : R3) :
    (wt μ x : ℂ) * ctaLaplacian μ (fun y => ((f y : ℝ) : ℂ)) x =
      ((wallOp (wt μ) f x : ℝ) : ℂ) := by
  have h2 : ∀ j, dirDeriv b3 j (dirDeriv b3 j fun y => ((f y : ℝ) : ℂ)) x =
      ((pd j (pd j f) x : ℝ) : ℂ) := fun j => by
    rw [dirDeriv_ofReal (hf.of_le one_le_two), dirDeriv_ofReal (contDiff_pd_one hf j)]
  rw [wt_mul_ctaLaplacian, h2, h2, h2]
  unfold wallOp
  push_cast; ring

lemma contDiff_wt {μ : R2 → ℝ} (hμ : ContDiff ℝ 1 μ) : ContDiff ℝ 1 (wt μ) :=
  (contDiff_const.mul (hμ.comp (contDiff_yz2.of_le le_top))).exp

lemma pd_zero_wt {μ : R2 → ℝ} (hμ : ContDiff ℝ 1 μ) (x : R3) : pd 0 (wt μ) x = 0 := by
  have h := hasDerivAt_line (contDiff_wt hμ) 0 x
  simp only [wt_add_smul_zero] at h
  exact h.unique (hasDerivAt_const _ _)

/-- **Equal potentials give equal conductivities, up to the hidden wall.** Let `c₁, c₂ > 0` be `C²`
and equal to `1` in a collar of the five accessible faces. If `q_{c₁} = q_{c₂}` in the part
`{x₁ > s}` of the open cube, `s ≥ -L/2`, then `c₁ = c₂` on `{x₁ ≥ s}`. -/
theorem conductivity_eq_of_potential_eq {R L s : ℝ} (hRL : 2 * R < L) (hs : -L / 2 ≤ s)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 1 μ) {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁)
    (hc₂ : ContDiff ℝ 2 c₂) (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hq : ∀ x : R3, (∀ j, x j ∈ Ioo (-L / 2) (L / 2)) → s < x 1 →
      ctaPotential μ c₁ x = ctaPotential μ c₂ x) :
    ∀ x : R3, s ≤ x 1 → c₁ x = c₂ x := by
  have hr : ∀ {c : R3 → ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) → ContDiff ℝ 2 fun x => √(c x) :=
    fun hc hp => hc.sqrt fun x => (hp x).ne'
  have hr₁ := hr hc₁ hc₁pos
  have hr₂ := hr hc₂ hc₂pos
  -- the potentials agree on the whole half space
  have hq' : ∀ x : R3, s < x 1 → ctaPotential μ c₁ x = ctaPotential μ c₂ x := by
    intro x hx
    by_cases hx' : R < |x 0| ∨ R < |x 2| ∨ R < x 1
    · rw [ctaPotential_eq_zero_of_collar hcol₁ hx', ctaPotential_eq_zero_of_collar hcol₂ hx']
    · push Not at hx'
      obtain ⟨h0, h2, h1⟩ := hx'
      have h0' := abs_le.mp h0
      have h2' := abs_le.mp h2
      refine hq x (fun j => ?_) hx
      fin_cases j
      · exact ⟨by change _ < x 0; linarith, by change x 0 < _; linarith⟩
      · exact ⟨by change _ < x 1; linarith, by change x 1 < _; linarith⟩
      · exact ⟨by change _ < x 2; linarith, by change x 2 < _; linarith⟩
  -- each square root solves the equation
  have heq : ∀ {c : R3 → ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) → ∀ x,
      ((wallOp (wt μ) (fun x => √(c x)) x : ℝ) : ℂ) =
        (wt μ x : ℂ) * ctaPotential μ c x * ((√(c x) : ℝ) : ℂ) := by
    intro c hc hp x
    rw [← wt_mul_ctaLaplacian_ofReal μ (hr hc hp)]
    have hne := realCondSqrt_ne_zero hp x
    have : ctaPotential μ c x * ((√(c x) : ℝ) : ℂ) =
        ctaLaplacian μ (fun y => ((√(c y) : ℝ) : ℂ)) x := div_mul_cancel₀ _ hne
    rw [mul_assoc, this]
  set V : R3 → ℝ := fun x => ((wt μ x : ℂ) * ctaPotential μ c₁ x).re with hVdef
  have hV : Continuous V := Complex.continuous_re.comp
    ((Complex.continuous_ofReal.comp (continuous_wt hμ.continuous)).mul
      (continuous_ctaPotential hμ.continuous hc₁ hc₁pos))
  have hre : ∀ {r t : ℝ} {z : ℂ}, (r : ℂ) = z * (t : ℂ) → r = z.re * t := fun {r t z} h => by
    simpa using congrArg Complex.re h
  have hw := wall_unique_continuation (contDiff_wt hμ) (wt_pos μ) (pd_zero_wt hμ)
    (w := fun x => √(c₁ x) - √(c₂ x)) (hr₁.sub hr₂) hV (a := s) (R := R)
    (fun x hx => by
      have h1 := hre (heq hc₁ hc₁pos x)
      have h2 := hre (heq hc₂ hc₂pos x)
      rw [← hq' x hx] at h2
      have hsub : wallOp (wt μ) (fun x => √(c₁ x) - √(c₂ x)) x =
          wallOp (wt μ) (fun x => √(c₁ x)) x - wallOp (wt μ) (fun x => √(c₂ x)) x := by
        have hd : ∀ {f g : R3 → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g → ∀ j,
            pd j (fun x => f x - g x) = fun x => pd j f x - pd j g x := fun hf hg j => by
          funext y
          unfold pd
          rw [fderiv_fun_sub (hf.differentiable one_ne_zero y) (hg.differentiable one_ne_zero y)]
          rfl
        have hd2 : ∀ j, pd j (pd j fun x => √(c₁ x) - √(c₂ x)) x =
            pd j (pd j fun x => √(c₁ x)) x - pd j (pd j fun x => √(c₂ x)) x := fun j => by
          rw [hd (hr₁.of_le one_le_two) (hr₂.of_le one_le_two) j,
            hd (contDiff_pd_one hr₁ j) (contDiff_pd_one hr₂ j) j]
        unfold wallOp
        rw [hd2, hd2, hd2]; ring
      rw [hsub, h1, h2]
      ring)
    (fun x _ hx => by simp [hcol₁ x hx, hcol₂ x hx])
  have hopen : ∀ x : R3, s < x 1 → c₁ x = c₂ x := fun x hx => by
    have h := sub_eq_zero.mp (hw x hx)
    rw [← Real.sq_sqrt (hc₁pos x).le, ← Real.sq_sqrt (hc₂pos x).le, h]
  -- the closed half space, by continuity
  intro x hx
  have hline : Continuous fun t : ℝ => x + t • b3 1 := by fun_prop
  have h1 : Tendsto (fun t : ℝ => c₁ (x + t • b3 1)) (𝓝[>] 0) (𝓝 (c₁ x)) :=
    ((hc₁.continuous.comp hline).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => c₂ (x + t • b3 1)) (𝓝[>] 0) (𝓝 (c₂ x)) :=
    ((hc₂.continuous.comp hline).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine hopen _ ?_
  have : (x + t • b3 1) 1 = x 1 + t := by simp [b3, EuclideanSpace.basisFun_apply]
  rw [this]
  linarith [mem_Ioi.mp ht]

/-- **Curved CTA Calderón with a hidden side wall, conductivities.** Under the hypotheses of
`hiddenWall_potential_eq_of_localRayInjective`, if `O` contains the part `{y₀ > s}` of the
transversal square, `s ≥ -L/2`, then `c₁ = c₂` on `{x₁ ≥ s}`. Injectivity of the local ray
transform on `O` is a hypothesis, as in Kenig–Salo Theorem 2.2. -/
theorem hiddenWall_conductivity_eq_of_localRayInjective {R L c_min C_max : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) {μ : R2 → ℝ} (hμ : ContDiff ℝ (5 : ℕ) μ) {M K : ℝ≥0}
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
    {O : Set R2} (hO : LocalRayInjective L hM hK O) {s : ℝ} (hs : -L / 2 ≤ s)
    (hOs : ∀ y : R2, (∀ j, y j ∈ Ioo (-L / 2) (L / 2)) → s < y 0 → y ∈ O) :
    ∀ x : R3, s ≤ x 1 → c₁ x = c₂ x :=
  conductivity_eq_of_potential_eq hRL hs (hμ.of_le (by norm_num)) hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂
    fun x hx hxs => hiddenWall_potential_eq_of_localRayInjective hL hRL hc_min hμ hM hK hW hc₁ hc₂
      hc₁pos hc₂pos hcol₁ hcol₂ hA₁ hA₂ hE₁ hE₂ hdtn hO x hx
      (hOs _ (fun j => by fin_cases j; exacts [hx 1, hx 2]) hxs)

/-- **Hidden side wall over a flat transversal metric: the conductivities agree.** If `μ = 0` and
the hidden-face DtN data agree, then `c₁ = c₂` on `{x₁ ≥ -L/2}`, the hidden face included. No
ray-transform hypothesis, and nothing is assumed about `c₁, c₂` near the hidden face. -/
theorem hiddenWall_conductivity_eq_flat {R L c_min C_max : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR (0 : R2 → ℝ) c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR (0 : R2 → ℝ) c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (0 : R2 → ℝ) c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (0 : R2 → ℝ) c₂))
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂) :
    ∀ x : R3, -L / 2 ≤ x 1 → c₁ x = c₂ x :=
  conductivity_eq_of_potential_eq hRL le_rfl contDiff_const hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂
    fun x hx _ => hiddenWall_potential_eq_flat hL hRL hc_min hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂
      hA₁ hA₂ hE₁ hE₂ hdtn x hx

end MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D
