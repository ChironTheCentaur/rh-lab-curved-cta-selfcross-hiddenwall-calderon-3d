/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaussianLaplaceLimit
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D

/-!
# Leading term of a Gaussian-beam pair: the Laplace limit (DKSU rung 3b-4)

Item (iv) of `HasCTABeamPairs` (`DKSUCurvedCalderonNoXray3D`): the leading term
`∫_{Q_L} f b₁ b₂ e^{2μ}` of a Gaussian-beam pair tends to `√π κ` times the attenuated X-ray
integral of the partial Fourier transform `Q = partialFourierX0 L f λ` along the geodesic.

The beams enter only through their product. With `S = [a, b] × [-δ, δ]` and an injective `C¹`
chart `Φ : ℝ × ℝ → ℝ × ℝ` (the tube chart, written in coordinates),

`b₁ τ (x₀, y) b₂ τ (x₀, y) = √τ e^{iλx₀} W τ y`, `W τ (Φ p) = G p e^{-τ c(t) s²}` on `S`,
`W τ = 0` off `Φ '' S`,

with `G` continuous and zero off `S`, `c ≥ c₀ > 0` on `[a, b]`.

## Main results

* `setIntegral_box3_eq_iterated`: `∫_{Q_L} h = ∫_{y ∈ (-L/2, L/2]²} ∫_{-L/2}^{L/2} h(x₀, y) dx₀`.
* `tendsto_beam_pair_integral`: for such a product, the leading term tends to
  `∫ t, |det DΦ(t, 0)| e^{2μ(Φ(t,0))} Q(Φ(t, 0)) G(t, 0) √(π / c(t))`
  (box split, the `x₀` integral gives `Q`, change of variables `y = Φ(t, s)`, Fubini, and
  `GaussianLaplaceLimit.tendsto_sqrt_mul_integral_gaussian_tube`).
* `abs_det_fderiv_tubeChartR_zero`: for the tube chart, `|det DΦ(t, 0)| = e^{-2μ(γ(t))}`.
* `tendsto_tube_beam_pair_xray`: for the tube chart of an `IsTubeGeodesic`, if
  `G(t, 0) = κ e^{λt} √(c(t))` on `[-T, T] ⊆ [a, b]` and `f` vanishes over `γ(t)` for the other
  `t ∈ [a, b]`, the leading term tends to `√π κ ∫_{-T}^{T} e^{λt} Q(γ(t)) dt`, the right side of
  item (iv) of `HasCTABeamPairs` (`ctaXRay` with `γ = xy2 ∘ geodesicFlow2D`).
* `tendsto_tube_beam_pair_xray_neg`: the same along the reversed geodesic, where the transport
  equation gives `G(t, 0) = κ e^{-λt} √(c(t))`.

Known mathematics (Dos Santos Ferreira–Kenig–Salo–Uhlmann 2009, §5); formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D

open MeasureTheory Real Set Filter Topology
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
open MathlibExt.Analysis.Scattering.GaussianLaplaceLimit

/-! ## Splitting the box `Q_L = (-L/2, L/2]³` along `x₀` -/

lemma boxPoint_b3_zero (t : ℝ) (y : Fin 2 → ℝ) : boxPoint b3 0 t y = mk3 t (y 0) (y 1) := by
  ext j
  fin_cases j
  · simpa [b3, mk3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 t y
  · simpa [b3, mk3, EuclideanSpace.inner_single_left] using
      boxPoint_inner_succAbove b3 0 t y 0
  · simpa [b3, mk3, EuclideanSpace.inner_single_left] using
      boxPoint_inner_succAbove b3 0 t y 1

/-- `∫_{Q_L} h = ∫_{y ∈ (-L/2, L/2]²} ∫_{-L/2}^{L/2} h(x₀, y) dx₀` for continuous `h`. -/
lemma setIntegral_box3_eq_iterated {L : ℝ} (hL : 0 < L) {h : R3 → ℂ} (hh : Continuous h) :
    ∫ x in boxSetND b3 L, h x =
      ∫ y in boxCube 2 L, ∫ x₀ in (-L / 2)..(L / 2), h (mk3 x₀ (y 0) (y 1)) := by
  rw [integral_boxSetND_eq_iterated b3 hL 0 hh]
  simp_rw [boxPoint_b3_zero]

/-- An integral over `Fin 2 → ℝ` as an integral over `ℝ × ℝ`. -/
lemma integral_fin_two_eq_prod (g : (Fin 2 → ℝ) → ℂ) :
    ∫ y, g y = ∫ p : ℝ × ℝ, g ![p.1, p.2] := by
  have h := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  rw [← h.integral_comp' g]
  rfl

/-! ## The general limit -/

/-- The partial Fourier transform in `x₀`, at the planar point `y = (y₁, y₂)`. -/
noncomputable def fourierQ (L : ℝ) (f : R3 → ℂ) (lam : ℝ) (y : ℝ × ℝ) : ℂ :=
  partialFourierX0 L f lam (mk2 y.1 y.2)

lemma continuous_fourierQ (L : ℝ) {f : R3 → ℂ} (hf : Continuous f) (lam : ℝ) :
    Continuous (fourierQ L f lam) := by
  unfold fourierQ partialFourierX0
  have hmk : Continuous
      (fun p : (ℝ × ℝ) × ℝ => mk3 p.2 (mk2 p.1.1 p.1.2 0) (mk2 p.1.1 p.1.2 1)) := by
    simp only [mk2]
    unfold mk3
    fun_prop
  have hF : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      Complex.exp (Complex.I * ((lam * p.2 : ℝ) : ℂ)) *
        f (mk3 p.2 (mk2 p.1.1 p.1.2 0) (mk2 p.1.1 p.1.2 1))) := by
    refine Continuous.mul ?_ (hf.comp hmk)
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _

/-- The limit integrand: `|det DΦ| e^{2μ(Φ)} Q(Φ) G`. -/
noncomputable def limitAmp (L : ℝ) (μ : R2 → ℝ) (f : R3 → ℂ) (lam : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((|(fderiv ℝ Φ p).det| * Real.exp (2 * μ (mk2 (Φ p).1 (Φ p).2)) : ℝ) : ℂ) *
    fourierQ L f lam (Φ p) * G p

/-- **Leading term of a Gaussian-beam pair.** If the beam product is
`√τ e^{iλx₀} W τ y` with `W τ (Φ p) = G p e^{-τ c(t) s²}` on `S = [a, b] × [-δ, δ]` and `0` off
`Φ '' S` (`Φ` an injective `C¹` chart on `S`, `G` continuous and `0` off `S`, `c ≥ c₀ > 0` on
`[a, b]`), and `f` vanishes over the points of `Φ '' S` outside the box, then
`∫_{Q_L} f b₁ b₂ e^{2μ} → ∫ t, |det DΦ(t,0)| e^{2μ(Φ(t,0))} Q(Φ(t,0)) G(t,0) √(π / c(t))`. -/
theorem tendsto_beam_pair_integral {L : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : Continuous μ)
    {f : R3 → ℂ} (hf : Continuous f) (lam : ℝ) {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {a b δ : ℝ} (hab : a ≤ b) (hinj : InjOn Φ (Icc a b ×ˢ Icc (-δ) δ))
    {G : ℝ × ℝ → ℂ} (hG : Continuous G) (hG0 : ∀ p ∉ Icc a b ×ˢ Icc (-δ) δ, G p = 0)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc a b)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcc : ∀ t ∈ Icc a b, c₀ ≤ c t)
    (hsupp : ∀ p ∈ Icc a b ×ˢ Icc (-δ) δ, Φ p ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2) →
      ∀ x₀, f (mk3 x₀ (Φ p).1 (Φ p).2) = 0)
    {b₁ b₂ : ℝ → R3 → ℂ} (hb₁ : ∀ τ ≥ 1, Continuous (b₁ τ)) (hb₂ : ∀ τ ≥ 1, Continuous (b₂ τ))
    (W : ℝ → ℝ × ℝ → ℂ)
    (hprod : ∀ τ ≥ 1, ∀ x₀ y₁ y₂ : ℝ, b₁ τ (mk3 x₀ y₁ y₂) * b₂ τ (mk3 x₀ y₁ y₂) =
      ((Real.sqrt τ : ℝ) : ℂ) * Complex.exp (Complex.I * ((lam * x₀ : ℝ) : ℂ)) * W τ (y₁, y₂))
    (hW : ∀ τ ≥ 1, ∀ p ∈ Icc a b ×ˢ Icc (-δ) δ,
      W τ (Φ p) = G p * ((Real.exp (-(τ * c p.1 * p.2 ^ 2)) : ℝ) : ℂ))
    (hW0 : ∀ τ ≥ 1, ∀ y ∉ Φ '' (Icc a b ×ˢ Icc (-δ) δ), W τ y = 0) :
    Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
        f x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 (∫ t : ℝ, limitAmp L μ f lam Φ G (t, 0) *
        ((Real.sqrt (π / c t) : ℝ) : ℂ))) := by
  set S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-δ) δ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_Icc
  -- the clamped coefficient `c'`, continuous on `ℝ` with `c' ≥ c₀`
  set c' : ℝ → ℝ := fun t => c (projIcc a b hab t) with hc'
  have hc'c : Continuous c' :=
    hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc a b hab t).2)
  have hc'0 : ∀ t, c₀ ≤ c' t := fun t => hcc _ (projIcc a b hab t).2
  have hc'eq : ∀ t ∈ Icc a b, c' t = c t := fun t ht => by
    simp only [hc', projIcc_of_mem hab ht]
  -- the limit amplitude
  set F : ℝ × ℝ → ℂ := limitAmp L μ f lam Φ G with hF
  have hFS : ∀ p ∉ S, F p = 0 := fun p hp => by simp [hF, limitAmp, hG0 p hp]
  have hdet : Continuous fun p => (fderiv ℝ Φ p).det :=
    ContinuousLinearMap.continuous_det.comp (hΦ.continuous_fderiv one_ne_zero)
  have hFc : Continuous F := by
    refine Continuous.mul (Continuous.mul ?_ ((continuous_fourierQ L hf lam).comp hΦ.continuous))
      hG
    refine Complex.continuous_ofReal.comp (hdet.abs.mul (Real.continuous_exp.comp ?_))
    refine continuous_const.mul (hμ.comp ?_)
    have h1 := hΦ.continuous
    simp only [mk2]
    fun_prop
  have hFsupp : HasCompactSupport F := by
    refine HasCompactSupport.intro ((isCompact_Icc).prod (isCompact_Icc)) fun p hp => hFS p hp
  have hFab : ∀ t s, t ∉ Icc a b → F (t, s) = 0 := fun t s ht =>
    hFS _ fun h => ht (mem_prod.mp h).1
  have hlim := tendsto_sqrt_mul_integral_gaussian_tube hFc hFsupp hFab hc'c hc₀ hc'0
  -- the limit value is unchanged by the clamping
  have hval : (∫ t : ℝ, F (t, 0) * ((Real.sqrt (π / c' t) : ℝ) : ℂ)) =
      ∫ t : ℝ, F (t, 0) * ((Real.sqrt (π / c t) : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc a b
    · simp only [hc'eq t ht]
    · simp only [hFab t 0 ht, zero_mul]
  rw [hval] at hlim
  refine Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
  -- evaluate the leading term for this `τ`
  have hτ0 : 0 < τ := by linarith
  set E : ℝ × ℝ → ℝ := fun y => Real.exp (2 * μ (mk2 y.1 y.2)) with hE
  set g : ℝ × ℝ → ℂ := fun y =>
    ((Real.sqrt τ : ℝ) : ℂ) * W τ y * ((E y : ℝ) : ℂ) * fourierQ L f lam y with hg
  have hint : Continuous fun x : R3 =>
      f x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) := by
    refine ((hf.mul (hb₁ τ hτ)).mul (hb₂ τ hτ)).mul (Complex.continuous_ofReal.comp ?_)
    exact Real.continuous_exp.comp (continuous_const.mul (hμ.comp contDiff_yz2.continuous))
  -- step 1: split the box; the `x₀` integral is `√τ W E Q`
  have hstep1 : ∫ x in boxSetND b3 L,
      f x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) =
      ∫ y in boxCube 2 L, g (y 0, y 1) := by
    rw [setIntegral_box3_eq_iterated hL hint]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hyz : ∀ x₀ : ℝ, yz2 (mk3 x₀ (y 0) (y 1)) = mk2 (y 0) (y 1) := fun _ => rfl
    have hpt : ∀ x₀ : ℝ, f (mk3 x₀ (y 0) (y 1)) * b₁ τ (mk3 x₀ (y 0) (y 1)) *
        b₂ τ (mk3 x₀ (y 0) (y 1)) * ((Real.exp (2 * μ (yz2 (mk3 x₀ (y 0) (y 1)))) : ℝ) : ℂ) =
        (((Real.sqrt τ : ℝ) : ℂ) * W τ (y 0, y 1) * ((E (y 0, y 1) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((lam * x₀ : ℝ) : ℂ)) * f (mk3 x₀ (y 0) (y 1))) := by
      intro x₀
      rw [mul_assoc (f _), hprod τ hτ, hyz]
      simp only [hE]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    simp only [hg, fourierQ, partialFourierX0]
    rfl
  -- step 2: `g` vanishes off `Φ '' S ∩ box`, so the box integral is the integral over `Φ '' S`
  have hg0 : ∀ y ∉ Φ '' S, g y = 0 := fun y hy => by simp [hg, hW0 τ hτ y hy]
  have hgbox : ∀ y ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2), g y = 0 := fun y hy => by
    by_cases hyS : y ∈ Φ '' S
    · obtain ⟨p, hp, rfl⟩ := hyS
      have hQ : fourierQ L f lam (Φ p) = 0 := by
        simp only [fourierQ, partialFourierX0]
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans
          (by simp)
        have h := hsupp p hp hy x₀
        simp [mk2, h]
      simp [hg, hQ]
    · exact hg0 y hyS
  have hstep2 : ∫ y in boxCube 2 L, g (y 0, y 1) = ∫ y in Φ '' S, g y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_),
      integral_fin_two_eq_prod, setIntegral_eq_integral_of_forall_compl_eq_zero hg0]
    · rfl
    · refine hgbox _ fun hmem => hy fun j _ => ?_
      fin_cases j
      · exact (mem_prod.mp hmem).1
      · exact (mem_prod.mp hmem).2
  -- step 3: change of variables `y = Φ p`
  have hstep3 : ∫ y in Φ '' S, g y =
      ∫ p : ℝ × ℝ, ((Real.sqrt τ : ℝ) : ℂ) *
        (F p * ((Real.exp (-(τ * c' p.1 * p.2 ^ 2)) : ℝ) : ℂ)) := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hSm
      (fun p _ => ((hΦ.differentiable one_ne_zero p).hasFDerivAt).hasFDerivWithinAt) hinj g]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := S)
      (f := fun p : ℝ × ℝ => ((Real.sqrt τ : ℝ) : ℂ) *
        (F p * ((Real.exp (-(τ * c' p.1 * p.2 ^ 2)) : ℝ) : ℂ))) (fun p hp => by
      simp [hFS p hp])]
    refine setIntegral_congr_fun hSm fun p hp => ?_
    have hcp : c' p.1 = c p.1 := hc'eq p.1 (mem_prod.mp hp).1
    simp only [hg, hW τ hτ p hp, hF, hE, limitAmp, hcp, Complex.real_smul]
    push_cast
    ring
  -- step 4: Fubini
  have hstep4 : ∫ p : ℝ × ℝ, ((Real.sqrt τ : ℝ) : ℂ) *
        (F p * ((Real.exp (-(τ * c' p.1 * p.2 ^ 2)) : ℝ) : ℂ)) =
      ((Real.sqrt τ : ℝ) : ℂ) *
        ∫ t : ℝ, ∫ s : ℝ, F (t, s) * ((Real.exp (-(τ * c' t * s ^ 2)) : ℝ) : ℂ) := by
    rw [integral_const_mul]
    congr 1
    have hcont : Continuous fun p : ℝ × ℝ =>
        F p * ((Real.exp (-(τ * c' p.1 * p.2 ^ 2)) : ℝ) : ℂ) := by
      refine hFc.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_))
      exact ((continuous_const.mul (hc'c.comp continuous_fst)).mul
        (continuous_snd.pow 2)).neg
    have hcs : HasCompactSupport fun p : ℝ × ℝ =>
        F p * ((Real.exp (-(τ * c' p.1 * p.2 ^ 2)) : ℝ) : ℂ) := hFsupp.mul_right
    exact integral_prod _ (hcont.integrable_of_hasCompactSupport hcs)
  rw [hstep1, hstep2, hstep3, hstep4]

/-! ## The tube chart -/

/-- The tube chart in coordinates, `ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def tubeChartR (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (tubeX0 μ γ θ p, tubeX1 μ γ θ p)

lemma mk2_tubeChartR (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ) (p : ℝ × ℝ) :
    mk2 (tubeChartR μ γ θ p).1 (tubeChartR μ γ θ p).2 = tubeChart μ γ θ p := rfl

lemma tubeChartR_zero (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ) (t : ℝ) :
    tubeChartR μ γ θ (t, 0) = (γ t 0, γ t 1) := by
  simp [tubeChartR, tubeX0, tubeX1]

lemma mk2_tubeChartR_zero (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ) (t : ℝ) :
    mk2 (tubeChartR μ γ θ (t, 0)).1 (tubeChartR μ γ θ (t, 0)).2 = γ t := by
  rw [mk2_tubeChartR, tubeChart_zero]

variable {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}

lemma contDiff_tubeChartR (h : IsTubeGeodesic μ γ θ) : ContDiff ℝ 1 (tubeChartR μ γ θ) := by
  have hc := (h.contDiff_tubeChart).of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
  have h0 : ContDiff ℝ 1 (fun p => tubeChart μ γ θ p 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).comp hc
  have h1 : ContDiff ℝ 1 (fun p => tubeChart μ γ θ p 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).comp hc
  have : tubeChartR μ γ θ = fun p => (tubeChart μ γ θ p 0, tubeChart μ γ θ p 1) := by
    funext p; simp [tubeChartR, tubeChart, mk2]
  rw [this]
  exact h0.prodMk h1

/-- **Jacobian of the tube chart on the geodesic:** `|det DΦ(t, 0)| = e^{-2μ(γ(t))}`. -/
theorem abs_det_fderiv_tubeChartR_zero (h : IsTubeGeodesic μ γ θ) (t : ℝ) :
    |(fderiv ℝ (tubeChartR μ γ θ) (t, 0)).det| = Real.exp (-(2 * μ (γ t))) := by
  set D := fderiv ℝ (tubeChartR μ γ θ) (t, 0) with hD
  have hdiff : DifferentiableAt ℝ (tubeChartR μ γ θ) (t, 0) :=
    (contDiff_tubeChartR h).differentiable one_ne_zero _
  -- column `∂_t Φ(t, 0) = γ'(t)`
  have hcol1 : D (1, 0) = (exp (-μ (γ t)) * cos (θ t), exp (-μ (γ t)) * sin (θ t)) := by
    have hl : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
    have hc := hdiff.hasFDerivAt.comp_hasDerivAt t hl
    have hfun : (tubeChartR μ γ θ ∘ fun u : ℝ => ((u, 0) : ℝ × ℝ)) =
        fun u => (γ u 0, γ u 1) := by
      funext u; exact tubeChartR_zero μ γ θ u
    rw [hfun] at hc
    exact hc.unique ((h.hasDerivAt_coord0 t).prodMk (h.hasDerivAt_coord1 t))
  -- column `∂_s Φ(t, 0) = ν(t)`
  have hcol2 : D (0, 1) = (tubeNu0 μ γ θ t, tubeNu1 μ γ θ t) := by
    have hl : HasDerivAt (fun u : ℝ => ((t, u) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) 0 :=
      (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
    have hc := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    have h0 := hasDerivAt_quad (γ t 0) (tubeNu0 μ γ θ t) (tubeW0 μ γ θ t) 0
    have h1 := hasDerivAt_quad (γ t 1) (tubeNu1 μ γ θ t) (tubeW1 μ γ θ t) 0
    have hpair := h0.prodMk h1
    simp only [zero_mul, add_zero] at hpair
    exact hc.unique hpair
  -- determinant in the basis `(1, 0), (0, 1)`
  have hdet : D.det = exp (-μ (γ t)) * cos (θ t) * tubeNu1 μ γ θ t -
      tubeNu0 μ γ θ t * (exp (-μ (γ t)) * sin (θ t)) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
      hcol1, hcol2]
  rw [hdet]
  simp only [tubeNu0, tubeNu1]
  have hval : exp (-μ (γ t)) * cos (θ t) * (exp (-μ (γ t)) * cos (θ t)) -
      exp (-μ (γ t)) * -sin (θ t) * (exp (-μ (γ t)) * sin (θ t)) = exp (-(2 * μ (γ t))) := by
    have hcs := sin_sq_add_cos_sq (θ t)
    rw [exp_neg_two_mul]
    linear_combination (exp (-μ (γ t))) ^ 2 * hcs
  rw [hval, abs_of_pos (exp_pos _)]

/-- `|det DΦ(t, 0)| e^{2μ(Φ(t, 0))} = 1` for the tube chart. -/
lemma limitAmp_tubeChartR_zero (h : IsTubeGeodesic μ γ θ) (L : ℝ) (f : R3 → ℂ) (lam : ℝ)
    (G : ℝ × ℝ → ℂ) (t : ℝ) :
    limitAmp L μ f lam (tubeChartR μ γ θ) G (t, 0) =
      partialFourierX0 L f lam (γ t) * G (t, 0) := by
  simp only [limitAmp, fourierQ, mk2_tubeChartR_zero, abs_det_fderiv_tubeChartR_zero h t]
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp

/-- **Item (iv) along a tube geodesic.** For the tube chart of an `IsTubeGeodesic` and a beam
product as in `tendsto_beam_pair_integral`, if `G(t, 0) = κ e^{λt} √(c(t))` on
`[-T, T] ⊆ [a, b]`, and `f` vanishes on the `x₀`-lines over `γ(t)` for the other `t ∈ [a, b]`,
then `∫_{Q_L} f b₁ b₂ e^{2μ} → √π κ ∫_{-T}^{T} e^{λt} Q(γ(t)) dt`. -/
theorem tendsto_tube_beam_pair_xray (h : IsTubeGeodesic μ γ θ) {L : ℝ} (hL : 0 < L)
    {f : R3 → ℂ} (hf : Continuous f) (lam ω : ℝ) {a b δ T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hTab : Icc (-T) T ⊆ Icc a b) (hinj : InjOn (tubeChartR μ γ θ) (Icc a b ×ˢ Icc (-δ) δ))
    {G : ℝ × ℝ → ℂ} (hG : Continuous G) (hG0 : ∀ p ∉ Icc a b ×ˢ Icc (-δ) δ, G p = 0)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc a b)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcc : ∀ t ∈ Icc a b, c₀ ≤ c t) {κ : ℂ}
    (hGt : ∀ t ∈ Icc (-T) T, G (t, 0) = κ * ((Real.exp (ω * t) * Real.sqrt (c t) : ℝ) : ℂ))
    (hfγ : ∀ t ∈ Icc a b, t ∉ Icc (-T) T → ∀ x₀, f (mk3 x₀ (γ t 0) (γ t 1)) = 0)
    (hsupp : ∀ p ∈ Icc a b ×ˢ Icc (-δ) δ,
      tubeChartR μ γ θ p ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2) →
      ∀ x₀, f (mk3 x₀ (tubeChartR μ γ θ p).1 (tubeChartR μ γ θ p).2) = 0)
    {b₁ b₂ : ℝ → R3 → ℂ} (hb₁ : ∀ τ ≥ 1, Continuous (b₁ τ)) (hb₂ : ∀ τ ≥ 1, Continuous (b₂ τ))
    (W : ℝ → ℝ × ℝ → ℂ)
    (hprod : ∀ τ ≥ 1, ∀ x₀ y₁ y₂ : ℝ, b₁ τ (mk3 x₀ y₁ y₂) * b₂ τ (mk3 x₀ y₁ y₂) =
      ((Real.sqrt τ : ℝ) : ℂ) * Complex.exp (Complex.I * ((lam * x₀ : ℝ) : ℂ)) * W τ (y₁, y₂))
    (hW : ∀ τ ≥ 1, ∀ p ∈ Icc a b ×ˢ Icc (-δ) δ,
      W τ (tubeChartR μ γ θ p) = G p * ((Real.exp (-(τ * c p.1 * p.2 ^ 2)) : ℝ) : ℂ))
    (hW0 : ∀ τ ≥ 1, ∀ y ∉ tubeChartR μ γ θ '' (Icc a b ×ˢ Icc (-δ) δ), W τ y = 0) :
    Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
        f x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 (((Real.sqrt π : ℝ) : ℂ) * κ *
        ∫ t in (-T)..T, ((Real.exp (ω * t) : ℝ) : ℂ) * partialFourierX0 L f lam (γ t))) := by
  have hlim := tendsto_beam_pair_integral hL h.contDiff_mu.continuous hf lam
    (contDiff_tubeChartR h) hab hinj hG hG0 hc hc₀ hcc hsupp hb₁ hb₂ W hprod hW hW0
  convert hlim using 2
  -- identify the limit
  have hpt : ∀ t : ℝ, limitAmp L μ f lam (tubeChartR μ γ θ) G (t, 0) *
      ((Real.sqrt (π / c t) : ℝ) : ℂ) = (Icc (-T) T).indicator (fun t =>
        ((Real.sqrt π : ℝ) : ℂ) * κ *
          (((Real.exp (ω * t) : ℝ) : ℂ) * partialFourierX0 L f lam (γ t))) t := by
    intro t
    rw [limitAmp_tubeChartR_zero h]
    by_cases ht : t ∈ Icc (-T) T
    · rw [indicator_of_mem ht, hGt t ht]
      have hct : 0 < c t := hc₀.trans_le (hcc t (hTab ht))
      have hsq : Real.sqrt (c t) * Real.sqrt (π / c t) = Real.sqrt π := by
        rw [← Real.sqrt_mul hct.le, mul_div_cancel₀ _ hct.ne']
      have hsqC : ((Real.sqrt (c t) : ℝ) : ℂ) * ((Real.sqrt (π / c t) : ℝ) : ℂ) =
          ((Real.sqrt π : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hsq]
      rw [Complex.ofReal_mul]
      linear_combination (partialFourierX0 L f lam (γ t) * κ *
        ((Real.exp (ω * t) : ℝ) : ℂ)) * hsqC
    · rw [indicator_of_notMem ht]
      by_cases hab' : t ∈ Icc a b
      · have hQ : partialFourierX0 L f lam (γ t) = 0 := by
          unfold partialFourierX0
          refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans
            (by simp)
          simp [hfγ t hab' ht x₀]
        simp [hQ]
      · have hG' : G (t, 0) = 0 := hG0 _ fun hm => hab' (mem_prod.mp hm).1
        simp [hG']
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc, ← integral_const_mul]

/-- **Item (iv) along the reversed geodesic.** The transport equation gives the product
`G(t, 0) = κ e^{-λt} √(c(t))` (`gaussian_beam_cross_section_cancel`); building the tube on the
reversed geodesic `t ↦ γ(-t)` turns it into the `e^{λt}` weight of `ctaXRay`. -/
theorem tendsto_tube_beam_pair_xray_neg (h : IsTubeGeodesic μ (fun t => γ (-t)) θ) {L : ℝ}
    (hL : 0 < L) {f : R3 → ℂ} (hf : Continuous f) (lam : ℝ) {a b δ T : ℝ} (hab : a ≤ b)
    (hT : 0 ≤ T) (hTab : Icc (-T) T ⊆ Icc a b)
    (hinj : InjOn (tubeChartR μ (fun t => γ (-t)) θ) (Icc a b ×ˢ Icc (-δ) δ))
    {G : ℝ × ℝ → ℂ} (hG : Continuous G) (hG0 : ∀ p ∉ Icc a b ×ˢ Icc (-δ) δ, G p = 0)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc a b)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcc : ∀ t ∈ Icc a b, c₀ ≤ c t) {κ : ℂ}
    (hGt : ∀ t ∈ Icc (-T) T,
      G (t, 0) = κ * ((Real.exp (-lam * t) * Real.sqrt (c t) : ℝ) : ℂ))
    (hfγ : ∀ t ∈ Icc a b, t ∉ Icc (-T) T → ∀ x₀, f (mk3 x₀ (γ (-t) 0) (γ (-t) 1)) = 0)
    (hsupp : ∀ p ∈ Icc a b ×ˢ Icc (-δ) δ,
      tubeChartR μ (fun t => γ (-t)) θ p ∉ Ioc (-L / 2) (L / 2) ×ˢ Ioc (-L / 2) (L / 2) →
      ∀ x₀, f (mk3 x₀ (tubeChartR μ (fun t => γ (-t)) θ p).1
        (tubeChartR μ (fun t => γ (-t)) θ p).2) = 0)
    {b₁ b₂ : ℝ → R3 → ℂ} (hb₁ : ∀ τ ≥ 1, Continuous (b₁ τ)) (hb₂ : ∀ τ ≥ 1, Continuous (b₂ τ))
    (W : ℝ → ℝ × ℝ → ℂ)
    (hprod : ∀ τ ≥ 1, ∀ x₀ y₁ y₂ : ℝ, b₁ τ (mk3 x₀ y₁ y₂) * b₂ τ (mk3 x₀ y₁ y₂) =
      ((Real.sqrt τ : ℝ) : ℂ) * Complex.exp (Complex.I * ((lam * x₀ : ℝ) : ℂ)) * W τ (y₁, y₂))
    (hW : ∀ τ ≥ 1, ∀ p ∈ Icc a b ×ˢ Icc (-δ) δ,
      W τ (tubeChartR μ (fun t => γ (-t)) θ p) =
        G p * ((Real.exp (-(τ * c p.1 * p.2 ^ 2)) : ℝ) : ℂ))
    (hW0 : ∀ τ ≥ 1, ∀ y ∉ tubeChartR μ (fun t => γ (-t)) θ '' (Icc a b ×ˢ Icc (-δ) δ),
      W τ y = 0) :
    Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
        f x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 (((Real.sqrt π : ℝ) : ℂ) * κ *
        ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) * partialFourierX0 L f lam (γ t))) := by
  have hlim := tendsto_tube_beam_pair_xray h hL hf lam (-lam) hab hT hTab hinj hG hG0 hc hc₀ hcc
    hGt hfγ hsupp hb₁ hb₂ W hprod hW hW0
  convert hlim using 2
  congr 1
  have hneg := intervalIntegral.integral_comp_neg (a := -T) (b := T)
    (fun t => ((Real.exp (lam * t) : ℝ) : ℂ) * partialFourierX0 L f lam (γ t))
  rw [neg_neg] at hneg
  refine hneg.symm.trans (intervalIntegral.integral_congr fun t _ => ?_)
  rw [show lam * -t = -lam * t by ring]

end MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D
