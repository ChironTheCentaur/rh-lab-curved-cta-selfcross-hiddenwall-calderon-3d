/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D

/-!
# `L²` bounds for tube-supported functions by change of variables (DKSU rung 3b-3c)

* `splitR3`: the volume-preserving split `R3 ≃ ℝ × R2`, `x ↦ (x₀, yz2 x)`.
* `setIntegral_box_comp_yz2_le`: `∫_{Q_L} k(yz2 x) dx ≤ L ∫_{R2} k` for integrable `k ≥ 0`.
* `setIntegral_image_le`: the tube change of variables `∫_{Φ(S)} g ≤ J ∫_S g ∘ Φ`.
* `weighted_integral_le_of_tube`: if `F` vanishes off the tube `Φ(S)` and `‖F x‖ ≤ f(Θ(yz2 x))`
  on it, then `∫_{Q_L} ‖F‖² e^{2μ} ≤ K L ∫_S f²` with `K` independent of `F` and `f`.
* `cutBeam_L2_le`, `cutBeam_L2_bounds`, `cutBeam_beam_bounds`, `star_cutBeam_beam_bounds`:
  items (i)–(iii) of `HasCTABeamPairs` for both beams (`b₁ = cutBeam τ λ …` for `P_τ`,
  `b₂ = conj (cutBeam τ 0 …)` for `P_{−τ}`), potential term included, from the Gaussian moments
  `fermi_gaussian_beam_L2_residual` and `integral_gaussian`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D

open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
open scoped RealInnerProductSpace

/-! ## The split `R3 ≃ ℝ × R2` -/

/-- The measurable split `x ↦ (x₀, (x₁, x₂))`. -/
noncomputable def splitR3 : R3 ≃ᵐ ℝ × R2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

lemma splitR3_apply (x : R3) : splitR3 x = (x 0, yz2 x) := by
  refine Prod.ext rfl ?_
  ext j
  fin_cases j <;> rfl

lemma measurePreserving_splitR3 : MeasurePreserving splitR3 := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact h3.comp (h2.comp h1)

/-! ## The split `ℝ × ℝ ≃ R2` -/

/-- The measurable equivalence `(t, s) ↦ mk2 t s`. -/
noncomputable def pairR2 : ℝ × ℝ ≃ᵐ R2 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma pairR2_symm_apply (y : R2) : pairR2.symm y = (y 0, y 1) := rfl

lemma measurePreserving_pairR2 : MeasurePreserving pairR2 :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

/-! ## Fubini on the box -/

private lemma integrableOn_box_real' (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) volume := by
  have hsub : boxSetND b3 L ⊆
      boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2)) := by
    intro x hx
    refine ⟨fun j => ⟪b3 j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
    rw [boxCoordEquiv_apply]
    have hrepr : WithLp.toLp 2 (fun j => ⟪b3 j, x⟫) = b3.repr x := by
      ext j; rw [b3.repr_apply_apply]
    rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
  have hK : IsCompact
      (boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (b3.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)))
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

lemma mem_Ioc_of_mem_box {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 L) :
    x 0 ∈ Set.Ioc (-L / 2) (L / 2) := by
  have h := hx 0
  simpa [b3, EuclideanSpace.inner_single_left] using h

/-- **Fubini on `Q_L`:** for integrable `k ≥ 0` on `R2`, `k ∘ yz2` is integrable on `Q_L` and
`∫_{Q_L} k(yz2 x) dx ≤ L ∫ k`. -/
theorem setIntegral_box_comp_yz2_le {L : ℝ} (hL : 0 ≤ L) {k : R2 → ℝ} (hk : Integrable k)
    (hk0 : ∀ y, 0 ≤ k y) :
    IntegrableOn (fun x => k (yz2 x)) (boxSetND b3 L) ∧
      ∫ x in boxSetND b3 L, k (yz2 x) ≤ L * ∫ y, k y := by
  set I : Set ℝ := Set.Ioc (-L / 2) (L / 2)
  have hI : Integrable (I.indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have hg : Integrable (fun q : ℝ × R2 => I.indicator (fun _ => (1 : ℝ)) q.1 * k q.2) :=
    hI.mul_prod hk
  have hf : Integrable (fun x : R3 => I.indicator (fun _ => (1 : ℝ)) (x 0) * k (yz2 x)) := by
    have := (measurePreserving_splitR3.integrable_comp_emb
      splitR3.measurableEmbedding).mpr hg
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [Function.comp, splitR3_apply]
  have hval : ∫ x : R3, I.indicator (fun _ => (1 : ℝ)) (x 0) * k (yz2 x) = L * ∫ y, k y := by
    have h1 := measurePreserving_splitR3.integral_comp'
      (fun q : ℝ × R2 => I.indicator (fun _ => (1 : ℝ)) q.1 * k q.2)
    simp only [splitR3_apply] at h1
    rw [h1]
    refine (integral_prod_mul (μ := volume) (ν := volume)
      (I.indicator fun _ => (1 : ℝ)) k).trans ?_
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
    rw [Real.volume_real_Ioc_of_le (by linarith)]
    ring
  have heq : Set.EqOn (fun x => k (yz2 x))
      (fun x : R3 => I.indicator (fun _ => (1 : ℝ)) (x 0) * k (yz2 x)) (boxSetND b3 L) :=
    fun x hx => by
      dsimp only
      rw [Set.indicator_of_mem (show x 0 ∈ I from mem_Ioc_of_mem_box hx), one_mul]
  have hon : IntegrableOn (fun x => k (yz2 x)) (boxSetND b3 L) :=
    (hf.integrableOn).congr_fun heq.symm (measurableSet_boxSetND b3 L)
  refine ⟨hon, ?_⟩
  rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) heq, ← hval]
  refine setIntegral_le_integral hf (Eventually.of_forall fun x => ?_)
  exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (hk0 _)

/-! ## Change of variables along the tube chart -/

/-- **Tube change of variables:** for `Φ` of class `C¹`, injective on a compact measurable `S`,
there is `J` with `∫_{Φ(S)} g ≤ J ∫_S g ∘ Φ` for every `g ≥ 0` continuous on `Φ(S)`. -/
theorem setIntegral_image_le {Φ : ℝ × ℝ → R2} (hΦ : ContDiff ℝ 1 Φ) {S : Set (ℝ × ℝ)}
    (hSc : IsCompact S) (hSm : MeasurableSet S) (hinj : Set.InjOn Φ S) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ g : R2 → ℝ, (∀ y, 0 ≤ g y) → ContinuousOn g (Φ '' S) →
      ∫ y in Φ '' S, g y ≤ J * ∫ p in S, g (Φ p) := by
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun p => pairR2.symm (Φ p)
  have hΨ : ContDiff ℝ 1 Ψ := by
    have : Ψ = fun p => ((Φ p) 0, (Φ p) 1) := funext fun p => pairR2_symm_apply _
    rw [this]
    exact ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp hΦ).prodMk
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp hΦ)
  have hΨinj : Set.InjOn Ψ S := fun p hp q hq h => hinj hp hq (pairR2.symm.injective h)
  have hdet : Continuous fun p => (fderiv ℝ Ψ p).det :=
    ContinuousLinearMap.continuous_det.comp (hΨ.continuous_fderiv (by norm_num))
  obtain ⟨J, hJ⟩ := hSc.exists_bound_of_continuousOn hdet.abs.continuousOn
  refine ⟨max J 0, le_max_right _ _, fun g hg0 hgc => ?_⟩
  have himg : Φ '' S = pairR2 '' (Ψ '' S) := by
    rw [Set.image_image]; simp [Ψ]
  rw [himg, measurePreserving_pairR2.setIntegral_image_emb pairR2.measurableEmbedding,
    integral_image_eq_integral_abs_det_fderiv_smul volume hSm
      (fun p _ => ((hΨ.differentiable (by norm_num)) p).hasFDerivAt.hasFDerivWithinAt) hΨinj]
  have hgΦ : ContinuousOn (fun p => g (Φ p)) S :=
    hgc.comp hΦ.continuous.continuousOn (Set.mapsTo_image Φ S)
  have hl : IntegrableOn (fun p => |(fderiv ℝ Ψ p).det| • g (pairR2 (Ψ p))) S := by
    have h2 : ContinuousOn (fun p => |(fderiv ℝ Ψ p).det| * g (Φ p)) S :=
      hdet.abs.continuousOn.mul hgΦ
    refine (h2.integrableOn_compact hSc).congr_fun (fun p _ => ?_) hSm
    simp [Ψ, smul_eq_mul]
  have hr : IntegrableOn (fun p => max J 0 * g (Φ p)) S :=
    (continuousOn_const.mul hgΦ).integrableOn_compact hSc
  rw [← integral_const_mul]
  refine setIntegral_mono_on hl hr hSm fun p hp => ?_
  simp only [Ψ, MeasurableEquiv.apply_symm_apply, smul_eq_mul]
  have := hJ p hp
  rw [Real.norm_eq_abs, abs_abs] at this
  exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (hg0 _)

/-! ## The weighted `L²` bound -/

/-- **Weighted `L²` bound for functions supported in the tube.** -/
theorem weighted_integral_le_of_tube {L : ℝ} (hL : 0 ≤ L) {μ : R2 → ℝ} (hμ : Continuous μ)
    {Φ : ℝ × ℝ → R2} (hΦ : ContDiff ℝ 1 Φ) {S : Set (ℝ × ℝ)} (hSc : IsCompact S)
    (hSm : MeasurableSet S) (hinj : Set.InjOn Φ S) {Θ : R2 → ℝ × ℝ}
    (hΘ : ContinuousOn Θ (Φ '' S)) (hleft : ∀ p ∈ S, Θ (Φ p) = p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : R3 → ℂ) (f : ℝ × ℝ → ℝ), Continuous F → ContinuousOn f S →
      (∀ x ∈ boxSetND b3 L, yz2 x ∉ Φ '' S → F x = 0) →
      (∀ x ∈ boxSetND b3 L, yz2 x ∈ Φ '' S → ‖F x‖ ≤ f (Θ (yz2 x))) →
      ∫ x in boxSetND b3 L, ‖F x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤
        K * L * ∫ p in S, f p ^ 2 := by
  obtain ⟨J, hJ0, hJ⟩ := setIntegral_image_le hΦ hSc hSm hinj
  have hKc : IsCompact (Φ '' S) := hSc.image hΦ.continuous
  have he : Continuous fun y => Real.exp (2 * μ y) :=
    Real.continuous_exp.comp (continuous_const.mul hμ)
  obtain ⟨E, hE⟩ := hKc.exists_bound_of_continuousOn he.continuousOn
  set E' := max E 0
  refine ⟨J * E', mul_nonneg hJ0 (le_max_right _ _), fun F f hF hf hF0 hFb => ?_⟩
  have hmaps : Set.MapsTo Θ (Φ '' S) S := by
    rintro _ ⟨p, hp, rfl⟩; rw [hleft p hp]; exact hp
  set g : R2 → ℝ := fun y => Real.exp (2 * μ y) * f (Θ y) ^ 2
  have hgc : ContinuousOn g (Φ '' S) :=
    he.continuousOn.mul ((hf.comp hΘ hmaps).pow 2)
  set k : R2 → ℝ := (Φ '' S).indicator g
  have hk0 : ∀ y, 0 ≤ k y := fun y =>
    Set.indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) y
  have hKm : MeasurableSet (Φ '' S) := hKc.isClosed.measurableSet
  have hk : Integrable k :=
    (integrable_indicator_iff hKm).mpr (hgc.integrableOn_compact hKc)
  obtain ⟨hon, hfub⟩ := setIntegral_box_comp_yz2_le hL hk hk0
  have hpt : ∀ x ∈ boxSetND b3 L, ‖F x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤ k (yz2 x) :=
      fun x hxb => by
    by_cases hx : yz2 x ∈ Φ '' S
    · simp only [k, Set.indicator_of_mem hx, g]
      have h1 := hFb x hxb hx
      have h2 : ‖F x‖ ^ 2 ≤ f (Θ (yz2 x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [Real.exp_pos (2 * μ (yz2 x))]
    · simp [k, Set.indicator_of_notMem hx, hF0 x hxb hx]
  have hlhs : IntegrableOn (fun x => ‖F x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) (boxSetND b3 L) :=
    integrableOn_box_real' L ((hF.norm.pow 2).mul (he.comp contDiff_yz2.continuous))
  have step1 := setIntegral_mono_on hlhs hon (measurableSet_boxSetND b3 L) hpt
  have step2 : ∫ y, k y = ∫ y in Φ '' S, g y := integral_indicator hKm
  have step3 := hJ g (fun y => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hgc
  have hgΦ : ∀ p ∈ S, g (Φ p) ≤ E' * f p ^ 2 := fun p hp => by
    simp only [g, hleft p hp]
    have h := hE (Φ p) ⟨p, hp, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
    exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (sq_nonneg _)
  have hfc : ContinuousOn (fun p => f p ^ 2) S := hf.pow 2
  have hgΦc : ContinuousOn (fun p => g (Φ p)) S :=
    hgc.comp hΦ.continuous.continuousOn (Set.mapsTo_image Φ S)
  have step4 : ∫ p in S, g (Φ p) ≤ E' * ∫ p in S, f p ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hgΦc.integrableOn_compact hSc)
      ((continuousOn_const.mul hfc).integrableOn_compact hSc) hSm hgΦ
  have hJ4 := mul_le_mul_of_nonneg_left step4 hJ0
  calc ∫ x in boxSetND b3 L, ‖F x‖ ^ 2 * Real.exp (2 * μ (yz2 x))
      ≤ ∫ x in boxSetND b3 L, k (yz2 x) := step1
    _ ≤ L * ∫ y, k y := hfub
    _ ≤ L * (J * (E' * ∫ p in S, f p ^ 2)) := by
        rw [step2]; exact mul_le_mul_of_nonneg_left (step3.trans hJ4) hL
    _ = J * E' * L * ∫ p in S, f p ^ 2 := by ring

/-! ## Gaussian integrals over the strip -/

lemma integrable_pow_mul_gauss (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2) := by
  refine (integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ)) (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)).congr (Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast]

/-- A function of `s` alone integrates over the strip as `(b − a) ∫_{[−δ, δ]}`, and the latter is
at most the integral over `ℝ`. -/
lemma setIntegral_strip_le {a b δ : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : Integrable g)
    (hg0 : ∀ s, 0 ≤ g s) :
    ∫ p in Set.Icc a b ×ˢ Set.Icc (-δ) δ, g p.2 ≤ (b - a) * ∫ s, g s := by
  have h1 : ∫ p in Set.Icc a b ×ˢ Set.Icc (-δ) δ, g p.2 =
      (b - a) * ∫ s in Set.Icc (-δ) δ, g s := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have := integral_prod_mul (μ := volume.restrict (Set.Icc a b))
      (ν := volume.restrict (Set.Icc (-δ) δ)) (fun _ : ℝ => (1 : ℝ)) g
    simp only [one_mul] at this
    rw [this, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real, Real.volume_Icc, hab]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact setIntegral_le_integral hg (Eventually.of_forall hg0)

/-- The squared residual profile is integrable. -/
lemma integrable_sq_residual_profile {c τ M₂ M₁ M₀ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    Integrable fun s : ℝ => (τ ^ (1 / 4 : ℝ) * (M₂ * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀) *
      Real.exp (-c * τ * s ^ 2)) ^ 2 := by
  have hb : 0 < 2 * c * τ := by positivity
  have hG : Integrable fun s : ℝ => 3 * τ ^ (1 / 2 : ℝ) *
      ((M₂ ^ 2 * τ ^ 4) * (s ^ 6 * Real.exp (-(2 * c * τ) * s ^ 2)) +
        (M₁ ^ 2 * τ ^ 2) * (s ^ 2 * Real.exp (-(2 * c * τ) * s ^ 2)) +
        M₀ ^ 2 * (s ^ 0 * Real.exp (-(2 * c * τ) * s ^ 2))) :=
    (((integrable_pow_mul_gauss 6 hb).const_mul _).add
      ((integrable_pow_mul_gauss 2 hb).const_mul _) |>.add
      ((integrable_pow_mul_gauss 0 hb).const_mul _)).const_mul _
  refine hG.mono' ?_ (Eventually.of_forall fun s => ?_)
  · exact (Continuous.pow (by fun_prop) 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq3 : (M₂ * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀) ^ 2 ≤
        3 * (M₂ * τ ^ 2 * |s| ^ 3) ^ 2 + 3 * (M₁ * τ * |s|) ^ 2 + 3 * M₀ ^ 2 := by
      nlinarith [sq_nonneg (M₂ * τ ^ 2 * |s| ^ 3 - M₁ * τ * |s|),
        sq_nonneg (M₁ * τ * |s| - M₀), sq_nonneg (M₀ - M₂ * τ ^ 2 * |s| ^ 3)]
    have hτ14 : (τ ^ (1 / 4 : ℝ)) ^ 2 = τ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ.le]; norm_num
    have hexp2 : (Real.exp (-c * τ * s ^ 2)) ^ 2 = Real.exp (-(2 * c * τ) * s ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hs6 : (|s| ^ 3) ^ 2 = s ^ 6 := by
      rw [← pow_mul, show 3 * 2 = 6 by norm_num, show 6 = 2 * 3 by norm_num, pow_mul,
        sq_abs, ← pow_mul]
    have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
    rw [mul_pow, mul_pow, hτ14, hexp2]
    have hE : 0 ≤ Real.exp (-(2 * c * τ) * s ^ 2) := (Real.exp_pos _).le
    have hT : 0 ≤ τ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hτ.le _
    calc τ ^ (1 / 2 : ℝ) * (M₂ * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀) ^ 2 *
          Real.exp (-(2 * c * τ) * s ^ 2)
        ≤ τ ^ (1 / 2 : ℝ) *
            (3 * (M₂ * τ ^ 2 * |s| ^ 3) ^ 2 + 3 * (M₁ * τ * |s|) ^ 2 + 3 * M₀ ^ 2) *
            Real.exp (-(2 * c * τ) * s ^ 2) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow, hs6, hs2]; ring

/-! ## Items (i)–(iii) for the cut-off beam -/

open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D

section Assembly

variable {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2} {a b δ C C₂ : ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ}
  {V : Set R2}

private lemma injOn_of_left_inv (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) :
    Set.InjOn Φ (Set.Icc a b ×ˢ Set.Icc (-δ) δ) := fun p hp q hq h => by
  rw [← hT.left_inv p hp, ← hT.left_inv q hq, h]

private lemma continuousOn_inv (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) :
    ContinuousOn Θ (Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) :=
  hT.contDiffOn.continuousOn.mono hT.image_subset

private lemma mem_strip_of_mem_image (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) {y : R2}
    (hy : y ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)) :
    Θ y ∈ Set.Icc a b ×ˢ Set.Icc (-δ) δ := by
  obtain ⟨p, hp, rfl⟩ := hy
  rw [hT.left_inv p hp]; exact hp

/-- **Item (ii):** the cut beam is bounded in `L²(Q_L, e^{2μ})` uniformly in `τ ≥ 1`. -/
theorem cutBeam_L2_le (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) (hΦ : ContDiff ℝ 1 Φ)
    (hμ : Continuous μ) {L : ℝ} (hL : 0 ≤ L) (hab : a ≤ b)
    {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0) {lam c₀ Mα : ℝ} (hc₀ : 0 < c₀)
    (hIm : ∀ t ∈ Set.Icc a b, c₀ ≤ (H t).im) (hαb : ∀ t ∈ Set.Icc a b, ‖A t‖ ≤ Mα)
    (hχ0 : ∀ s, |χ s| ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, 1 ≤ τ →
      Real.sqrt (∫ x in boxSetND b3 L,
        ‖cutBeam τ lam H χ A Θ V x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B := by
  set S := Set.Icc a b ×ˢ Set.Icc (-δ) δ with hSdef
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨K₁, hK₁, hK₁b⟩ := weighted_integral_le_of_tube hL hμ hΦ hSc hSm
    (injOn_of_left_inv hT) (continuousOn_inv hT) hT.left_inv
  have hMα : 0 ≤ Mα := (norm_nonneg _).trans (hαb a ⟨le_rfl, hab⟩)
  set B := Real.sqrt (K₁ * L * ((b - a) * (Mα ^ 2 * Real.sqrt (Real.pi / c₀))))
  refine ⟨B, Real.sqrt_nonneg _, fun τ hτ1 => ?_⟩
  have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hcont := contDiff_cutBeam hT hΦ.continuous (τ := τ) (lam := lam) hH hχ hA hχs hAs
  set f : ℝ × ℝ → ℝ := fun p => τ ^ (1 / 4 : ℝ) * Mα * Real.exp (-(c₀ / 2) * τ * p.2 ^ 2)
  have hfc : ContinuousOn f S := (Continuous.continuousOn (by fun_prop))
  have hb := hK₁b (cutBeam τ lam H χ A Θ V) f hcont.continuous hfc
    (fun x _ hx => cutBeam_eq_zero hT hχs hAs hx) (fun x _ hx => by
      have hp := mem_strip_of_mem_image hT hx
      rw [norm_cutBeam hT hτ.le hx]
      simp only [f]
      have h1 : |χ (Θ (yz2 x)).2| * ‖A (Θ (yz2 x)).1‖ ≤ Mα := by
        have := hαb _ hp.1
        nlinarith [hχ0 (Θ (yz2 x)).2, abs_nonneg (χ (Θ (yz2 x)).2), norm_nonneg (A (Θ (yz2 x)).1)]
      have h2 : Real.exp (-(τ * (H (Θ (yz2 x)).1).im * (Θ (yz2 x)).2 ^ 2 / 2)) ≤
          Real.exp (-(c₀ / 2) * τ * (Θ (yz2 x)).2 ^ 2) := by
        apply Real.exp_le_exp.mpr
        have := hIm _ hp.1
        have : 0 ≤ τ * (Θ (yz2 x)).2 ^ 2 := by positivity
        nlinarith
      have hT4 : 0 ≤ τ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hτ.le _
      calc τ ^ (1 / 4 : ℝ) * (|χ (Θ (yz2 x)).2| * ‖A (Θ (yz2 x)).1‖ *
            Real.exp (-(τ * (H (Θ (yz2 x)).1).im * (Θ (yz2 x)).2 ^ 2 / 2)))
          ≤ τ ^ (1 / 4 : ℝ) * (Mα * Real.exp (-(c₀ / 2) * τ * (Θ (yz2 x)).2 ^ 2)) := by
            gcongr
        _ = _ := by ring)
  have hint : ∫ p in S, f p ^ 2 ≤ (b - a) * (Mα ^ 2 * Real.sqrt (Real.pi / c₀)) := by
    have hg : Integrable fun s : ℝ => (τ ^ (1 / 4 : ℝ) * Mα *
        Real.exp (-(c₀ / 2) * τ * s ^ 2)) ^ 2 := by
      have := (integrable_exp_neg_mul_sq (b := c₀ * τ) (by positivity)).const_mul
        ((τ ^ (1 / 4 : ℝ) * Mα) ^ 2)
      refine this.congr (Eventually.of_forall fun s => ?_)
      have e : Real.exp (-(c₀ / 2) * τ * s ^ 2) ^ 2 = Real.exp (-(c₀ * τ) * s ^ 2) := by
        rw [← Real.exp_nat_mul]; ring_nf
      simp only
      rw [mul_pow _ (Real.exp _) 2, e]
    refine (setIntegral_strip_le hab hg (fun s => sq_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by linarith)
    have hτ14 : (τ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt τ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ.le]; norm_num
    calc ∫ s : ℝ, (τ ^ (1 / 4 : ℝ) * Mα * Real.exp (-(c₀ / 2) * τ * s ^ 2)) ^ 2
        = ∫ s : ℝ, (τ ^ (1 / 4 : ℝ) * Mα) ^ 2 * Real.exp (-(c₀ * τ) * s ^ 2) := by
          congr 1; funext s
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
          congr 2; ring
      _ = (τ ^ (1 / 4 : ℝ) * Mα) ^ 2 * Real.sqrt (Real.pi / (c₀ * τ)) := by
          rw [integral_const_mul, integral_gaussian]
      _ = Mα ^ 2 * Real.sqrt (Real.pi / c₀) := by
          rw [mul_pow, hτ14, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ c₀ * τ),
            Real.sqrt_mul hc₀.le, Real.sqrt_div' _ hc₀.le]
          have : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
          field_simp
  refine Real.sqrt_le_sqrt (hb.trans ?_)
  exact mul_le_mul_of_nonneg_left hint (by positivity)

/-- **Rung 3b-3 items (i)–(iii) for the cut-off curved CTA Gaussian beam.** Under the inverse-chart
hypothesis, uniform Riccati/amplitude bounds on `[a, b]` with `Im H ≥ c₀ > 0`, cutoff bounds, and
the transport equation for `A` at every tube point seen from `Q_{2L}`:
for `τ ≥ 1`, `b_τ` is `C²`, `‖b_τ‖_{L²(Q_L, e^{2μ})} ≤ B` and
`‖P_τ b_τ‖_{L²(Q_{2L}, e^{2μ})} ≤ C' √τ`, with `B`, `C'` independent of `τ`. -/
theorem cutBeam_L2_bounds (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) (hΦ : ContDiff ℝ 1 Φ)
    (hμ : Continuous μ) {L : ℝ} (hL : 0 < L) (hab : a ≤ b) (hδ : 0 < δ) (hC : 0 ≤ C)
    {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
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
    (hχ2 : ∀ s, |deriv (deriv χ) s| ≤ Kχ2)
    (htr : ∀ x ∈ boxSetND b3 (2 * L), yz2 x ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ) →
      2 * deriv A (Θ (yz2 x)).1 + (H (Θ (yz2 x)).1 + 2 * (lam : ℂ)) * A (Θ (yz2 x)).1 = 0) :
    ∃ B C' : ℝ, 0 ≤ B ∧ 0 ≤ C' ∧ ∀ τ : ℝ, 1 ≤ τ →
      ContDiff ℝ 2 (cutBeam τ lam H χ A Θ V) ∧
      Real.sqrt (∫ x in boxSetND b3 L,
        ‖cutBeam τ lam H χ A Θ V x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B ∧
      Real.sqrt (∫ x in boxSetND b3 (2 * L),
        ‖ctaCarlemanOp μ τ (cutBeam τ lam H χ A Θ V) x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
          C' * Real.sqrt τ := by
  set S := Set.Icc a b ×ˢ Set.Icc (-δ) δ with hSdef
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hinj := injOn_of_left_inv hT
  have hΘc := continuousOn_inv hT
  obtain ⟨K₂, hK₂, hK₂b⟩ := weighted_integral_le_of_tube (by linarith : (0 : ℝ) ≤ 2 * L) hμ hΦ
    hSc hSm hinj hΘc hT.left_inv
  -- the residual constants
  set M₂ := eikConst C δ MH Mβ * Mα
  set M₁ := 2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα +
    2 * sGradConst C δ MH Mβ * Kχ * Mα
  set M₀ := resConst0 C δ Mβ lam Mα Mα' Mα'' + cutConst0 C C₂ δ Kχ Kχ2 Mα Mα'
  set c := c₀ / 2
  have hc : 0 < c := by positivity
  set K₀ := (3 * M₂ ^ 2 * (6 / c ^ 3) + 3 * M₁ ^ 2 * (1 / c) + 3 * M₀ ^ 2) *
    Real.sqrt (Real.pi / c)
  have hK₀ : 0 ≤ K₀ := by positivity
  -- `Mα ≥ 0` unless the strip is empty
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
  obtain ⟨B, hB0, hB⟩ := cutBeam_L2_le (lam := lam) hT hΦ hμ hL.le hab hH hA hχ hχs hAs hc₀
    hIm hαb hχ0
  set C' := Real.sqrt (K₂ * (2 * L) * ((b - a) * K₀))
  refine ⟨B, C', hB0, Real.sqrt_nonneg _, fun τ hτ1 => ?_⟩
  have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hcont := contDiff_cutBeam hT hΦ.continuous (τ := τ) (lam := lam) hH hχ hA hχs hAs
  refine ⟨hcont, ?_, ?_⟩
  · exact hB τ hτ1
  · -- item (iii)
    obtain ⟨Cf, _, hfermi⟩ := fermi_gaussian_beam_L2_residual (a := a) (b := b) (c := c)
      (M₂ := M₂) (M₁ := M₁) (M₀ := M₀) hab hc hM₂ hM₁ hM₀
    set g : ℝ → ℝ := fun s => τ ^ (1 / 4 : ℝ) * (M₂ * τ ^ 2 * |s| ^ 3 + M₁ * τ * |s| + M₀) *
      Real.exp (-c * τ * s ^ 2)
    set f : ℝ × ℝ → ℝ := fun p => g p.2
    have hgc : Continuous g := by fun_prop
    have hfc : ContinuousOn f S := (hgc.comp continuous_snd).continuousOn
    have hPc : Continuous (ctaCarlemanOp μ τ (cutBeam τ lam H χ A Θ V)) := by
      exact continuous_ctaCarlemanOp hμ τ hcont
    have hb := hK₂b (ctaCarlemanOp μ τ (cutBeam τ lam H χ A Θ V)) f hPc hfc
      (fun x _ hx => ctaCarlemanOp_cutBeam_eq_zero hT hΦ.continuous hχs hAs hx)
      (fun x hxb hx => by
        have hp := mem_strip_of_mem_image hT hx
        have h := norm_ctaCarlemanOp_cutBeam_tube_le hT hH hA hχ hτ.le hx hC
          (hric _ hp.1) (htr x hxb hx) (hHb _ hp.1) (hβ _ hp.1) (hH2 _ hp.1) (hIm _ hp.1)
          (hαb _ hp.1) (hα1 _ hp.1) (hα2 _ hp.1) hKχ (hχ0 _) (hχ1 _) (hχ2 _)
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

/-- **Adding the potential:** `‖P_τ b − q b‖_{L²(Q_{2L}, e^{2μ})} ≤ C √τ` for `τ ≥ 1`, from
`‖P_τ b‖ ≤ C' √τ` and `‖b‖ ≤ B₂` on `Q_{2L}` and `‖q‖ ≤ M` there. -/
lemma wNorm_sub_potential_le {L M B₂ C' τ : ℝ} (hM : 0 ≤ M) (hτ : 1 ≤ τ) {μ : R2 → ℝ}
    (hμ : Continuous μ) {Pb q b : R3 → ℂ} (hPb : Continuous Pb) (hq : Continuous q)
    (hb : Continuous b) (hq_bd : ∀ x ∈ boxSetND b3 L, ‖q x‖ ≤ M)
    (hP : Real.sqrt (∫ x in boxSetND b3 L, ‖Pb x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
      C' * Real.sqrt τ)
    (hB : Real.sqrt (∫ x in boxSetND b3 L, ‖b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B₂) :
    Real.sqrt (∫ x in boxSetND b3 L, ‖Pb x - q x * b x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
      (C' + M * B₂) * Real.sqrt τ := by
  have h := sqrt_weighted_integral_sub_mul_le hM hμ hPb hq hb hq_bd
  have h1 : 1 ≤ Real.sqrt τ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ
  have hB0 : 0 ≤ B₂ := (Real.sqrt_nonneg _).trans hB
  have h2 : M * B₂ ≤ M * B₂ * Real.sqrt τ := le_mul_of_one_le_right (by positivity) h1
  nlinarith [mul_le_mul_of_nonneg_left hB hM]

/-- **Items (i)–(iii) of `HasCTABeamPairs` for the first beam, potential included:** under the
hypotheses of `cutBeam_L2_bounds` and a potential `q` with `‖q‖ ≤ M_q` on `Q_{2L}`, for `τ ≥ 1`:
`b_τ ∈ C²`, `‖b_τ‖_{L²(Q_L, e^{2μ})} ≤ B`, `‖P_τ b_τ − q b_τ‖_{L²(Q_{2L}, e^{2μ})} ≤ C √τ`. -/
theorem cutBeam_beam_bounds (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hΦ : ContDiff ℝ 1 Φ) (hμ : Continuous μ) {L : ℝ} (hL : 0 < L) (hab : a ≤ b) (hδ : 0 < δ)
    (hC : 0 ≤ C) {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0)
    {MH Mβ MH2 c₀ Mα Mα' Mα'' Kχ Kχ2 : ℝ} (hc₀ : 0 < c₀)
    (hric : ∀ t ∈ Set.Icc a b, deriv H t = -(H t ^ 2 + β t))
    (hHb : ∀ t ∈ Set.Icc a b, ‖H t‖ ≤ MH) (hβ : ∀ t ∈ Set.Icc a b, |β t| ≤ Mβ)
    (hH2 : ∀ t ∈ Set.Icc a b, ‖deriv (deriv H) t‖ ≤ MH2)
    (hIm : ∀ t ∈ Set.Icc a b, c₀ ≤ (H t).im)
    (hαb : ∀ t ∈ Set.Icc a b, ‖A t‖ ≤ Mα) (hα1 : ∀ t ∈ Set.Icc a b, ‖deriv A t‖ ≤ Mα')
    (hα2 : ∀ t ∈ Set.Icc a b, ‖deriv (deriv A) t‖ ≤ Mα'') (hKχ : 0 ≤ Kχ)
    (hχ0 : ∀ s, |χ s| ≤ 1) (hχ1 : ∀ s, |deriv χ s| ≤ Kχ * |s|)
    (hχ2 : ∀ s, |deriv (deriv χ) s| ≤ Kχ2)
    {q : R3 → ℂ} (hq : Continuous q) {Mq : ℝ} (hMq : 0 ≤ Mq)
    (hqb : ∀ x ∈ boxSetND b3 (2 * L), ‖q x‖ ≤ Mq)
    {lam : ℝ}
    (htr : ∀ x ∈ boxSetND b3 (2 * L), yz2 x ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ) →
      2 * deriv A (Θ (yz2 x)).1 + (H (Θ (yz2 x)).1 + 2 * (lam : ℂ)) * A (Θ (yz2 x)).1 = 0) :
    ∃ B C' : ℝ, 0 ≤ B ∧ 0 ≤ C' ∧ ∀ τ : ℝ, 1 ≤ τ →
      ContDiff ℝ 2 (cutBeam τ lam H χ A Θ V) ∧
      Real.sqrt (∫ x in boxSetND b3 L,
        ‖cutBeam τ lam H χ A Θ V x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B ∧
      Real.sqrt (∫ x in boxSetND b3 (2 * L),
        ‖ctaCarlemanOp μ τ (cutBeam τ lam H χ A Θ V) x - q x * cutBeam τ lam H χ A Θ V x‖ ^ 2 *
          Real.exp (2 * μ (yz2 x))) ≤ C' * Real.sqrt τ := by
  obtain ⟨B, C', hB0, hC'0, h⟩ := cutBeam_L2_bounds hT hΦ hμ hL hab hδ hC hH hA hχ hχs hAs hc₀
    hric hHb hβ hH2 hIm hαb hα1 hα2 hKχ hχ0 hχ1 hχ2 htr
  obtain ⟨B₂, hB₂0, hB₂⟩ := cutBeam_L2_le (lam := lam) hT hΦ hμ (by linarith : (0 : ℝ) ≤ 2 * L)
    hab hH hA hχ hχs hAs hc₀ hIm hαb hχ0
  refine ⟨B, C' + Mq * B₂, hB0, by positivity, fun τ hτ => ⟨(h τ hτ).1, (h τ hτ).2.1, ?_⟩⟩
  exact wNorm_sub_potential_le hMq hτ hμ (continuous_ctaCarlemanOp hμ τ (h τ hτ).1) hq
    (h τ hτ).1.continuous hqb (h τ hτ).2.2 (hB₂ τ hτ)

/-- **Items (i)–(iii) for the second beam** `b₂ = conj (cutBeam τ 0 …)`, a beam for `P_{−τ}`:
the amplitude `A` now solves the `λ = 0` transport equation. -/
theorem star_cutBeam_beam_bounds (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V)
    (hΦ : ContDiff ℝ 1 Φ) (hμ : Continuous μ) {L : ℝ} (hL : 0 < L) (hab : a ≤ b) (hδ : 0 < δ)
    (hC : 0 ≤ C) {H A : ℝ → ℂ} {χ : ℝ → ℝ} (hH : ContDiff ℝ 2 H) (hA : ContDiff ℝ 2 A)
    (hχ : ContDiff ℝ 2 χ) (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0)
    (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0)
    {MH Mβ MH2 c₀ Mα Mα' Mα'' Kχ Kχ2 : ℝ} (hc₀ : 0 < c₀)
    (hric : ∀ t ∈ Set.Icc a b, deriv H t = -(H t ^ 2 + β t))
    (hHb : ∀ t ∈ Set.Icc a b, ‖H t‖ ≤ MH) (hβ : ∀ t ∈ Set.Icc a b, |β t| ≤ Mβ)
    (hH2 : ∀ t ∈ Set.Icc a b, ‖deriv (deriv H) t‖ ≤ MH2)
    (hIm : ∀ t ∈ Set.Icc a b, c₀ ≤ (H t).im)
    (hαb : ∀ t ∈ Set.Icc a b, ‖A t‖ ≤ Mα) (hα1 : ∀ t ∈ Set.Icc a b, ‖deriv A t‖ ≤ Mα')
    (hα2 : ∀ t ∈ Set.Icc a b, ‖deriv (deriv A) t‖ ≤ Mα'') (hKχ : 0 ≤ Kχ)
    (hχ0 : ∀ s, |χ s| ≤ 1) (hχ1 : ∀ s, |deriv χ s| ≤ Kχ * |s|)
    (hχ2 : ∀ s, |deriv (deriv χ) s| ≤ Kχ2)
    {q : R3 → ℂ} (hq : Continuous q) {Mq : ℝ} (hMq : 0 ≤ Mq)
    (hqb : ∀ x ∈ boxSetND b3 (2 * L), ‖q x‖ ≤ Mq)
    (htr : ∀ x ∈ boxSetND b3 (2 * L), yz2 x ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ) →
      2 * deriv A (Θ (yz2 x)).1 + (H (Θ (yz2 x)).1 + 2 * ((0 : ℝ) : ℂ)) * A (Θ (yz2 x)).1 = 0) :
    ∃ B C' : ℝ, 0 ≤ B ∧ 0 ≤ C' ∧ ∀ τ : ℝ, 1 ≤ τ →
      ContDiff ℝ 2 (fun x => star (cutBeam τ 0 H χ A Θ V x)) ∧
      Real.sqrt (∫ x in boxSetND b3 L,
        ‖star (cutBeam τ 0 H χ A Θ V x)‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤ B ∧
      Real.sqrt (∫ x in boxSetND b3 (2 * L),
        ‖ctaCarlemanOp μ (-τ) (fun y => star (cutBeam τ 0 H χ A Θ V y)) x -
            q x * star (cutBeam τ 0 H χ A Θ V x)‖ ^ 2 *
          Real.exp (2 * μ (yz2 x))) ≤ C' * Real.sqrt τ := by
  obtain ⟨B, C', hB0, hC'0, h⟩ := cutBeam_beam_bounds (q := fun x => star (q x)) (lam := 0) hT hΦ
    hμ hL hab hδ hC hH hA hχ hχs hAs hc₀ hric hHb hβ hH2 hIm hαb hα1 hα2 hKχ hχ0 hχ1 hχ2
    (continuous_star.comp hq) hMq (fun x hx => by rw [norm_star]; exact hqb x hx) htr
  refine ⟨B, C', hB0, hC'0, fun τ hτ => ⟨?_, ?_, ?_⟩⟩
  · exact Complex.conjCLE.contDiff.comp (h τ hτ).1
  · simpa only [norm_star] using (h τ hτ).2.1
  · have he : ∀ x, ‖ctaCarlemanOp μ (-τ) (fun y => star (cutBeam τ 0 H χ A Θ V y)) x -
        q x * star (cutBeam τ 0 H χ A Θ V x)‖ =
        ‖ctaCarlemanOp μ τ (cutBeam τ 0 H χ A Θ V) x -
          star (q x) * cutBeam τ 0 H χ A Θ V x‖ := fun x => by
      rw [ctaCarlemanOp_neg_star_cutBeam hT hΦ.continuous hH hχ hA hχs hAs x, ← norm_star]
      simp only [star_sub, star_mul', star_star]
    simp only [he]
    exact (h τ hτ).2.2

end Assembly

end MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D
