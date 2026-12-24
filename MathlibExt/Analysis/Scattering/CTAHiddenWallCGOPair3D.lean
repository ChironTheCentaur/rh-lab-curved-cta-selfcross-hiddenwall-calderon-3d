/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAContinuousMetricMollify3D
public import MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D
public import MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D

/-!
# CGO pairs vanishing on a hidden wall (Kenig–Salo, Section 5)

The face `{x₁ = -L/2}` of `Q_L` is never measured. The solutions that may be tested there vanish
on it. As in Kenig–Salo (arXiv:1211.1054, Section 5) they come from reflection: extend `μ` and the
potentials evenly across the wall (`evenExt2`, `evenExt3`; the extended metric is only continuous),
take a complex geometrical optics solution with an odd amplitude there, and antisymmetrise.

## Main results

* `exists_odd_cgo`: odd CGO solutions for an even continuous metric and an odd `C²` amplitude.
* `hiddenWall_pairing_eq_zero`: equal hidden-face DtN data make `∫_{Q_L} e^{2μ}(q₁ - q₂) u₁ u₂`
  vanish for odd very weak `L²` solutions of the reflected equations.
* `hiddenWall_leading_limit_eq_zero`: the `τ → ∞` limit, for amplitudes that vanish near the
  hidden wall.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D

open MeasureTheory Metric Real Set Topology Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D
open MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D
open MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D
open MathlibExt.Analysis.Scattering.CTAContinuousMetricMollify3D
open MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D

lemma continuous_coord (i : Fin 3) : Continuous fun x : R3 => x i :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous

/-! ## Even extension across `x₁ = a` -/

/-- Even extension of a transversal function across `y₀ = a`, from the side `y₀ ≥ a`. -/
def evenExt2 (a : ℝ) (μ : R2 → ℝ) (y : R2) : ℝ := μ (mk2 (max (y 0) (2 * a - y 0)) (y 1))

/-- Even extension across `x₁ = a`, from the side `x₁ ≥ a`. -/
def evenExt3 (a : ℝ) (q : R3 → ℂ) (x : R3) : ℂ := q (mk3 (x 0) (max (x 1) (2 * a - x 1)) (x 2))

lemma continuous_evenExt2 (a : ℝ) {μ : R2 → ℝ} (hμ : Continuous μ) :
    Continuous (evenExt2 a μ) := by
  unfold evenExt2 mk2; fun_prop

lemma continuous_evenExt3 (a : ℝ) {q : R3 → ℂ} (hq : Continuous q) :
    Continuous (evenExt3 a q) := by
  unfold evenExt3 mk3; fun_prop

lemma evenExt2_refl (a : ℝ) (μ : R2 → ℝ) (x : R3) :
    evenExt2 a μ (yz2 (refl3 a x)) = evenExt2 a μ (yz2 x) := by
  simp only [evenExt2, yz2_apply_0, yz2_apply_1, refl3_apply_1, refl3_apply_2]
  rw [show 2 * a - (2 * a - x 1) = x 1 by ring, max_comm]

lemma evenExt3_refl (a : ℝ) (q : R3 → ℂ) (x : R3) :
    evenExt3 a q (refl3 a x) = evenExt3 a q x := by
  simp only [evenExt3, refl3_apply_0, refl3_apply_1, refl3_apply_2]
  rw [show 2 * a - (2 * a - x 1) = x 1 by ring, max_comm]

lemma evenExt2_eq {a : ℝ} (μ : R2 → ℝ) {x : R3} (hx : a ≤ x 1) :
    evenExt2 a μ (yz2 x) = μ (yz2 x) := by
  simp only [evenExt2, yz2_apply_0, yz2_apply_1]
  rw [max_eq_left (by linarith)]; rfl

lemma evenExt3_eq {a : ℝ} (q : R3 → ℂ) {x : R3} (hx : a ≤ x 1) : evenExt3 a q x = q x := by
  simp only [evenExt3]
  rw [max_eq_left (by linarith)]
  congr 1; ext j; fin_cases j <;> rfl

/-! ## The operators under reflection -/

/-- The linear part of `refl3`. -/
noncomputable def reflL : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.id ℝ R3 -
    (2 : ℝ) • ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).smulRight (b3 1))

lemma refl3_eq_reflL (a : ℝ) (x : R3) : refl3 a x = reflL x + (2 * a) • b3 1 := by
  ext j; fin_cases j <;>
    simp [refl3, mk3, reflL, b3, EuclideanSpace.basisFun_apply]
  ring

/-- Sign of the coordinate direction `j` under `refl3`. -/
def sgn3 (j : Fin 3) : ℝ := if j = 1 then -1 else 1

lemma sgn3_mul_self (j : Fin 3) : sgn3 j * sgn3 j = 1 := by
  unfold sgn3; split_ifs <;> norm_num

lemma reflL_b3 (j : Fin 3) : reflL (b3 j) = sgn3 j • b3 j := by
  ext i; fin_cases j <;> fin_cases i <;>
    simp [reflL, sgn3, b3, EuclideanSpace.basisFun_apply]
  norm_num

lemma hasFDerivAt_refl3 (a : ℝ) (x : R3) : HasFDerivAt (refl3 a) reflL x := by
  rw [show refl3 a = fun x => reflL x + (2 * a) • b3 1 from funext (refl3_eq_reflL a)]
  exact reflL.hasFDerivAt.add_const _

lemma dirDeriv_comp_refl3 (a : ℝ) {f : R3 → ℂ} (hf : Differentiable ℝ f) (j : Fin 3) (x : R3) :
    dirDeriv b3 j (fun y => f (refl3 a y)) x = (sgn3 j : ℂ) * dirDeriv b3 j f (refl3 a x) := by
  have h := ((hf (refl3 a x)).hasFDerivAt.comp x (hasFDerivAt_refl3 a x)).fderiv
  unfold dirDeriv
  rw [show (fun y => f (refl3 a y)) = f ∘ refl3 a from rfl, h, ContinuousLinearMap.comp_apply,
    reflL_b3, map_smul, Complex.real_smul]

lemma dirDeriv2_comp_refl3 (a : ℝ) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (j : Fin 3) (x : R3) :
    dirDeriv b3 j (dirDeriv b3 j (fun y => f (refl3 a y))) x =
      dirDeriv b3 j (dirDeriv b3 j f) (refl3 a x) := by
  have hd := (contDiff_dirDeriv' hf j).differentiable one_ne_zero
  have h1 : dirDeriv b3 j (fun y => f (refl3 a y)) =
      fun y => (fun z => (sgn3 j : ℂ) * dirDeriv b3 j f z) (refl3 a y) :=
    funext fun y => dirDeriv_comp_refl3 a (hf.differentiable (by norm_num)) j y
  rw [h1, dirDeriv_comp_refl3 a (hd.const_mul _)]
  have h2 : dirDeriv b3 j (fun z => (sgn3 j : ℂ) * dirDeriv b3 j f z) (refl3 a x) =
      (sgn3 j : ℂ) * dirDeriv b3 j (dirDeriv b3 j f) (refl3 a x) := by
    unfold dirDeriv at hd ⊢
    rw [fderiv_const_mul (hd _)]; rfl
  rw [h2, ← mul_assoc, ← Complex.ofReal_mul, sgn3_mul_self, Complex.ofReal_one, one_mul]

lemma ctaLaplacian_comp_refl3 {a : ℝ} {m : R2 → ℝ} (hm : ∀ x, m (yz2 (refl3 a x)) = m (yz2 x))
    {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x : R3) :
    ctaLaplacian m (fun y => f (refl3 a y)) x = ctaLaplacian m f (refl3 a x) := by
  unfold ctaLaplacian
  rw [dirDeriv2_comp_refl3 a hf, dirDeriv2_comp_refl3 a hf, dirDeriv2_comp_refl3 a hf, hm]

lemma ctaCarlemanOp_comp_refl3 {a : ℝ} {m : R2 → ℝ} (hm : ∀ x, m (yz2 (refl3 a x)) = m (yz2 x))
    (τ : ℝ) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x : R3) :
    ctaCarlemanOp m τ (fun y => f (refl3 a y)) x = ctaCarlemanOp m τ f (refl3 a x) := by
  unfold ctaCarlemanOp
  rw [ctaLaplacian_comp_refl3 hm hf, dirDeriv_comp_refl3 a (hf.differentiable (by norm_num))]
  simp [sgn3]

/-- The Carleman operator is local, and sees the exponent only at the point. -/
lemma ctaCarlemanOp_congr {m m' : R2 → ℝ} (τ : ℝ) {f g : R3 → ℂ} {x : R3}
    (hm : m (yz2 x) = m' (yz2 x)) (h : f =ᶠ[𝓝 x] g) :
    ctaCarlemanOp m τ f x = ctaCarlemanOp m' τ g x := by
  have h1 : ∀ j, dirDeriv b3 j f =ᶠ[𝓝 x] dirDeriv b3 j g := fun j =>
    h.fderiv.mono fun y hy => by unfold dirDeriv; rw [hy]
  have h2 : ∀ j, dirDeriv b3 j (dirDeriv b3 j f) x = dirDeriv b3 j (dirDeriv b3 j g) x :=
    fun j => by
      have h3 : fderiv ℝ (dirDeriv b3 j f) x = fderiv ℝ (dirDeriv b3 j g) x := (h1 j).fderiv_eq
      change fderiv ℝ (dirDeriv b3 j f) x (b3 j) = fderiv ℝ (dirDeriv b3 j g) x (b3 j)
      rw [h3]
  unfold ctaCarlemanOp ctaLaplacian
  rw [h2, h2, h2, (h1 0).eq_of_nhds, h.eq_of_nhds, hm]

/-! ## Very weak solutions: locality, linearity, reflection -/

lemma ctaLaplacian_eq_zero_of_notMem (m : R2 → ℝ) {w : R3 → ℂ} {x : R3} (hx : x ∉ tsupport w) :
    ctaLaplacian m w x = 0 := by
  have h := ctaCarlemanOp_eq_zero_of_notMem m 0 hx
  simpa [ctaCarlemanOp] using h

/-- Being a very weak solution on `U` only depends on the values on `U`. -/
lemma IsVeryWeakCTA.congr_on {U : Set R3} {m : R2 → ℝ} {q u v : R3 → ℂ}
    (hu : IsVeryWeakCTA U m q u) (h : ∀ x ∈ U, u x = v x) : IsVeryWeakCTA U m q v := by
  intro φ hφ hφc hφU
  rw [← hu φ hφ hφc hφU]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · simp only [h x hx]
  · have hx' : x ∉ tsupport φ := fun h' => hx (hφU h')
    simp only [ctaLaplacian_eq_zero_of_notMem m hx', image_eq_zero_of_notMem_tsupport hx',
      mul_zero, sub_zero]

lemma integrable_veryWeak_test {U : Set R3} {m : R2 → ℝ} (hm : Continuous m) {q u : R3 → ℂ}
    (hq : Continuous q) (hu : MemLp u 2 (volume.restrict U)) {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => (wt m x : ℂ) * u x * (ctaLaplacian m φ x - q x * φ x)) volume := by
  set k : R3 → ℂ := fun x => (wt m x : ℂ) * (ctaLaplacian m φ x - q x * φ x) with hk
  have hkc : Continuous k := (Complex.continuous_ofReal.comp (continuous_wt hm)).mul
    ((continuous_ctaLaplacian' hm hφ).sub (hq.mul hφ.continuous))
  have hk0 : ∀ x ∉ tsupport φ, k x = 0 := fun x hx => by
    simp only [hk, ctaLaplacian_eq_zero_of_notMem m hx, image_eq_zero_of_notMem_tsupport hx,
      mul_zero, sub_zero]
  have hks : HasCompactSupport k := HasCompactSupport.intro hφc hk0
  have h1 : Integrable (fun x => k x * u x) (volume.restrict U) :=
    ((hkc.memLp_of_hasCompactSupport hks (p := 2)).restrict U).integrable_mul hu
  have h2 : Integrable (fun x => k x * u x) volume := by
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp h1
    by_contra hxU
    exact hx (by simp only [hk0 x fun h' => hxU (hφU h'), zero_mul])
  exact h2.congr (Eventually.of_forall fun x => by simp only [hk]; ring)

/-- Reflection keeps very weak solutions of an even equation on a symmetric set. -/
lemma IsVeryWeakCTA.refl {U : Set R3} {a : ℝ} (hU : ∀ x, refl3 a x ∈ U ↔ x ∈ U)
    {m : R2 → ℝ} (hm : ∀ x, m (yz2 (refl3 a x)) = m (yz2 x)) {q u : R3 → ℂ}
    (hq : ∀ x, q (refl3 a x) = q x) (hu : IsVeryWeakCTA U m q u) :
    IsVeryWeakCTA U m q (fun x => u (refl3 a x)) := by
  intro φ hφ hφc hφU
  have hs : tsupport (fun x => φ (refl3 a x)) = refl3 a ⁻¹' tsupport φ :=
    tsupport_comp_eq_preimage φ (refl3Homeo a)
  have h := hu (fun x => φ (refl3 a x)) (hφ.comp (contDiff_refl3 a))
    (hφc.comp_homeomorph (refl3Homeo a)) (by
      rw [hs]; intro x hx; exact (hU x).mp (hφU hx))
  rw [← integral_comp_refl3 a, ← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [refl3_refl3, ctaLaplacian_comp_refl3 hm hφ, wt, hm, hq]

lemma memLp_comp_refl3 {U : Set R3} {a : ℝ} (hUm : MeasurableSet U)
    (hU : ∀ x, refl3 a x ∈ U ↔ x ∈ U) {u : R3 → ℂ} (hu : MemLp u 2 (volume.restrict U)) :
    MemLp (fun x => u (refl3 a x)) 2 (volume.restrict U) := by
  have h := (measurePreserving_refl3 a).restrict_preimage hUm
  rw [show refl3 a ⁻¹' U = U from Set.ext hU] at h
  exact hu.comp_measurePreserving h

lemma setIntegral_comp_refl3 {a : ℝ} (f : R3 → ℝ) (U : Set R3) :
    ∫ x in refl3 a ⁻¹' U, f (refl3 a x) = ∫ x in U, f x :=
  (measurePreserving_refl3 a).setIntegral_preimage_emb (refl3Homeo a).measurableEmbedding f U

/-- **Odd CGO solutions.** For an even continuous metric exponent and potential on a symmetric
bounded open `U ⊆ {|x₀| ≤ D}`, and an odd `C²` amplitude `b`, the remainder of
`exists_cgo_remainder` can be taken odd. -/
theorem exists_odd_cgo {U : Set R3} (hUm : MeasurableSet U) (hUb : Bornology.IsBounded U)
    {a : ℝ} (hU : ∀ x, refl3 a x ∈ U ↔ x ∈ U)
    {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hUD : ∀ x ∈ U, |x 0| ≤ D)
    {m : R2 → ℝ} (hm : Continuous m) (hme : ∀ x, m (yz2 (refl3 a x)) = m (yz2 x))
    {q : R3 → ℂ} (hq : Continuous q) (hqe : ∀ x, q (refl3 a x) = q x)
    (hqM : ∀ x ∈ U, ‖q x‖ ≤ M) {τ : ℝ} (hτ : τ ≠ 0) (hτM : 2 * D * M ≤ |τ|)
    {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) (hbo : ∀ x, b (refl3 a x) = -b x) :
    ∃ r : R3 → ℂ, MemLp r 2 (volume.restrict U) ∧ (∀ x, r (refl3 a x) = -r x) ∧
      ∫ x in U, wt m x * ‖r x‖ ^ 2 ≤
        (2 * D / τ) ^ 2 * ∫ x in U, wt m x * ‖ctaCarlemanOp m τ b x - q x * b x‖ ^ 2 ∧
      IsVeryWeakCTA U m q (fun x => Complex.exp (((τ * x 0 : ℝ) : ℂ)) * (b x + r x)) := by
  obtain ⟨s, hs, hsn, hsol⟩ := exists_cgo_remainder hUm hUb hD hM hUD hm hq hqM hτ hτM hb
  have hs' := memLp_comp_refl3 hUm hU hs
  have hsol' := IsVeryWeakCTA.refl hU hme hqe hsol
  have hwi : ∀ {f : R3 → ℂ}, MemLp f 2 (volume.restrict U) →
      Integrable (fun x => wt m x * ‖f x‖ ^ 2) (volume.restrict U) := fun {f} hf => by
    obtain ⟨C, hC⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
      (continuous_wt hm).continuousOn
    refine hf.norm.integrable_sq.bdd_mul (c := C) (continuous_wt hm).aestronglyMeasurable ?_
    exact (ae_restrict_iff' hUm).mpr (Eventually.of_forall fun x hx => hC x (subset_closure hx))
  refine ⟨fun x => (s x - s (refl3 a x)) / 2, ?_, fun x => ?_, ?_, ?_⟩
  · have h := (hs.sub hs').const_mul (2⁻¹ : ℂ)
    refine h.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  · simp only [refl3_refl3]; ring
  · refine le_trans ?_ hsn
    have e : ∫ x in U, wt m x * ‖s (refl3 a x)‖ ^ 2 = ∫ x in U, wt m x * ‖s x‖ ^ 2 := by
      have h := setIntegral_comp_refl3 (a := a) (fun x => wt m x * ‖s x‖ ^ 2) U
      rw [show refl3 a ⁻¹' U = U from Set.ext hU] at h
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [wt, hme]
    have hpt : ∀ x, wt m x * ‖(s x - s (refl3 a x)) / 2‖ ^ 2 ≤
        1 / 2 * (wt m x * ‖s x‖ ^ 2) + 1 / 2 * (wt m x * ‖s (refl3 a x)‖ ^ 2) := fun x => by
      have h1 : ‖(s x - s (refl3 a x)) / 2‖ ≤ (‖s x‖ + ‖s (refl3 a x)‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_sub_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : ‖(s x - s (refl3 a x)) / 2‖ ^ 2 ≤
          1 / 2 * ‖s x‖ ^ 2 + 1 / 2 * ‖s (refl3 a x)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖s x‖ - ‖s (refl3 a x)‖)]
      nlinarith [mul_le_mul_of_nonneg_left h3 (wt_pos m x).le]
    calc ∫ x in U, wt m x * ‖(s x - s (refl3 a x)) / 2‖ ^ 2
        ≤ ∫ x in U, (1 / 2 * (wt m x * ‖s x‖ ^ 2) + 1 / 2 * (wt m x * ‖s (refl3 a x)‖ ^ 2)) :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun x => mul_nonneg (wt_pos m x).le (sq_nonneg _))
            (((hwi hs).const_mul _).add ((hwi hs').const_mul _)) (Eventually.of_forall hpt)
      _ = ∫ x in U, wt m x * ‖s x‖ ^ 2 := by
          rw [integral_add ((hwi hs).const_mul _) ((hwi hs').const_mul _), integral_const_mul,
            integral_const_mul, e]; ring
  · intro φ hφ hφc hφU
    have hE : ∀ {f : R3 → ℂ}, MemLp f 2 (volume.restrict U) →
        MemLp (fun x => Complex.exp (((τ * x 0 : ℝ) : ℂ)) * f x) 2 (volume.restrict U) :=
      fun {f} hf => by
        obtain ⟨C, hC⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
          (contDiff_expx0 τ).continuous.continuousOn
        refine hf.of_le_mul (c := C)
          ((contDiff_expx0 τ).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
        refine (ae_restrict_iff' hUm).mpr (Eventually.of_forall fun x hx => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)
    have hbm : MemLp b 2 (volume.restrict U) := by
      obtain ⟨C, hC⟩ :=
        hUb.isCompact_closure.exists_bound_of_continuousOn hb.continuous.continuousOn
      have : IsFiniteMeasure (volume.restrict U) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
      exact MemLp.of_bound hb.continuous.aestronglyMeasurable C
        ((ae_restrict_iff' hUm).mpr (Eventually.of_forall fun x hx => hC x (subset_closure hx)))
    have i1 := integrable_veryWeak_test hm hq (hE (hbm.add hs)) hφ hφc hφU
    have i2 := integrable_veryWeak_test hm hq
      (memLp_comp_refl3 hUm hU (hE (hbm.add hs))) hφ hφc hφU
    have h1 := hsol φ hφ hφc hφU
    have h2 := hsol' φ hφ hφc hφU
    have h3 : ∫ x, ((1 / 2 : ℂ) * ((wt m x : ℂ) * (Complex.exp (((τ * x 0 : ℝ) : ℂ)) *
        (b + s) x) * (ctaLaplacian m φ x - q x * φ x)) -
        (1 / 2 : ℂ) * ((wt m x : ℂ) * (Complex.exp (((τ * refl3 a x 0 : ℝ) : ℂ)) *
        (b + s) (refl3 a x)) * (ctaLaplacian m φ x - q x * φ x))) = 0 := by
      rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
      simp only [Pi.add_apply]
      rw [h1, h2]; simp
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, refl3_apply_0, hbo]; ring

/-! ## The pairing identity for odd very weak solutions -/

lemma memLp_restrict_of_continuous {K : Set R3} (hK : IsCompact K) {f : R3 → ℂ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun x hx => hC x hx))

lemma cs_box {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) {Q : R3 → ℂ} (hQ : Continuous Q)
    (hQb : ∀ x ∈ boxSetND b3 L, ‖Q x‖ ≤ M) {f g : R3 → ℂ}
    (hf : MemLp f 2 (volume.restrict (boxSetND b3 L)))
    (hg : MemLp g 2 (volume.restrict (boxSetND b3 L))) :
    Integrable (fun x => Q x * f x * g x) (volume.restrict (boxSetND b3 L)) ∧
      ‖∫ x in boxSetND b3 L, Q x * f x * g x‖ ≤
        M * Real.sqrt (∫ x in boxSetND b3 L, ‖f x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND b3 L, ‖g x‖ ^ 2) := by
  have h := weighted_pairing_le hL hM (μ := fun _ => 0) continuous_const hQ hQb hf hg
  simpa [wNorm] using h

/-- A nonnegative number below `C √η` for all `η ∈ (0, 1]` is `0`. -/
lemma eq_zero_of_le_sqrt {I C : ℝ} (hI : 0 ≤ I) (h : ∀ η, 0 < η → η ≤ 1 → I ≤ C * Real.sqrt η) :
    I = 0 := by
  have h1 : Tendsto (fun η : ℝ => C * Real.sqrt η) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => C * Real.sqrt η := continuous_const.mul Real.continuous_sqrt
    have h2 := this.tendsto 0
    simp only [Real.sqrt_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto h1 ?_) hI
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη using h η hη.1 hη.2

/-- **The pairing identity for odd solutions.** Equal hidden-face DtN data of
`c_j diag(e^{2μ}, 1, 1)` give `∫_{Q_L} e^{2μ}(q₁ - q₂) u₁ u₂ = 0` for all `u_j ∈ L²` that are odd
about the hidden wall and solve the evenly reflected equations very weakly near `Q_L`. -/
theorem hiddenWall_pairing_eq_zero {R L c_min C_max : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    (hq₁ : Continuous (ctaPotential μ c₁)) (hq₂ : Continuous (ctaPotential μ c₂))
    {U : Set R3} (hU : IsOpen U) (hUK : closure (boxSetND b3 L) ⊆ U)
    {u₁ u₂ : R3 → ℂ} (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume)
    (ho₁ : ∀ x, u₁ (refl3 (-L / 2) x) = -u₁ x) (ho₂ : ∀ x, u₂ (refl3 (-L / 2) x) = -u₂ x)
    (hs₁ : IsVeryWeakCTA U (evenExt2 (-L / 2) μ) (evenExt3 (-L / 2) (ctaPotential μ c₁)) u₁)
    (hs₂ : IsVeryWeakCTA U (evenExt2 (-L / 2) μ) (evenExt3 (-L / 2) (ctaPotential μ c₂)) u₂) :
    ∫ x in boxSetND b3 L, (wt μ x : ℂ) * (ctaPotential μ c₁ x - ctaPotential μ c₂ x) *
      u₁ x * u₂ x = 0 := by
  set a : ℝ := -L / 2 with ha
  set S : Set R3 := boxSetND b3 L with hS
  have hSm : MeasurableSet S := measurableSet_boxSetND b3 L
  have hSa : ∀ x ∈ S, a ≤ x 1 := fun x hx => by
    have := (hx 1).1; rw [← coord_eq_inner] at this; exact this.le
  have hK : IsCompact (closure S) :=
    (isBounded_closedBall.subset (boxSetND_subset_closedBall hL)).isCompact_closure
  obtain ⟨K, hK0, hbd⟩ := hiddenFace_schrodinger_bound hL hRL hc_min
    (contDiff_ctaAnisoMatR_unit hμ) (ctaAnisoMatR_unit_isSymm μ) hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂
    (ctaAnisoMatR_eq_conf μ c₁) (ctaAnisoMatR_eq_conf μ c₂) hA₁ hA₂ hE₁ hE₂ hdtn
  set Q : R3 → ℂ := fun x => (wt μ x : ℂ) * (ctaPotential μ c₁ x - ctaPotential μ c₂ x) with hQ
  have hQc : Continuous Q :=
    (Complex.continuous_ofReal.comp (continuous_wt hμ.continuous)).mul (hq₁.sub hq₂)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hQc.continuousOn
  set M : ℝ := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hQM : ∀ x ∈ S, ‖Q x‖ ≤ M := fun x hx => (hM₀ x (subset_closure hx)).trans (le_max_left _ _)
  set N : ℝ := 2 * ((∫ x, ‖u₁ x‖ ^ 2) + ∫ x, ‖u₂ x‖ ^ 2) + 2 with hN
  have hB₁ : 0 ≤ ∫ x, ‖u₁ x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hB₂ : 0 ≤ ∫ x, ‖u₂ x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hN0 : 0 ≤ N := by positivity
  set T : ℝ := Real.sqrt (1 + N) with hT
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have key : ∀ η, 0 < η → η ≤ 1 →
      ‖∫ x in S, Q x * u₁ x * u₂ x‖ ≤ (2 * K * T + 2 * M * T) * Real.sqrt η := by
    intro η hη hη1
    have approx : ∀ {c : R3 → ℝ} {u : R3 → ℂ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
        Continuous (ctaPotential μ c) → MemLp u 2 volume → (∀ x, u (refl3 a x) = -u x) →
        IsVeryWeakCTA U (evenExt2 a μ) (evenExt3 a (ctaPotential μ c)) u →
        2 * (∫ x, ‖u x‖ ^ 2) + 2 ≤ N →
        ∃ g : R3 → ℂ, ContDiff ℝ 2 g ∧ (∀ x : R3, x 1 = -L / 2 → g x = 0) ∧
          ∫ x in S, ‖g x - u x‖ ^ 2 ≤ η ∧ ∫ x in S, ‖g x‖ ^ 2 ≤ N ∧
          ∫ x in S, ‖divAnisoOpND b3 (anisoRealToC (ctaAnisoMatR μ (fun _ => 1))) g x -
            confPotential (ctaAnisoMatR μ (fun _ => 1)) c x * g x‖ ^ 2 ≤ η := by
      intro c u hc hcp hq hu ho hs hNu
      obtain ⟨g, hg, h1, h2, h3⟩ := exists_smooth_approx hU hK hUK
        (continuous_evenExt2 a hμ.continuous) (continuous_evenExt3 a hq) hu hs hη
      have hgo := h3 a (Eventually.of_forall ho)
      have hgm : MemLp g 2 (volume.restrict S) := memLp_box_of_continuous hL hg.continuous
      have i1 : Integrable (fun x => ‖g x - u x‖ ^ 2) (volume.restrict (closure S)) :=
        ((memLp_restrict_of_continuous hK hg.continuous).sub (hu.restrict _)).norm.integrable_sq
      have d1 : ∫ x in S, ‖g x - u x‖ ^ 2 ≤ η :=
        (setIntegral_mono_set i1 (Eventually.of_forall fun x => sq_nonneg _)
          (Eventually.of_forall (subset_closure (s := S)))).trans h1
      refine ⟨g, hg, fun x hx => ?_, d1, ?_, ?_⟩
      · have hfix : refl3 a x = x := by
          ext j; fin_cases j
          · rfl
          · simp only [Fin.mk_one, refl3_apply_1, hx, ha]; ring
          · rfl
        have h := hgo x
        rw [hfix] at h
        exact self_eq_neg.mp h
      · have hur : ∫ x in S, ‖u x‖ ^ 2 ≤ ∫ x, ‖u x‖ ^ 2 :=
          setIntegral_le_integral hu.norm.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)
        have j1 : Integrable (fun x => ‖g x - u x‖ ^ 2) (volume.restrict S) :=
          (hgm.sub (hu.restrict _)).norm.integrable_sq
        have j2 : Integrable (fun x => ‖u x‖ ^ 2) (volume.restrict S) :=
          (hu.restrict S).norm.integrable_sq
        have h4 : ∫ x in S, ‖g x‖ ^ 2 ≤
            ∫ x in S, (2 * ‖g x - u x‖ ^ 2 + 2 * ‖u x‖ ^ 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            ((j1.const_mul _).add (j2.const_mul _)) (Eventually.of_forall fun x => ?_)
          have h5 : ‖g x‖ ≤ ‖g x - u x‖ + ‖u x‖ := by
            simpa using norm_add_le (g x - u x) (u x)
          have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
          simp only
          nlinarith [sq_nonneg (‖g x - u x‖ - ‖u x‖)]
        rw [integral_add (j1.const_mul _) (j2.const_mul _), integral_const_mul,
          integral_const_mul] at h4
        linarith
      · have hEc : Continuous fun x => ‖(wt (evenExt2 a μ) x : ℂ) *
            (ctaLaplacian (evenExt2 a μ) g x -
            evenExt3 a (ctaPotential μ c) x * g x)‖ ^ 2 :=
          (((Complex.continuous_ofReal.comp
            (continuous_wt (continuous_evenExt2 a hμ.continuous))).mul
            ((continuous_ctaLaplacian' (continuous_evenExt2 a hμ.continuous) hg).sub
              ((continuous_evenExt3 a hq).mul hg.continuous))).norm).pow 2
        refine le_trans (le_of_eq ?_) ((setIntegral_mono_set
          (hEc.continuousOn.integrableOn_compact hK) (Eventually.of_forall fun x => sq_nonneg _)
          (Eventually.of_forall (subset_closure (s := S)))).trans h2)
        refine setIntegral_congr_fun hSm fun x hx => ?_
        rw [conf_schrodinger_cta hμ hc hcp hg x, evenExt3_eq _ (hSa x hx)]
        simp only [wt, ctaLaplacian, evenExt2_eq μ (hSa x hx)]
    obtain ⟨g₁, hg₁, z₁, d₁, n₁, e₁⟩ := approx hc₁ hc₁pos hq₁ hu₁ ho₁ hs₁ (by rw [hN]; linarith)
    obtain ⟨g₂, hg₂, z₂, d₂, n₂, e₂⟩ := approx hc₂ hc₂pos hq₂ hu₂ ho₂ hs₂ (by rw [hN]; linarith)
    have hb := hbd g₁ g₂ η η N N hg₁ hg₂ z₁ z₂ e₁ e₂ n₁ n₂
    have hg₁m : MemLp g₁ 2 (volume.restrict S) := memLp_box_of_continuous hL hg₁.continuous
    have hg₂m : MemLp g₂ 2 (volume.restrict S) := memLp_box_of_continuous hL hg₂.continuous
    have hu₁m := hu₁.restrict S
    have hu₂m := hu₂.restrict S
    obtain ⟨i0, -⟩ := cs_box hL hM0 hQc hQM hg₁m hg₂m
    obtain ⟨i1, c1⟩ := cs_box hL hM0 hQc hQM (hg₁m.sub hu₁m) hu₂m
    obtain ⟨i2, c2⟩ := cs_box hL hM0 hQc hQM hg₁m (hg₂m.sub hu₂m)
    have hsplit : ∫ x in S, Q x * u₁ x * u₂ x = (∫ x in S, Q x * g₁ x * g₂ x) -
        (∫ x in S, Q x * (g₁ - u₁) x * u₂ x) - ∫ x in S, Q x * g₁ x * (g₂ - u₂) x := by
      have i01 : Integrable (fun x => Q x * g₁ x * g₂ x - Q x * (g₁ - u₁) x * u₂ x)
          (volume.restrict S) := i0.sub i1
      rw [← integral_sub i0 i1, ← integral_sub i01 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]; ring
    have hb' : ‖∫ x in S, Q x * g₁ x * g₂ x‖ ≤ 2 * K * T * Real.sqrt η := by
      have e : ∫ x in S, Q x * g₁ x * g₂ x = ∫ x in S,
          (confPotential (ctaAnisoMatR μ (fun _ => 1)) c₁ x -
            confPotential (ctaAnisoMatR μ (fun _ => 1)) c₂ x) * g₁ x * g₂ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hQ, confPotential_cta hμ hc₁ hc₁pos, confPotential_cta hμ hc₂ hc₂pos, wt]
        ring
      rw [e]
      refine hb.trans ?_
      have h1 : Real.sqrt (η + N) ≤ T := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt η * Real.sqrt (η + N) ≤ Real.sqrt η * T :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h2 hK0]
    have sN : Real.sqrt N ≤ T := Real.sqrt_le_sqrt (by linarith)
    have c1' : ‖∫ x in S, Q x * (g₁ - u₁) x * u₂ x‖ ≤ M * T * Real.sqrt η := by
      refine c1.trans ?_
      have h1 : Real.sqrt (∫ x in S, ‖(g₁ - u₁) x‖ ^ 2) ≤ Real.sqrt η := Real.sqrt_le_sqrt d₁
      have h2 : Real.sqrt (∫ x in S, ‖u₂ x‖ ^ 2) ≤ T := by
        refine Real.sqrt_le_sqrt ?_
        have := setIntegral_le_integral (s := S) hu₂.norm.integrable_sq
          (Eventually.of_forall fun x => sq_nonneg _)
        rw [hN]; linarith
      have h3 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h3 hM0]
    have c2' : ‖∫ x in S, Q x * g₁ x * (g₂ - u₂) x‖ ≤ M * T * Real.sqrt η := by
      refine c2.trans ?_
      have h1 : Real.sqrt (∫ x in S, ‖(g₂ - u₂) x‖ ^ 2) ≤ Real.sqrt η := Real.sqrt_le_sqrt d₂
      have h2 : Real.sqrt (∫ x in S, ‖g₁ x‖ ^ 2) ≤ T := (Real.sqrt_le_sqrt n₁).trans sN
      have h3 := mul_le_mul h2 h1 (Real.sqrt_nonneg _) hT0
      nlinarith [mul_le_mul_of_nonneg_left h3 hM0]
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (∫ x in S, Q x * g₁ x * g₂ x) (∫ x in S, Q x * (g₁ - u₁) x * u₂ x)
    linarith
  exact norm_eq_zero.mp (eq_zero_of_le_sqrt (norm_nonneg _) key)

/-! ## Reflecting an amplitude that vanishes near the wall -/

/-- The amplitude cut off at the wall. -/
noncomputable def cutWall (a d : ℝ) (b : R3 → ℂ) (x : R3) : ℂ :=
  (Real.smoothTransition ((x 1 - a) * (3 / d) - 1) : ℂ) * b x

/-- The odd amplitude `cut b - (cut b) ∘ refl`. -/
noncomputable def oddAmp (a d : ℝ) (b : R3 → ℂ) (x : R3) : ℂ :=
  cutWall a d b x - cutWall a d b (refl3 a x)

lemma contDiff_cutWall (a d : ℝ) {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (cutWall a d b) := by
  have h1 : ContDiff ℝ 2 fun x : R3 => (x 1 - a) * (3 / d) - 1 :=
    (((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.sub contDiff_const).mul
      contDiff_const).sub contDiff_const
  exact (Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff (n := 2)).comp h1)).mul hb

lemma contDiff_oddAmp (a d : ℝ) {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (oddAmp a d b) :=
  (contDiff_cutWall a d hb).sub ((contDiff_cutWall a d hb).comp (contDiff_refl3 a))

lemma oddAmp_refl (a d : ℝ) (b : R3 → ℂ) (x : R3) :
    oddAmp a d b (refl3 a x) = -oddAmp a d b x := by
  simp only [oddAmp, refl3_refl3]; ring

/-- On the physical side, near points where `b` vanishes close to the wall, `oddAmp b = b`. -/
lemma oddAmp_eventuallyEq {a d w : ℝ} (hd : 0 < d) {b : R3 → ℂ}
    (hb0 : ∀ x : R3, |x 1 - a| ≤ d → |x 2| ≤ w → b x = 0) {x : R3} (hxa : a ≤ x 1)
    (hxw : |x 2| < w) : oddAmp a d b =ᶠ[𝓝 x] b := by
  have e1 : ∀ᶠ y : R3 in 𝓝 x, a - d / 3 < y 1 :=
    (continuous_coord 1).continuousAt.eventually_const_lt (by linarith)
  have e2 : ∀ᶠ y : R3 in 𝓝 x, |y 2| < w :=
    (continuous_coord 2).abs.continuousAt.eventually_lt_const hxw
  filter_upwards [e1, e2] with y h1 h2
  have h3 : cutWall a d b (refl3 a y) = 0 := by
    unfold cutWall
    rw [refl3_apply_1, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero, zero_mul]
    have : (2 * a - y 1 - a) * (3 / d) ≤ d / 3 * (3 / d) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : d / 3 * (3 / d) = 1 := by field_simp
    linarith
  have h5 : cutWall a d b y = b y := by
    unfold cutWall
    rcases le_or_gt (y 1) (a + d) with h | h
    · rw [hb0 y (abs_le.mpr ⟨by linarith, by linarith⟩) h2.le, mul_zero]
    · rw [Real.smoothTransition.one_of_one_le, Complex.ofReal_one, one_mul]
      have : d * (3 / d) ≤ (y 1 - a) * (3 / d) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : d * (3 / d) = 3 := by field_simp
      linarith
  simp only [oddAmp, h3, h5, sub_zero]

/-! ## The `τ → ∞` limit -/

/-- The doubled neighbourhood of `Q_L ∪ refl Q_L`. -/
def dblBox (L d : ℝ) : Set R3 :=
  {x | |x 0| < L / 2 + d ∧ |x 1 - -L / 2| < L + d ∧ |x 2| < L / 2 + d}

lemma isOpen_dblBox (L d : ℝ) : IsOpen (dblBox L d) :=
  (isOpen_lt (continuous_coord 0).abs continuous_const).inter
    ((isOpen_lt ((continuous_coord 1).sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_coord 2).abs continuous_const))

lemma refl3_mem_dblBox (L d : ℝ) (x : R3) :
    refl3 (-L / 2) x ∈ dblBox L d ↔ x ∈ dblBox L d := by
  simp only [dblBox, mem_ofPred_eq, refl3_apply_0, refl3_apply_1, refl3_apply_2]
  rw [show 2 * (-L / 2) - x 1 - -L / 2 = -(x 1 - -L / 2) by ring, abs_neg]

lemma isBounded_dblBox (L d : ℝ) : Bornology.IsBounded (dblBox L d) := by
  refine (isBounded_closedBall (x := (0 : R3)) (r := 3 * (|L| + |L| + |d|))).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  refine (norm_le_sum x).trans ?_
  obtain ⟨h0, h1, h2⟩ := hx
  have := le_abs_self L; have := le_abs_self d; have := abs_nonneg L
  have h3 : |x 1| ≤ |x 1 - -L / 2| + |-L / 2| := by simpa using abs_add_le (x 1 - -L / 2) (-L / 2)
  have h4 : |-L / 2| = |L| / 2 := by rw [abs_div, abs_neg, abs_two]
  linarith

lemma closure_box_subset_dblBox {L d : ℝ} (hd : 0 < d) :
    closure (boxSetND b3 L) ⊆ dblBox L d := by
  have hc : IsClosed {x : R3 | ∀ j : Fin 3, x j ∈ Icc (-L / 2) (L / 2)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_Icc.preimage (continuous_coord j)
  have hs : boxSetND b3 L ⊆ {x : R3 | ∀ j : Fin 3, x j ∈ Icc (-L / 2) (L / 2)} := fun x hx j => by
    have := hx j; rw [← coord_eq_inner] at this; exact Ioc_subset_Icc_self this
  refine (closure_minimal hs hc).trans fun x hx => ?_
  · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    refine ⟨abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩,
      abs_lt.mpr ⟨by linarith [h1.1, h1.2], by linarith [h1.2]⟩,
      abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

lemma phys_mem_box {L d : ℝ} (hL : 0 < L) (hdL : d ≤ L / 2) {x : R3} (hx : x ∈ dblBox L d)
    (hxa : -L / 2 ≤ x 1) : x ∈ boxSetND b3 (2 * L) := fun j => by
  obtain ⟨h0, h1, h2⟩ := hx
  rw [abs_lt] at h0 h1 h2
  rw [← coord_eq_inner]
  fin_cases j
  · exact ⟨by simp only [Fin.zero_eta]; linarith, by simp only [Fin.zero_eta]; linarith⟩
  · exact ⟨by simp only [Fin.mk_one]; linarith, by simp only [Fin.mk_one]; linarith⟩
  · exact ⟨by change _ < x 2; linarith, by change x 2 ≤ _; linarith⟩

/-- The residual of the odd amplitude on the doubled region costs twice the physical residual. -/
lemma oddAmp_residual_le {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (hdL : d ≤ L / 2) {μ : R2 → ℝ}
    (hμ : Continuous μ) {q : R3 → ℂ} (hq : Continuous q) (τ : ℝ) {b : R3 → ℂ}
    (hb : ContDiff ℝ 2 b)
    (hb0 : ∀ x : R3, |x 1 - -L / 2| ≤ d → |x 2| ≤ L / 2 + d → b x = 0) :
    ∫ x in dblBox L d, wt (evenExt2 (-L / 2) μ) x *
        ‖ctaCarlemanOp (evenExt2 (-L / 2) μ) τ (oddAmp (-L / 2) d b) x -
          evenExt3 (-L / 2) q x * oddAmp (-L / 2) d b x‖ ^ 2 ≤
      2 * wNorm (2 * L) μ (fun x => ctaCarlemanOp μ τ b x - q x * b x) ^ 2 := by
  set a : ℝ := -L / 2 with ha
  set m := evenExt2 a μ with hm
  set o := oddAmp a d b with ho
  have hoc : ContDiff ℝ 2 o := contDiff_oddAmp a d hb
  have hmc : Continuous m := continuous_evenExt2 a hμ
  set G : R3 → ℝ := fun x => wt m x * ‖ctaCarlemanOp m τ o x - evenExt3 a q x * o x‖ ^ 2 with hG
  have hGc : Continuous G := (continuous_wt hmc).mul
    (((continuous_ctaCarlemanOp hmc τ hoc).sub
      ((continuous_evenExt3 a hq).mul hoc.continuous)).norm.pow 2)
  have hG0 : ∀ x, 0 ≤ G x := fun x => mul_nonneg (wt_pos m x).le (sq_nonneg _)
  have hGe : ∀ x, G (refl3 a x) = G x := fun x => by
    have h1 : ctaCarlemanOp m τ o (refl3 a x) = -ctaCarlemanOp m τ o x := by
      rw [← ctaCarlemanOp_comp_refl3 (evenExt2_refl a μ) τ hoc x]
      have : (fun y => o (refl3 a y)) = (-1 : ℂ) • o := funext fun y => by
        simp only [ho, oddAmp_refl, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, linear_ctaCarlemanOp_smul m τ _ hoc]; ring
    have h2 : o (refl3 a x) = -o x := by rw [ho, oddAmp_refl]
    have h3 : wt m (refl3 a x) = wt m x := by simp only [wt, hm, evenExt2_refl]
    simp only [hG]
    rw [h1, h2, h3, evenExt3_refl, show -ctaCarlemanOp m τ o x - evenExt3 a q x * -o x =
      -(ctaCarlemanOp m τ o x - evenExt3 a q x * o x) by ring, norm_neg]
  set U := dblBox L d with hU
  have hUm : MeasurableSet U := (isOpen_dblBox L d).measurableSet
  set P : Set R3 := U ∩ {x | a ≤ x 1} with hP
  have hHm : MeasurableSet {x : R3 | a ≤ x 1} :=
    (isClosed_le continuous_const (continuous_coord 1)).measurableSet
  have hPm : MeasurableSet P := hUm.inter hHm
  have hGi : IntegrableOn G U := (hGc.continuousOn.integrableOn_compact
    (isBounded_dblBox L d).isCompact_closure).mono_set subset_closure
  have hpre : IntegrableOn G (refl3 a ⁻¹' P) := by
    refine hGi.mono_set fun x hx => (refl3_mem_dblBox L d x).mp hx.1
  have h1 : ∫ x in U, G x ≤ 2 * ∫ x in P, G x := by
    have h2 := integral_inter_add_sdiff (μ := volume) (s := U) hHm hGi
    have h3 : ∫ x in U \ {x | a ≤ x 1}, G x ≤ ∫ x in refl3 a ⁻¹' P, G x := by
      refine setIntegral_mono_set hpre (Eventually.of_forall hG0)
        (Eventually.of_forall fun x hx => ?_)
      have hx2 : ¬ a ≤ x 1 := hx.2
      exact ⟨(refl3_mem_dblBox L d x).mpr hx.1, by
        change a ≤ refl3 a x 1; rw [refl3_apply_1]; linarith⟩
    have h4 : ∫ x in refl3 a ⁻¹' P, G x = ∫ x in P, G x := by
      rw [← setIntegral_comp_refl3 (a := a) G P]
      exact integral_congr_ae (Eventually.of_forall fun x => (hGe x).symm)
    rw [← h2]; linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hsq : 0 ≤ ∫ x in boxSetND b3 (2 * L),
      ‖ctaCarlemanOp μ τ b x - q x * b x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) :=
    integral_nonneg fun x => by positivity
  rw [wNorm, Real.sq_sqrt hsq]
  have hrc : Continuous fun x => ‖ctaCarlemanOp μ τ b x - q x * b x‖ ^ 2 *
      Real.exp (2 * μ (yz2 x)) :=
    (((continuous_ctaCarlemanOp hμ τ hb).sub (hq.mul hb.continuous)).norm.pow 2).mul
      (continuous_wt hμ)
  have hPb : P ⊆ boxSetND b3 (2 * L) := fun x hx => phys_mem_box hL hdL hx.1 hx.2
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set
    (integrableOn_boxSetND_of_continuous_real b3 (2 * L) hrc)
    (Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)
    (Eventually.of_forall hPb))
  refine setIntegral_congr_fun hPm fun x hx => ?_
  have hev := oddAmp_eventuallyEq hd hb0 (x := x) hx.2 hx.1.2.2
  simp only [hG]
  rw [ctaCarlemanOp_congr τ (evenExt2_eq μ hx.2) hev, evenExt3_eq q hx.2, ho, hev.eq_of_nhds]
  simp only [wt, hm, evenExt2_eq μ hx.2]
  ring

/-- **The leading-order limit with a hidden wall (Kenig–Salo, Section 5).** Let the hidden-face
DtN data of `c_j diag(e^{2μ}, 1, 1)` agree. Let `b₁ τ, b₂ τ` be `C²` amplitudes with bounded
weighted norm and Carleman residuals `O(√τ)`, both vanishing within `d` of the hidden wall. If
`∫_{Q_L} (q₁ - q₂) b₁ b₂ e^{2μ} → ℓ`, then `ℓ = 0`. -/
theorem hiddenWall_leading_limit_eq_zero {R L c_min C_max B C d : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : 0 < d) (hdL : d ≤ L / 2) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    (hq₁ : Continuous (ctaPotential μ c₁)) (hq₂ : Continuous (ctaPotential μ c₂))
    {b₁ b₂ : ℝ → R3 → ℂ}
    (hb_c : ∀ τ ≥ 1, ContDiff ℝ 2 (b₁ τ) ∧ ContDiff ℝ 2 (b₂ τ))
    (hb_0 : ∀ τ : ℝ, ∀ x : R3, |x 1 - -L / 2| ≤ d → |x 2| ≤ L / 2 + d →
      b₁ τ x = 0 ∧ b₂ τ x = 0)
    (hb_bd : ∀ τ ≥ 1, wNorm L μ (b₁ τ) ≤ B ∧ wNorm L μ (b₂ τ) ≤ B)
    (hres : ∀ τ ≥ 1,
      wNorm (2 * L) μ (fun x => ctaCarlemanOp μ τ (b₁ τ) x - ctaPotential μ c₁ x * b₁ τ x) ≤
        C * Real.sqrt τ ∧
      wNorm (2 * L) μ (fun x => ctaCarlemanOp μ (-τ) (b₂ τ) x - ctaPotential μ c₂ x * b₂ τ x) ≤
        C * Real.sqrt τ)
    {ℓ : ℂ} (hlead : Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
      (ctaPotential μ c₁ x - ctaPotential μ c₂ x) * b₁ τ x * b₂ τ x *
        ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) atTop (𝓝 ℓ)) :
    ℓ = 0 := by
  set a : ℝ := -L / 2 with ha
  set m := evenExt2 a μ with hm
  have hmc : Continuous m := continuous_evenExt2 a hμ.continuous
  set U := dblBox L d with hU
  have hUo : IsOpen U := isOpen_dblBox L d
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUb : Bornology.IsBounded U := isBounded_dblBox L d
  have hUD : ∀ x ∈ U, |x 0| ≤ L := fun x hx => by linarith [hx.1.le]
  have hSU : boxSetND b3 L ⊆ U := subset_closure.trans (closure_box_subset_dblBox hd)
  have hSm : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have hSa : ∀ x ∈ boxSetND b3 L, a ≤ x 1 := fun x hx => by
    have := (hx 1).1; rw [← coord_eq_inner] at this; exact this.le
  obtain ⟨M₁, hM₁⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
    (continuous_evenExt3 a hq₁).continuousOn
  obtain ⟨M₂, hM₂⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
    (continuous_evenExt3 a hq₂).continuousOn
  set M : ℝ := max 0 (max M₁ M₂) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  have hq₁M : ∀ x ∈ U, ‖evenExt3 a (ctaPotential μ c₁) x‖ ≤ M := fun x hx =>
    (hM₁ x (subset_closure hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hq₂M : ∀ x ∈ U, ‖evenExt3 a (ctaPotential μ c₂) x‖ ≤ M := fun x hx =>
    (hM₂ x (subset_closure hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  set τ₀ : ℝ := max 1 (2 * L * M)
  set Cr : ℝ := 4 * L * C with hCr
  -- a remainder bound on `Q_L`
  have hrem : ∀ {σ τ : ℝ} {q b r : R3 → ℂ}, 1 ≤ τ → |σ| = τ → Continuous q → ContDiff ℝ 2 b →
      (∀ x : R3, |x 1 - a| ≤ d → |x 2| ≤ L / 2 + d → b x = 0) →
      MemLp r 2 (volume.restrict U) →
      ∫ x in U, wt m x * ‖r x‖ ^ 2 ≤ (2 * L / σ) ^ 2 * ∫ x in U, wt m x *
        ‖ctaCarlemanOp m σ (oddAmp a d b) x - evenExt3 a q x * oddAmp a d b x‖ ^ 2 →
      wNorm (2 * L) μ (fun x => ctaCarlemanOp μ σ b x - q x * b x) ≤ C * Real.sqrt τ →
      wNorm L μ r ≤ Cr / Real.sqrt τ := by
    intro σ τ q b r hτ1 hσ hq hb hb0 hr hrn hw
    have hτpos : 0 < τ := by linarith
    have hsqp : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτpos
    have h1 := oddAmp_residual_le hL hd hdL hμ.continuous hq σ hb hb0
    have hw0 : 0 ≤ wNorm (2 * L) μ (fun x => ctaCarlemanOp μ σ b x - q x * b x) :=
      Real.sqrt_nonneg _
    have h2 := pow_le_pow_left₀ hw0 hw 2
    have hi : Integrable (fun x => wt m x * ‖r x‖ ^ 2) (volume.restrict U) := by
      obtain ⟨C', hC'⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
        (continuous_wt hmc).continuousOn
      refine hr.norm.integrable_sq.bdd_mul (c := C') (continuous_wt hmc).aestronglyMeasurable ?_
      exact (ae_restrict_iff' hUm).mpr (Eventually.of_forall fun x hx => hC' x (subset_closure hx))
    have h3 : ∫ x in boxSetND b3 L, ‖r x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) ≤
        ∫ x in U, wt m x * ‖r x‖ ^ 2 := by
      refine le_trans (le_of_eq ?_) (setIntegral_mono_set hi
        (Eventually.of_forall fun x => mul_nonneg (wt_pos m x).le (sq_nonneg _))
        (Eventually.of_forall hSU))
      refine setIntegral_congr_fun hSm fun x hx => ?_
      simp only [wt, hm, evenExt2_eq μ (hSa x hx)]; ring
    refine Real.sqrt_le_iff.mpr ⟨by positivity, h3.trans (hrn.trans ?_)⟩
    have e1 : (2 * L / σ) ^ 2 = 4 * L ^ 2 / τ ^ 2 := by
      rw [div_pow, ← sq_abs σ, hσ]; ring
    have e2 : (Cr / Real.sqrt τ) ^ 2 = 16 * L ^ 2 * C ^ 2 / τ := by
      rw [div_pow, Real.sq_sqrt hτpos.le, hCr]; ring
    have e3 : (C * Real.sqrt τ) ^ 2 = C ^ 2 * τ := by rw [mul_pow, Real.sq_sqrt hτpos.le]
    rw [e1, e2]
    calc 4 * L ^ 2 / τ ^ 2 * _ ≤ 4 * L ^ 2 / τ ^ 2 * (2 * (C ^ 2 * τ)) :=
          mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
      _ = 8 * L ^ 2 * C ^ 2 / τ := by field_simp; ring
      _ ≤ 16 * L ^ 2 * C ^ 2 / τ := by gcongr; norm_num
  -- the CGO pair
  have hex : ∀ τ : ℝ, ∃ r₁ r₂ : R3 → ℂ, τ₀ ≤ τ →
      MemLp r₁ 2 (volume.restrict (boxSetND b3 L)) ∧
      MemLp r₂ 2 (volume.restrict (boxSetND b3 L)) ∧
      wNorm L μ r₁ ≤ Cr / Real.sqrt τ ∧ wNorm L μ r₂ ≤ Cr / Real.sqrt τ ∧
      ∫ x in boxSetND b3 L, (ctaPotential μ c₁ x - ctaPotential μ c₂ x) *
          (b₁ τ x + r₁ x) * (b₂ τ x + r₂ x) * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) = 0 := by
    intro τ
    by_cases hτ : τ₀ ≤ τ
    swap
    · exact ⟨0, 0, fun h => absurd h hτ⟩
    have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
    have hτpos : 0 < τ := by linarith
    have hτM : 2 * L * M ≤ |τ| := by rw [abs_of_pos hτpos]; exact (le_max_right _ _).trans hτ
    obtain ⟨hbc₁, hbc₂⟩ := hb_c τ hτ1
    have h01 : ∀ x : R3, |x 1 - a| ≤ d → |x 2| ≤ L / 2 + d → b₁ τ x = 0 := fun x h h' =>
      (hb_0 τ x h h').1
    have h02 : ∀ x : R3, |x 1 - a| ≤ d → |x 2| ≤ L / 2 + d → b₂ τ x = 0 := fun x h h' =>
      (hb_0 τ x h h').2
    have hoc₁ := contDiff_oddAmp a d hbc₁
    have hoc₂ := contDiff_oddAmp a d hbc₂
    obtain ⟨r₁, hr₁, hro₁, hrn₁, hsol₁⟩ := exists_odd_cgo hUm hUb (refl3_mem_dblBox L d) hL.le hM0
      hUD hmc (evenExt2_refl a μ) (continuous_evenExt3 a hq₁) (evenExt3_refl a _) hq₁M hτpos.ne'
      hτM hoc₁ (oddAmp_refl a d _)
    obtain ⟨r₂, hr₂, hro₂, hrn₂, hsol₂⟩ := exists_odd_cgo hUm hUb (refl3_mem_dblBox L d) hL.le hM0
      hUD hmc (evenExt2_refl a μ) (continuous_evenExt3 a hq₂) (evenExt3_refl a _) hq₂M
      (neg_ne_zero.mpr hτpos.ne') (by rwa [abs_neg]) hoc₂ (oddAmp_refl a d _)
    have hrestr := Measure.restrict_mono (μ := (volume : Measure R3)) hSU le_rfl
    refine ⟨r₁, r₂, fun _ => ⟨hr₁.mono_measure hrestr, hr₂.mono_measure hrestr,
      hrem hτ1 (abs_of_pos hτpos) hq₁ hbc₁ h01 hr₁ hrn₁ (hres τ hτ1).1,
      hrem hτ1 (by rw [abs_neg, abs_of_pos hτpos]) hq₂ hbc₂ h02 hr₂ hrn₂ (hres τ hτ1).2, ?_⟩⟩
    -- the pairing identity
    have hmem : ∀ {σ : ℝ} {o r : R3 → ℂ}, ContDiff ℝ 2 o → MemLp r 2 (volume.restrict U) →
        MemLp (U.indicator fun x => Complex.exp (((σ * x 0 : ℝ) : ℂ)) * (o x + r x)) 2 volume := by
      intro σ o r ho hr
      refine (memLp_indicator_iff_restrict hUm.nullMeasurableSet).mpr ?_
      have hom : MemLp o 2 (volume.restrict U) :=
        (memLp_restrict_of_continuous hUb.isCompact_closure ho.continuous).mono_measure
          (Measure.restrict_mono subset_closure le_rfl)
      obtain ⟨C', hC'⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
        (contDiff_expx0 σ).continuous.continuousOn
      refine (hom.add hr).of_le_mul (c := C')
        ((contDiff_expx0 σ).continuous.aestronglyMeasurable.mul
          (hom.add hr).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' hUm).mpr (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC' x (subset_closure hx)) (norm_nonneg _)
    have hodd : ∀ {σ : ℝ} {o r : R3 → ℂ}, (∀ x, o (refl3 a x) = -o x) →
        (∀ x, r (refl3 a x) = -r x) → ∀ x,
        U.indicator (fun x => Complex.exp (((σ * x 0 : ℝ) : ℂ)) * (o x + r x)) (refl3 a x) =
          -U.indicator (fun x => Complex.exp (((σ * x 0 : ℝ) : ℂ)) * (o x + r x)) x := by
      intro σ o r ho hr x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, indicator_of_mem ((refl3_mem_dblBox L d x).mpr hx), ho, hr,
          refl3_apply_0]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem fun h =>
          hx ((refl3_mem_dblBox L d x).mp h), neg_zero]
    have h := hiddenWall_pairing_eq_zero hL hRL hc_min hμ hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂
      hA₁ hA₂ hE₁ hE₂ hdtn hq₁ hq₂ hUo (closure_box_subset_dblBox hd)
      (hmem (σ := τ) hoc₁ hr₁) (hmem (σ := -τ) hoc₂ hr₂)
      (hodd (oddAmp_refl a d _) hro₁) (hodd (oddAmp_refl a d _) hro₂)
      (IsVeryWeakCTA.congr_on hsol₁ fun x hx => (indicator_of_mem hx fun x : R3 =>
        Complex.exp (((τ * x 0 : ℝ) : ℂ)) * (oddAmp a d (b₁ τ) x + r₁ x)).symm)
      (IsVeryWeakCTA.congr_on hsol₂ fun x hx => (indicator_of_mem hx fun x : R3 =>
        Complex.exp (((-τ * x 0 : ℝ) : ℂ)) * (oddAmp a d (b₂ τ) x + r₂ x)).symm)
    rw [← h]
    refine setIntegral_congr_fun hSm fun x hx => ?_
    have hxU := hSU hx
    have e1 := (oddAmp_eventuallyEq hd h01 (hSa x hx) hxU.2.2).eq_of_nhds
    have e2 := (oddAmp_eventuallyEq hd h02 (hSa x hx) hxU.2.2).eq_of_nhds
    simp only [indicator_of_mem hxU, e1, e2, wt]
    have h1 := exp_neg_mul_exp (τ * x 0)
    have h2 : Complex.exp (((-τ * x 0 : ℝ) : ℂ)) = Complex.exp (((-(τ * x 0) : ℝ) : ℂ)) := by
      congr 2; ring
    rw [h2]
    linear_combination (-(((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
      (ctaPotential μ c₁ x - ctaPotential μ c₂ x) * (b₁ τ x + r₁ x) * (b₂ τ x + r₂ x))) * h1
  choose r₁ r₂ hr using hex
  have hevτ : ∀ᶠ τ in atTop, τ₀ ≤ τ := eventually_ge_atTop τ₀
  refine cgo_pair_limit_L2 (M := 2 * M) (C_r := Cr) hL (by positivity) hB (by positivity)
    hμ.continuous (hq₁.sub hq₂) (fun x hx => ?_) (b₁ := b₁) (b₂ := b₂) (r₁ := r₁) (r₂ := r₂)
    ?_ ?_ ?_ ?_ hlead
  · have h1 := hq₁M x (hSU hx)
    have h2 := hq₂M x (hSU hx)
    rw [evenExt3_eq _ (hSa x hx)] at h1 h2
    exact (norm_sub_le _ _).trans (by linarith)
  · filter_upwards [hevτ] with τ hτ
    have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
    exact ⟨memLp_box_of_continuous hL (hb_c τ hτ1).1.continuous,
      memLp_box_of_continuous hL (hb_c τ hτ1).2.continuous, (hr τ hτ).1, (hr τ hτ).2.1⟩
  · filter_upwards [hevτ] with τ hτ using (hr τ hτ).2.2.2.2
  · filter_upwards [hevτ] with τ hτ using hb_bd τ ((le_max_left _ _).trans hτ)
  · filter_upwards [hevτ] with τ hτ using ⟨(hr τ hτ).2.2.1, (hr τ hτ).2.2.2.1⟩

end MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D
