/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D
public import MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Smoothing very weak solutions when the transversal metric is only continuous

A very weak `L²` solution of `Δ_g u = q u`, `g = dx₀² + e^{2m}(dx₁² + dx₂²)`, is approximated in
`L²` on compact sets by smooth functions whose equation residual tends to `0` in `L²`, assuming
only that `m` is **continuous**. No elliptic regularity, Caccioppoli inequality or Friedrichs
commutator is used: the kernel is anisotropic, `K(z) = α_δ(z₀) β_ε(z₁) β_ε(z₂)`. As `e^{2m}` does
not depend on `x₀`, the only commutator is `≤ ω(ε) ‖α_δ''‖_{L¹}`, with `ω` the modulus of
continuity of `e^{2m}`, and it is made small by choosing `ε` after `δ`.

The kernel is even in `x₁`, so odd solutions (about any plane `x₁ = a`) have odd approximations.

* `exists_smooth_approx`: the approximation theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAContinuousMetricMollify3D

open MeasureTheory Metric Real Set Topology Filter
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
open MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)

/-! ## Convolution with a compactly supported real kernel -/

/-- `(k * f)(x) = ∫ k(x - y) f(y) dy` for a real kernel `k`. -/
noncomputable def cv (k : R3 → ℝ) (f : R3 → ℂ) (x : R3) : ℂ := ∫ y, (k (x - y) : ℂ) * f y

lemma cv_eq_sub (k : R3 → ℝ) (f : R3 → ℂ) (x : R3) :
    cv k f x = ∫ w, (k w : ℂ) * f (x - w) := by
  unfold cv
  rw [← integral_sub_left_eq_self (fun y => (k (x - y) : ℂ) * f y) volume x]
  simp

lemma cv_eq_convolution (k : R3 → ℝ) (f : R3 → ℂ) :
    cv k f = convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x
  rw [cv_eq_sub]
  unfold convolution
  simp

lemma integrable_cv {k : R3 → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    {f : R3 → ℂ} (hf : LocallyIntegrable f volume) (x : R3) :
    Integrable (fun y => (k (x - y) : ℂ) * f y) volume :=
  integrable_ofReal_mul (hk.comp (continuous_const.sub continuous_id))
    (hkc.comp_homeomorph (Homeomorph.subLeft x)) hf

/-- The partial derivative of a real kernel. -/
noncomputable def pd (j : Fin 3) (k : R3 → ℝ) (z : R3) : ℝ := fderiv ℝ k z (b3 j)

lemma contDiff_pd {k : R3 → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (pd j k) :=
  (hk.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma hasCompactSupport_pd {k : R3 → ℝ} (hk : HasCompactSupport k) (j : Fin 3) :
    HasCompactSupport (pd j k) := hk.fderiv_apply (𝕜 := ℝ) (b3 j)

lemma contDiff_cv {k : R3 → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k)
    {f : R3 → ℂ} (hf : LocallyIntegrable f volume) : ContDiff ℝ (⊤ : ℕ∞) (cv k f) := by
  rw [cv_eq_convolution]
  exact hkc.contDiff_convolution_left _ hk hf

lemma dirDeriv_cv {k : R3 → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k)
    {f : R3 → ℂ} (hf : LocallyIntegrable f volume) (j : Fin 3) :
    dirDeriv b3 j (cv k f) = cv (pd j k) f := by
  funext x
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by exact_mod_cast le_top)
  have h := hkc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk1 hf x
  unfold dirDeriv
  rw [cv_eq_convolution, h.fderiv, cv_eq_sub]
  unfold convolution
  have hi : Integrable (fun t => (ContinuousLinearMap.precompL R3
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)) (fderiv ℝ k t) (f (x - t))) volume := by
    have hc : ConvolutionExistsAt (fderiv ℝ k) f x (ContinuousLinearMap.precompL R3
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)) volume :=
      (hkc.fderiv ℝ).convolutionExists_left _ (hk1.continuous_fderiv one_ne_zero) hf x
    exact hc
  rw [ContinuousLinearMap.integral_apply hi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [ContinuousLinearMap.precompL_apply, pd]

/-! ## `L²` approximation by a nonnegative unit-mass kernel -/

lemma cv_L2_bound {k : R3 → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hk0 : ∀ w, 0 ≤ k w) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    MemLp (cv k f) 2 volume ∧
      ∫ z, ‖cv k f z‖ ^ 2 ≤ (∫ w, k w) ^ 2 * ∫ z, ‖f z‖ ^ 2 := by
  have hfl := hf.locallyIntegrable one_le_two
  have hc : Continuous (cv k f) := by
    rw [cv_eq_convolution]; exact hkc.continuous_convolution_left _ hk hfl
  refine young_kernel hk hkc hk0 hf hc.aestronglyMeasurable fun z => ?_
  rw [cv_eq_sub]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp [abs_of_nonneg (hk0 w)]

lemma cv_sub {k : R3 → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    {f g : R3 → ℂ} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (x : R3) :
    cv k (fun y => f y - g y) x = cv k f x - cv k g x := by
  unfold cv
  rw [← integral_sub (integrable_cv hk hkc hf x) (integrable_cv hk hkc hg x)]
  congr 1; funext y; ring

lemma norm_cv_sub_le {k : R3 → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hk0 : ∀ w, 0 ≤ k w) (hk1 : ∫ w, k w = 1) {g : R3 → ℂ} (hg : Continuous g) {s ρ : ℝ}
    (hkρ : ∀ w, ρ < ‖w‖ → k w = 0) {z : R3} (hs : ∀ w, ‖w‖ ≤ ρ → ‖g (z - w) - g z‖ ≤ s) :
    ‖cv k g z - g z‖ ≤ s := by
  have hkI : Integrable k volume := hk.integrable_of_hasCompactSupport hkc
  have hkC : Continuous fun w => (k w : ℂ) := Complex.continuous_ofReal.comp hk
  have hkCc : HasCompactSupport fun w => (k w : ℂ) := hkc.comp_left Complex.ofReal_zero
  have hgz : Continuous fun w => g (z - w) := hg.comp (continuous_const.sub continuous_id)
  have h1 : g z = ∫ w, (k w : ℂ) * g z := by
    rw [integral_mul_const, integral_complex_ofReal, hk1, Complex.ofReal_one, one_mul]
  have h2 : cv k g z - g z = ∫ w, (k w : ℂ) * (g (z - w) - g z) := by
    rw [cv_eq_sub]
    conv_lhs => rw [h1]
    have a1 : Integrable fun w => (k w : ℂ) * g (z - w) :=
      (hkC.mul hgz).integrable_of_hasCompactSupport hkCc.mul_right
    have a2 : Integrable fun w => (k w : ℂ) * g z :=
      (hkC.mul continuous_const).integrable_of_hasCompactSupport hkCc.mul_right
    rw [← integral_sub a1 a2]
    congr 1; funext w; ring
  rw [h2]
  calc _ ≤ ∫ w, k w * s := by
        refine norm_integral_le_of_norm_le (hkI.mul_const s) (Eventually.of_forall fun w => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hk0 w)]
        by_cases hw : ‖w‖ ≤ ρ
        · exact mul_le_mul_of_nonneg_left (hs w hw) (hk0 w)
        · simp [hkρ w (not_le.mp hw)]
    _ = s := by rw [integral_mul_const, hk1, one_mul]

/-- **`L²` approximation, uniformly in the kernel.** -/
theorem exists_cv_approx {f : R3 → ℂ} (hf : MemLp f 2 volume) {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ > 0, ∀ k : R3 → ℝ, Continuous k → HasCompactSupport k → (∀ w, 0 ≤ k w) →
      ∫ w, k w = 1 → (∀ w, ρ₀ < ‖w‖ → k w = 0) → ∫ z, ‖cv k f z - f z‖ ^ 2 ≤ η := by
  obtain ⟨g, hgc, hfg, hg, hgL⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < η / 9))).ne'
  have hfgL : MemLp (fun z => f z - g z) 2 volume := hf.sub hgL
  have hfg2 : ∫ z, ‖f z - g z‖ ^ 2 ≤ η / 9 := by
    have h := integral_norm_sq_le_of_eLpNorm_le hfgL (Real.sqrt_nonneg _) hfg
    rwa [Real.sq_sqrt (by positivity)] at h
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : R3)
  set B : Set R3 := closedBall 0 (R + 1)
  set V : ℝ := (volume B).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hs : 0 < Real.sqrt (η / (9 * (V + 1))) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨r, hr, hru⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hg) _ hs
  refine ⟨min 1 (r / 2), lt_min one_pos (by positivity), fun k hk hkc hk0 hk1 hkρ => ?_⟩
  have hpt : ∀ z, ‖cv k g z - g z‖ ≤ Real.sqrt (η / (9 * (V + 1))) := fun z =>
    norm_cv_sub_le hk hkc hk0 hk1 hg hkρ fun w hw => by
      rw [← dist_eq_norm]
      refine (hru ?_).le
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith [min_le_right 1 (r / 2)]
  have hg0 : ∀ z, R < ‖z‖ → g z = 0 := fun z hz => by
    by_contra h
    have := hR (subset_tsupport g h)
    rw [mem_closedBall_zero_iff] at this; linarith
  have hoff : ∀ z ∉ B, cv k g z - g z = 0 := fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    refine norm_le_zero_iff.mp (norm_cv_sub_le hk hkc hk0 hk1 hg hkρ fun w hw => ?_)
    have : R < ‖z - w‖ := by
      linarith [norm_sub_norm_le z w, min_le_left 1 (r / 2)]
    rw [hg0 _ this, hg0 z (by linarith)]; simp
  have hcg := cv_L2_bound hk hkc hk0 hgL
  have hcfg := cv_L2_bound hk hkc hk0 hfgL
  have hgg : ∫ z, ‖cv k g z - g z‖ ^ 2 ≤ η / 9 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun z hz => by
      rw [hoff z hz]; simp]
    have hBf : volume B < ⊤ := measure_closedBall_lt_top
    calc _ ≤ ∫ _ in B, η / (9 * (V + 1)) := by
          refine setIntegral_mono_on (hcg.1.sub hgL).norm.integrable_sq.integrableOn
            (integrableOn_const hBf.ne) isClosed_closedBall.measurableSet fun z _ => ?_
          calc _ ≤ Real.sqrt (η / (9 * (V + 1))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hpt z) 2
            _ = _ := Real.sq_sqrt (by positivity)
      _ = V * (η / (9 * (V + 1))) := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ η / 9 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have i1 : Integrable fun z => ‖cv k (fun y => f y - g y) z‖ ^ 2 := hcfg.1.norm.integrable_sq
  have i2 : Integrable fun z => ‖cv k g z - g z‖ ^ 2 := (hcg.1.sub hgL).norm.integrable_sq
  have i3 : Integrable fun z => ‖f z - g z‖ ^ 2 := hfgL.norm.integrable_sq
  have hcL := (cv_L2_bound hk hkc hk0 hf).1
  calc ∫ z, ‖cv k f z - f z‖ ^ 2
      ≤ ∫ z, (3 * ‖cv k (fun y => f y - g y) z‖ ^ 2 + 3 * ‖cv k g z - g z‖ ^ 2 +
          3 * ‖f z - g z‖ ^ 2) := by
        refine integral_mono (hcL.sub hf).norm.integrable_sq
          (((i1.const_mul 3).add (i2.const_mul 3)).add (i3.const_mul 3)) fun z => ?_
        simp only
        have e : cv k f z - f z = cv k (fun y => f y - g y) z + (cv k g z - g z) -
            (f z - g z) := by
          rw [cv_sub hk hkc (hf.locallyIntegrable one_le_two) (hgL.locallyIntegrable one_le_two)]
          ring
        have h := (norm_sub_le (cv k (fun y => f y - g y) z + (cv k g z - g z)) (f z - g z)).trans
          (add_le_add_left (norm_add_le _ _) _)
        rw [← e] at h
        have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith [sq_nonneg (‖cv k (fun y => f y - g y) z‖ - ‖cv k g z - g z‖),
          sq_nonneg (‖cv k (fun y => f y - g y) z‖ - ‖f z - g z‖),
          sq_nonneg (‖cv k g z - g z‖ - ‖f z - g z‖)]
    _ = 3 * (∫ z, ‖cv k (fun y => f y - g y) z‖ ^ 2) + 3 * (∫ z, ‖cv k g z - g z‖ ^ 2) +
          3 * ∫ z, ‖f z - g z‖ ^ 2 := by
        have i12 : Integrable fun z => 3 * ‖cv k (fun y => f y - g y) z‖ ^ 2 +
            3 * ‖cv k g z - g z‖ ^ 2 := (i1.const_mul 3).add (i2.const_mul 3)
        rw [integral_add i12 (i3.const_mul 3),
          integral_add (i1.const_mul 3) (i2.const_mul 3), integral_const_mul, integral_const_mul,
          integral_const_mul]
    _ ≤ η := by
        have := hcfg.2
        rw [hk1, one_pow, one_mul] at this
        linarith

/-- Four-term additivity of the integral, in pointwise form. -/
lemma integral_comb4 {f₁ f₂ f₃ f₄ : R3 → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂)
    (h₃ : Integrable f₃) (h₄ : Integrable f₄) :
    (∫ x, f₁ x) + ((∫ x, f₂ x) + ∫ x, f₃ x) - (∫ x, f₄ x) =
      ∫ x, (f₁ x + (f₂ x + f₃ x) - f₄ x) := by
  have h23 : Integrable fun x => f₂ x + f₃ x := h₂.add h₃
  have h123 : Integrable fun x => f₁ x + (f₂ x + f₃ x) := h₁.add h23
  rw [integral_sub h123 h₄, integral_add h₁ h23, integral_add h₂ h₃]

/-! ## The anisotropic product kernel -/

/-- `K(z) = α(z₀) β(z₁) β(z₂)`. -/
noncomputable def kern (α β : ℝ → ℝ) (z : R3) : ℝ := α (z 0) * (β (z 1) * β (z 2))

lemma integral_kern (α β : ℝ → ℝ) :
    ∫ z, kern α β z = (∫ t, α t) * ((∫ t, β t) * ∫ t, β t) := by
  have h1 : ∫ z : R3, kern α β z = ∫ y : Fin 3 → ℝ, α (y 0) * (β (y 1) * β (y 2)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
      (g := fun y : Fin 3 → ℝ => α (y 0) * (β (y 1) * β (y 2)))
  have h2 := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin 3) (E := fun _ => ℝ)
    (fun i => ![α, β, β] i)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
  rw [h1, ← mul_assoc, ← h2]
  simp only [mul_assoc]

lemma contDiff_kern {α β : ℝ → ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hβ : ContDiff ℝ (⊤ : ℕ∞) β) :
    ContDiff ℝ (⊤ : ℕ∞) (kern α β) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) fun z : R3 => z i := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  exact (hα.comp (hp 0)).mul ((hβ.comp (hp 1)).mul (hβ.comp (hp 2)))

/-- `∂₀ (α ⊗ β ⊗ β) = α' ⊗ β ⊗ β`. -/
lemma pd_zero_kern {α β : ℝ → ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hβ : ContDiff ℝ (⊤ : ℕ∞) β) :
    pd 0 (kern α β) = kern (deriv α) β := by
  funext z
  have hd : DifferentiableAt ℝ (kern α β) z :=
    (contDiff_kern hα hβ).differentiable (by simp) z
  have h1 : pd 0 (kern α β) z = lineDeriv ℝ (kern α β) z (b3 0) := hd.lineDeriv_eq_fderiv.symm
  rw [h1, lineDeriv]
  have h2 : (fun t : ℝ => kern α β (z + t • b3 0)) =
      fun t => α (z 0 + t) * (β (z 1) * β (z 2)) := by
    funext t; simp [kern, b3, EuclideanSpace.basisFun_apply]
  rw [h2, deriv_mul_const (by
    exact ((hα.differentiable (by simp)).comp (differentiable_id.const_add _)) 0),
    deriv_comp_const_add]
  simp [kern]

lemma norm_le_sum (z : R3) : ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
  have h : z = z 0 • b3 0 + z 1 • b3 1 + z 2 • b3 2 := by
    ext j; fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]
  have hb : ∀ i : Fin 3, ‖b3 i‖ = 1 := fun i => b3.orthonormal.1 i
  calc ‖z‖ = ‖z 0 • b3 0 + z 1 • b3 1 + z 2 • b3 2‖ := by rw [← h]
    _ ≤ ‖z 0 • b3 0‖ + ‖z 1 • b3 1‖ + ‖z 2 • b3 2‖ := norm_add₃_le
    _ = _ := by simp only [norm_smul, hb, mul_one, Real.norm_eq_abs]

/-! ## Reflection in a plane `x₁ = a` -/

/-- Reflection `(x₀, x₁, x₂) ↦ (x₀, 2a - x₁, x₂)`. -/
def refl3 (a : ℝ) (x : R3) : R3 := mk3 (x 0) (2 * a - x 1) (x 2)

@[simp] lemma refl3_apply_0 (a : ℝ) (x : R3) : refl3 a x 0 = x 0 := rfl
@[simp] lemma refl3_apply_1 (a : ℝ) (x : R3) : refl3 a x 1 = 2 * a - x 1 := rfl
@[simp] lemma refl3_apply_2 (a : ℝ) (x : R3) : refl3 a x 2 = x 2 := rfl

@[simp] lemma refl3_refl3 (a : ℝ) (x : R3) : refl3 a (refl3 a x) = x := by
  ext j; fin_cases j <;> simp [refl3]

lemma refl3_eq (a : ℝ) (x : R3) :
    refl3 a x = ((ℝ ∙ (b3 1 : R3))ᗮ.reflection x) + (2 * a) • b3 1 := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext j; fin_cases j <;>
    simp [refl3, mk3, b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  ring

lemma contDiff_refl3 (a : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (refl3 a) := by
  rw [show refl3 a = fun x => _ from funext (refl3_eq a)]
  exact ((ℝ ∙ (b3 1 : R3))ᗮ.reflection.toContinuousLinearEquiv.contDiff).add contDiff_const

lemma measurePreserving_refl3 (a : ℝ) : MeasurePreserving (refl3 a) volume volume := by
  rw [show refl3 a = (fun x => x + (2 * a) • b3 1) ∘ (ℝ ∙ (b3 1 : R3))ᗮ.reflection from
    funext (refl3_eq a)]
  exact (measurePreserving_add_right volume _).comp
    (LinearIsometryEquiv.measurePreserving ((ℝ ∙ (b3 1 : R3))ᗮ.reflection))

/-- `refl3 a` as a homeomorphism. -/
def refl3Homeo (a : ℝ) : R3 ≃ₜ R3 where
  toFun := refl3 a
  invFun := refl3 a
  left_inv := refl3_refl3 a
  right_inv := refl3_refl3 a
  continuous_toFun := (contDiff_refl3 a (n := 0)).continuous
  continuous_invFun := (contDiff_refl3 a (n := 0)).continuous

lemma integral_comp_refl3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ)
    (f : R3 → E) : ∫ x, f (refl3 a x) = ∫ x, f x :=
  (measurePreserving_refl3 a).integral_comp (refl3Homeo a).measurableEmbedding f

/-- Convolution with an `x₁`-even kernel keeps oddness about `x₁ = a`. -/
lemma cv_kern_refl3 {α β : ℝ → ℝ} (hβ : ∀ t, β (-t) = β t) {u : R3 → ℂ} {a : ℝ}
    (hu : ∀ᵐ x, u (refl3 a x) = -u x) (x : R3) :
    cv (kern α β) u (refl3 a x) = -cv (kern α β) u x := by
  unfold cv
  rw [← integral_comp_refl3 a, ← integral_neg]
  refine integral_congr_ae (hu.mono fun y hy => ?_)
  have hk : kern α β (refl3 a x - refl3 a y) = kern α β (x - y) := by
    simp only [kern, PiLp.sub_apply, refl3_apply_0, refl3_apply_1, refl3_apply_2]
    rw [show 2 * a - x 1 - (2 * a - y 1) = -(x 1 - y 1) by ring, hβ]
  simp only [hk, hy]; ring

/-! ## The approximation theorem -/

/-- Uniform continuity near a compact set. -/
lemma exists_modulus {E : Type*} [NormedAddCommGroup E] {h : R3 → E} (hh : Continuous h)
    {K : Set R3} (hK : IsCompact K) {s : ℝ} (hs : 0 < s) :
    ∃ ρ > 0, ∀ x ∈ K, ∀ y, ‖x - y‖ ≤ ρ → ‖h x - h y‖ ≤ s := by
  have h1 := hK.uniformContinuousAt_of_continuousAt h (fun a _ => hh.continuousAt)
    (Metric.dist_mem_uniformity hs)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_uniformity_dist.mp h1
  refine ⟨r / 2, by positivity, fun x hx y hxy => ?_⟩
  have h2 := hr' (a := x) (b := y) (by rw [dist_eq_norm]; linarith) hx
  rw [← dist_eq_norm]; exact (show dist (h x) (h y) < s from h2).le

lemma dirDeriv_comp_sub {k : R3 → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (j : Fin 3) (x y : R3) :
    dirDeriv b3 j (fun y => (k (x - y) : ℂ)) y = -(pd j k (x - y) : ℂ) := by
  have h1 : HasFDerivAt k (fderiv ℝ k (x - y)) (x - y) :=
    (hk.differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : R3 => x - y) (-ContinuousLinearMap.id ℝ R3) y :=
    (hasFDerivAt_id y).const_sub x
  have h3 := (Complex.ofRealCLM.hasFDerivAt.comp y (h1.comp y h2)).fderiv
  unfold dirDeriv pd
  rw [show (fun y => (k (x - y) : ℂ)) = Complex.ofRealCLM ∘ (k ∘ fun y => x - y) from rfl, h3]
  simp

lemma dirDeriv2_comp_sub {k : R3 → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (j : Fin 3) (x y : R3) :
    dirDeriv b3 j (dirDeriv b3 j (fun y => (k (x - y) : ℂ))) y = (pd j (pd j k) (x - y) : ℂ) := by
  have h1 : dirDeriv b3 j (fun y => (k (x - y) : ℂ)) =
      fun y => (((fun z => -pd j k z) (x - y) : ℝ) : ℂ) := by
    funext y; rw [dirDeriv_comp_sub hk]; push_cast; rfl
  rw [h1, dirDeriv_comp_sub (contDiff_pd hk j).neg]
  have : pd j (fun z => -pd j k z) (x - y) = -pd j (pd j k) (x - y) := by
    unfold pd
    rw [fderiv_fun_neg]; rfl
  rw [this]; push_cast; ring

/-- **Smooth approximation of very weak solutions, continuous transversal metric.** Let
`u ∈ L²(ℝ³)` be a very weak solution of `Δ_g u = q u` on the open set `U ⊇ K₀`, `K₀` compact. For
every `η > 0` there is a smooth `g` with `∫_{K₀} |g - u|² ≤ η` and
`∫_{K₀} |e^{2m}(Δ_g g - q g)|² ≤ η`; and `g` is odd about `x₁ = a` whenever `u` is. -/
theorem exists_smooth_approx {U K₀ : Set R3} (hU : IsOpen U) (hK : IsCompact K₀) (hKU : K₀ ⊆ U)
    {m : R2 → ℝ} (hm : Continuous m) {q : R3 → ℂ} (hq : Continuous q) {u : R3 → ℂ}
    (hu : MemLp u 2 volume) (hsol : IsVeryWeakCTA U m q u) {η : ℝ} (hη : 0 < η) :
    ∃ g : R3 → ℂ, ContDiff ℝ 2 g ∧ ∫ x in K₀, ‖g x - u x‖ ^ 2 ≤ η ∧
      ∫ x in K₀, ‖(wt m x : ℂ) * (ctaLaplacian m g x - q x * g x)‖ ^ 2 ≤ η ∧
      ∀ a : ℝ, (∀ᵐ x, u (refl3 a x) = -u x) → ∀ x, g (refl3 a x) = -g x := by
  have hul := hu.locallyIntegrable one_le_two
  have hWc := continuous_wt hm
  have hW : Continuous fun x => (wt m x : ℂ) := Complex.continuous_ofReal.comp hWc
  set B : ℝ := ∫ x, ‖u x‖ ^ 2 with hB
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  set s : ℝ := Real.sqrt (η / (B + 1)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsB : s ^ 2 * B ≤ η := by
    rw [hs, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- the scale `δ` along `x₀`
  obtain ⟨ρ₁, hρ₁, happ⟩ := exists_cv_approx hu hη
  obtain ⟨ρ₂, hρ₂, hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨ρ₃, hρ₃, hmodq⟩ := exists_modulus (hW.mul hq) hK (by positivity : 0 < s / 2)
  set δ : ℝ := min ρ₁ (min ρ₂ ρ₃) / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : 3 * δ ≤ ρ₁ := by rw [hδ]; linarith [min_le_left ρ₁ (min ρ₂ ρ₃)]
  have hδ2 : 3 * δ ≤ ρ₂ := by
    rw [hδ]; linarith [min_le_right ρ₁ (min ρ₂ ρ₃), min_le_left ρ₂ ρ₃]
  have hδ3 : 3 * δ ≤ ρ₃ := by
    rw [hδ]; linarith [min_le_right ρ₁ (min ρ₂ ρ₃), min_le_right ρ₂ ρ₃]
  let fα : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  set α : ℝ → ℝ := fα.normed volume with hα
  have hαs : ContDiff ℝ (⊤ : ℕ∞) α := fα.contDiff_normed
  have hαc : HasCompactSupport α := fα.hasCompactSupport_normed
  have hα0 : ∀ t, δ < |t| → α t = 0 := fun t ht => by
    by_contra h
    have : t ∈ Function.support (fα.normed volume) := h
    rw [fα.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at this
    exact absurd this (not_lt.mpr ht.le)
  have hα1s : ContDiff ℝ (⊤ : ℕ∞) (deriv α) := (contDiff_infty_iff_deriv.mp hαs).2
  have hα2s : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv α)) := (contDiff_infty_iff_deriv.mp hα1s).2
  have hα2c : HasCompactSupport (deriv (deriv α)) := hαc.deriv.deriv
  have hd0 : ∀ {f : ℝ → ℝ}, (∀ t, δ < |t| → f t = 0) → ∀ t, δ < |t| → deriv f t = 0 := by
    intro f hf t ht
    have : f =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt ht] with y hy using hf y hy
    rw [this.deriv_eq]; simp
  have hα2z := hd0 (hd0 hα0)
  set A : ℝ := ∫ t, |deriv (deriv α) t| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun t => abs_nonneg _
  -- the scale `ε` across
  obtain ⟨ρ₄, hρ₄, hmodw⟩ := exists_modulus hWc hK (by positivity : 0 < s / (2 * (A + 1)))
  set ε : ℝ := min δ (ρ₄ / 2) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε4 : 2 * ε ≤ ρ₄ := by rw [hε]; linarith [min_le_right δ (ρ₄ / 2)]
  let fβ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  set β : ℝ → ℝ := fβ.normed volume with hβ
  have hβs : ContDiff ℝ (⊤ : ℕ∞) β := fβ.contDiff_normed
  have hβ0 : ∀ t, ε < |t| → β t = 0 := fun t ht => by
    by_contra h
    have : t ∈ Function.support (fβ.normed volume) := h
    rw [fβ.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at this
    exact absurd this (not_lt.mpr ht.le)
  have hβn : ∀ t, 0 ≤ β t := fun t => fβ.nonneg_normed t
  have hαn : ∀ t, 0 ≤ α t := fun t => fα.nonneg_normed t
  have hα1 : ∫ t, α t = 1 := fα.integral_normed
  have hβ1 : ∫ t, β t = 1 := fβ.integral_normed
  -- supports of product kernels
  have hsupp : ∀ {f : ℝ → ℝ}, (∀ t, δ < |t| → f t = 0) → ∀ z, kern f β z ≠ 0 →
      |z 0| ≤ δ ∧ |z 1| ≤ ε ∧ |z 2| ≤ ε := by
    intro f hf z hz
    refine ⟨?_, ?_, ?_⟩ <;> by_contra h <;> rw [not_le] at h <;> apply hz <;> unfold kern
    · rw [hf _ h, zero_mul]
    · rw [hβ0 _ h, zero_mul, mul_zero]
    · rw [hβ0 _ h, mul_zero, mul_zero]
  have hsuppn : ∀ {f : ℝ → ℝ}, (∀ t, δ < |t| → f t = 0) → ∀ z, 3 * δ < ‖z‖ →
      kern f β z = 0 := by
    intro f hf z hz
    by_contra h
    obtain ⟨h0, h1, h2⟩ := hsupp hf z h
    linarith [norm_le_sum z]
  have hcs : ∀ {f : ℝ → ℝ}, (∀ t, δ < |t| → f t = 0) → HasCompactSupport (kern f β) :=
    fun hf => HasCompactSupport.intro (isCompact_closedBall (0 : R3) (3 * δ)) fun z hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz; exact hsuppn hf z hz
  set K : R3 → ℝ := kern α β with hKdef
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K := contDiff_kern hαs hβs
  have hKc : HasCompactSupport K := hcs hα0
  have hKn : ∀ z, 0 ≤ K z := fun z => mul_nonneg (hαn _) (mul_nonneg (hβn _) (hβn _))
  have hK1 : ∫ z, K z = 1 := by rw [hKdef, integral_kern, hα1, hβ1]; norm_num
  have hK00 : pd 0 (pd 0 K) = kern (deriv (deriv α)) β := by
    rw [hKdef, pd_zero_kern hαs hβs, pd_zero_kern hα1s hβs]
  have hD : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (pd j (pd j K)) := fun j =>
    contDiff_pd (contDiff_pd hKs j) j
  have hDc : ∀ j, HasCompactSupport (pd j (pd j K)) := fun j =>
    hasCompactSupport_pd (hasCompactSupport_pd hKc j) j
  set g : R3 → ℂ := cv K u with hg
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_cv hKs hKc hul
  have hg2 : ContDiff ℝ 2 g := contDiff_infty.mp hgs 2
  have hgd : ∀ j, dirDeriv b3 j (dirDeriv b3 j g) = cv (pd j (pd j K)) u := fun j => by
    rw [hg, dirDeriv_cv hKs hKc hul,
      dirDeriv_cv (contDiff_pd hKs j) (hasCompactSupport_pd hKc j) hul]
  refine ⟨g, hg2, ?_, ?_, fun a ha x => cv_kern_refl3 (fun t => fβ.normed_neg t) ha x⟩
  · have h1 := happ K hKs.continuous hKc hKn hK1 fun w hw => hsuppn hα0 w (by linarith)
    refine (setIntegral_le_integral ?_ (Eventually.of_forall fun x => sq_nonneg _)).trans h1
    exact ((cv_L2_bound hKs.continuous hKc hKn hu).1.sub hu).norm.integrable_sq
  · -- the residual
    set E : R3 → ℂ := fun x => (wt m x : ℂ) * (ctaLaplacian m g x - q x * g x) with hE
    have hEc : Continuous E :=
      hW.mul ((continuous_ctaLaplacian' hm hg2).sub (hq.mul hg2.continuous))
    set s₁ : ℝ := s / (2 * (A + 1)) with hs₁
    have hs₁0 : 0 < s₁ := by positivity
    set k₁ : R3 → ℝ := fun z => s₁ * |pd 0 (pd 0 K) z| + s / 2 * K z with hk₁
    have hk₁c : Continuous k₁ :=
      (continuous_const.mul (hD 0).continuous.abs).add (continuous_const.mul hKs.continuous)
    have hk₁s : HasCompactSupport k₁ := (((hDc 0).abs).mul_left).add hKc.mul_left
    have hk₁n : ∀ z, 0 ≤ k₁ z := fun z => by
      have := hKn z
      positivity
    have hk₁i : ∫ z, k₁ z ≤ s := by
      have i1 : Integrable (fun z => s₁ * |pd 0 (pd 0 K) z|) volume :=
        ((hD 0).continuous.integrable_of_hasCompactSupport (hDc 0)).abs.const_mul _
      have i2 : Integrable (fun z => s / 2 * K z) volume :=
        (hKs.continuous.integrable_of_hasCompactSupport hKc).const_mul _
      have h3 : ∫ z, |pd 0 (pd 0 K) z| = A := by
        have : (fun z => |pd 0 (pd 0 K) z|) = kern (fun t => |deriv (deriv α) t|) β := by
          funext z
          rw [hK00]; simp only [kern, abs_mul, abs_of_nonneg (hβn _)]
        rw [this, integral_kern, hβ1]; ring
      rw [hk₁, integral_add i1 i2, integral_const_mul, integral_const_mul, h3, hK1]
      have : s₁ * A ≤ s / 2 := by
        rw [hs₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hpt : ∀ x ∈ K₀, ‖E x‖ ≤ ∫ w, k₁ w * ‖u (x - w)‖ := by
      intro x hx
      set φ : R3 → ℂ := fun y => (K (x - y) : ℂ) with hφ
      have hφs : ContDiff ℝ 2 φ := Complex.ofRealCLM.contDiff.comp
        ((contDiff_infty.mp hKs 2).comp (contDiff_const.sub contDiff_id))
      have hφz : ∀ y ∉ closedBall x (3 * δ), φ y = 0 := fun y hy => by
        rw [mem_closedBall', dist_eq_norm, not_le] at hy
        simp only [hφ, hsuppn hα0 _ hy, Complex.ofReal_zero, hKdef]
      have hφc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall _ _) hφz
      have hφU : tsupport φ ⊆ U := by
        refine (closure_minimal (fun y hy => ?_) isClosed_closedBall).trans
          (((closedBall_subset_closedBall hδ2).trans
            (closedBall_subset_cthickening hx ρ₂)).trans hthick)
        by_contra h; exact hy (hφz y h)
      have h0 := hsol φ hφs hφc hφU
      have hint : ∀ {c : R3 → ℂ}, Continuous c → HasCompactSupport c →
          Integrable (fun y => c y * u y) volume := fun hc hcc => by
        have := hul.integrable_smul_left_of_hasCompactSupport (𝕜 := ℂ) hc hcc
        simpa [smul_eq_mul] using this
      have hshift : ∀ {k : R3 → ℝ}, Continuous k → HasCompactSupport k →
          Continuous (fun y => (k (x - y) : ℂ)) ∧ HasCompactSupport (fun y => (k (x - y) : ℂ)) :=
        fun hk hkc =>
          ⟨Complex.continuous_ofReal.comp (hk.comp (continuous_const.sub continuous_id)),
          (hkc.comp_homeomorph (Homeomorph.subLeft x)).comp_left Complex.ofReal_zero⟩
      obtain ⟨c0, c0c⟩ := hshift hKs.continuous hKc
      obtain ⟨c1, c1c⟩ := hshift (hD 0).continuous (hDc 0)
      obtain ⟨c2, c2c⟩ := hshift (hD 1).continuous (hDc 1)
      obtain ⟨c3, c3c⟩ := hshift (hD 2).continuous (hDc 2)
      have hEx : E x = ∫ y, (((wt m x : ℂ) * (pd 0 (pd 0 K) (x - y) : ℂ) +
          ((pd 1 (pd 1 K) (x - y) : ℂ) + (pd 2 (pd 2 K) (x - y) : ℂ)) -
          (wt m x : ℂ) * q x * (K (x - y) : ℂ)) * u y) := by
        have e1 : E x = (wt m x : ℂ) * cv (pd 0 (pd 0 K)) u x + (cv (pd 1 (pd 1 K)) u x +
            cv (pd 2 (pd 2 K)) u x) - (wt m x : ℂ) * q x * cv K u x := by
          have := wt_mul_ctaLaplacian m g x
          rw [hgd, hgd, hgd] at this
          simp only [hE]; linear_combination this
        rw [e1]; unfold cv
        rw [← integral_const_mul, ← integral_const_mul,
          integral_comb4 ((hint c1 c1c).const_mul _) (hint c2 c2c) (hint c3 c3c)
            ((hint c0 c0c).const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        ring
      have h0' : ∫ y, (((wt m y : ℂ) * (pd 0 (pd 0 K) (x - y) : ℂ) +
          ((pd 1 (pd 1 K) (x - y) : ℂ) + (pd 2 (pd 2 K) (x - y) : ℂ)) -
          (wt m y : ℂ) * q y * (K (x - y) : ℂ)) * u y) = 0 := by
        rw [← h0]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have := wt_mul_ctaLaplacian m φ y
        simp only [hφ, dirDeriv2_comp_sub hKs] at this
        simp only [hφ]
        linear_combination (-u y) * this
      have j1 : Integrable (fun y => (((wt m x : ℂ) * (pd 0 (pd 0 K) (x - y) : ℂ) +
          ((pd 1 (pd 1 K) (x - y) : ℂ) + (pd 2 (pd 2 K) (x - y) : ℂ)) -
          (wt m x : ℂ) * q x * (K (x - y) : ℂ)) * u y)) volume :=
        hint (((continuous_const.mul c1).add (c2.add c3)).sub (continuous_const.mul c0))
          (((c1c.mul_left).add (c2c.add c3c)).sub c0c.mul_left)
      have j2 : Integrable (fun y => (((wt m y : ℂ) * (pd 0 (pd 0 K) (x - y) : ℂ) +
          ((pd 1 (pd 1 K) (x - y) : ℂ) + (pd 2 (pd 2 K) (x - y) : ℂ)) -
          (wt m y : ℂ) * q y * (K (x - y) : ℂ)) * u y)) volume :=
        hint (((hW.mul c1).add (c2.add c3)).sub ((hW.mul hq).mul c0))
          (((c1c.mul_left).add (c2c.add c3c)).sub c0c.mul_left)
      have hEd : E x = ∫ y, ((((wt m x - wt m y : ℝ) : ℂ) * (pd 0 (pd 0 K) (x - y) : ℂ) -
          ((wt m x : ℂ) * q x - (wt m y : ℂ) * q y) * (K (x - y) : ℂ)) * u y) := by
        rw [← sub_zero (E x), hEx, ← h0', ← integral_sub j1 j2]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only; push_cast; ring
      rw [hEd, ← integral_sub_left_eq_self (fun w => k₁ w * ‖u (x - w)‖) volume x]
      have hR : Integrable (fun y => k₁ (x - y) * ‖u (x - (x - y))‖) volume := by
        simp only [sub_sub_cancel]
        obtain ⟨d1, d2⟩ := hshift hk₁c hk₁s
        refine (hint d1 d2).norm.congr (Eventually.of_forall fun y => ?_)
        simp [abs_of_nonneg (hk₁n _)]
      refine norm_integral_le_of_norm_le hR (Eventually.of_forall fun y => ?_)
      simp only [sub_sub_cancel]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hKn _)]
      refine add_le_add ?_ ?_
      · by_cases hz : pd 0 (pd 0 K) (x - y) = 0
        · simp [hz]
        · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [hK00] at hz
          obtain ⟨-, h1, h2⟩ := hsupp hα2z _ hz
          have hy' : wt m y = wt m (y + (x 0 - y 0) • b3 0) := (wt_add_smul_zero m _ _).symm
          rw [hy', ← Real.norm_eq_abs]
          refine hmodw x hx _ ((norm_le_sum _).trans ?_)
          have e0 : (x - (y + (x 0 - y 0) • b3 0)) 0 = 0 := by
            simp [b3, EuclideanSpace.basisFun_apply]
          have e1 : (x - (y + (x 0 - y 0) • b3 0)) 1 = (x - y) 1 := by
            simp [b3, EuclideanSpace.basisFun_apply]
          have e2 : (x - (y + (x 0 - y 0) • b3 0)) 2 = (x - y) 2 := by
            simp [b3, EuclideanSpace.basisFun_apply]
          rw [e0, e1, e2, abs_zero]; linarith
      · by_cases hz : K (x - y) = 0
        · simp [hz]
        · refine mul_le_mul_of_nonneg_right (hmodq x hx y ?_) (hKn _)
          by_contra h
          exact hz (hsuppn hα0 _ (by linarith [not_le.mp h]))
    have hKm : MeasurableSet K₀ := hK.isClosed.measurableSet
    have hY := young_kernel hk₁c hk₁s hk₁n hu
      (F := K₀.indicator E) (hEc.aestronglyMeasurable.indicator hKm) fun x => by
        by_cases hx : x ∈ K₀
        · rw [Set.indicator_of_mem hx]; exact hpt x hx
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact integral_nonneg fun w => mul_nonneg (hk₁n w) (norm_nonneg _)
    have e : ∫ x in K₀, ‖E x‖ ^ 2 = ∫ x, ‖K₀.indicator E x‖ ^ 2 := by
      rw [← integral_indicator hKm]; congr 1; funext x
      by_cases hx : x ∈ K₀ <;> simp [hx]
    rw [e]
    refine hY.2.trans (le_trans ?_ hsB)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (integral_nonneg hk₁n) hk₁i 2) hB0

end MathlibExt.Analysis.Scattering.CTAContinuousMetricMollify3D
