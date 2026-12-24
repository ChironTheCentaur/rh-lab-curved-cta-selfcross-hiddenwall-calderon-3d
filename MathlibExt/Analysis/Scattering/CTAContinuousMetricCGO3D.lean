/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# CGO remainders on `ℝ × ℝ²` for a transversal metric that is only continuous

For the hidden-wall problem of Kenig–Salo (arXiv:1211.1054, Section 5) the transversal metric
`e^{2m}(dx₁² + dx₂²)` is reflected across the inaccessible wall, so `m` is no longer `C²`. As the
paper remarks, this does no harm: `e^{2m}` does not depend on the Carleman axis `x₀`, and it only
multiplies `∂₀²` in `e^{2m} Δ_g = e^{2m} ∂₀² + ∂₁² + ∂₂²`. This file proves it for tests with
compact support in a set `U ⊆ {|x₀| ≤ D}`:

* `carleman_c2c_est`: `∫ ‖w‖² e^{2m} ≤ (D/τ)² ∫ ‖P_τ w‖² e^{2m}` for `m` continuous;
* `exists_cgo_remainder`: for `C²` amplitudes `b` and `2 D M ≤ |τ|` there is `r ∈ L²(U)` with
  `∫_U ‖r‖² e^{2m} ≤ (2D/τ)² ∫_U ‖P_τ b - q b‖² e^{2m}` such that `e^{τ x₀}(b + r)` is a very
  weak solution of `Δ_g u = q u` on `U`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D

open MeasureTheory Metric Real Set Topology Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)

/-! ## Weights and integration by parts -/

/-- The weight `e^{2m(x₁,x₂)}`, as a real function on `ℝ³`. -/
noncomputable def wt (m : R2 → ℝ) (x : R3) : ℝ := Real.exp (2 * m (yz2 x))

lemma wt_pos (m : R2 → ℝ) (x : R3) : 0 < wt m x := Real.exp_pos _

lemma continuous_wt {m : R2 → ℝ} (hm : Continuous m) : Continuous (wt m) :=
  Real.continuous_exp.comp (continuous_const.mul (hm.comp contDiff_yz2.continuous))

lemma yz2_add_smul_zero (x : R3) (t : ℝ) : yz2 (x + t • b3 0) = yz2 x := by
  ext j; fin_cases j <;> simp [yz2, mk2, b3, EuclideanSpace.basisFun_apply]

lemma wt_add_smul_zero (m : R2 → ℝ) (x : R3) (t : ℝ) : wt m (x + t • b3 0) = wt m x := by
  unfold wt; rw [yz2_add_smul_zero]

lemma dirDeriv_eq_zero_of_notMem {f : R3 → ℂ} {x : R3} (hx : x ∉ tsupport f) (j : Fin 3) :
    dirDeriv b3 j f x = 0 := by
  unfold dirDeriv
  rw [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]; simp

lemma hasCompactSupport_dirDeriv {f : R3 → ℂ} (hf : HasCompactSupport f) (j : Fin 3) :
    HasCompactSupport (dirDeriv b3 j f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
    by_contra h; exact hx (dirDeriv_eq_zero_of_notMem h j)) (isClosed_tsupport _))

lemma continuous_dirDeriv' {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    Continuous (dirDeriv b3 j f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **Integration by parts with a weight constant along the direction.** -/
theorem weighted_ibp {ω : R3 → ℝ} (hω : Continuous ω) {j : Fin 3}
    (hinv : ∀ (x : R3) (t : ℝ), ω (x + t • b3 j) = ω x) {f g : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫ x, (ω x : ℂ) * dirDeriv b3 j f x * g x = -∫ x, (ω x : ℂ) * f x * dirDeriv b3 j g x := by
  have hωc : Continuous fun x => (ω x : ℂ) := Complex.continuous_ofReal.comp hω
  have hdf := continuous_dirDeriv' hf j
  have hdg := continuous_dirDeriv' hg j
  have hdgc := hasCompactSupport_dirDeriv hgc j
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun x => (ω x : ℂ) * f x) (f' := fun x => (ω x : ℂ) * dirDeriv b3 j f x)
    (g := g) (g' := dirDeriv b3 j g) (v := b3 j) (B := ContinuousLinearMap.mul ℝ ℂ)
    (((hωc.mul hdf).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (((hωc.mul hf.continuous).mul hdg).integrable_of_hasCompactSupport hdgc.mul_left)
    (((hωc.mul hf.continuous).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (fun x _ => by
      have h1 : HasLineDerivAt ℝ f (dirDeriv b3 j f x) x (b3 j) :=
        (hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (b3 j)
      unfold HasLineDerivAt at h1 ⊢
      simp only [hinv]
      exact h1.const_mul _)
    (fun x _ => (hg.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (b3 j))
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [h, neg_neg]

lemma contDiff_dirDeriv' {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (j : Fin 3) :
    ContDiff ℝ 1 (dirDeriv b3 j f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma dirDeriv_star' (f : R3 → ℂ) (j : Fin 3) (x : R3) :
    dirDeriv b3 j (fun y => star (f y)) x = star (dirDeriv b3 j f x) := by
  unfold dirDeriv
  rw [fderiv_star]; rfl

lemma wt_mul_ctaLaplacian (m : R2 → ℝ) (v : R3 → ℂ) (x : R3) :
    (wt m x : ℂ) * ctaLaplacian m v x = (wt m x : ℂ) * dirDeriv b3 0 (dirDeriv b3 0 v) x +
      (dirDeriv b3 1 (dirDeriv b3 1 v) x + dirDeriv b3 2 (dirDeriv b3 2 v) x) := by
  have h : (wt m x : ℂ) * ((Real.exp (-2 * m (yz2 x)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, wt, ← Real.exp_add]
    simp
  unfold ctaLaplacian
  linear_combination (dirDeriv b3 1 (dirDeriv b3 1 v) x + dirDeriv b3 2 (dirDeriv b3 2 v) x) * h

lemma continuous_ctaLaplacian' {m : R2 → ℝ} (hm : Continuous m) {v : R3 → ℂ}
    (hv : ContDiff ℝ 2 v) : Continuous (ctaLaplacian m v) := by
  have hd : ∀ j : Fin 3, Continuous (dirDeriv b3 j (dirDeriv b3 j v)) := fun j =>
    continuous_dirDeriv' (contDiff_dirDeriv' hv j) j
  unfold ctaLaplacian
  exact (hd 0).add ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (hm.comp contDiff_yz2.continuous)))).mul ((hd 1).add (hd 2)))

lemma continuous_ctaCarlemanOp {m : R2 → ℝ} (hm : Continuous m) (τ : ℝ) {v : R3 → ℂ}
    (hv : ContDiff ℝ 2 v) : Continuous (ctaCarlemanOp m τ v) :=
  ((continuous_ctaLaplacian' hm hv).add (continuous_const.mul hv.continuous)).add
    (continuous_const.mul (continuous_dirDeriv' (hv.of_le one_le_two) 0))

lemma ctaCarlemanOp_eq_zero_of_notMem (m : R2 → ℝ) (τ : ℝ) {w : R3 → ℂ} {x : R3}
    (hx : x ∉ tsupport w) : ctaCarlemanOp m τ w x = 0 := by
  have hs : ∀ j : Fin 3, x ∉ tsupport (dirDeriv b3 j w) := fun j h => hx
    ((closure_minimal (fun y hy => by
      by_contra h'; exact hy (dirDeriv_eq_zero_of_notMem h' j)) (isClosed_tsupport _)) h)
  unfold ctaCarlemanOp ctaLaplacian
  simp [dirDeriv_eq_zero_of_notMem (hs _), dirDeriv_eq_zero_of_notMem hx,
    image_eq_zero_of_notMem_tsupport hx]

/-! ## The Carleman estimate -/

/-- Five-term additivity of the integral, in pointwise form. -/
lemma integral_add5 {f₁ f₂ f₃ f₄ f₅ : R3 → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂)
    (h₃ : Integrable f₃) (h₄ : Integrable f₄) (h₅ : Integrable f₅) :
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) =
      (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) + (∫ x, f₄ x) + ∫ x, f₅ x := by
  have h12 : Integrable fun x => f₁ x + f₂ x := h₁.add h₂
  have h123 : Integrable fun x => f₁ x + f₂ x + f₃ x := h12.add h₃
  have h1234 : Integrable fun x => f₁ x + f₂ x + f₃ x + f₄ x := h123.add h₄
  rw [integral_add h1234 h₅, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

lemma integrable_wt_sq {m : R2 → ℝ} (hm : Continuous m) {f : R3 → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable fun x => wt m x * ‖f x‖ ^ 2 := by
  have hc : Continuous fun x => wt m x * ‖f x‖ ^ 2 := (continuous_wt hm).mul (hf.norm.pow 2)
  refine hc.integrable_of_hasCompactSupport (hfc.mono fun x hx => ?_)
  simp only [Function.mem_support] at hx ⊢
  intro h0
  exact hx (by simp [h0])

section Carleman

variable {m : R2 → ℝ} (hm : Continuous m) {w : R3 → ℂ} (hw : ContDiff ℝ 2 w)
  (hwc : HasCompactSupport w)

include hm hw hwc in
/-- `Re ∫ e^{2m} P_τ w · conj(∂₀ w) = 2 τ ∫ e^{2m} |∂₀ w|²`. -/
theorem re_integral_carleman (τ : ℝ) :
    (∫ x, (wt m x : ℂ) * ctaCarlemanOp m τ w x * star (dirDeriv b3 0 w x)).re =
      2 * τ * ∫ x, wt m x * ‖dirDeriv b3 0 w x‖ ^ 2 := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le one_le_two
  have hD : ∀ j, ContDiff ℝ 1 (dirDeriv b3 j w) := contDiff_dirDeriv' hw
  have hDc : ∀ j, HasCompactSupport (dirDeriv b3 j w) := hasCompactSupport_dirDeriv hwc
  have hS : ∀ {f : R3 → ℂ}, ContDiff ℝ 1 f → ContDiff ℝ 1 (fun y => star (f y)) := fun hf =>
    (Complex.conjCLE.contDiff (n := 1)).comp hf
  have hSc : ∀ {f : R3 → ℂ}, HasCompactSupport f → HasCompactSupport (fun y => star (f y)) :=
    fun hf => hf.comp_left (g := star) (star_zero _)
  have hWc := continuous_wt hm
  have hW : Continuous fun x => (wt m x : ℂ) := Complex.continuous_ofReal.comp hWc
  have skew : ∀ {I : ℂ}, I = -star I → I.re = 0 := fun {I} h => by
    have := congrArg Complex.re h
    simp at this; linarith
  -- the three skew terms
  have h0 : ∀ {f : R3 → ℂ}, ContDiff ℝ 1 f → HasCompactSupport f → ∀ {ω : R3 → ℝ},
      Continuous ω → (∀ (x : R3) (t : ℝ), ω (x + t • b3 0) = ω x) →
      (∫ x, (ω x : ℂ) * dirDeriv b3 0 f x * star (f x)).re = 0 := by
    intro f hf hfc ω hω hinv
    refine skew ?_
    refine (weighted_ibp hω hinv hf (hS hf) (hSc hfc)).trans (congrArg Neg.neg ?_)
    refine Eq.trans ?_ integral_conj
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dirDeriv_star']
    simp; ring
  have ha := h0 (hD 0) (hDc 0) hWc (wt_add_smul_zero m)
  have hb0 := h0 hw1 hwc hWc (wt_add_smul_zero m)
  have hb : (∫ x, (wt m x : ℂ) * w x * star (dirDeriv b3 0 w x)).re = 0 := by
    have : ∫ x, (wt m x : ℂ) * w x * star (dirDeriv b3 0 w x) =
        star (∫ x, (wt m x : ℂ) * dirDeriv b3 0 w x * star (w x)) := by
      refine Eq.trans ?_ integral_conj
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp; ring
    rw [this]; simpa using hb0
  have hc : ∀ j : Fin 3,
      (∫ x, dirDeriv b3 j (dirDeriv b3 j w) x * star (dirDeriv b3 0 w x)).re = 0 := by
    intro j
    have h1 := weighted_ibp (ω := fun _ => 1) continuous_const (fun _ _ => rfl) (j := j)
      (hD j) (hS (hD 0)) (hSc (hDc 0))
    simp only [Complex.ofReal_one, one_mul] at h1
    have h2 := h0 (hD j) (hDc j) (ω := fun _ => 1) continuous_const (fun _ _ => rfl)
    simp only [Complex.ofReal_one, one_mul] at h2
    have h3 : ∫ x, dirDeriv b3 j w x * dirDeriv b3 j (fun y => star (dirDeriv b3 0 w y)) x =
        star (∫ x, dirDeriv b3 0 (dirDeriv b3 j w) x * star (dirDeriv b3 j w x)) := by
      refine Eq.trans ?_ integral_conj
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [dirDeriv_star']
      rw [dirDeriv_comm_C hw j 0 x]
      simp; ring
    rw [h1, h3]; simpa using h2
  -- integrability
  have hint : ∀ {f g : R3 → ℂ}, Continuous f → Continuous g → HasCompactSupport g →
      Integrable fun x => f x * g x := fun hf hg hgc =>
    (hf.mul hg).integrable_of_hasCompactSupport hgc.mul_left
  have hs0 : Continuous fun x => star (dirDeriv b3 0 w x) := (hS (hD 0)).continuous
  have hs0c := hSc (hDc 0)
  have hdd : ∀ j, Continuous (dirDeriv b3 j (dirDeriv b3 j w)) := fun j =>
    continuous_dirDeriv' (hD j) j
  have i1 := hint (hW.mul (hdd 0)) hs0 hs0c
  have i2 := hint (hdd 1) hs0 hs0c
  have i3 := hint (hdd 2) hs0 hs0c
  have i4 := (hint (hW.mul hw.continuous) hs0 hs0c).const_mul ((τ ^ 2 : ℝ) : ℂ)
  have i5 := (hint (hW.mul (hD 0).continuous) hs0 hs0c).const_mul ((2 * τ : ℝ) : ℂ)
  have e : ∫ x, (wt m x : ℂ) * ctaCarlemanOp m τ w x * star (dirDeriv b3 0 w x) =
      (∫ x, (wt m x : ℂ) * dirDeriv b3 0 (dirDeriv b3 0 w) x * star (dirDeriv b3 0 w x)) +
      (∫ x, dirDeriv b3 1 (dirDeriv b3 1 w) x * star (dirDeriv b3 0 w x)) +
      (∫ x, dirDeriv b3 2 (dirDeriv b3 2 w) x * star (dirDeriv b3 0 w x)) +
      ((τ ^ 2 : ℝ) : ℂ) * (∫ x, (wt m x : ℂ) * w x * star (dirDeriv b3 0 w x)) +
      ((2 * τ : ℝ) : ℂ) * ∫ x, (wt m x : ℂ) * dirDeriv b3 0 w x * star (dirDeriv b3 0 w x) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add5 i1 i2 i3 i4 i5)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have := wt_mul_ctaLaplacian m w x
    simp only [ctaCarlemanOp]
    linear_combination star (dirDeriv b3 0 w x) * this
  have hlast : ∫ x, (wt m x : ℂ) * dirDeriv b3 0 w x * star (dirDeriv b3 0 w x) =
      ((∫ x, wt m x * ‖dirDeriv b3 0 w x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.star_def, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [e, hlast]
  simp only [Complex.add_re, ha, hc, Complex.re_ofReal_mul, hb, Complex.ofReal_re]
  ring

include hm hw hwc in
/-- `∫ e^{2m} |∂₀ w|² ≤ (2τ)⁻² ∫ e^{2m} |P_τ w|²`. -/
theorem integral_dirDeriv_zero_le {τ : ℝ} :
    4 * τ ^ 2 * ∫ x, wt m x * ‖dirDeriv b3 0 w x‖ ^ 2 ≤
      ∫ x, wt m x * ‖ctaCarlemanOp m τ w x‖ ^ 2 := by
  have hWc := continuous_wt hm
  have hP := continuous_ctaCarlemanOp hm τ hw
  have hPc : HasCompactSupport (ctaCarlemanOp m τ w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
      by_contra h; exact hx (ctaCarlemanOp_eq_zero_of_notMem m τ h)) (isClosed_tsupport _))
  have hd := continuous_dirDeriv' (hw.of_le one_le_two) 0
  have hdc := hasCompactSupport_dirDeriv hwc 0
  have hsq : ∀ {f : R3 → ℂ}, Continuous f → HasCompactSupport f →
      Integrable fun x => wt m x * ‖f x‖ ^ 2 := fun {_} hf hfc =>
    integrable_wt_sq hm hf hfc
  have hre := re_integral_carleman hm hw hwc τ
  have hI : Integrable fun x => (wt m x : ℂ) * ctaCarlemanOp m τ w x * star (dirDeriv b3 0 w x) :=
    (((Complex.continuous_ofReal.comp hWc).mul hP).mul (continuous_star.comp hd)
      ).integrable_of_hasCompactSupport (HasCompactSupport.mul_left
        (hdc.comp_left (g := star) (star_zero _)))
  set A := ∫ x, wt m x * ‖dirDeriv b3 0 w x‖ ^ 2 with hA
  set B := ∫ x, wt m x * ‖ctaCarlemanOp m τ w x‖ ^ 2 with hB
  -- Young with `s = 2τ`
  have key : 2 * (2 * τ) * (2 * τ * A) ≤ B + (2 * τ) ^ 2 * A := by
    rw [← hre, ← Complex.re_ofReal_mul, ← integral_const_mul, hB, hA, ← integral_const_mul,
      ← integral_add (hsq hP hPc) ((hsq hd hdc).const_mul _)]
    have hI' := hI.const_mul ((2 * (2 * τ) : ℝ) : ℂ)
    rw [show ∀ z : ℂ, z.re = Complex.reCLM z from fun _ => rfl,
      ← ContinuousLinearMap.integral_comp_comm _ hI']
    refine integral_mono (Complex.reCLM.integrable_comp hI')
      ((hsq hP hPc).add ((hsq hd hdc).const_mul _)) fun x => ?_
    simp only [Complex.reCLM_apply]
    set p := ctaCarlemanOp m τ w x
    set d := dirDeriv b3 0 w x
    have h1 : (((2 * (2 * τ) : ℝ) : ℂ) * ((wt m x : ℂ) * p * star d)).re =
        wt m x * (2 * (2 * τ) * (p * star d).re) := by
      rw [mul_assoc (wt m x : ℂ), Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
    have h2 : 0 ≤ ‖p - ((2 * τ : ℝ) : ℂ) * d‖ ^ 2 := sq_nonneg _
    have h3 : ‖p - ((2 * τ : ℝ) : ℂ) * d‖ ^ 2 =
        ‖p‖ ^ 2 - 2 * (2 * τ) * (p * star d).re + (2 * τ) ^ 2 * ‖d‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1]
    nlinarith [wt_pos m x]
  nlinarith

include hm hw hwc in
/-- Poincaré along `x₀`: `∫ e^{2m} |w|² ≤ 4 D² ∫ e^{2m} |∂₀ w|²` if `|x₀| ≤ D` on the support. -/
theorem poincare_x0 {D : ℝ} (hsupp : ∀ x ∈ tsupport w, |x 0| ≤ D) :
    ∫ x, wt m x * ‖w x‖ ^ 2 ≤ 4 * D ^ 2 * ∫ x, wt m x * ‖dirDeriv b3 0 w x‖ ^ 2 := by
  have hWc := continuous_wt hm
  have hw1 : ContDiff ℝ 1 w := hw.of_le one_le_two
  have hd := continuous_dirDeriv' hw1 0
  have hdc := hasCompactSupport_dirDeriv hwc 0
  have hsq : ∀ {f : R3 → ℂ}, Continuous f → HasCompactSupport f →
      Integrable fun x => wt m x * ‖f x‖ ^ 2 := fun {_} hf hfc =>
    integrable_wt_sq hm hf hfc
  set p0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hx0 : ContDiff ℝ 1 fun x : R3 => ((x 0 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp p0.contDiff
  have hSw : ContDiff ℝ 1 (fun y => star (w y)) := (Complex.conjCLE.contDiff (n := 1)).comp hw1
  have hSwc : HasCompactSupport (fun y => star (w y)) := hwc.comp_left (g := star) (star_zero _)
  have hdx0 : ∀ x : R3, dirDeriv b3 0 (fun x : R3 => ((x 0 : ℝ) : ℂ)) x = 1 := fun x => by
    unfold dirDeriv
    have : HasFDerivAt (fun x : R3 => ((x 0 : ℝ) : ℂ)) (Complex.ofRealCLM.comp p0) x :=
      (Complex.ofRealCLM.comp p0).hasFDerivAt
    rw [this.fderiv]; simp [p0, b3, EuclideanSpace.basisFun_apply]
  -- `∫ e^{2m} |w|² = -∫ e^{2m} x₀ ∂₀(w conj w)`
  have h := weighted_ibp hWc (wt_add_smul_zero m) (f := fun x : R3 => ((x 0 : ℝ) : ℂ))
    (g := fun x => w x * star (w x)) hx0 (hw1.mul hSw) (hSwc.mul_left)
  have hdg : ∀ x, dirDeriv b3 0 (fun x => w x * star (w x)) x =
      ((2 * (star (w x) * dirDeriv b3 0 w x).re : ℝ) : ℂ) := fun x => by
    have h1 : dirDeriv b3 0 (fun x => w x * star (w x)) x =
        dirDeriv b3 0 w x * star (w x) + w x * dirDeriv b3 0 (fun y => star (w y)) x :=
      dirDeriv_mul b3 0 (hw1.differentiable one_ne_zero x) (hSw.differentiable one_ne_zero x)
    rw [h1, dirDeriv_star']
    apply Complex.ext <;> simp <;> ring
  have hL : ∫ x, (wt m x : ℂ) * dirDeriv b3 0 (fun x : R3 => ((x 0 : ℝ) : ℂ)) x *
      (w x * star (w x)) = ((∫ x, wt m x * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hdx0, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hR : ∫ x, (wt m x : ℂ) * ((x 0 : ℝ) : ℂ) * dirDeriv b3 0 (fun x => w x * star (w x)) x =
      ((∫ x, wt m x * (x 0 * (2 * (star (w x) * dirDeriv b3 0 w x).re)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hdg]; push_cast; ring
  rw [hL, hR, ← Complex.ofReal_neg, Complex.ofReal_inj, ← integral_neg] at h
  have hmono : ∫ x, wt m x * ‖w x‖ ^ 2 ≤
      ∫ x, ((1 / 2) * (wt m x * ‖w x‖ ^ 2) +
        2 * D ^ 2 * (wt m x * ‖dirDeriv b3 0 w x‖ ^ 2)) := by
    conv_lhs => rw [h]
    have hcs : HasCompactSupport fun x => -(wt m x * (x 0 * (2 * (star (w x) *
        dirDeriv b3 0 w x).re))) :=
      hwc.mono' fun x hx => by
        by_contra h'
        exact hx (by simp [image_eq_zero_of_notMem_tsupport h'])
    have hct : Continuous fun x => -(wt m x * (x 0 * (2 * (star (w x) *
        dirDeriv b3 0 w x).re))) :=
      (hWc.mul (p0.continuous.mul (continuous_const.mul (Complex.continuous_re.comp
        ((continuous_star.comp hw.continuous).mul hd))))).neg
    refine integral_mono (hct.integrable_of_hasCompactSupport hcs)
      (((hsq hw.continuous hwc).const_mul _).add ((hsq hd hdc).const_mul _)) fun x => ?_
    simp only
    by_cases hx : x ∈ tsupport w
    · have hD := hsupp x hx
      have h1 : |x 0 * (star (w x) * dirDeriv b3 0 w x).re| ≤
          D * (‖w x‖ * ‖dirDeriv b3 0 w x‖) := by
        rw [abs_mul]
        refine mul_le_mul hD ((Complex.abs_re_le_norm _).trans (by simp)) (abs_nonneg _)
          ((abs_nonneg _).trans hD)
      have h2 := neg_abs_le (x 0 * (star (w x) * dirDeriv b3 0 w x).re)
      have h3 : -(x 0 * (2 * (star (w x) * dirDeriv b3 0 w x).re)) ≤
          (1 / 2) * ‖w x‖ ^ 2 + 2 * D ^ 2 * ‖dirDeriv b3 0 w x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖w x‖ - 2 * D * ‖dirDeriv b3 0 w x‖)]
      have h4 := mul_le_mul_of_nonneg_left h3 (wt_pos m x).le
      linarith
    · simp [image_eq_zero_of_notMem_tsupport hx, dirDeriv_eq_zero_of_notMem hx]
  rw [integral_add ((hsq hw.continuous hwc).const_mul _) ((hsq hd hdc).const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  linarith

include hm hw hwc in
/-- **Carleman estimate, continuous transversal metric.** For `w ∈ C²_c` with `|x₀| ≤ D` on its
support, `∫ e^{2m} |w|² ≤ (D/τ)² ∫ e^{2m} |P_τ w|²`. -/
theorem carleman_c2c_est {D τ : ℝ} (hτ : τ ≠ 0) (hsupp : ∀ x ∈ tsupport w, |x 0| ≤ D) :
    ∫ x, wt m x * ‖w x‖ ^ 2 ≤ (D / τ) ^ 2 * ∫ x, wt m x * ‖ctaCarlemanOp m τ w x‖ ^ 2 := by
  have h1 := poincare_x0 hm hw hwc hsupp
  have h2 := integral_dirDeriv_zero_le hm hw hwc (τ := τ)
  have hτ2 : 0 < τ ^ 2 := by positivity
  set A := ∫ x, wt m x * ‖dirDeriv b3 0 w x‖ ^ 2
  set B := ∫ x, wt m x * ‖ctaCarlemanOp m τ w x‖ ^ 2
  have h3 : A ≤ B / (4 * τ ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc _ ≤ 4 * D ^ 2 * A := h1
    _ ≤ 4 * D ^ 2 * (B / (4 * τ ^ 2)) := by gcongr
    _ = _ := by field_simp

include hm hw hwc in
/-- Carleman estimate with a bounded potential: if `|q| ≤ M` on the support and `2 D M ≤ |τ|`,
`∫ e^{2m} |w|² ≤ (2D/τ)² ∫ e^{2m} |P_τ w - q w|²`. -/
theorem carleman_c2c_potential_est {D M τ : ℝ} (hD : 0 ≤ D) (hτ : τ ≠ 0) (hM : 0 ≤ M)
    (hτM : 2 * D * M ≤ |τ|) (hsupp : ∀ x ∈ tsupport w, |x 0| ≤ D) {q : R3 → ℂ}
    (hq : Continuous q) (hqM : ∀ x ∈ tsupport w, ‖q x‖ ≤ M) :
    ∫ x, wt m x * ‖w x‖ ^ 2 ≤
      (2 * D / τ) ^ 2 * ∫ x, wt m x * ‖ctaCarlemanOp m τ w x - q x * w x‖ ^ 2 := by
  have h1 := carleman_c2c_est hm hw hwc hτ hsupp
  have hWc := continuous_wt hm
  have hP := continuous_ctaCarlemanOp hm τ hw
  have hsq : ∀ {f : R3 → ℂ}, Continuous f → (∀ x ∉ tsupport w, f x = 0) →
      Integrable fun x => wt m x * ‖f x‖ ^ 2 := fun {f} hf hfc =>
    (hWc.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
      (hwc.mono' fun x hx => by by_contra h'; exact hx (by simp [hfc x h']))
  have i0 := hsq hw.continuous fun x hx => image_eq_zero_of_notMem_tsupport hx
  have iP := hsq hP fun x hx => ctaCarlemanOp_eq_zero_of_notMem m τ hx
  have iQ : Integrable fun x => wt m x * ‖ctaCarlemanOp m τ w x - q x * w x‖ ^ 2 :=
    hsq (hP.sub (hq.mul hw.continuous)) fun x hx => by
    simp [ctaCarlemanOp_eq_zero_of_notMem m τ hx, image_eq_zero_of_notMem_tsupport hx]
  have h2 : ∫ x, wt m x * ‖ctaCarlemanOp m τ w x‖ ^ 2 ≤
      2 * (∫ x, wt m x * ‖ctaCarlemanOp m τ w x - q x * w x‖ ^ 2) +
        2 * M ^ 2 * ∫ x, wt m x * ‖w x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iQ.const_mul _) (i0.const_mul _)]
    refine integral_mono iP ((iQ.const_mul _).add (i0.const_mul _)) fun x => ?_
    simp only
    have hqw : ‖q x * w x‖ ≤ M * ‖w x‖ := by
      by_cases hx : x ∈ tsupport w
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hqM x hx) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have ht : ‖ctaCarlemanOp m τ w x‖ ≤
        ‖ctaCarlemanOp m τ w x - q x * w x‖ + M * ‖w x‖ := by
      calc _ = ‖(ctaCarlemanOp m τ w x - q x * w x) + q x * w x‖ := by ring_nf
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
    have hs : ‖ctaCarlemanOp m τ w x‖ ^ 2 ≤
        2 * ‖ctaCarlemanOp m τ w x - q x * w x‖ ^ 2 + 2 * M ^ 2 * ‖w x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) ht 2
      nlinarith [sq_nonneg (‖ctaCarlemanOp m τ w x - q x * w x‖ - M * ‖w x‖)]
    have := mul_le_mul_of_nonneg_left hs (wt_pos m x).le
    linarith
  set W := ∫ x, wt m x * ‖w x‖ ^ 2
  set A := ∫ x, wt m x * ‖ctaCarlemanOp m τ w x - q x * w x‖ ^ 2
  have hW0 : 0 ≤ W := integral_nonneg fun x => mul_nonneg (wt_pos m x).le (sq_nonneg _)
  have hτ2 : 0 < τ ^ 2 := by positivity
  have h3 : (2 * D * M) ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs τ]; exact pow_le_pow_left₀ (by positivity) hτM 2
  have h4 : W ≤ (D / τ) ^ 2 * (2 * A + 2 * M ^ 2 * W) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have h5 : (D / τ) ^ 2 * (2 * M ^ 2 * W) ≤ W / 2 := by
    have : (D / τ) ^ 2 * (2 * M ^ 2) ≤ 1 / 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hτ2]; nlinarith
    nlinarith
  have h6 : (2 * D / τ) ^ 2 * A = 2 * ((D / τ) ^ 2 * (2 * A)) := by ring
  rw [h6]; linarith

end Carleman

/-! ## Transposition against compactly supported tests -/

/-- `∫ e^{2m} (P_τ b) w = ∫ e^{2m} b (P_{-τ} w)` for `b ∈ C²`, `w ∈ C²_c`. -/
theorem integral_carlemanOp_transpose {m : R2 → ℝ} (hm : Continuous m) (τ : ℝ) {b w : R3 → ℂ}
    (hb : ContDiff ℝ 2 b) (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) :
    ∫ x, (wt m x : ℂ) * ctaCarlemanOp m τ b x * w x =
      ∫ x, (wt m x : ℂ) * b x * ctaCarlemanOp m (-τ) w x := by
  have hWc := continuous_wt hm
  have hW : Continuous fun x => (wt m x : ℂ) := Complex.continuous_ofReal.comp hWc
  have hb1 : ContDiff ℝ 1 b := hb.of_le one_le_two
  have hw1 : ContDiff ℝ 1 w := hw.of_le one_le_two
  have hDb := contDiff_dirDeriv' hb
  have hDw := contDiff_dirDeriv' hw
  have hDwc := fun j => hasCompactSupport_dirDeriv hwc j
  have hDDwc := fun j => hasCompactSupport_dirDeriv (hDwc j) j
  have hone : ∀ (j : Fin 3) (x : R3) (t : ℝ), (fun _ : R3 => (1 : ℝ)) (x + t • b3 j) =
    (fun _ : R3 => (1 : ℝ)) x := fun _ _ _ => rfl
  -- twice integration by parts
  have two : ∀ {ω : R3 → ℝ} (_ : Continuous ω) (j : Fin 3),
      (∀ (x : R3) (t : ℝ), ω (x + t • b3 j) = ω x) →
      ∫ x, (ω x : ℂ) * dirDeriv b3 j (dirDeriv b3 j b) x * w x =
        ∫ x, (ω x : ℂ) * b x * dirDeriv b3 j (dirDeriv b3 j w) x := by
    intro ω hω j hinv
    rw [weighted_ibp hω hinv (hDb j) hw1 hwc, weighted_ibp hω hinv hb1 (hDw j) (hDwc j), neg_neg]
  have t0 := two hWc 0 (wt_add_smul_zero m)
  have t1 := two (ω := fun _ => 1) continuous_const 1 (hone 1)
  have t2 := two (ω := fun _ => 1) continuous_const 2 (hone 2)
  have t3 := weighted_ibp hWc (wt_add_smul_zero m) hb1 hw1 hwc
  simp only [Complex.ofReal_one, one_mul] at t1 t2
  have hint : ∀ {f g : R3 → ℂ}, Continuous f → Continuous g → HasCompactSupport g →
      Integrable fun x => f x * g x := fun hf hg hgc =>
    (hf.mul hg).integrable_of_hasCompactSupport hgc.mul_left
  have hddb : ∀ j, Continuous (dirDeriv b3 j (dirDeriv b3 j b)) := fun j =>
    continuous_dirDeriv' (hDb j) j
  have hddw : ∀ j, Continuous (dirDeriv b3 j (dirDeriv b3 j w)) := fun j =>
    continuous_dirDeriv' (hDw j) j
  have i1 := hint (hW.mul (hddb 0)) hw.continuous hwc
  have i2 := hint (hddb 1) hw.continuous hwc
  have i3 := hint (hddb 2) hw.continuous hwc
  have i4 := (hint (hW.mul hb.continuous) hw.continuous hwc).const_mul ((τ ^ 2 : ℝ) : ℂ)
  have i5 := (hint (hW.mul (hDb 0).continuous) hw.continuous hwc).const_mul ((2 * τ : ℝ) : ℂ)
  have k1 := hint (hW.mul hb.continuous) (hddw 0) (hDDwc 0)
  have k2 := hint hb.continuous (hddw 1) (hDDwc 1)
  have k3 := hint hb.continuous (hddw 2) (hDDwc 2)
  have k5 := (hint (hW.mul hb.continuous) (hDw 0).continuous (hDwc 0)).const_mul
    ((2 * -τ : ℝ) : ℂ)
  have eL : ∫ x, (wt m x : ℂ) * ctaCarlemanOp m τ b x * w x =
      (∫ x, (wt m x : ℂ) * dirDeriv b3 0 (dirDeriv b3 0 b) x * w x) +
      (∫ x, dirDeriv b3 1 (dirDeriv b3 1 b) x * w x) +
      (∫ x, dirDeriv b3 2 (dirDeriv b3 2 b) x * w x) +
      ((τ ^ 2 : ℝ) : ℂ) * (∫ x, (wt m x : ℂ) * b x * w x) +
      ((2 * τ : ℝ) : ℂ) * ∫ x, (wt m x : ℂ) * dirDeriv b3 0 b x * w x := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add5 i1 i2 i3 i4 i5)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have := wt_mul_ctaLaplacian m b x
    simp only [ctaCarlemanOp]
    linear_combination w x * this
  have eR : ∫ x, (wt m x : ℂ) * b x * ctaCarlemanOp m (-τ) w x =
      (∫ x, (wt m x : ℂ) * b x * dirDeriv b3 0 (dirDeriv b3 0 w) x) +
      (∫ x, b x * dirDeriv b3 1 (dirDeriv b3 1 w) x) +
      (∫ x, b x * dirDeriv b3 2 (dirDeriv b3 2 w) x) +
      ((τ ^ 2 : ℝ) : ℂ) * (∫ x, (wt m x : ℂ) * b x * w x) +
      ((2 * -τ : ℝ) : ℂ) * ∫ x, (wt m x : ℂ) * b x * dirDeriv b3 0 w x := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add5 k1 k2 k3 i4 k5)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have := wt_mul_ctaLaplacian m w x
    simp only [ctaCarlemanOp]
    push_cast
    linear_combination b x * this
  rw [eL, eR, t0, t1, t2, t3]
  push_cast; ring

/-! ## Very weak solutions and the CGO remainder -/

/-- `u` is a very weak (`L²_loc`) solution of `Δ_g u = q u` on `U`, for the metric with
transversal exponent `m`: tested, with the weight `e^{2m}`, against every `C²_c(U)` function. -/
def IsVeryWeakCTA (U : Set R3) (m : R2 → ℝ) (q u : R3 → ℂ) : Prop :=
  ∀ φ : R3 → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x, (wt m x : ℂ) * u x * (ctaLaplacian m φ x - q x * φ x) = 0

lemma contDiff_expx0 (τ : ℝ) : ContDiff ℝ 2 (fun x : R3 => Complex.exp (((τ * x 0 : ℝ) : ℂ))) :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff))

lemma linear_ctaCarlemanOp_add (m : R2 → ℝ) (τ : ℝ) {u v : R3 → ℂ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (x : R3) :
    ctaCarlemanOp m τ (u + v) x = ctaCarlemanOp m τ u x + ctaCarlemanOp m τ v x := by
  have hd : ∀ j : Fin 3, dirDeriv b3 j (u + v) = dirDeriv b3 j u + dirDeriv b3 j v := fun j =>
    funext fun y => dirDeriv_add b3 j (hu.differentiable (by norm_num) y)
      (hv.differentiable (by norm_num) y)
  have hdd : ∀ j : Fin 3, dirDeriv b3 j (dirDeriv b3 j (u + v)) x =
      dirDeriv b3 j (dirDeriv b3 j u) x + dirDeriv b3 j (dirDeriv b3 j v) x := fun j => by
    rw [hd j]
    exact dirDeriv_add b3 j ((contDiff_dirDeriv' hu j).differentiable one_ne_zero x)
      ((contDiff_dirDeriv' hv j).differentiable one_ne_zero x)
  unfold ctaCarlemanOp ctaLaplacian
  rw [hdd 0, hdd 1, hdd 2, hd 0]; simp only [Pi.add_apply]; ring

lemma linear_ctaCarlemanOp_smul (m : R2 → ℝ) (τ : ℝ) (c : ℂ) {u : R3 → ℂ} (hu : ContDiff ℝ 2 u)
    (x : R3) : ctaCarlemanOp m τ (c • u) x = c * ctaCarlemanOp m τ u x := by
  have hd : ∀ j : Fin 3, dirDeriv b3 j (c • u) = c • dirDeriv b3 j u := fun j =>
    funext fun y => dirDeriv_const_mul b3 j c (hu.differentiable (by norm_num) y)
  have hdd : ∀ j : Fin 3, dirDeriv b3 j (dirDeriv b3 j (c • u)) x =
      c * dirDeriv b3 j (dirDeriv b3 j u) x := fun j => by
    rw [hd j]
    exact dirDeriv_const_mul b3 j c ((contDiff_dirDeriv' hu j).differentiable one_ne_zero x)
  unfold ctaCarlemanOp ctaLaplacian
  rw [hdd 0, hdd 1, hdd 2, hd 0]; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma norm_toLp_sq {ν : Measure R3} {g : R3 → ℂ} (hg : MemLp g 2 ν) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂ν := by
  have h := L2.inner_def (𝕜 := ℂ) (hg.toLp g) (hg.toLp g)
  have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hg.toLp g)
  rw [h] at h2
  have h3 : ∫ x, inner ℂ ((hg.toLp g : R3 → ℂ) x) ((hg.toLp g : R3 → ℂ) x) ∂ν =
      ((∫ x, ‖g x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h3] at h2
  have h4 : ((∫ x, ‖g x‖ ^ 2 ∂ν : ℝ) : ℂ) = ((‖hg.toLp g‖ ^ 2 : ℝ) : ℂ) := by
    rw [h2]; push_cast; rfl
  exact (Complex.ofReal_injective h4).symm

/-- **CGO remainder for a continuous transversal exponent.** -/
theorem exists_cgo_remainder {U : Set R3} (hUm : MeasurableSet U) (hUb : Bornology.IsBounded U)
    {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hUD : ∀ x ∈ U, |x 0| ≤ D)
    {m : R2 → ℝ} (hm : Continuous m) {q : R3 → ℂ} (hq : Continuous q)
    (hqM : ∀ x ∈ U, ‖q x‖ ≤ M) {τ : ℝ} (hτ : τ ≠ 0) (hτM : 2 * D * M ≤ |τ|)
    {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) :
    ∃ r : R3 → ℂ, MemLp r 2 (volume.restrict U) ∧
      ∫ x in U, wt m x * ‖r x‖ ^ 2 ≤
        (2 * D / τ) ^ 2 * ∫ x in U, wt m x * ‖ctaCarlemanOp m τ b x - q x * b x‖ ^ 2 ∧
      IsVeryWeakCTA U m q (fun x => Complex.exp (((τ * x 0 : ℝ) : ℂ)) * (b x + r x)) := by
  set ν : Measure R3 := volume.restrict U with hν
  set E : R3 → ℝ := fun x => Real.exp (m (yz2 x)) with hE
  have hEc : Continuous E := Real.continuous_exp.comp (hm.comp contDiff_yz2.continuous)
  have hEp : ∀ x, 0 < E x := fun x => Real.exp_pos _
  have hE2 : ∀ x, wt m x = E x ^ 2 := fun x => by
    simp only [wt, E, sq, ← Real.exp_add]; ring_nf
  have hECc : Continuous fun x => (E x : ℂ) := Complex.continuous_ofReal.comp hEc
  have hmem : ∀ {f : R3 → ℂ}, Continuous f → MemLp f 2 ν := fun {f} hf => by
    obtain ⟨C, hC⟩ := (hUb.isCompact_closure).exists_bound_of_continuousOn hf.continuousOn
    have : IsFiniteMeasure ν := ⟨by
      rw [hν, Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_iff' hUm).mpr (Eventually.of_forall fun x hx => hC x (subset_closure hx)))
  -- the test space
  let W : Submodule ℂ (R3 → ℂ) :=
    { carrier := {w | ContDiff ℝ 2 w ∧ HasCompactSupport w ∧ tsupport w ⊆ U}
      add_mem' := fun {u v} hu hv => ⟨hu.1.add hv.1, hu.2.1.add hv.2.1,
        (tsupport_add u v).trans (union_subset hu.2.2 hv.2.2)⟩
      zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
      smul_mem' := fun c u hu => ⟨contDiff_const.smul hu.1, hu.2.1.smul_left,
        (closure_mono (Function.support_const_smul_subset c u)).trans hu.2.2⟩ }
  have hAm : ∀ w : W, MemLp (fun x => (E x : ℂ) * w.1 x) 2 ν := fun w =>
    hmem (hECc.mul w.2.1.continuous)
  have hTm : ∀ w : W, MemLp (fun x => (E x : ℂ) *
      (ctaCarlemanOp m (-τ) w.1 x - q x * w.1 x)) 2 ν := fun w =>
    hmem (hECc.mul ((continuous_ctaCarlemanOp hm (-τ) w.2.1).sub (hq.mul w.2.1.continuous)))
  let A : W →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun w => (hAm w).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        congr 1; funext x; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        congr 1; funext x; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
  let T : W →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun w => (hTm w).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        congr 1; funext x
        simp only [Submodule.coe_add, Pi.add_apply, linear_ctaCarlemanOp_add m (-τ) u.2.1 v.2.1]
        ring
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        congr 1; funext x
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          linear_ctaCarlemanOp_smul m (-τ) c u.2.1]
        ring }
  have hnE : ∀ (f : R3 → ℂ) (x : R3), ‖(E x : ℂ) * f x‖ ^ 2 = wt m x * ‖f x‖ ^ 2 := fun f x => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hEp x), mul_pow, hE2]
  have hC : 0 ≤ 2 * D / |τ| := by positivity
  have hest : ∀ w : W, ‖A w‖ ≤ 2 * D / |τ| * ‖T w‖ := fun w => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have hoff : ∀ x ∉ U, x ∉ tsupport w.1 := fun x hx h => hx (w.2.2.2 h)
    have h := carleman_c2c_potential_est hm w.2.1 w.2.2.1 hD (neg_ne_zero.mpr hτ) hM
      (by rwa [abs_neg]) (fun x hx => hUD x (w.2.2.2 hx)) hq (fun x hx => hqM x (w.2.2.2 hx))
    change ‖(hAm w).toLp _‖ ^ 2 ≤ (2 * D / |τ| * ‖(hTm w).toLp _‖) ^ 2
    rw [mul_pow, norm_toLp_sq, norm_toLp_sq]
    simp_rw [hnE]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (hoff x hx)],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (hoff x hx),
          ctaCarlemanOp_eq_zero_of_notMem m (-τ) (hoff x hx)]]
    refine h.trans_eq ?_
    rw [div_pow, div_pow, neg_sq, sq_abs]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (hnE (fun x => ctaCarlemanOp m (-τ) w.1 x - q x * w.1 x) x).symm)
  set S : R3 → ℂ := fun x => ctaCarlemanOp m τ b x - q x * b x with hS
  have hSc : Continuous S := (continuous_ctaCarlemanOp hm τ hb).sub (hq.mul hb.continuous)
  set F : R3 → ℂ := fun x => -((E x : ℂ) * star (S x)) with hF
  have hFm : MemLp F 2 ν := hmem (hECc.mul (continuous_star.comp hSc)).neg
  obtain ⟨r₀, hr₀n, hr₀⟩ := hilbert_carleman_weak_sol_exists T A hC hest (hFm.toLp F)
  set r : R3 → ℂ := fun x => ((E x : ℂ))⁻¹ * star ((r₀ : R3 → ℂ) x) with hr
  have hEne : ∀ x, (E x : ℂ) ≠ 0 := fun x => by exact_mod_cast (hEp x).ne'
  have hEr : ∀ x, (E x : ℂ) * r x = star ((r₀ : R3 → ℂ) x) := fun x => by
    simp only [hr]; rw [← mul_assoc, mul_inv_cancel₀ (hEne x), one_mul]
  have hrm : MemLp r 2 ν := by
    have hEic : Continuous fun x => ((E x : ℂ))⁻¹ := hECc.inv₀ hEne
    obtain ⟨C, hC⟩ := (hUb.isCompact_closure).exists_bound_of_continuousOn hEic.continuousOn
    refine (Lp.memLp r₀).star.of_le_mul (c := C)
      (hEic.aestronglyMeasurable.mul (Lp.memLp r₀).star.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hUm).mpr (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)
  refine ⟨r, hrm, ?_, ?_⟩
  · have h1 : ∫ x in U, wt m x * ‖r x‖ ^ 2 = ‖r₀‖ ^ 2 := by
      have := norm_toLp_sq (Lp.memLp r₀)
      rw [Lp.toLp_coeFn] at this
      rw [this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [← hnE, hEr, norm_star]
    have h2 : ∫ x in U, wt m x * ‖S x‖ ^ 2 = ‖hFm.toLp F‖ ^ 2 := by
      rw [norm_toLp_sq]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hF, norm_neg, norm_mul, norm_star, ← hnE]
    rw [h1, h2]
    have h3 : (2 * D / τ) ^ 2 = (2 * D / |τ|) ^ 2 := by rw [div_pow, div_pow, sq_abs]
    rw [h3, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hr₀n 2
  · intro φ hφ hφc hφU
    set w : R3 → ℂ := fun x => Complex.exp (((τ * x 0 : ℝ) : ℂ)) * φ x with hw
    have hw2 : ContDiff ℝ 2 w := (contDiff_expx0 τ).mul hφ
    have hwc : HasCompactSupport w := hφc.mul_left
    have hwU : tsupport w ⊆ U := (tsupport_mul_subset_right).trans hφU
    have hoff : ∀ x ∉ U, x ∉ tsupport w := fun x hx h => hx (hwU h)
    have hP : ∀ x, Complex.exp (((τ * x 0 : ℝ) : ℂ)) * ctaLaplacian m φ x =
        ctaCarlemanOp m (-τ) w x := fun x => by
      have h := ctaCarlemanOp_conj_eq m (-τ) hw2 x
      have hfun : (fun y => Complex.exp (((-τ * y 0 : ℝ) : ℂ)) * w y) = φ := funext fun y => by
        simp only [hw, ← mul_assoc]
        rw [← Complex.exp_add]; push_cast; ring_nf; simp
      rw [hfun, show -(-τ * x 0) = τ * x 0 by ring] at h
      exact h
    have hpair := hr₀ ⟨w, hw2, hwc, hwU⟩
    rw [L2.inner_def, L2.inner_def] at hpair
    have hl : ∫ x, inner ℂ ((r₀ : R3 → ℂ) x) ((T ⟨w, hw2, hwc, hwU⟩ : R3 → ℂ) x) ∂ν =
        ∫ x in U, (wt m x : ℂ) * r x * (ctaCarlemanOp m (-τ) w x - q x * w x) := by
      refine integral_congr_ae ?_
      filter_upwards [(hTm ⟨w, hw2, hwc, hwU⟩).coeFn_toLp] with x hx
      change inner ℂ ((r₀ : R3 → ℂ) x) (((hTm ⟨w, hw2, hwc, hwU⟩).toLp _ : R3 → ℂ) x) = _
      rw [hx, RCLike.inner_apply, ← Complex.star_def, ← hEr, hE2]; push_cast; ring
    have hrt : ∫ x, inner ℂ ((hFm.toLp F : R3 → ℂ) x)
          ((A ⟨w, hw2, hwc, hwU⟩ : R3 → ℂ) x) ∂ν =
        -∫ x in U, (wt m x : ℂ) * S x * w x := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [(hAm ⟨w, hw2, hwc, hwU⟩).coeFn_toLp, hFm.coeFn_toLp] with x hx hx'
      change inner ℂ ((hFm.toLp F : R3 → ℂ) x)
        (((hAm ⟨w, hw2, hwc, hwU⟩).toLp _ : R3 → ℂ) x) = _
      rw [hx, hx', RCLike.inner_apply, ← Complex.star_def, hE2]
      simp only [hF, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_conj]
      push_cast; ring
    rw [hl, hrt] at hpair
    -- transposition for `b`
    have htr := integral_carlemanOp_transpose hm τ hb hw2 hwc
    have hWc : Continuous fun x => (wt m x : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_wt hm)
    have hPw := continuous_ctaCarlemanOp hm (-τ) hw2
    have hcs : ∀ {f : R3 → ℂ}, (∀ x ∉ tsupport w, f x = 0) → HasCompactSupport f := fun hf =>
      hwc.mono' fun x hx => by by_contra h'; exact hx (hf x h')
    have j1 : Integrable fun x => (wt m x : ℂ) * ctaCarlemanOp m τ b x * w x :=
      ((hWc.mul (continuous_ctaCarlemanOp hm τ hb)).mul
        hw2.continuous).integrable_of_hasCompactSupport hwc.mul_left
    have j2 : Integrable fun x => (wt m x : ℂ) * b x * (q x * w x) :=
      ((hWc.mul hb.continuous).mul (hq.mul hw2.continuous)).integrable_of_hasCompactSupport
        (hwc.mul_left.mul_left)
    have j3 : Integrable fun x => (wt m x : ℂ) * b x * ctaCarlemanOp m (-τ) w x :=
      ((hWc.mul hb.continuous).mul hPw).integrable_of_hasCompactSupport
        (hcs fun x hx => by simp [ctaCarlemanOp_eq_zero_of_notMem m (-τ) hx])
    have hSw : ∫ x in U, (wt m x : ℂ) * S x * w x =
        ∫ x in U, (wt m x : ℂ) * b x * (ctaCarlemanOp m (-τ) w x - q x * w x) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport (hoff x hx)],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport (hoff x hx),
            ctaCarlemanOp_eq_zero_of_notMem m (-τ) (hoff x hx)]]
      have e1 : ∫ x, (wt m x : ℂ) * S x * w x =
          (∫ x, (wt m x : ℂ) * ctaCarlemanOp m τ b x * w x) -
            ∫ x, (wt m x : ℂ) * b x * (q x * w x) := by
        rw [← integral_sub j1 j2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hS]; ring
      have e2 : ∫ x, (wt m x : ℂ) * b x * (ctaCarlemanOp m (-τ) w x - q x * w x) =
          (∫ x, (wt m x : ℂ) * b x * ctaCarlemanOp m (-τ) w x) -
            ∫ x, (wt m x : ℂ) * b x * (q x * w x) := by
        rw [← integral_sub j3 j2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        ring
      rw [e1, e2, htr]
    have hKc : Continuous fun x => (wt m x : ℂ) * (ctaCarlemanOp m (-τ) w x - q x * w x) :=
      hWc.mul (hPw.sub (hq.mul hw2.continuous))
    have i1 : Integrable (fun x => (wt m x : ℂ) * b x *
        (ctaCarlemanOp m (-τ) w x - q x * w x)) ν :=
      ((hmem hKc).integrable_mul (hmem hb.continuous)).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    have i2 : Integrable (fun x => (wt m x : ℂ) * r x *
        (ctaCarlemanOp m (-τ) w x - q x * w x)) ν :=
      ((hmem hKc).integrable_mul hrm).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    have hfin : ∫ x, (wt m x : ℂ) * (Complex.exp (((τ * x 0 : ℝ) : ℂ)) * (b x + r x)) *
        (ctaLaplacian m φ x - q x * φ x) =
        ∫ x in U, ((wt m x : ℂ) * b x * (ctaCarlemanOp m (-τ) w x - q x * w x) +
          (wt m x : ℂ) * r x * (ctaCarlemanOp m (-τ) w x - q x * w x)) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (hoff x hx),
            ctaCarlemanOp_eq_zero_of_notMem m (-τ) (hoff x hx)]]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [← hP x]; simp only [hw]; ring
    rw [hfin, integral_add i1 i2, hpair, hSw]; ring

end MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D
