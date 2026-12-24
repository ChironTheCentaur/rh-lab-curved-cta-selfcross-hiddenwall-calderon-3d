/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D

/-!
# Unique continuation up to a hidden side wall for `ω ∂₀² + ∂₁² + ∂₂²`

Let `ω > 0` be `C¹` on `ℝ³` and independent of `x₀`. If `w` is `C²`, solves
`ω ∂₀² w + ∂₁² w + ∂₂² w = V w` on `{x₁ > a}` with `V` continuous, and vanishes there when
`|x₀| > R`, `|x₂| > R` or `x₁ > R`, then `w = 0` on `{x₁ > a}`.

The proof is a Carleman estimate with the weight `exp (τ e^{k x₁})`. It comes from one pointwise
inequality whose left side is a divergence plus nonnegative terms, so no operator theory is used.

## Main results

* `wall_pointwise`: the pointwise inequality.
* `wall_carleman`: `∫ (τ e^{k x₁})³ k⁴ v² ≤ 2 ∫ |P_τ v|²` for `v ∈ C²_c`.
* `wall_unique_continuation`: the unique continuation statement above.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D

open MeasureTheory Metric Real Set Topology Filter
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

/-! ## Real partial derivatives -/

/-- The partial derivative `∂_j f` of a real function on `ℝ³`. -/
def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (b3 j)

lemma contDiff_pd {n : ℕ} {f : R3 → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (j : Fin 3) :
    ContDiff ℝ n (pd j f) :=
  (hf.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

lemma continuous_pd {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) : Continuous (pd j f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma hasDerivAt_line {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) (x : R3) :
    HasDerivAt (fun t : ℝ => f (x + t • b3 j)) (pd j f x) 0 :=
  (hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (b3 j)

lemma pd_congr {f g : R3 → ℝ} {x : R3} (h : f =ᶠ[𝓝 x] g) (j : Fin 3) : pd j f x = pd j g x := by
  unfold pd; rw [h.fderiv_eq]

lemma pd_eventuallyEq {f g : R3 → ℝ} {x : R3} (h : f =ᶠ[𝓝 x] g) (j : Fin 3) :
    pd j f =ᶠ[𝓝 x] pd j g :=
  h.eventuallyEq_nhds.mono fun _ hy => pd_congr hy j

lemma pd_zero_of_notMem {f : R3 → ℝ} {x : R3} (hx : x ∉ tsupport f) (j : Fin 3) :
    pd j f x = 0 := by
  rw [pd_congr (notMem_tsupport_iff_eventuallyEq.mp hx) j]
  simp [pd]

lemma hasCompactSupport_pd {f : R3 → ℝ} (hf : HasCompactSupport f) (j : Fin 3) :
    HasCompactSupport (pd j f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
    by_contra h; exact hx (pd_zero_of_notMem h j)) (isClosed_tsupport _))

lemma pd_comm {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : R3) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h : ∀ i j : Fin 3, pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (b3 i) (b3 j) := fun i j => by
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The integral of a partial derivative of a compactly supported `C¹` function is zero. -/
lemma integral_pd_eq_zero {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (j : Fin 3) : ∫ x, pd j f x = 0 := by
  have hd := continuous_pd hf j
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : R3 => (1 : ℝ)) (f' := fun _ => 0) (g := f) (g' := pd j f) (v := b3 j)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp)
    (by simpa using hd.integrable_of_hasCompactSupport (hasCompactSupport_pd hfc j))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hfc)
    (fun x _ => by simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ))
    (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (b3 j))
  simpa using h

/-! ## The operator and the pointwise inequality -/

/-- `P w = ω ∂₀² w + ∂₁² w + ∂₂² w`. -/
def wallOp (ω : R3 → ℝ) (w : R3 → ℝ) (x : R3) : ℝ :=
  ω x * pd 0 (pd 0 w) x + pd 1 (pd 1 w) x + pd 2 (pd 2 w) x

/-- The weight exponent `T = τ e^{k x₁}`. -/
def wexp (τ k : ℝ) (x : R3) : ℝ := τ * Real.exp (k * x 1)

/-- The conjugated operator `e^T P (e^{-T} v)`. -/
def wallConj (ω : R3 → ℝ) (τ k : ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  wallOp ω v x - 2 * k * wexp τ k x * pd 1 v x +
    (k ^ 2 * wexp τ k x ^ 2 - k ^ 2 * wexp τ k x) * v x

lemma contDiff_wexp (τ k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (wexp τ k) :=
  contDiff_const.mul ((contDiff_const.mul
    (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).exp)

lemma pd_wexp (τ k : ℝ) (j : Fin 3) (x : R3) :
    pd j (wexp τ k) x = if j = 1 then k * wexp τ k x else 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (x + t • b3 j) 1) (b3 j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b3 j 1)).const_add (x 1)
  have h1 := ((h0.const_mul k).exp).const_mul τ
  have h2 := (hasDerivAt_line (contDiff_wexp τ k) j x).unique h1
  rw [h2]
  fin_cases j <;> simp [wexp, b3, EuclideanSpace.basisFun_apply]
  ring

/-- First component of the flux. -/
def flux1 (ω : R3 → ℝ) (τ k : ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  -(2 * k * wexp τ k x * pd 1 v x ^ 2) + 2 * k * wexp τ k x * pd 2 v x ^ 2 +
    2 * k * wexp τ k x * ω x * pd 0 v x ^ 2 - 2 * k ^ 3 * wexp τ k x ^ 3 * v x ^ 2 -
    4 * k ^ 2 * wexp τ k x * v x * pd 1 v x + 2 * k ^ 3 * wexp τ k x * v x ^ 2

/-- Second component of the flux. -/
def flux2 (τ k : ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  -(4 * k * wexp τ k x * pd 1 v x * pd 2 v x) - 4 * k ^ 2 * wexp τ k x * v x * pd 2 v x

/-- Zeroth component of the flux. -/
def flux0 (ω : R3 → ℝ) (τ k : ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  -(4 * k * wexp τ k x * ω x * pd 1 v x * pd 0 v x) -
    4 * k ^ 2 * wexp τ k x * ω x * v x * pd 0 v x

section Pointwise

variable {ω : R3 → ℝ} (hω : ContDiff ℝ 1 ω) {v : R3 → ℝ} (hv : ContDiff ℝ 2 v)

include hv in
lemma contDiff_pd_one (j : Fin 3) : ContDiff ℝ 1 (pd j v) :=
  contDiff_pd (n := 1) (by exact_mod_cast hv) j

include hω hv in
lemma contDiff_flux1 (τ k : ℝ) : ContDiff ℝ 1 (flux1 ω τ k v) := by
  have h := contDiff_pd_one hv
  have hT := contDiff_wexp τ k (n := 1)
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have hv1 := hv.of_le one_le_two
  unfold flux1
  fun_prop

include hv in
lemma contDiff_flux2 (τ k : ℝ) : ContDiff ℝ 1 (flux2 τ k v) := by
  have h := contDiff_pd_one hv
  have hT := contDiff_wexp τ k (n := 1)
  have h1 := h 1; have h2 := h 2
  have hv1 := hv.of_le one_le_two
  unfold flux2
  fun_prop

include hω hv in
lemma contDiff_flux0 (τ k : ℝ) : ContDiff ℝ 1 (flux0 ω τ k v) := by
  have h := contDiff_pd_one hv
  have hT := contDiff_wexp τ k (n := 1)
  have h0 := h 0; have h1 := h 1
  have hv1 := hv.of_le one_le_two
  unfold flux0
  fun_prop

include hω hv in
lemma pd_flux1 (τ k : ℝ) (x : R3) : pd 1 (flux1 ω τ k v) x =
    -(2 * k * (k * wexp τ k x * pd 1 v x ^ 2 +
      wexp τ k x * (2 * pd 1 v x * pd 1 (pd 1 v) x))) +
    2 * k * (k * wexp τ k x * pd 2 v x ^ 2 + wexp τ k x * (2 * pd 2 v x * pd 1 (pd 2 v) x)) +
    2 * k * ((k * wexp τ k x * ω x + wexp τ k x * pd 1 ω x) * pd 0 v x ^ 2 +
      wexp τ k x * ω x * (2 * pd 0 v x * pd 1 (pd 0 v) x)) -
    2 * k ^ 3 * (3 * k * wexp τ k x ^ 3 * v x ^ 2 + wexp τ k x ^ 3 * (2 * v x * pd 1 v x)) -
    4 * k ^ 2 * ((k * wexp τ k x * v x + wexp τ k x * pd 1 v x) * pd 1 v x +
      wexp τ k x * v x * pd 1 (pd 1 v) x) +
    2 * k ^ 3 * (k * wexp τ k x * v x ^ 2 + wexp τ k x * (2 * v x * pd 1 v x)) := by
  have hT := hasDerivAt_line (contDiff_wexp τ k) 1 x
  rw [pd_wexp, ite_eq_left rfl] at hT
  have h := fun j => hasDerivAt_line (contDiff_pd_one hv j) 1 x
  have hv0 := hasDerivAt_line (hv.of_le one_le_two) 1 x
  have hw := hasDerivAt_line hω 1 x
  have H := ((((((hT.const_mul (2 * k)).mul ((h 1).pow 2)).neg.add
    ((hT.const_mul (2 * k)).mul ((h 2).pow 2))).add
    (((hT.const_mul (2 * k)).mul hw).mul ((h 0).pow 2))).sub
    (((hT.pow 3).const_mul (2 * k ^ 3)).mul (hv0.pow 2))).sub
    (((hT.const_mul (4 * k ^ 2)).mul hv0).mul (h 1))).add
    ((hT.const_mul (2 * k ^ 3)).mul (hv0.pow 2))
  refine ((hasDerivAt_line (contDiff_flux1 hω hv τ k) 1 x).unique H).trans ?_
  simp
  ring

include hv in
lemma pd_flux2 (τ k : ℝ) (x : R3) : pd 2 (flux2 τ k v) x =
    -(4 * k * wexp τ k x * (pd 2 (pd 1 v) x * pd 2 v x + pd 1 v x * pd 2 (pd 2 v) x)) -
      4 * k ^ 2 * wexp τ k x * (pd 2 v x ^ 2 + v x * pd 2 (pd 2 v) x) := by
  have hT := hasDerivAt_line (contDiff_wexp τ k) 2 x
  rw [pd_wexp, ite_eq_right (by decide)] at hT
  have h := fun j => hasDerivAt_line (contDiff_pd_one hv j) 2 x
  have hv0 := hasDerivAt_line (hv.of_le one_le_two) 2 x
  have H := (((hT.const_mul (4 * k)).mul (h 1)).mul (h 2)).neg.sub
    (((hT.const_mul (4 * k ^ 2)).mul hv0).mul (h 2))
  refine ((hasDerivAt_line (contDiff_flux2 hv τ k) 2 x).unique H).trans ?_
  simp
  ring

include hω hv in
lemma pd_flux0 (hω0 : ∀ x, pd 0 ω x = 0) (τ k : ℝ) (x : R3) : pd 0 (flux0 ω τ k v) x =
    -(4 * k * wexp τ k x * ω x * (pd 0 (pd 1 v) x * pd 0 v x + pd 1 v x * pd 0 (pd 0 v) x)) -
      4 * k ^ 2 * wexp τ k x * ω x * (pd 0 v x ^ 2 + v x * pd 0 (pd 0 v) x) := by
  have hT := hasDerivAt_line (contDiff_wexp τ k) 0 x
  rw [pd_wexp, ite_eq_right (by decide)] at hT
  have h := fun j => hasDerivAt_line (contDiff_pd_one hv j) 0 x
  have hv0 := hasDerivAt_line (hv.of_le one_le_two) 0 x
  have hw := hasDerivAt_line hω 0 x
  rw [hω0] at hw
  have H := ((((hT.const_mul (4 * k)).mul hw).mul (h 1)).mul (h 0)).neg.sub
    ((((hT.const_mul (4 * k ^ 2)).mul hw).mul hv0).mul (h 0))
  refine ((hasDerivAt_line (contDiff_flux0 hω hv τ k) 0 x).unique H).trans ?_
  simp
  ring

include hω hv in
/-- **The pointwise Carleman inequality.** Where `T = τ e^{k x₁} ≥ 3`, `k ≥ 0` and
`∂₁ω ≤ k ω`, twice the square of the conjugated operator dominates a divergence plus
`k⁴ T³ v²`. -/
theorem wall_pointwise (hω0 : ∀ x, pd 0 ω x = 0) {τ k : ℝ} (hk : 0 ≤ k) {x : R3}
    (hT : 3 ≤ wexp τ k x) (hω1 : pd 1 ω x ≤ k * ω x) :
    pd 0 (flux0 ω τ k v) x + pd 1 (flux1 ω τ k v) x + pd 2 (flux2 τ k v) x +
      k ^ 4 * wexp τ k x ^ 3 * v x ^ 2 ≤ 2 * wallConj ω τ k v x ^ 2 := by
  rw [pd_flux0 hω hv hω0, pd_flux1 hω hv, pd_flux2 hv, pd_comm hv 0 1, pd_comm hv 2 1]
  unfold wallConj wallOp
  set T := wexp τ k x
  set o := ω x
  set u := v x
  set v0 := pd 0 v x
  set v1 := pd 1 v x
  set v2 := pd 2 v x
  set v00 := pd 0 (pd 0 v) x
  set v11 := pd 1 (pd 1 v) x
  set v22 := pd 2 (pd 2 v) x
  set S := o * v00 + v11 + v22 + k ^ 2 * T ^ 2 * u with hS
  have hT0 : 0 ≤ T := by linarith
  have a1 : 0 ≤ (S + 2 * k * T * v1 + 2 * k ^ 2 * T * u) ^ 2 := sq_nonneg _
  have a1' : 0 ≤ S ^ 2 := sq_nonneg _
  have a2 : 0 ≤ (S - 2 * k * T * v1) ^ 2 := sq_nonneg _
  have a3 : 0 ≤ k * T * (k * o - pd 1 ω x) * v0 ^ 2 := by
    have : 0 ≤ k * o - pd 1 ω x := by linarith
    positivity
  have a4 : 0 ≤ k ^ 2 * T * v2 ^ 2 := by positivity
  have a5 : 0 ≤ k ^ 2 * T * v1 ^ 2 := by positivity
  have a6 : 0 ≤ k ^ 4 * T * u ^ 2 * (T ^ 2 - 2 * T - 2) := by
    have : 0 ≤ T ^ 2 - 2 * T - 2 := by nlinarith
    positivity
  have a7 : 0 ≤ (S - 2 * k * T * v1 - k ^ 2 * T * u + k ^ 2 * T * u) ^ 2 := sq_nonneg _
  nlinarith [a1, a1', a2, a3, a4, a5, a6, a7,
    sq_nonneg (2 * k * T * v1 + 2 * k ^ 2 * T * u)]

end Pointwise

/-! ## The integrated estimate -/

/-- **Carleman estimate.** For `v ∈ C²_c` with `T = τ e^{k x₁} ≥ 3` and `∂₁ω ≤ k ω` on the support,
`∫ k⁴ T³ v² ≤ 2 ∫ |P_τ v|²`, where `P_τ = e^T P e^{-T}`. -/
theorem wall_carleman {ω : R3 → ℝ} (hω : ContDiff ℝ 1 ω) (hω0 : ∀ x, pd 0 ω x = 0)
    {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) {τ k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ x ∈ tsupport v, 3 ≤ wexp τ k x) (hω1 : ∀ x ∈ tsupport v, pd 1 ω x ≤ k * ω x) :
    ∫ x, k ^ 4 * wexp τ k x ^ 3 * v x ^ 2 ≤ ∫ x, 2 * wallConj ω τ k v x ^ 2 := by
  have hv1 := hv.of_le one_le_two
  have hTc := (contDiff_wexp τ k (n := 1)).continuous
  have hd := contDiff_pd_one hv
  have hzero : ∀ x ∉ tsupport v, v x = 0 ∧ (∀ j, pd j v x = 0) ∧ ∀ i j, pd i (pd j v) x = 0 := by
    intro x hx
    have h := notMem_tsupport_iff_eventuallyEq.mp hx
    refine ⟨h.eq_of_nhds, pd_zero_of_notMem hx, fun i j => ?_⟩
    have h1 : pd j v =ᶠ[𝓝 x] pd j 0 := pd_eventuallyEq h j
    rw [pd_congr h1 i]
    have : pd j (0 : R3 → ℝ) = 0 := by funext y; simp [pd]
    rw [this]; simp [pd]
  have hcs : ∀ {F : R3 → ℝ}, (∀ x ∉ tsupport v, F x = 0) → HasCompactSupport F := fun h =>
    HasCompactSupport.intro hvc h
  have c0 := contDiff_flux0 hω hv τ k
  have c1 := contDiff_flux1 hω hv τ k
  have c2 := contDiff_flux2 hv τ k
  have s0 : HasCompactSupport (flux0 ω τ k v) := hcs fun x hx => by
    obtain ⟨h, h', -⟩ := hzero x hx; simp [flux0, h, h']
  have s1 : HasCompactSupport (flux1 ω τ k v) := hcs fun x hx => by
    obtain ⟨h, h', -⟩ := hzero x hx; simp [flux1, h, h']
  have s2 : HasCompactSupport (flux2 τ k v) := hcs fun x hx => by
    obtain ⟨h, h', -⟩ := hzero x hx; simp [flux2, h, h']
  have i0 : Integrable (pd 0 (flux0 ω τ k v)) :=
    (continuous_pd c0 0).integrable_of_hasCompactSupport (hasCompactSupport_pd s0 0)
  have i1 : Integrable (pd 1 (flux1 ω τ k v)) :=
    (continuous_pd c1 1).integrable_of_hasCompactSupport (hasCompactSupport_pd s1 1)
  have i2 : Integrable (pd 2 (flux2 τ k v)) :=
    (continuous_pd c2 2).integrable_of_hasCompactSupport (hasCompactSupport_pd s2 2)
  have iv : Integrable fun x => k ^ 4 * wexp τ k x ^ 3 * v x ^ 2 := by
    have hcv := hv.continuous
    exact (by fun_prop : Continuous fun x => k ^ 4 * wexp τ k x ^ 3 * v x ^ 2
      ).integrable_of_hasCompactSupport (hcs fun x hx => by simp [(hzero x hx).1])
  have ic : Integrable fun x => 2 * wallConj ω τ k v x ^ 2 := by
    have hc : Continuous fun x => 2 * wallConj ω τ k v x ^ 2 := by
      have hcv := hv.continuous
      have hcω := hω.continuous
      have h1 := (hd 1).continuous
      have d := fun j => continuous_pd (hd j) j
      have d0 := d 0; have d1 := d 1; have d2 := d 2
      unfold wallConj wallOp
      fun_prop
    refine hc.integrable_of_hasCompactSupport (hcs fun x hx => ?_)
    obtain ⟨h, h', h''⟩ := hzero x hx
    simp [wallConj, wallOp, h, h', h'']
  have i01 : Integrable fun x => pd 0 (flux0 ω τ k v) x + pd 1 (flux1 ω τ k v) x := i0.add i1
  have i012 : Integrable fun x => pd 0 (flux0 ω τ k v) x + pd 1 (flux1 ω τ k v) x +
      pd 2 (flux2 τ k v) x := i01.add i2
  have hsum : ∫ x, (pd 0 (flux0 ω τ k v) x + pd 1 (flux1 ω τ k v) x + pd 2 (flux2 τ k v) x +
      k ^ 4 * wexp τ k x ^ 3 * v x ^ 2) = ∫ x, k ^ 4 * wexp τ k x ^ 3 * v x ^ 2 := by
    rw [integral_add i012 iv, integral_add i01 i2, integral_add i0 i1, integral_pd_eq_zero c0 s0,
      integral_pd_eq_zero c1 s1, integral_pd_eq_zero c2 s2]
    ring
  rw [← hsum]
  refine integral_mono (i012.add iv) ic fun x => ?_
  by_cases hx : x ∈ tsupport v
  · exact wall_pointwise hω hv hω0 hk (hT x hx) (hω1 x hx)
  · have e : ∀ {F : R3 → ℝ}, (∀ y ∉ tsupport v, F y = 0) → ∀ j, pd j F x = 0 := fun {F} hF j => by
      have : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx] with y hy
        exact hF y hy
      rw [pd_congr this]; simp [pd]
    have e0 := e (F := flux0 ω τ k v) (fun y hy => by
      obtain ⟨h, h', -⟩ := hzero y hy; simp [flux0, h, h']) 0
    have e1 := e (F := flux1 ω τ k v) (fun y hy => by
      obtain ⟨h, h', -⟩ := hzero y hy; simp [flux1, h, h']) 1
    have e2 := e (F := flux2 τ k v) (fun y hy => by
      obtain ⟨h, h', -⟩ := hzero y hy; simp [flux2, h, h']) 2
    simp only [e0, e1, e2, (hzero x hx).1]
    have := sq_nonneg (wallConj ω τ k v x)
    simpa using this

/-- The conjugation identity `P_τ (e^T u) = e^T P u`. -/
theorem wallConj_exp_mul (ω : R3 → ℝ) (τ k : ℝ) {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) (x : R3) :
    wallConj ω τ k (fun y => Real.exp (wexp τ k y) * u y) x =
      Real.exp (wexp τ k x) * wallOp ω u x := by
  have hT := contDiff_wexp τ k (n := 1)
  have hu1 := hu.of_le one_le_two
  have hd := contDiff_pd_one hu
  have hE : ∀ j y, HasDerivAt (fun t : ℝ => Real.exp (wexp τ k (y + t • b3 j)))
      (Real.exp (wexp τ k y) * (if j = 1 then k * wexp τ k y else 0)) 0 := fun j y => by
    have h := hasDerivAt_line hT j y
    rw [pd_wexp] at h
    simpa using h.exp
  have hv1 : ContDiff ℝ 1 fun y => Real.exp (wexp τ k y) * u y := hT.exp.mul hu1
  have p1 : ∀ j, pd j (fun y => Real.exp (wexp τ k y) * u y) = fun y =>
      Real.exp (wexp τ k y) * (pd j u y + (if j = 1 then k * wexp τ k y else 0) * u y) := by
    intro j; funext y
    refine ((hasDerivAt_line hv1 j y).unique ((hE j y).mul (hasDerivAt_line hu1 j y))).trans ?_
    simp only [zero_smul, add_zero]
    ring
  have q : ∀ j, j ≠ 1 → pd j (pd j fun y => Real.exp (wexp τ k y) * u y) x =
      Real.exp (wexp τ k x) * pd j (pd j u) x := by
    intro j hj
    have h1 : pd j (fun y => Real.exp (wexp τ k y) * u y) = fun y =>
        Real.exp (wexp τ k y) * pd j u y := by
      rw [p1]; funext y; simp [hj]
    rw [h1]
    refine ((hasDerivAt_line (hT.exp.mul (hd j)) j x).unique
      ((hE j x).mul (hasDerivAt_line (hd j) j x))).trans ?_
    simp [hj]
  have q1 : pd 1 (pd 1 fun y => Real.exp (wexp τ k y) * u y) x =
      Real.exp (wexp τ k x) * (pd 1 (pd 1 u) x + 2 * k * wexp τ k x * pd 1 u x +
        (k ^ 2 * wexp τ k x + k ^ 2 * wexp τ k x ^ 2) * u x) := by
    have h1 : pd 1 (fun y => Real.exp (wexp τ k y) * u y) = fun y =>
        Real.exp (wexp τ k y) * (pd 1 u y + k * wexp τ k y * u y) := by
      rw [p1]; funext y; simp
    have h2 : ContDiff ℝ 1 fun y => pd 1 u y + k * wexp τ k y * u y :=
      (hd 1).add ((contDiff_const.mul hT).mul hu1)
    have hTl := hasDerivAt_line hT 1 x
    rw [pd_wexp, ite_eq_left rfl] at hTl
    rw [h1]
    refine ((hasDerivAt_line (hT.exp.mul h2) 1 x).unique ((hE 1 x).mul
      ((hasDerivAt_line (hd 1) 1 x).add ((hTl.const_mul k).mul
        (hasDerivAt_line hu1 1 x))))).trans ?_
    simp; ring
  unfold wallConj wallOp
  rw [q 0 (by decide), q 2 (by decide), q1, p1]
  simp; ring

/-! ## Unique continuation -/

lemma wallOp_congr (ω : R3 → ℝ) {f g : R3 → ℝ} {x : R3} (h : f =ᶠ[𝓝 x] g) :
    wallOp ω f x = wallOp ω g x := by
  unfold wallOp
  simp only [fun j => pd_congr (pd_eventuallyEq h j) j]

/-- **Unique continuation up to the wall.** Let `ω > 0` be `C¹` and independent of `x₀`, and let
`w ∈ C²` solve `ω ∂₀²w + ∂₁²w + ∂₂²w = V w` on `{x₁ > a}` with `V` continuous. If `w = 0` at the
points of `{x₁ > a}` with `|x₀| > R`, `|x₂| > R` or `x₁ > R`, then `w = 0` on `{x₁ > a}`. -/
theorem wall_unique_continuation {ω : R3 → ℝ} (hω : ContDiff ℝ 1 ω) (hωpos : ∀ x, 0 < ω x)
    (hω0 : ∀ x, pd 0 ω x = 0) {w V : R3 → ℝ} (hw : ContDiff ℝ 2 w) (hV : Continuous V)
    {a R : ℝ} (heq : ∀ x : R3, a < x 1 → wallOp ω w x = V x * w x)
    (hcol : ∀ x : R3, a < x 1 → (R < |x 0| ∨ R < |x 2| ∨ R < x 1) → w x = 0) :
    ∀ x : R3, a < x 1 → w x = 0 := by
  intro z hz
  have hcoord : ∀ i : Fin 3, Continuous fun x : R3 => x i := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous
  obtain ⟨b₀, hab₀, hb₀z⟩ := exists_between hz
  obtain ⟨b, hb₀b, hbz⟩ := exists_between hb₀z
  obtain ⟨b', hbb', hb'z⟩ := exists_between hbz
  -- the cut-off function
  set χ : R3 → ℝ := fun x => Real.smoothTransition ((x 1 - b₀) / (b - b₀)) with hχdef
  have hχ : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff.comp
    (((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.sub contDiff_const).div_const _)
  have hbb₀ : 0 < b - b₀ := by linarith
  have hχ0 : ∀ x : R3, x 1 ≤ b₀ → χ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hbb₀.le)
  have hχ1 : ∀ x : R3, b ≤ x 1 → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div hbb₀).mpr (by linarith))
  set u : R3 → ℝ := fun x => χ x * w x with hudef
  have hu : ContDiff ℝ 2 u := hχ.mul hw
  -- a compact set carrying the support
  set K : Set R3 := {x : R3 | |x 0| ≤ R ∧ |x 2| ≤ R ∧ b₀ ≤ x 1 ∧ x 1 ≤ R} with hKdef
  have hKcl : IsClosed K :=
    (isClosed_le (hcoord 0).abs continuous_const).inter
      ((isClosed_le (hcoord 2).abs continuous_const).inter
        ((isClosed_le continuous_const (hcoord 1)).inter
          (isClosed_le (hcoord 1) continuous_const)))
  have hKb : Bornology.IsBounded K := by
    refine (isBounded_iff_forall_norm_le).mpr ⟨√(3 * (|R| + |b₀|) ^ 2), fun x hx => ?_⟩
    obtain ⟨h0, h2, h1, h1'⟩ := hx
    have hR := le_abs_self R
    have hb := neg_abs_le b₀
    have hc : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ (|R| + |b₀|) ^ 2 := by
      intro i
      have hnn := abs_nonneg b₀
      have hnR := abs_nonneg R
      rw [Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      fin_cases i
      · exact h0.trans (by linarith)
      · exact abs_le.mpr ⟨by change _ ≤ x 1; linarith, by change x 1 ≤ _; linarith⟩
      · exact h2.trans (by linarith)
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three]
    linarith [hc 0, hc 1, hc 2]
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKcl hKb
  have hu0 : ∀ x ∉ K, u x = 0 := by
    intro x hx
    by_cases h1 : x 1 ≤ b₀
    · simp [hudef, hχ0 x h1]
    · push Not at h1
      have : w x = 0 := hcol x (hab₀.trans h1) (by
        by_contra hn
        push Not at hn
        exact hx ⟨hn.1, hn.2.1, h1.le, hn.2.2⟩)
      simp [hudef, this]
  have huK : tsupport u ⊆ K := closure_minimal (fun x hx => by
    by_contra h; exact hx (hu0 x h)) hKcl
  have huc : HasCompactSupport u := HasCompactSupport.intro hKc hu0
  -- constants
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hV.continuousOn
  have hPuc : Continuous (wallOp ω u) := by
    have hd := contDiff_pd_one hu
    have d := fun j => continuous_pd (hd j) j
    have d0 := d 0; have d1 := d 1; have d2 := d 2
    have hcω := hω.continuous
    unfold wallOp
    fun_prop
  obtain ⟨G, hG⟩ := hKc.exists_bound_of_continuousOn hPuc.continuousOn
  obtain ⟨k₀, hk₀⟩ := hKc.exists_bound_of_continuousOn
    (((continuous_pd hω 1).div hω.continuous fun x => (hωpos x).ne').continuousOn)
  set k : ℝ := max k₀ 1 with hkdef
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk0 : 0 < k := by linarith
  have hωk : ∀ x ∈ K, pd 1 ω x ≤ k * ω x := fun x hx => by
    have h1 := (le_abs_self _).trans (hk₀ x hx)
    exact (div_le_iff₀ (hωpos x)).mp (h1.trans (le_max_left _ _))
  -- the estimate for large `τ`
  set g : R3 → ℝ := fun x => max (x 1 - b') 0 * u x ^ 2 with hgdef
  have hgc : Continuous g := by
    have := hu.continuous; have := hcoord 1; fun_prop
  have hgs : HasCompactSupport g := HasCompactSupport.intro hKc fun x hx => by
    simp [hgdef, hu0 x hx]
  have hg0 : 0 ≤ g := fun x => mul_nonneg (le_max_right _ _) (sq_nonneg _)
  set δ : ℝ := Real.exp (k * b') - Real.exp (k * b) with hδdef
  have hδ : 0 < δ := sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  set C : ℝ := (|R| + |b'|) * (∫ x in K, 2 * G ^ 2) with hCdef
  have hest : ∀ᶠ τ : ℝ in atTop, ∫ x, g x ≤ C * Real.exp (-(2 * δ * τ)) := by
    have hlarge : ∀ᶠ τ : ℝ in atTop, max 3 (2 * M ^ 2 + 1) ≤ τ * Real.exp (k * b₀) :=
      (tendsto_id.atTop_mul_const (Real.exp_pos _)).eventually_ge_atTop _
    filter_upwards [hlarge, eventually_ge_atTop 0] with τ hτ hτ0
    set v : R3 → ℝ := fun y => Real.exp (wexp τ k y) * u y with hvdef
    have hv : ContDiff ℝ 2 v := (contDiff_wexp τ k).exp.mul hu
    have hv0 : ∀ x ∉ K, v x = 0 := fun x hx => by simp [hvdef, hu0 x hx]
    have hvK : tsupport v ⊆ K := closure_minimal (fun x hx => by
      by_contra h; exact hx (hv0 x h)) hKcl
    have hvc : HasCompactSupport v := HasCompactSupport.intro hKc hv0
    have hTK : ∀ x ∈ K, max 3 (2 * M ^ 2 + 1) ≤ wexp τ k x := fun x hx =>
      hτ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hx.2.2.1 hk0.le)) hτ0)
    have hC := wall_carleman hω hω0 hv hvc (τ := τ) hk0.le
      (fun x hx => (le_max_left _ _).trans (hTK x (hvK hx))) (fun x hx => hωk x (hvK hx))
    set E : ℝ := Real.exp (τ * Real.exp (k * b)) with hE
    have hTc := (contDiff_wexp τ k (n := 1)).continuous
    have hvct := hv.continuous
    have iv2 : Integrable fun x => v x ^ 2 :=
      (hvct.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro hKc fun x hx => by
        simp [hv0 x hx])
    have iTv : Integrable fun x => k ^ 4 * wexp τ k x ^ 3 * v x ^ 2 :=
      (by fun_prop : Continuous fun x => k ^ 4 * wexp τ k x ^ 3 * v x ^ 2
        ).integrable_of_hasCompactSupport (HasCompactSupport.intro hKc fun x hx => by
        simp [hv0 x hx])
    have iK : Integrable (K.indicator fun _ : R3 => 2 * G ^ 2 * E ^ 2) :=
      (integrable_indicator_iff hKcl.measurableSet).mpr
        (continuousOn_const.integrableOn_compact hKc)
    have hconj : ∀ x, 2 * wallConj ω τ k v x ^ 2 ≤
        2 * M ^ 2 * v x ^ 2 + K.indicator (fun _ : R3 => 2 * G ^ 2 * E ^ 2) x := by
      intro x
      rw [hvdef, wallConj_exp_mul ω τ k hu]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        by_cases hxb : b < x 1
        · have hev : u =ᶠ[𝓝 x] w := by
            filter_upwards [(isOpen_lt continuous_const (hcoord 1)).mem_nhds hxb] with y hy
            simp [hudef, hχ1 y (le_of_lt hy)]
          rw [wallOp_congr ω hev, heq x (hab₀.trans (hb₀b.trans hxb)), ← hev.eq_of_nhds]
          have h1 : V x ^ 2 ≤ M ^ 2 := by
            have := hM x hx
            rw [Real.norm_eq_abs] at this
            exact sq_le_sq' (by linarith [neg_abs_le (V x)]) ((le_abs_self _).trans this)
          have h2 : 0 ≤ (Real.exp (wexp τ k x) * u x) ^ 2 := sq_nonneg _
          have h3 : 0 ≤ 2 * G ^ 2 * E ^ 2 := by positivity
          simp only
          nlinarith [mul_le_mul_of_nonneg_right h1 h2]
        · push Not at hxb
          have h1 : Real.exp (wexp τ k x) ≤ E := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hxb hk0.le)) hτ0)
          have h2 : wallOp ω u x ^ 2 ≤ G ^ 2 := by
            have := hG x hx
            rw [Real.norm_eq_abs] at this
            exact sq_le_sq' (by linarith [neg_abs_le (wallOp ω u x)])
              ((le_abs_self _).trans this)
          have h3 : Real.exp (wexp τ k x) ^ 2 ≤ E ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le h1 2
          have h4 : 0 ≤ 2 * M ^ 2 * (Real.exp (wexp τ k x) * u x) ^ 2 := by positivity
          have h5 := mul_le_mul h3 h2 (sq_nonneg _) (sq_nonneg E)
          rw [mul_pow]
          linarith
      · have hop : wallOp ω u x = 0 := by
          have hev : u =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [hKcl.isOpen_compl.mem_nhds hx] with y hy
            exact hu0 y hy
          rw [wallOp_congr ω hev]
          have : ∀ j, pd j (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := fun j => by
            funext y; simp [pd]
          simp [wallOp, this]
        rw [indicator_of_notMem hx, hop]
        have : 0 ≤ 2 * M ^ 2 * (Real.exp (wexp τ k x) * u x) ^ 2 := by positivity
        simpa using this
    have hlow : ∀ x, (2 * M ^ 2 + 1) * v x ^ 2 ≤ k ^ 4 * wexp τ k x ^ 3 * v x ^ 2 := by
      intro x
      by_cases hx : x ∈ K
      · have h1 := (le_max_left _ _).trans (hTK x hx)
        have h2 := (le_max_right _ _).trans (hTK x hx)
        have h3 : wexp τ k x ≤ wexp τ k x ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        have h4 : (1 : ℝ) ≤ k ^ 4 := one_le_pow₀ hk1
        have h5 : wexp τ k x ^ 3 ≤ k ^ 4 * wexp τ k x ^ 3 :=
          le_mul_of_one_le_left (by linarith) h4
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      · simp [hv0 x hx]
    have hI : ∫ x, v x ^ 2 ≤ E ^ 2 * ∫ x in K, 2 * G ^ 2 := by
      have h1 := integral_mono (iv2.const_mul (2 * M ^ 2 + 1)) iTv hlow
      have h2 : ∫ x, 2 * wallConj ω τ k v x ^ 2 ≤ ∫ x, (2 * M ^ 2 * v x ^ 2 +
          K.indicator (fun _ : R3 => 2 * G ^ 2 * E ^ 2) x) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          ((iv2.const_mul _).add iK) (Eventually.of_forall hconj)
      rw [integral_add (iv2.const_mul _) iK, integral_indicator hKcl.measurableSet,
        integral_const_mul (2 * M ^ 2)] at h2
      rw [integral_const_mul] at h1
      have h3 : ∫ x in K, 2 * G ^ 2 * E ^ 2 = E ^ 2 * ∫ x in K, 2 * G ^ 2 := by
        rw [← integral_const_mul]; congr 1; funext x; ring
      linarith
    -- transfer to `g`
    have hgv : ∀ x, g x ≤ (|R| + |b'|) * Real.exp (-(2 * τ * Real.exp (k * b'))) * v x ^ 2 := by
      intro x
      have hA : 0 ≤ |R| + |b'| := by positivity
      by_cases hx : x ∈ K
      · by_cases hxb : x 1 ≤ b'
        · have : g x = 0 := by simp [hgdef, max_eq_right (sub_nonpos.mpr hxb)]
          rw [this]; positivity
        · push Not at hxb
          have h1 : max (x 1 - b') 0 ≤ |R| + |b'| :=
            max_le (by linarith [hx.2.2.2, le_abs_self R, neg_abs_le b']) hA
          have h2 : τ * Real.exp (k * b') ≤ wexp τ k x :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left hxb.le hk0.le)) hτ0
          have h3 : 1 ≤ Real.exp (-(2 * τ * Real.exp (k * b'))) * Real.exp (wexp τ k x) ^ 2 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            exact Real.one_le_exp (by push_cast; linarith)
          have h4 : u x ^ 2 ≤ Real.exp (-(2 * τ * Real.exp (k * b'))) * v x ^ 2 := by
            have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (u x))
            simp only [hvdef]
            linarith
          calc g x ≤ (|R| + |b'|) * u x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ ≤ (|R| + |b'|) * (Real.exp (-(2 * τ * Real.exp (k * b'))) * v x ^ 2) :=
              mul_le_mul_of_nonneg_left h4 hA
            _ = _ := by ring
      · simp [hgdef, hu0 x hx, hv0 x hx]
    calc ∫ x, g x ≤ ∫ x, (|R| + |b'|) * Real.exp (-(2 * τ * Real.exp (k * b'))) * v x ^ 2 :=
          integral_mono (hgc.integrable_of_hasCompactSupport hgs) (iv2.const_mul _) hgv
      _ = (|R| + |b'|) * Real.exp (-(2 * τ * Real.exp (k * b'))) * ∫ x, v x ^ 2 :=
          integral_const_mul _ _
      _ ≤ (|R| + |b'|) * Real.exp (-(2 * τ * Real.exp (k * b'))) *
          (E ^ 2 * ∫ x in K, 2 * G ^ 2) := by gcongr
      _ = C * (Real.exp (-(2 * τ * Real.exp (k * b'))) * E ^ 2) := by rw [hCdef]; ring
      _ = C * Real.exp (-(2 * δ * τ)) := by
          rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          rw [hδdef]; push_cast; ring
  have hlim : Tendsto (fun τ : ℝ => C * Real.exp (-(2 * δ * τ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => 2 * δ * τ) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  have hgi : ∫ x, g x ≤ 0 := ge_of_tendsto hlim hest
  have hgz : g z = 0 := by
    by_contra hne
    exact absurd (hgc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgs hg0 hne) (not_lt.mpr hgi)
  have h1 : 0 < max (z 1 - b') 0 := lt_max_of_lt_left (by linarith)
  have h2 : u z = 0 := by
    have := (mul_eq_zero.mp hgz).resolve_left h1.ne'
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  simpa [hudef, hχ1 z hbz.le] using h2

end MathlibExt.Analysis.Scattering.CTAHiddenWallCarleman3D
