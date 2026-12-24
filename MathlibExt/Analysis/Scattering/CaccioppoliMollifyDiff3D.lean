/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D

/-!
# Interior `H¹` regularity of very weak solutions on `ℝᵈ`

DKSU rung 2, piece (d). For a very weak solution `s` of `-L s = G - div H`
(`VeryWeakDivFormMollify3D.IsVeryWeakSol`, diagonal coefficients `aᵢ`), the mollifications
`J_ε s` satisfy the weak (energy) form of the equation with data `J_ε G`, `H^ε`
(`weak_form_mollify`). Applying the Caccioppoli inequality of `BoxMollifierCaccioppoli3D` to the
real part of `J_ε s - J_δ s` gives

`∫_S η² ‖∇ Re(J_ε s - J_δ s)‖²`
`  ≤ C ∫_S (|Re(J_ε s - J_δ s)|² + |Re(J_ε G - J_δ G)|² + Σᵢ |Re(H^ε_i - H^δ_i)|²)`

(`caccioppoli_mollify_diff`). For `L²` data the right side tends to `0`
(`tendsto_gradient_mollify_cauchy`, and `_im` via `-i s`), so `∂ᵢ J_ε s` converges in `L²(C)` on
compacts `C` where `η = 1` (`exists_tendsto_fderiv_mollify`, by completeness of `L²`,
`exists_tendsto_integral_sq_of_cauchy`), and the limit is the weak derivative
(`integral_mul_fderiv_eq_of_tendsto`). Capstone: `exists_weak_gradient_L2`.

## Honest scope

Coefficients `aᵢ` are global `C¹` functions with global bounds (an application cuts them off;
`J_ε` is local). Standard analysis, not new mathematics.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D

open MeasureTheory Metric Real Set Topology Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
open MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D

variable {d : ℕ}

/-- `ℝᵈ` as Euclidean space. -/
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Coordinates, gradients and the diagonal coefficient field -/

lemma inner_eq_sum (u v : Rd) : ⟪u, v⟫ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

lemma gradient_apply_ev {φ : Rd → ℝ} (x : Rd) (i : Fin d) :
    gradient φ x i = fderiv ℝ φ x (ev i) := by
  have h : ⟪ev i, gradient φ x⟫ = fderiv ℝ φ x (ev i) := by
    rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [← h, inner_eq_sum]
  simp [ev]

lemma norm_sq_eq_sum (u : Rd) : ‖u‖ ^ 2 = ∑ i, u i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

/-- Coordinate projection onto the line `ℝ eᵢ`. -/
noncomputable def diagP (i : Fin d) : Rd →L[ℝ] Rd :=
  (EuclideanSpace.proj i : Rd →L[ℝ] ℝ).smulRight (ev i)

/-- The diagonal coefficient field `diag(a₀ x, …, a_{d-1} x)`. -/
noncomputable def diagA (a : Fin d → Rd → ℝ) (x : Rd) : Rd →L[ℝ] Rd :=
  ∑ i, a i x • diagP i

lemma diagA_apply (a : Fin d → Rd → ℝ) (x ξ : Rd) (j : Fin d) :
    diagA a x ξ j = a j x * ξ j := by
  simp [diagA, diagP, ev, Pi.single_apply]

lemma continuous_diagA {a : Fin d → Rd → ℝ} (ha : ∀ i, Continuous (a i)) :
    Continuous (diagA a) :=
  continuous_finsetSum _ fun i _ ↦ (ha i).smul continuous_const

lemma inner_diagA (a : Fin d → Rd → ℝ) (x ξ ζ : Rd) :
    ⟪diagA a x ξ, ζ⟫ = ∑ i, a i x * ξ i * ζ i := by
  rw [inner_eq_sum]
  simp only [diagA_apply]

lemma diagA_elliptic {a : Fin d → Rd → ℝ} {l : ℝ} {x : Rd} (hl : ∀ i, l ≤ a i x) (ξ : Rd) :
    l * ‖ξ‖ ^ 2 ≤ ⟪diagA a x ξ, ξ⟫ := by
  rw [inner_diagA, norm_sq_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hl i, sq_nonneg (ξ i)]

lemma norm_diagA_le {a : Fin d → Rd → ℝ} {A : ℝ} (hA0 : 0 ≤ A) {x : Rd}
    (hA : ∀ i, |a i x| ≤ A) : ‖diagA a x‖ ≤ A := by
  refine ContinuousLinearMap.opNorm_le_bound _ hA0 fun ξ ↦ ?_
  have hsq : ‖diagA a x ξ‖ ^ 2 ≤ (A * ‖ξ‖) ^ 2 := by
    rw [norm_sq_eq_sum, mul_pow, norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [diagA_apply, mul_pow]
    have h1 : a i x ^ 2 ≤ A ^ 2 := by
      have := hA i
      nlinarith [abs_nonneg (a i x), sq_abs (a i x)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ### 2. Integration by parts against a real test function -/

lemma integrable_ofReal_mul_of_hasCompactSupport {φ : Rd → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {g : Rd → ℂ} (hg : Continuous g) :
    Integrable (fun x ↦ (φ x : ℂ) * g x) volume :=
  ((Complex.continuous_ofReal.comp hφ).mul hg).integrable_of_hasCompactSupport
    ((hφc.comp_left Complex.ofReal_zero).mul_right)

/-- `∫ φ ∂_e F = -∫ (∂_e φ) F` for real `φ ∈ C¹_c` and complex `F ∈ C¹`. -/
theorem integral_ofReal_mul_fderiv {φ : Rd → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {F : Rd → ℂ} (hF : ContDiff ℝ 1 F) (e : Rd) :
    ∫ x, (φ x : ℂ) * fderiv ℝ F x e = -∫ x, (fderiv ℝ φ x e : ℂ) * F x := by
  have hDφ : Continuous fun x ↦ fderiv ℝ φ x e :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDF : Continuous fun x ↦ fderiv ℝ F x e :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := φ) (g := F)
    (v := e) ?_ ?_ ?_ (fun x _ ↦ (hφ.differentiable one_ne_zero) x)
    (fun x _ ↦ (hF.differentiable one_ne_zero) x)
  · simpa [Complex.real_smul] using h
  · simpa [Complex.real_smul] using integrable_ofReal_mul_of_hasCompactSupport hDφ
      (hasCompactSupport_fderiv_apply hφc e) hF.continuous
  · simpa [Complex.real_smul] using
      integrable_ofReal_mul_of_hasCompactSupport hφ.continuous hφc hDF
  · simpa [Complex.real_smul] using
      integrable_ofReal_mul_of_hasCompactSupport hφ.continuous hφc hF.continuous

/-! ### 3. The weak (energy) form of the mollified equation -/

lemma contDiff_fderiv_mollify_apply {ε : ℝ} (hε : 0 < ε) {f : Rd → ℂ}
    (hf : LocallyIntegrable f volume) (e : Rd) :
    ContDiff ℝ 1 fun z ↦ fderiv ℝ (mollify ε f) z e :=
  ((contDiff_mollify hε hf (n := 2)).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const

lemma contDiff_friedrichsComm {ε : ℝ} (hε : 0 < ε) {a : Rd → ℝ} (ha : ContDiff ℝ 1 a) (e : Rd)
    {s : Rd → ℂ} (hs : LocallyIntegrable s volume)
    (has : LocallyIntegrable (fun y ↦ (a y : ℂ) * s y) volume) :
    ContDiff ℝ 1 (friedrichsComm ε a e s) := by
  have h : friedrichsComm ε a e s = fun z ↦ (a z : ℂ) * fderiv ℝ (mollify ε s) z e -
      fderiv ℝ (mollify ε fun y ↦ (a y : ℂ) * s y) z e :=
    funext fun z ↦ friedrichsComm_eq hε e hs has z
  rw [h]
  exact ((Complex.ofRealCLM.contDiff.comp ha).mul (contDiff_fderiv_mollify_apply hε hs e)).sub
    (contDiff_fderiv_mollify_apply hε has e)

lemma contDiff_mollFlux {ε : ℝ} (hε : 0 < ε) {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {s : Rd → ℂ} {H : Fin d → Rd → ℂ}
    (hs : LocallyIntegrable s volume) (hH : ∀ i, LocallyIntegrable (H i) volume)
    (has : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * s y) volume)
    (hdas : ∀ i, LocallyIntegrable (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) volume)
    (i : Fin d) : ContDiff ℝ 1 (mollFlux ε a s H i) := by
  unfold mollFlux
  exact ((contDiff_friedrichsComm hε (ha i) (ev i) hs (has i)).add
    (contDiff_mollify hε (hH i))).add (contDiff_mollify hε (hdas i))

/-- **Weak form of the mollified equation:** for a real `C¹` test `φ` with compact support in
the `ε`-interior of `V`,
`Σᵢ ∫ ∂ᵢφ · aᵢ ∂ᵢ(J_ε s) = ∫ φ · J_ε G + Σᵢ ∫ ∂ᵢφ · H^ε_i`. -/
theorem weak_form_mollify {V : Set Rd} {a : Fin d → Rd → ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i))
    {s G : Rd → ℂ} {H : Fin d → Rd → ℂ} (hsol : IsVeryWeakSol V a s G H)
    (hs : LocallyIntegrable s volume) (hG : LocallyIntegrable G volume)
    (hH : ∀ i, LocallyIntegrable (H i) volume)
    (has : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * s y) volume)
    (hdas : ∀ i, LocallyIntegrable (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) volume)
    {ε : ℝ} (hε : 0 < ε) {φ : Rd → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφV : ∀ x ∈ tsupport φ, closedBall x ε ⊆ V) :
    ∑ i, ∫ x, (fderiv ℝ φ x (ev i) : ℂ) * ((a i x : ℂ) * fderiv ℝ (mollify ε s) x (ev i)) =
      (∫ x, (φ x : ℂ) * mollify ε G x) +
        ∑ i, ∫ x, (fderiv ℝ φ x (ev i) : ℂ) * mollFlux ε a s H i x := by
  have hF : ∀ i, ContDiff ℝ 1 fun z ↦ (a i z : ℂ) * fderiv ℝ (mollify ε s) z (ev i) := fun i ↦
    (Complex.ofRealCLM.contDiff.comp (ha i)).mul (contDiff_fderiv_mollify_apply hε hs (ev i))
  have hM := contDiff_mollFlux hε ha hs hH has hdas
  have hDc : ∀ {F : Rd → ℂ}, ContDiff ℝ 1 F → ∀ e : Rd, Continuous fun x ↦ fderiv ℝ F x e :=
    fun hF e ↦ (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : ∀ {g : Rd → ℂ}, Continuous g → Integrable (fun x ↦ (φ x : ℂ) * g x) volume :=
    fun hg ↦ integrable_ofReal_mul_of_hasCompactSupport hφ.continuous hφc hg
  have hJG : Continuous (mollify ε G) := (contDiff_mollify hε hG (n := 0)).continuous
  have hpt : ∀ x, (φ x : ℂ) * divAC a (mollify ε s) x =
      (φ x : ℂ) * (-mollify ε G x + ∑ i, fderiv ℝ (mollFlux ε a s H i) x (ev i)) := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [divAC_mollify_eq ha hsol hs hH has hdas hε (hφV x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hL : (∫ x, (φ x : ℂ) * divAC a (mollify ε s) x) =
      -∑ i, ∫ x, (fderiv ℝ φ x (ev i) : ℂ) * ((a i x : ℂ) * fderiv ℝ (mollify ε s) x (ev i)) := by
    unfold divAC
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ hint (hDc (hF i) (ev i)), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ integral_ofReal_mul_fderiv hφ hφc (hF i) (ev i)
  have hR : (∫ x, (φ x : ℂ) * (-mollify ε G x + ∑ i, fderiv ℝ (mollFlux ε a s H i) x (ev i))) =
      -(∫ x, (φ x : ℂ) * mollify ε G x) -
        ∑ i, ∫ x, (fderiv ℝ φ x (ev i) : ℂ) * mollFlux ε a s H i x := by
    simp_rw [mul_add, mul_neg, Finset.mul_sum]
    have h1 : Integrable (fun x ↦ -((φ x : ℂ) * mollify ε G x)) volume := (hint hJG).neg
    have h2 : Integrable (fun x ↦ ∑ i, (φ x : ℂ) * fderiv ℝ (mollFlux ε a s H i) x (ev i))
        volume := integrable_finsetSum _ fun i _ ↦ hint (hDc (hM i) (ev i))
    rw [integral_add h1 h2,
      integral_neg, integral_finsetSum _ fun i _ ↦ hint (hDc (hM i) (ev i)), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_ofReal_mul_fderiv hφ hφc (hM i) (ev i)
  have hEq := integral_congr_ae (μ := volume) (Eventually.of_forall hpt)
  rw [hL, hR] at hEq
  linear_combination -hEq

/-! ### 4. Caccioppoli for the real part of a difference of mollifications -/

lemma fderiv_re_apply {w : Rd → ℂ} {x : Rd} (hw : DifferentiableAt ℝ w x) (e : Rd) :
    fderiv ℝ (fun y ↦ (w y).re) x e = (fderiv ℝ w x e).re := by
  have h : HasFDerivAt (fun y ↦ (w y).re) (Complex.reCLM.comp (fderiv ℝ w x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hw.hasFDerivAt
  rw [h.fderiv]
  rfl

lemma fderiv_eq_zero_of_notMem_tsupport {φ : Rd → ℝ} {x : Rd} (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)

/-- **Caccioppoli for differences of mollifications.** Let `s` be a very weak solution of
`-L s = G - div H` on `V`, `aᵢ ∈ C¹` with `l ≤ aᵢ`, `|aᵢ| ≤ A` on `S = tsupport η`, and let
`η ∈ C¹_c` with `|η| ≤ 1`, `‖∇η‖ ≤ M`, whose support has its `ε`- and `δ`-balls inside `V`.
With `u = Re(J_ε s - J_δ s)`, `G' = Re(J_ε G - J_δ G)`, `H'ᵢ = Re(H^ε_i - H^δ_i)`:
`∫_S η² ‖∇u‖² ≤ (2 C / l) ∫_S (u² + G'² + Σᵢ H'ᵢ²)`, `C = caccConst l A M`. -/
theorem caccioppoli_mollify_diff {V : Set Rd} {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {s G : Rd → ℂ} {H : Fin d → Rd → ℂ}
    (hsol : IsVeryWeakSol V a s G H) (hs : LocallyIntegrable s volume)
    (hG : LocallyIntegrable G volume) (hH : ∀ i, LocallyIntegrable (H i) volume)
    (has : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * s y) volume)
    (hdas : ∀ i, LocallyIntegrable (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) volume)
    {η : Rd → ℝ} (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    {l A M : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (ha_ell : ∀ x ∈ tsupport η, ∀ i, l ≤ a i x) (ha_bd : ∀ x ∈ tsupport η, ∀ i, |a i x| ≤ A)
    (hη : ∀ x ∈ tsupport η, |η x| ≤ 1) (hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ M)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hεV : ∀ x ∈ tsupport η, closedBall x ε ⊆ V)
    (hδV : ∀ x ∈ tsupport η, closedBall x δ ⊆ V) :
    ∫ x in tsupport η, η x ^ 2 *
        ‖gradient (fun y ↦ (mollify ε s y - mollify δ s y).re) x‖ ^ 2 ≤
      (2 * caccConst l A M / l) * ∫ x in tsupport η,
        ((mollify ε s x - mollify δ s x).re ^ 2 + (mollify ε G x - mollify δ G x).re ^ 2 +
          ∑ i, (mollFlux ε a s H i x - mollFlux δ a s H i x).re ^ 2) := by
  set S := tsupport η
  have hS : IsCompact S := hηc
  set w : Rd → ℂ := fun y ↦ mollify ε s y - mollify δ s y with hw_def
  set u : Rd → ℝ := fun y ↦ (w y).re with hu_def
  have hw1 : ContDiff ℝ 1 w := (contDiff_mollify hε hs).sub (contDiff_mollify hδ hs)
  have hu1 : ContDiff ℝ 1 u := Complex.reCLM.contDiff.comp hw1
  set φ : Rd → ℝ := fun y ↦ η y ^ 2 * u y with hφ_def
  have hφ1 : ContDiff ℝ 1 φ := (hη1.pow 2).mul hu1
  have hsuppφ : Function.support φ ⊆ S := fun x hx ↦ subset_tsupport η fun h0 ↦ hx (by
    simp [φ, h0])
  have hφS : tsupport φ ⊆ S := closure_minimal hsuppφ (isClosed_tsupport η)
  have hφc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact hS hsuppφ
  have hφε : ∀ x ∈ tsupport φ, closedBall x ε ⊆ V := fun x hx ↦ hεV x (hφS hx)
  have hφδ : ∀ x ∈ tsupport φ, closedBall x δ ⊆ V := fun x hx ↦ hδV x (hφS hx)
  have hWε := weak_form_mollify ha hsol hs hG hH has hdas hε hφ1 hφc hφε
  have hWδ := weak_form_mollify ha hsol hs hG hH has hdas hδ hφ1 hφc hφδ
  -- continuity and integrability bookkeeping
  have hDφc : ∀ i : Fin d, Continuous fun x ↦ fderiv ℝ φ x (ev i) := fun i ↦
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDφs : ∀ i : Fin d, HasCompactSupport fun x ↦ fderiv ℝ φ x (ev i) := fun i ↦
    hasCompactSupport_fderiv_apply hφc (ev i)
  have hiC : ∀ i : Fin d, ∀ {g : Rd → ℂ}, Continuous g →
      Integrable (fun x ↦ (fderiv ℝ φ x (ev i) : ℂ) * g x) volume := fun i _ hg ↦
    integrable_ofReal_mul_of_hasCompactSupport (hDφc i) (hDφs i) hg
  have hiR : ∀ i : Fin d, ∀ {g : Rd → ℝ}, Continuous g →
      Integrable (fun x ↦ fderiv ℝ φ x (ev i) * g x) volume := fun i _ hg ↦
    ((hDφc i).mul hg).integrable_of_hasCompactSupport (hDφs i).mul_right
  have hφR : ∀ {g : Rd → ℝ}, Continuous g → Integrable (fun x ↦ φ x * g x) volume := fun hg ↦
    (hφ1.continuous.mul hg).integrable_of_hasCompactSupport hφc.mul_right
  have hdJ : ∀ {t : ℝ}, 0 < t → ∀ i : Fin d,
      Continuous fun x ↦ fderiv ℝ (mollify t s) x (ev i) := fun ht i ↦
    (contDiff_fderiv_mollify_apply ht hs (ev i)).continuous
  have haC : ∀ i : Fin d, Continuous fun x ↦ (a i x : ℂ) := fun i ↦
    Complex.continuous_ofReal.comp (ha i).continuous
  have hMc : ∀ {t : ℝ}, 0 < t → ∀ i, Continuous (mollFlux t a s H i) := fun ht i ↦
    (contDiff_mollFlux ht ha hs hH has hdas i).continuous
  have hJG : ∀ {t : ℝ}, 0 < t → Continuous (mollify t G) := fun ht ↦
    (contDiff_mollify ht hG (n := 0)).continuous
  have hc1 : ∀ i : Fin d, ∀ {t : ℝ}, 0 < t →
      Continuous fun x ↦ (a i x : ℂ) * fderiv ℝ (mollify t s) x (ev i) := fun i _ ht ↦
    (haC i).mul (hdJ ht i)
  have hc2 : ∀ i : Fin d, Continuous fun x ↦ (a i x : ℂ) *
      (fderiv ℝ (mollify ε s) x (ev i) - fderiv ℝ (mollify δ s) x (ev i)) := fun i ↦
    (haC i).mul ((hdJ hε i).sub (hdJ hδ i))
  have hc3 : Continuous fun x ↦ mollify ε G x - mollify δ G x := (hJG hε).sub (hJG hδ)
  have hc4 : ∀ i : Fin d, Continuous fun x ↦ mollFlux ε a s H i x - mollFlux δ a s H i x :=
    fun i ↦ (hMc hε i).sub (hMc hδ i)
  -- subtract the two weak identities
  have hC : ∑ i, ∫ x, (fderiv ℝ φ x (ev i) : ℂ) * ((a i x : ℂ) *
        (fderiv ℝ (mollify ε s) x (ev i) - fderiv ℝ (mollify δ s) x (ev i))) =
      (∫ x, (φ x : ℂ) * (mollify ε G x - mollify δ G x)) +
        ∑ i, ∫ x, (fderiv ℝ φ x (ev i) : ℂ) * (mollFlux ε a s H i x - mollFlux δ a s H i x) := by
    have e1 : ∀ i : Fin d, (∫ x, (fderiv ℝ φ x (ev i) : ℂ) * ((a i x : ℂ) *
        (fderiv ℝ (mollify ε s) x (ev i) - fderiv ℝ (mollify δ s) x (ev i)))) =
        (∫ x, (fderiv ℝ φ x (ev i) : ℂ) * ((a i x : ℂ) * fderiv ℝ (mollify ε s) x (ev i))) -
        ∫ x, (fderiv ℝ φ x (ev i) : ℂ) * ((a i x : ℂ) * fderiv ℝ (mollify δ s) x (ev i)) := by
      intro i
      rw [← integral_sub (hiC i (hc1 i hε)) (hiC i (hc1 i hδ))]
      congr 1; funext x; ring
    have e2 : (∫ x, (φ x : ℂ) * (mollify ε G x - mollify δ G x)) =
        (∫ x, (φ x : ℂ) * mollify ε G x) - ∫ x, (φ x : ℂ) * mollify δ G x := by
      rw [← integral_sub (integrable_ofReal_mul_of_hasCompactSupport hφ1.continuous hφc (hJG hε))
        (integrable_ofReal_mul_of_hasCompactSupport hφ1.continuous hφc (hJG hδ))]
      congr 1; funext x; ring
    have e3 : ∀ i : Fin d, (∫ x, (fderiv ℝ φ x (ev i) : ℂ) *
        (mollFlux ε a s H i x - mollFlux δ a s H i x)) =
        (∫ x, (fderiv ℝ φ x (ev i) : ℂ) * mollFlux ε a s H i x) -
        ∫ x, (fderiv ℝ φ x (ev i) : ℂ) * mollFlux δ a s H i x := by
      intro i
      rw [← integral_sub (hiC i (hMc hε i)) (hiC i (hMc hδ i))]
      congr 1; funext x; ring
    simp_rw [e1, e3, e2, Finset.sum_sub_distrib]
    linear_combination hWε - hWδ
  -- real parts
  have hDu : ∀ x (i : Fin d), fderiv ℝ u x (ev i) =
      (fderiv ℝ (mollify ε s) x (ev i) - fderiv ℝ (mollify δ s) x (ev i)).re := by
    intro x i
    have hdε := ((contDiff_mollify hε hs (n := 1)).differentiable one_ne_zero) x
    have hdδ := ((contDiff_mollify hδ hs (n := 1)).differentiable one_ne_zero) x
    rw [hu_def, fderiv_re_apply ((hw1.differentiable one_ne_zero) x), hw_def,
      fderiv_fun_sub hdε hdδ]
    rfl
  set Gr : Rd → ℝ := fun x ↦ (mollify ε G x - mollify δ G x).re with hGr_def
  set Hr : Fin d → Rd → ℝ := fun i x ↦ (mollFlux ε a s H i x - mollFlux δ a s H i x).re
    with hHr_def
  have hGrc : Continuous Gr := Complex.continuous_re.comp ((hJG hε).sub (hJG hδ))
  have hHrc : ∀ i, Continuous (Hr i) := fun i ↦
    Complex.continuous_re.comp ((hMc hε i).sub (hMc hδ i))
  have hDuc : ∀ i : Fin d, Continuous fun x ↦ fderiv ℝ u x (ev i) := fun i ↦
    (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hR : ∑ i, ∫ x, fderiv ℝ φ x (ev i) * (a i x * fderiv ℝ u x (ev i)) =
      (∫ x, φ x * Gr x) + ∑ i, ∫ x, fderiv ℝ φ x (ev i) * Hr i x := by
    have h := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.add_re] at h
    have r1 : ∀ i : Fin d, (∫ x, (fderiv ℝ φ x (ev i) : ℂ) * ((a i x : ℂ) *
        (fderiv ℝ (mollify ε s) x (ev i) - fderiv ℝ (mollify δ s) x (ev i)))).re =
        ∫ x, fderiv ℝ φ x (ev i) * (a i x * fderiv ℝ u x (ev i)) := by
      intro i
      have hre := integral_re (𝕜 := ℂ) (hiC i (hc2 i))
      simp only [RCLike.re_to_complex] at hre
      rw [← hre]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Complex.re_ofReal_mul, hDu]
    have r2 : (∫ x, (φ x : ℂ) * (mollify ε G x - mollify δ G x)).re = ∫ x, φ x * Gr x := by
      have hre := integral_re (𝕜 := ℂ)
        (integrable_ofReal_mul_of_hasCompactSupport hφ1.continuous hφc hc3)
      simp only [RCLike.re_to_complex] at hre
      rw [← hre]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Complex.re_ofReal_mul, Gr]
    have r3 : ∀ i : Fin d, (∫ x, (fderiv ℝ φ x (ev i) : ℂ) *
        (mollFlux ε a s H i x - mollFlux δ a s H i x)).re =
        ∫ x, fderiv ℝ φ x (ev i) * Hr i x := by
      intro i
      have hre := integral_re (𝕜 := ℂ) (hiC i (hc4 i))
      simp only [RCLike.re_to_complex] at hre
      rw [← hre]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Complex.re_ofReal_mul, Hr]
    simp only [r1, r2, r3] at h
    exact h
  -- the Caccioppoli weak form
  set Hv : Rd → Rd := fun x ↦ WithLp.toLp 2 (fun i ↦ Hr i x) with hHv_def
  have hHvc : Continuous Hv := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hHrc i)
  have hHv_apply : ∀ x i, Hv x i = Hr i x := fun x i ↦ rfl
  have hzero : ∀ x, x ∉ S → fderiv ℝ φ x = 0 := fun x hx ↦
    fderiv_eq_zero_of_notMem_tsupport fun h ↦ hx (hφS h)
  have hφ0 : ∀ x, x ∉ S → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφS h)
  have p1 : ∀ x, ⟪diagA a x (gradient u x), gradient φ x⟫ =
      ∑ i, fderiv ℝ φ x (ev i) * (a i x * fderiv ℝ u x (ev i)) := by
    intro x
    rw [inner_diagA]
    simp only [gradient_apply_ev]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have p2 : ∀ x, ⟪Hv x, gradient φ x⟫ = ∑ i, fderiv ℝ φ x (ev i) * Hr i x := by
    intro x
    rw [inner_eq_sum]
    simp only [gradient_apply_ev, hHv_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcDu : ∀ i : Fin d, Continuous fun x ↦ a i x * fderiv ℝ u x (ev i) := fun i ↦
    (ha i).continuous.mul (hDuc i)
  have hweak : ∫ x in S, ⟪diagA a x (gradient u x), gradient (fun y ↦ η y ^ 2 * u y) x⟫ =
      (∫ x in S, Gr x * (η x ^ 2 * u x)) +
        ∫ x in S, ⟪Hv x, gradient (fun y ↦ η y ^ 2 * u y) x⟫ := by
    change ∫ x in S, ⟪diagA a x (gradient u x), gradient φ x⟫ =
      (∫ x in S, Gr x * φ x) + ∫ x in S, ⟪Hv x, gradient φ x⟫
    simp only [p1, p2]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero x hx],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hφ0 x hx],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero x hx],
      integral_finsetSum _ fun i _ ↦ hiR i (hcDu i), integral_finsetSum _ fun i _ ↦ hiR i (hHrc i),
      hR]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hmain := caccioppoli_of_contDiff hS hl hA hM (continuous_diagA fun i ↦ (ha i).continuous)
    (fun x hx ξ ↦ diagA_elliptic (ha_ell x hx) ξ) (fun x hx ↦ norm_diagA_le hA (ha_bd x hx))
    hη1 hu1 hGrc hHvc hη hDη hweak
  have hn : ∀ x, ‖Hv x‖ ^ 2 = ∑ i, Hr i x ^ 2 := fun x ↦ by
    rw [norm_sq_eq_sum]
  simp only [hn] at hmain
  exact hmain

/-- The Cauchy step: along any filter on `(ε, δ)` along which the right-hand side of
`caccioppoli_mollify_diff` tends to `0` and eventually `ε, δ` are small enough for the
locality hypotheses, the weighted gradient energy of `Re(J_ε s - J_δ s)` tends to `0`. -/
theorem tendsto_caccioppoli_mollify_diff {V : Set Rd} {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {s G : Rd → ℂ} {H : Fin d → Rd → ℂ}
    (hsol : IsVeryWeakSol V a s G H) (hs : LocallyIntegrable s volume)
    (hG : LocallyIntegrable G volume) (hH : ∀ i, LocallyIntegrable (H i) volume)
    (has : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * s y) volume)
    (hdas : ∀ i, LocallyIntegrable (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) volume)
    {η : Rd → ℝ} (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    {l A M : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (ha_ell : ∀ x ∈ tsupport η, ∀ i, l ≤ a i x) (ha_bd : ∀ x ∈ tsupport η, ∀ i, |a i x| ≤ A)
    (hη : ∀ x ∈ tsupport η, |η x| ≤ 1) (hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ M)
    {F : Filter (ℝ × ℝ)}
    (hloc : ∀ᶠ p in F, 0 < p.1 ∧ 0 < p.2 ∧ (∀ x ∈ tsupport η, closedBall x p.1 ⊆ V) ∧
      ∀ x ∈ tsupport η, closedBall x p.2 ⊆ V)
    (hrhs : Tendsto (fun p : ℝ × ℝ ↦ ∫ x in tsupport η,
        ((mollify p.1 s x - mollify p.2 s x).re ^ 2 +
          (mollify p.1 G x - mollify p.2 G x).re ^ 2 +
          ∑ i, (mollFlux p.1 a s H i x - mollFlux p.2 a s H i x).re ^ 2)) F (𝓝 0)) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ x in tsupport η, η x ^ 2 *
        ‖gradient (fun y ↦ (mollify p.1 s y - mollify p.2 s y).re) x‖ ^ 2) F (𝓝 0) := by
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ (2 * caccConst l A M / l) * ∫ x in tsupport η,
      ((mollify p.1 s x - mollify p.2 s x).re ^ 2 +
        (mollify p.1 G x - mollify p.2 G x).re ^ 2 +
        ∑ i, (mollFlux p.1 a s H i x - mollFlux p.2 a s H i x).re ^ 2)) F (𝓝 0) := by
    simpa using hrhs.const_mul (2 * caccConst l A M / l)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun p ↦ setIntegral_nonneg (isClosed_tsupport η).measurableSet
      fun x _ ↦ by positivity) ?_
  filter_upwards [hloc] with p ⟨h1, h2, h3, h4⟩
  exact caccioppoli_mollify_diff ha hsol hs hG hH has hdas hη1 hηc hl hA hM ha_ell ha_bd hη hDη
    h1 h2 h3 h4

/-- If `F ε → f` in `L²` as `ε → 0⁺`, then `∫_S (Re(F ε - F δ))² → 0` as `(ε, δ) → (0⁺, 0⁺)`. -/
theorem tendsto_setIntegral_re_sq_sub (S : Set Rd) {F : ℝ → Rd → ℂ} {f : Rd → ℂ}
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (fun x ↦ F ε x - f x) 2 volume)
    (hlim : Tendsto (fun ε ↦ ∫ x, ‖F ε x - f x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ x in S, (F p.1 x - F p.2 x).re ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  have hlim2 : Tendsto (fun p : ℝ × ℝ ↦ 2 * (∫ x, ‖F p.1 x - f x‖ ^ 2) +
      2 * ∫ x, ‖F p.2 x - f x‖ ^ 2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    simpa using ((hlim.comp tendsto_fst).const_mul 2).add ((hlim.comp tendsto_snd).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Eventually.of_forall fun p ↦ setIntegral_nonneg_of_ae_restrict
      (Eventually.of_forall fun _ ↦ sq_nonneg _)) ?_
  filter_upwards [hF.prod_mk hF] with p ⟨h1, h2⟩
  have hd : MemLp (fun x ↦ F p.1 x - F p.2 x) 2 volume := by
    convert h1.sub h2 using 1
    funext x
    simp
  have hI1 := h1.norm.integrable_sq
  have hI2 := h2.norm.integrable_sq
  have hId := hd.norm.integrable_sq
  calc ∫ x in S, (F p.1 x - F p.2 x).re ^ 2 ≤ ∫ x in S, ‖F p.1 x - F p.2 x‖ ^ 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hId.integrableOn
          (Eventually.of_forall fun x ↦ by
            have h := Complex.abs_re_le_norm (F p.1 x - F p.2 x)
            nlinarith [abs_nonneg (F p.1 x - F p.2 x).re, sq_abs (F p.1 x - F p.2 x).re])
    _ ≤ ∫ x, ‖F p.1 x - F p.2 x‖ ^ 2 :=
        setIntegral_le_integral hId (Eventually.of_forall fun _ ↦ sq_nonneg _)
    _ ≤ ∫ x, (2 * ‖F p.1 x - f x‖ ^ 2 + 2 * ‖F p.2 x - f x‖ ^ 2) :=
        integral_mono hId ((hI1.const_mul 2).add (hI2.const_mul 2)) fun x ↦ by
          have h := norm_sub_sq_le (F p.1 x - f x) (F p.2 x - f x)
          rwa [sub_sub_sub_cancel_right] at h
    _ = 2 * (∫ x, ‖F p.1 x - f x‖ ^ 2) + 2 * ∫ x, ‖F p.2 x - f x‖ ^ 2 := by
        rw [integral_add (hI1.const_mul 2) (hI2.const_mul 2), integral_const_mul,
          integral_const_mul]

lemma memLp_ofReal_mul_of_bound {b : Rd → ℝ} (hb : Continuous b) {B : ℝ} (hB : ∀ x, |b x| ≤ B)
    {s : Rd → ℂ} (hs : MemLp s 2 volume) : MemLp (fun y ↦ (b y : ℂ) * s y) 2 volume :=
  hs.of_le_mul (c := B) ((Complex.continuous_ofReal.comp hb).aestronglyMeasurable.mul
    hs.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))

lemma abs_fderiv_apply_ev_le {a : Rd → ℝ} {K : NNReal} (hK : ∀ x, ‖fderiv ℝ a x‖₊ ≤ K)
    (i : Fin d) (x : Rd) : |fderiv ℝ a x (ev i)| ≤ K := by
  have h := (fderiv ℝ a x).le_opNorm (ev i)
  have hev : ‖(ev i : Rd)‖ = 1 := by simp [ev]
  rw [hev, mul_one] at h
  rw [← Real.norm_eq_abs]
  exact h.trans (by exact_mod_cast hK x)

lemma memLp_mollFlux {ε : ℝ} (hε : 0 < ε) {a : Fin d → Rd → ℝ} {K : NNReal}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K)
    {s : Rd → ℂ} {H : Fin d → Rd → ℂ} (hs : MemLp s 2 volume) (hH : ∀ i, MemLp (H i) 2 volume)
    (i : Fin d) : MemLp (mollFlux ε a s H i) 2 volume := by
  have hLip : LipschitzWith K (a i) :=
    lipschitzWith_of_nnNorm_fderiv_le ((ha i).differentiable one_ne_zero) (hK i)
  have hDa : Continuous fun x ↦ fderiv ℝ (a i) x (ev i) :=
    ((ha i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb := memLp_ofReal_mul_of_bound hDa (abs_fderiv_apply_ev_le (hK i) i) hs
  exact (((friedrichsComm_L2_bound hε hLip (ev i) hs).1.add
    (memLp_mollify_and_integral_sq_le hε (hH i)).1).add
    (memLp_mollify_and_integral_sq_le hε hb).1)

/-- **`∇ J_ε s` is Cauchy in `L²_loc`** (real part): for a very weak solution `s ∈ L²` with
`G, Hᵢ ∈ L²`, globally bounded `C¹` coefficients with bounded derivatives, elliptic on the
support `S` of a cutoff `η` with `S ⊆ V` (open), the weighted gradient energy of
`Re(J_ε s - J_δ s)` on `S` tends to `0` as `(ε, δ) → (0⁺, 0⁺)`. -/
theorem tendsto_gradient_mollify_cauchy {V : Set Rd} (hV : IsOpen V) {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {A : ℝ} {K : NNReal} (hA : 0 ≤ A) (hAg : ∀ i x, |a i x| ≤ A)
    (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K) {s G : Rd → ℂ} {H : Fin d → Rd → ℂ}
    (hsol : IsVeryWeakSol V a s G H) (hs : MemLp s 2 volume) (hG : MemLp G 2 volume)
    (hH : ∀ i, MemLp (H i) 2 volume)
    {η : Rd → ℝ} (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηV : tsupport η ⊆ V)
    {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (ha_ell : ∀ x ∈ tsupport η, ∀ i, l ≤ a i x)
    (hη : ∀ x ∈ tsupport η, |η x| ≤ 1) (hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ M) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ x in tsupport η, η x ^ 2 *
        ‖gradient (fun y ↦ (mollify p.1 s y - mollify p.2 s y).re) x‖ ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  set S := tsupport η
  have hS : IsCompact S := hηc
  have hsl := hs.locallyIntegrable (by norm_num)
  have hDa : ∀ i, Continuous fun x ↦ fderiv ℝ (a i) x (ev i) := fun i ↦
    ((ha i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have has : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * s y) volume := fun i ↦
    (memLp_ofReal_mul_of_bound (ha i).continuous (hAg i) hs).locallyIntegrable (by norm_num)
  have hdas : ∀ i, LocallyIntegrable (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) volume :=
    fun i ↦ (memLp_ofReal_mul_of_bound (hDa i) (abs_fderiv_apply_ev_le (hK i) i)
      hs).locallyIntegrable (by norm_num)
  have hHl : ∀ i, LocallyIntegrable (H i) volume := fun i ↦ (hH i).locallyIntegrable (by norm_num)
  have hGl := hG.locallyIntegrable (by norm_num)
  obtain ⟨r, hr, hrV⟩ := hS.exists_cthickening_subset_open hV hηV
  have hgt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < r :=
    hgt.and (nhdsWithin_le_nhds (Iio_mem_nhds hr))
  have hball : ∀ ε, ε < r → ∀ x ∈ S, closedBall x ε ⊆ V := fun ε hεr x hx ↦
    (closedBall_subset_cthickening hx ε).trans ((cthickening_mono hεr.le _).trans hrV)
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, (0 < p.1 ∧ p.1 < r) ∧ (0 < p.2 ∧ p.2 < r) :=
    hev.prod_mk hev
  have hloc : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, 0 < p.1 ∧ 0 < p.2 ∧
      (∀ x ∈ S, closedBall x p.1 ⊆ V) ∧ ∀ x ∈ S, closedBall x p.2 ⊆ V :=
    hpos.mono fun p ⟨⟨h1, h1r⟩, ⟨h2, h2r⟩⟩ ↦ ⟨h1, h2, hball _ h1r, hball _ h2r⟩
  have hJ : ∀ {f : Rd → ℂ}, MemLp f 2 volume →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (fun x ↦ mollify ε f x - f x) 2 volume := fun hf ↦
    hgt.mono fun ε hε ↦ (memLp_mollify_and_integral_sq_le hε hf).1.sub hf
  have t1 := tendsto_setIntegral_re_sq_sub S (F := fun ε ↦ mollify ε s) (hJ hs)
    (tendsto_integral_norm_sq_mollify_sub hs)
  have t2 := tendsto_setIntegral_re_sq_sub S (F := fun ε ↦ mollify ε G) (hJ hG)
    (tendsto_integral_norm_sq_mollify_sub hG)
  have t3 : ∀ i, Tendsto (fun p : ℝ × ℝ ↦
      ∫ x in S, (mollFlux p.1 a s H i x - mollFlux p.2 a s H i x).re ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := fun i ↦
    tendsto_setIntegral_re_sq_sub S (F := fun ε ↦ mollFlux ε a s H i)
      (hgt.mono fun ε hε ↦ (memLp_mollFlux hε ha hK hs hH i).sub (hH i))
      (tendsto_mollFlux ha hAg hK hs hH i)
  have hsum : Tendsto (fun p : ℝ × ℝ ↦
      (∫ x in S, (mollify p.1 s x - mollify p.2 s x).re ^ 2) +
        (∫ x in S, (mollify p.1 G x - mollify p.2 G x).re ^ 2) +
        ∑ i, ∫ x in S, (mollFlux p.1 a s H i x - mollFlux p.2 a s H i x).re ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    simpa using (t1.add t2).add (tendsto_finsetSum Finset.univ fun i _ ↦ t3 i)
  refine tendsto_caccioppoli_mollify_diff ha hsol hsl hGl hHl has hdas hη1 hηc hl hA hM
    ha_ell (fun x _ i ↦ hAg i x) hη hDη hloc (hsum.congr' ?_)
  filter_upwards [hpos] with p hp
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := hp
  have hc : ∀ {g : Rd → ℂ}, Continuous g → IntegrableOn (fun x ↦ (g x).re ^ 2) S volume :=
    fun hg ↦ ((Complex.continuous_re.comp hg).pow 2).continuousOn.integrableOn_compact hS
  have c1 : IntegrableOn (fun x ↦ (mollify p.1 s x - mollify p.2 s x).re ^ 2) S volume :=
    hc ((contDiff_mollify h1 hsl (n := 0)).continuous.sub
      (contDiff_mollify h2 hsl (n := 0)).continuous)
  have c2 : IntegrableOn (fun x ↦ (mollify p.1 G x - mollify p.2 G x).re ^ 2) S volume :=
    hc ((contDiff_mollify h1 hGl (n := 0)).continuous.sub
      (contDiff_mollify h2 hGl (n := 0)).continuous)
  have c3 : ∀ i, IntegrableOn
      (fun x ↦ (mollFlux p.1 a s H i x - mollFlux p.2 a s H i x).re ^ 2) S volume := fun i ↦
    hc (((contDiff_mollFlux h1 ha hsl hHl has hdas) i).continuous.sub
      ((contDiff_mollFlux h2 ha hsl hHl has hdas) i).continuous)
  have c12 : IntegrableOn (fun x ↦ (mollify p.1 s x - mollify p.2 s x).re ^ 2 +
      (mollify p.1 G x - mollify p.2 G x).re ^ 2) S volume := c1.add c2
  have c3' : IntegrableOn (fun x ↦ ∑ i, (mollFlux p.1 a s H i x - mollFlux p.2 a s H i x).re ^ 2)
      S volume := integrable_finsetSum _ fun i _ ↦ c3 i
  rw [integral_add c12 c3', integral_add c1 c2, integral_finsetSum _ fun i _ ↦ c3 i]

lemma mollify_const_mul (ε : ℝ) (c : ℂ) (f : Rd → ℂ) (z : Rd) :
    mollify ε (fun y ↦ c * f y) z = c * mollify ε f z := by
  rw [mollify_apply, mollify_apply, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

lemma friedrichsComm_const_mul (ε : ℝ) (a : Rd → ℝ) (e : Rd) (c : ℂ) (s : Rd → ℂ) (x : Rd) :
    friedrichsComm ε a e (fun y ↦ c * s y) x = c * friedrichsComm ε a e s x := by
  unfold friedrichsComm
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

lemma mollFlux_const_mul (ε : ℝ) (a : Fin d → Rd → ℝ) (c : ℂ) (s : Rd → ℂ) (H : Fin d → Rd → ℂ)
    (i : Fin d) (z : Rd) :
    mollFlux ε a (fun y ↦ c * s y) (fun j y ↦ c * H j y) i z = c * mollFlux ε a s H i z := by
  have h : (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * (c * s y)) =
      fun y ↦ c * ((fderiv ℝ (a i) y (ev i) : ℂ) * s y) := funext fun _ ↦ by ring
  simp only [mollFlux, friedrichsComm_const_mul, mollify_const_mul, h]
  ring

lemma isVeryWeakSol_const_mul {V : Set Rd} {a : Fin d → Rd → ℝ} {s G : Rd → ℂ}
    {H : Fin d → Rd → ℂ} (hsol : IsVeryWeakSol V a s G H) (c : ℂ) :
    IsVeryWeakSol V a (fun y ↦ c * s y) (fun y ↦ c * G y) (fun j y ↦ c * H j y) := by
  intro φ hφ hφc hφV
  simp_rw [mul_assoc, integral_const_mul]
  rw [hsol φ hφ hφc hφV, ← Finset.mul_sum]
  ring

/-- **Imaginary part** of `tendsto_gradient_mollify_cauchy`, by applying it to `-i s`. -/
theorem tendsto_gradient_mollify_cauchy_im {V : Set Rd} (hV : IsOpen V) {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {A : ℝ} {K : NNReal} (hA : 0 ≤ A) (hAg : ∀ i x, |a i x| ≤ A)
    (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K) {s G : Rd → ℂ} {H : Fin d → Rd → ℂ}
    (hsol : IsVeryWeakSol V a s G H) (hs : MemLp s 2 volume) (hG : MemLp G 2 volume)
    (hH : ∀ i, MemLp (H i) 2 volume)
    {η : Rd → ℝ} (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηV : tsupport η ⊆ V)
    {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (ha_ell : ∀ x ∈ tsupport η, ∀ i, l ≤ a i x)
    (hη : ∀ x ∈ tsupport η, |η x| ≤ 1) (hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ M) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ x in tsupport η, η x ^ 2 *
        ‖gradient (fun y ↦ (mollify p.1 s y - mollify p.2 s y).im) x‖ ^ 2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_gradient_mollify_cauchy hV ha hA hAg hK
    (isVeryWeakSol_const_mul hsol (-Complex.I)) (hs.const_mul _) (hG.const_mul _)
    (fun i ↦ (hH i).const_mul _) hη1 hηc hηV hl hM ha_ell hη hDη
  have hfun : ∀ p : ℝ × ℝ, (fun y ↦ (mollify p.1 (fun y ↦ -Complex.I * s y) y -
      mollify p.2 (fun y ↦ -Complex.I * s y) y).re) =
      fun y ↦ (mollify p.1 s y - mollify p.2 s y).im := fun p ↦ funext fun y ↦ by
    rw [mollify_const_mul, mollify_const_mul, ← mul_sub]
    simp
  simpa only [hfun] using h

lemma integral_norm_sq_eq_toReal_sq {μ : Measure Rd} {f : Rd → ℂ} (hf : MemLp f 2 μ) :
    ∫ z, ‖f z‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have hnn : 0 ≤ ∫ z, ‖f z‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
    ← Real.rpow_mul hnn]
  norm_num

/-- `L²` completeness in integral form: a sequence that is Cauchy for `∫ ‖f m - f n‖²` has an
`L²` limit. -/
theorem exists_tendsto_integral_sq_of_cauchy {μ : Measure Rd} {f : ℕ → Rd → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hc : Tendsto (fun p : ℕ × ℕ ↦ ∫ x, ‖f p.1 x - f p.2 x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ g : Rd → ℂ, MemLp g 2 μ ∧ Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  set F : ℕ → Lp ℂ 2 μ := fun n ↦ (hf n).toLp (f n)
  have hdist : ∀ m n, dist (F m) (F n) = Real.sqrt (∫ x, ‖f m x - f n x‖ ^ 2 ∂μ) := by
    intro m n
    have h := integral_norm_sq_eq_toReal_sq ((hf m).sub (hf n))
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    rw [show (∫ x, ‖f m x - f n x‖ ^ 2 ∂μ) = ∫ z, ‖(f m - f n) z‖ ^ 2 ∂μ from rfl, h,
      Real.sqrt_sq ENNReal.toReal_nonneg]
  have hF : CauchySeq F := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [hdist]
    have := (Real.continuous_sqrt.tendsto 0).comp hc
    rwa [Real.sqrt_zero] at this
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hF
  refine ⟨G, Lp.memLp G, ?_⟩
  have hG' := (tendsto_iff_norm_sub_tendsto_zero.mp hG).pow 2
  rw [zero_pow two_ne_zero] at hG'
  refine hG'.congr fun n ↦ ?_
  have hmem : MemLp (fun x ↦ f n x - G x) 2 μ := (hf n).sub (Lp.memLp G)
  rw [integral_norm_sq_eq_toReal_sq hmem, Lp.norm_def]
  congr 2
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (F n) G, (hf n).coeFn_toLp] with x h1 h2
  rw [h1, Pi.sub_apply, h2]

lemma fderiv_im_apply {w : Rd → ℂ} {x : Rd} (hw : DifferentiableAt ℝ w x) (e : Rd) :
    fderiv ℝ (fun y ↦ (w y).im) x e = (fderiv ℝ w x e).im := by
  have h : HasFDerivAt (fun y ↦ (w y).im) (Complex.imCLM.comp (fderiv ℝ w x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hw.hasFDerivAt
  rw [h.fderiv]
  rfl

lemma sq_fderiv_apply_ev_le {u : Rd → ℝ} (x : Rd) (i : Fin d) :
    fderiv ℝ u x (ev i) ^ 2 ≤ ‖gradient u x‖ ^ 2 := by
  rw [norm_sq_eq_sum, ← gradient_apply_ev]
  exact Finset.single_le_sum (f := fun j ↦ gradient u x j ^ 2) (fun j _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

lemma continuous_gradient_of_contDiff {u : Rd → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (gradient u) :=
  (InnerProductSpace.toDual ℝ Rd).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

lemma memLp_restrict_of_continuous {K : Set Rd} (hK : IsCompact K) {h : Rd → ℂ}
    (hh : Continuous h) : MemLp h 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  exact MemLp.of_bound hh.aestronglyMeasurable C
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall hC))

/-- **The `L²` limit of `∂ᵢ J_ε s`.** Under the hypotheses of `tendsto_gradient_mollify_cauchy`, on
a compact `K` where `η = 1`, the derivatives `∂ᵢ J_{1/(n+1)} s` converge in `L²(K)`. -/
theorem exists_tendsto_fderiv_mollify {V : Set Rd} (hV : IsOpen V) {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {A : ℝ} {K : NNReal} (hA : 0 ≤ A) (hAg : ∀ i x, |a i x| ≤ A)
    (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K) {s G : Rd → ℂ} {H : Fin d → Rd → ℂ}
    (hsol : IsVeryWeakSol V a s G H) (hs : MemLp s 2 volume) (hG : MemLp G 2 volume)
    (hH : ∀ i, MemLp (H i) 2 volume)
    {η : Rd → ℝ} (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηV : tsupport η ⊆ V)
    {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (ha_ell : ∀ x ∈ tsupport η, ∀ i, l ≤ a i x)
    (hη : ∀ x ∈ tsupport η, |η x| ≤ 1) (hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ M)
    {C : Set Rd} (hC : IsCompact C) (hηC : ∀ x ∈ C, η x = 1) (i : Fin d) :
    ∃ g : Rd → ℂ, MemLp g 2 (volume.restrict C) ∧
      Tendsto (fun n : ℕ ↦ ∫ x in C,
        ‖fderiv ℝ (mollify (1 / ((n : ℝ) + 1)) s) x (ev i) - g x‖ ^ 2) atTop (𝓝 0) := by
  set S := tsupport η
  have hS : IsCompact S := hηc
  have hCS : C ⊆ S := fun x hx ↦ subset_tsupport η (by simp [hηC x hx])
  have hsl := hs.locallyIntegrable (by norm_num)
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hε_def
  have hεpos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ hεpos n⟩
  have hpair : Tendsto (fun p : ℕ × ℕ ↦ (ε p.1, ε p.2)) atTop (𝓝[>] 0 ×ˢ 𝓝[>] 0) := by
    rw [← prod_atTop_atTop_eq]
    exact hε.prodMap hε
  have hRe := (tendsto_gradient_mollify_cauchy hV ha hA hAg hK hsol hs hG hH hη1 hηc hηV hl hM
    ha_ell hη hDη).comp hpair
  have hIm := (tendsto_gradient_mollify_cauchy_im hV ha hA hAg hK hsol hs hG hH hη1 hηc hηV hl hM
    ha_ell hη hDη).comp hpair
  have hJ : ∀ n, ContDiff ℝ 1 (mollify (ε n) s) := fun n ↦ contDiff_mollify (hεpos n) hsl
  set f : ℕ → Rd → ℂ := fun n x ↦ fderiv ℝ (mollify (ε n) s) x (ev i) with hf_def
  have hfc : ∀ n, Continuous (f n) := fun n ↦
    ((hJ n).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hf : ∀ n, MemLp (f n) 2 (volume.restrict C) := fun n ↦
    memLp_restrict_of_continuous hC (hfc n)
  -- the energy bound for each pair
  have hint : ∀ {u : Rd → ℝ}, ContDiff ℝ 1 u →
      IntegrableOn (fun x ↦ η x ^ 2 * ‖gradient u x‖ ^ 2) S volume := fun hu ↦
    (((hη1.continuous.pow 2).mul ((continuous_gradient_of_contDiff hu).norm.pow 2))).continuousOn
      |>.integrableOn_compact hS
  have hbound : ∀ p : ℕ × ℕ, ∫ x in C, ‖f p.1 x - f p.2 x‖ ^ 2 ≤
      (∫ x in S, η x ^ 2 *
        ‖gradient (fun y ↦ (mollify (ε p.1) s y - mollify (ε p.2) s y).re) x‖ ^ 2) +
      ∫ x in S, η x ^ 2 *
        ‖gradient (fun y ↦ (mollify (ε p.1) s y - mollify (ε p.2) s y).im) x‖ ^ 2 := by
    intro p
    set w : Rd → ℂ := fun y ↦ mollify (ε p.1) s y - mollify (ε p.2) s y
    have hw : ContDiff ℝ 1 w := (hJ p.1).sub (hJ p.2)
    have hwd : ∀ x, DifferentiableAt ℝ w x := fun x ↦ (hw.differentiable one_ne_zero) x
    have hre : ContDiff ℝ 1 fun y ↦ (w y).re := Complex.reCLM.contDiff.comp hw
    have him : ContDiff ℝ 1 fun y ↦ (w y).im := Complex.imCLM.contDiff.comp hw
    have h1 := hint hre
    have h2 := hint him
    have hpt : ∀ x ∈ C, ‖f p.1 x - f p.2 x‖ ^ 2 ≤
        η x ^ 2 * ‖gradient (fun y ↦ (w y).re) x‖ ^ 2 +
          η x ^ 2 * ‖gradient (fun y ↦ (w y).im) x‖ ^ 2 := by
      intro x hx
      have hdw : f p.1 x - f p.2 x = fderiv ℝ w x (ev i) := by
        simp only [f, w]
        rw [fderiv_fun_sub ((hJ p.1).differentiable one_ne_zero x)
          ((hJ p.2).differentiable one_ne_zero x)]
        rfl
      rw [hdw, hηC x hx, one_pow, one_mul, one_mul, Complex.sq_norm, Complex.normSq_apply,
        ← fderiv_re_apply (hwd x), ← fderiv_im_apply (hwd x)]
      have r1 := sq_fderiv_apply_ev_le (u := fun y ↦ (w y).re) x i
      have r2 := sq_fderiv_apply_ev_le (u := fun y ↦ (w y).im) x i
      nlinarith
    have hfm : IntegrableOn (fun x ↦ ‖f p.1 x - f p.2 x‖ ^ 2) C volume :=
      (((hfc p.1).sub (hfc p.2)).norm.pow 2).continuousOn.integrableOn_compact hC
    calc ∫ x in C, ‖f p.1 x - f p.2 x‖ ^ 2
        ≤ ∫ x in C, (η x ^ 2 * ‖gradient (fun y ↦ (w y).re) x‖ ^ 2 +
            η x ^ 2 * ‖gradient (fun y ↦ (w y).im) x‖ ^ 2) :=
          setIntegral_mono_on hfm ((h1.mono_set hCS).add (h2.mono_set hCS)) hC.measurableSet hpt
      _ = (∫ x in C, η x ^ 2 * ‖gradient (fun y ↦ (w y).re) x‖ ^ 2) +
            ∫ x in C, η x ^ 2 * ‖gradient (fun y ↦ (w y).im) x‖ ^ 2 :=
          integral_add (h1.mono_set hCS) (h2.mono_set hCS)
      _ ≤ _ := add_le_add
          (setIntegral_mono_set h1 (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall hCS))
          (setIntegral_mono_set h2 (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall hCS))
  have hc : Tendsto (fun p : ℕ × ℕ ↦ ∫ x in C, ‖f p.1 x - f p.2 x‖ ^ 2) atTop (𝓝 0) := by
    have hsum := hRe.add hIm
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun p ↦ setIntegral_nonneg hC.measurableSet fun _ _ ↦ sq_nonneg _) hbound
  exact exists_tendsto_integral_sq_of_cauchy hf hc

/-- Pairing against a fixed `L²` function is continuous for `L²` convergence. -/
theorem tendsto_integral_mul_of_tendsto_L2 {μ : Measure Rd} {h : Rd → ℂ} (hh : MemLp h 2 μ)
    {F : ℕ → Rd → ℂ} {F₀ : Rd → ℂ} (hF : ∀ n, MemLp (F n) 2 μ) (hF₀ : MemLp F₀ 2 μ)
    (hlim : Tendsto (fun n ↦ ∫ x, ‖F n x - F₀ x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, h x * F n x ∂μ) atTop (𝓝 (∫ x, h x * F₀ x ∂μ)) := by
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim' : Tendsto (fun n ↦ (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
      (∫ x, ‖F n x - F₀ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
    simp only [Real.rpow_two]
    have := ((Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto.comp
      hlim).const_mul ((∫ x, ‖h x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)))
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hd : MemLp (fun x ↦ F n x - F₀ x) 2 μ := (hF n).sub hF₀
  have hi1 : Integrable (fun x ↦ h x * F n x) μ := hh.integrable_mul (hF n)
  have hi0 : Integrable (fun x ↦ h x * F₀ x) μ := hh.integrable_mul hF₀
  rw [← integral_sub hi1 hi0]
  calc ‖∫ x, (h x * F n x - h x * F₀ x) ∂μ‖ ≤ ∫ x, ‖h x‖ * ‖F n x - F₀ x‖ ∂μ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        congr 1
        funext x
        rw [← mul_sub, norm_mul]
    _ ≤ _ := integral_mul_norm_le_Lp_mul_Lq hpq (by rwa [h2]) (by rwa [h2])

/-- **The limit is the weak derivative.** If `∂ᵢ J_{1/(n+1)} s → g` in `L²(C)` and `s ∈ L²`, then
`∫ s ∂ᵢφ = -∫_C g φ` for every real `φ ∈ C¹_c` with `tsupport φ ⊆ C`. -/
theorem integral_mul_fderiv_eq_of_tendsto {s : Rd → ℂ} (hs : MemLp s 2 volume) {C : Set Rd}
    (hC : IsCompact C) {g : Rd → ℂ} (hg : MemLp g 2 (volume.restrict C)) (i : Fin d)
    (hlim : Tendsto (fun n : ℕ ↦ ∫ x in C,
        ‖fderiv ℝ (mollify (1 / ((n : ℝ) + 1)) s) x (ev i) - g x‖ ^ 2) atTop (𝓝 0))
    {φ : Rd → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφC : tsupport φ ⊆ C) :
    ∫ x, s x * (fderiv ℝ φ x (ev i) : ℂ) = -∫ x in C, g x * (φ x : ℂ) := by
  have hsl := hs.locallyIntegrable (by norm_num)
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ hεpos n⟩
  have hJ : ∀ n, ContDiff ℝ 1 (mollify (ε n) s) := fun n ↦ contDiff_mollify (hεpos n) hsl
  have hDφ : Continuous fun x ↦ fderiv ℝ φ x (ev i) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDφL : MemLp (fun x ↦ (fderiv ℝ φ x (ev i) : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hDφ).memLp_of_hasCompactSupport
      ((hasCompactSupport_fderiv_apply hφc (ev i)).comp_left Complex.ofReal_zero)
  -- left side: `∫ ∂ᵢφ · J_ε s → ∫ ∂ᵢφ · s`
  have hL := tendsto_integral_mul_of_tendsto_L2 hDφL
    (fun n ↦ (memLp_mollify_and_integral_sq_le (hεpos n) hs).1) hs
    ((tendsto_integral_norm_sq_mollify_sub hs).comp hε)
  -- right side: `∫_C φ · ∂ᵢ J_ε s → ∫_C φ · g`
  have hφL : MemLp (fun x ↦ (φ x : ℂ)) 2 (volume.restrict C) :=
    memLp_restrict_of_continuous hC (Complex.continuous_ofReal.comp hφ.continuous)
  have hR := tendsto_integral_mul_of_tendsto_L2 hφL
    (fun n ↦ memLp_restrict_of_continuous hC
      (((hJ n).continuous_fderiv one_ne_zero).clm_apply continuous_const)) hg hlim
  have hφ0 : ∀ x, x ∉ C → (φ x : ℂ) = 0 := fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφC h)]
  have heq : ∀ n, ∫ x in C, (φ x : ℂ) * fderiv ℝ (mollify (ε n) s) x (ev i) =
      -∫ x, (fderiv ℝ φ x (ev i) : ℂ) * mollify (ε n) s x := fun n ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hφ0 x hx]]
    exact integral_ofReal_mul_fderiv hφ hφc (hJ n) (ev i)
  have hR' : Tendsto (fun n ↦ -∫ x, (fderiv ℝ φ x (ev i) : ℂ) * mollify (ε n) s x) atTop
      (𝓝 (∫ x in C, (φ x : ℂ) * g x)) := by
    simpa only [heq] using hR
  have hlimit := tendsto_nhds_unique hR' hL.neg
  have e1 : ∫ x, s x * (fderiv ℝ φ x (ev i) : ℂ) = ∫ x, (fderiv ℝ φ x (ev i) : ℂ) * s x := by
    simp_rw [mul_comm (s _)]
  have e2 : ∫ x in C, g x * (φ x : ℂ) = ∫ x in C, (φ x : ℂ) * g x := by
    simp_rw [mul_comm (g _)]
  rw [e1, e2, hlimit, neg_neg]

/-- **Interior `H¹` regularity of very weak `L²` solutions (DKSU rung 2, piece (d)).** Let
`s ∈ L²(ℝᵈ)` solve `-Σᵢ ∂ᵢ(aᵢ ∂ᵢ s) = G - div H` very weakly in an open `V`, with `G, Hᵢ ∈ L²`
and `C¹` coefficients, globally bounded with bounded derivatives, `aᵢ ≥ l > 0` on the support of
a cutoff `η` with `tsupport η ⊆ V`. Then on every compact `C` where `η = 1`, `s` has a weak
gradient `g ∈ L²(C)`: `∫ s ∂ᵢφ = -∫_C gᵢ φ` for all real `φ ∈ C¹_c` with `tsupport φ ⊆ C`. -/
theorem exists_weak_gradient_L2 {V : Set Rd} (hV : IsOpen V) {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {A : ℝ} {K : NNReal} (hA : 0 ≤ A) (hAg : ∀ i x, |a i x| ≤ A)
    (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K) {s G : Rd → ℂ} {H : Fin d → Rd → ℂ}
    (hsol : IsVeryWeakSol V a s G H) (hs : MemLp s 2 volume) (hG : MemLp G 2 volume)
    (hH : ∀ i, MemLp (H i) 2 volume)
    {η : Rd → ℝ} (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηV : tsupport η ⊆ V)
    {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (ha_ell : ∀ x ∈ tsupport η, ∀ i, l ≤ a i x)
    (hη : ∀ x ∈ tsupport η, |η x| ≤ 1) (hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ M)
    {C : Set Rd} (hC : IsCompact C) (hηC : ∀ x ∈ C, η x = 1) :
    ∃ g : Fin d → Rd → ℂ, ∀ i, MemLp (g i) 2 (volume.restrict C) ∧
      ∀ φ : Rd → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ C →
        ∫ x, s x * (fderiv ℝ φ x (ev i) : ℂ) = -∫ x in C, g i x * (φ x : ℂ) := by
  choose g hg hlim using fun i ↦ exists_tendsto_fderiv_mollify hV ha hA hAg hK hsol hs hG hH hη1
    hηc hηV hl hM ha_ell hη hDη hC hηC i
  exact ⟨g, fun i ↦ ⟨hg i, fun φ hφ hφc hφC ↦
    integral_mul_fderiv_eq_of_tendsto hs hC (hg i) i (hlim i) hφ hφc hφC⟩⟩

end MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D
