/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FriedrichsCommutator3D

/-!
# Mollifying a very weak divergence-form equation on `ℝᵈ`

DKSU rung 2, piece (d), first half. Let `a i : ℝᵈ → ℝ` (`i : Fin d`) be `C¹` diagonal
coefficients and `L φ = Σᵢ ∂ᵢ(aᵢ ∂ᵢ φ)` (`divA`). A function `s ∈ L¹_loc` is a **very weak
solution** of `-L s = G - div H` on an open set `V` (`IsVeryWeakSol`) if
`∫ s · L φ = -∫ G φ - Σᵢ ∫ Hᵢ ∂ᵢ φ` for every real `C^∞` test `φ` with compact support in `V`
(for smooth `s` this is `∫ ⟪a ∇s, ∇φ⟫ = ∫ G φ + ∫ ⟪H, ∇φ⟫`, the form used by
`BoxMollifierCaccioppoli3D.caccioppoli_ineq`).

## Main result

* `divAC_mollify_eq`: the mollification `J_ε s` is a classical solution of
  `L (J_ε s) = -J_ε G + div H^ε` at every `x` with `closedBall x ε ⊆ V`, with the explicit flux
  `H^ε_i = T^i_ε s + J_ε Hᵢ + J_ε((∂ᵢ aᵢ) s)` (`mollFlux`), `T^i_ε` the Friedrichs commutator of
  `aᵢ` in direction `eᵢ`. By `FriedrichsCommutator3D.tendsto_friedrichsComm`,
  `T^i_ε s → -(∂ᵢ aᵢ) s`, so `H^ε_i → Hᵢ` in `L²`: the flux converges to the original one.

## Honest scope

Diagonal coefficients only (this covers the DKSU tensor `diag(e^{2μ}, 1, 1)`). Standard analysis,
not new mathematics.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D

open MeasureTheory Metric Real Set Topology Filter
open scoped Convolution
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D

variable {d : ℕ}

/-- `ℝᵈ` as Euclidean space. -/
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Standard basis vector `eᵢ` of `ℝᵈ`. -/
noncomputable abbrev ev (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1

/-- Diagonal divergence-form operator on real functions, `L φ = Σᵢ ∂ᵢ(aᵢ ∂ᵢ φ)`. -/
noncomputable def divA (a : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, fderiv ℝ (fun z ↦ a i z * fderiv ℝ φ z (ev i)) y (ev i)

/-- The same operator on complex functions, `L w = Σᵢ ∂ᵢ(aᵢ ∂ᵢ w)`. -/
noncomputable def divAC (a : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℂ) (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ i, fderiv ℝ (fun z ↦ (a i z : ℂ) * fderiv ℝ w z (ev i)) y (ev i)

/-- `s` is a very weak solution of `-L s = G - div H` on `V`. -/
def IsVeryWeakSol (V : Set (EuclideanSpace ℝ (Fin d))) (a : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (s G : EuclideanSpace ℝ (Fin d) → ℂ) (H : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ V →
      ∫ y, s y * (divA a φ y : ℂ) =
        -(∫ y, G y * (φ y : ℂ)) - ∑ i, ∫ y, H i y * (fderiv ℝ φ y (ev i) : ℂ)

/-- The mollified flux `H^ε_i = T^i_ε s + J_ε Hᵢ + J_ε((∂ᵢ aᵢ) s)`. -/
noncomputable def mollFlux (ε : ℝ) (a : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℂ) (H : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) (i : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) : ℂ :=
  friedrichsComm ε (a i) (ev i) s z + mollify ε (H i) z +
    mollify ε (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) z

/-! ### Derivatives under the convolution -/

/-- Derivative of a convolution with a real `C^∞_c` kernel, kernel form. -/
theorem fderiv_conv_kernel_apply {k : Rd → ℝ} (hk : HasCompactSupport k)
    (hk1 : ContDiff ℝ (⊤ : ℕ∞) k) {f : Rd → ℂ} (hf : LocallyIntegrable f volume) (x e : Rd) :
    fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x e =
      ∫ y : Rd, (fderiv ℝ k (x - y) e : ℂ) * f y := by
  rw [fderiv_conv_apply hk (hk1.of_le (by exact_mod_cast le_top)) hf, convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp [Complex.real_smul]

/-- Second derivative of a mollification of `f ∈ L¹_loc`:
`∂_{e'} ∂_e (J_ε f)(x) = ∫ ∂_{e'} ∂_e moll ε (x - y) f(y) dy`. -/
theorem fderiv_fderiv_mollify_apply {ε : ℝ} (hε : 0 < ε) {f : Rd → ℂ}
    (hf : LocallyIntegrable f volume) (x e e' : Rd) :
    fderiv ℝ (fun z ↦ fderiv ℝ (mollify ε f) z e) x e' =
      ∫ y : Rd, (fderiv ℝ (fun t ↦ fderiv ℝ (moll ε) t e) (x - y) e' : ℂ) * f y := by
  have hρc : HasCompactSupport (moll (d := d) ε) := hasCompactSupport_moll hε
  have hfun : (fun z ↦ fderiv ℝ (mollify ε f) z e) =
      (fun t ↦ fderiv ℝ (moll ε) t e) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
    unfold mollify
    exact fderiv_conv_eq hρc (contDiff_moll ε) hf e
  rw [hfun]
  exact fderiv_conv_kernel_apply (hasCompactSupport_fderiv_apply hρc e)
    (contDiff_fderiv_apply (contDiff_moll ε) e) hf x e'

lemma hasFDerivAt_comp_sub_left_real {k : Rd → ℝ} (hk : ContDiff ℝ 1 k) (x t : Rd) :
    HasFDerivAt (fun s ↦ k (x - s)) (-(fderiv ℝ k (x - t))) t := by
  have h := ((hk.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp t
    ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
  refine h.congr_fderiv ?_
  ext1 v
  simp

/-! ### The test function `y ↦ moll ε (x - y)` under `L` -/

/-- `L` applied to the test function `φₓ(y) = moll ε (x - y)`. -/
theorem divA_moll_sub {a : Fin d → Rd → ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i)) (ε : ℝ) (x y : Rd) :
    divA a (fun z ↦ moll ε (x - z)) y =
      ∑ i, (a i y * fderiv ℝ (fun t ↦ fderiv ℝ (moll ε) t (ev i)) (x - y) (ev i) -
        fderiv ℝ (a i) y (ev i) * fderiv ℝ (moll ε) (x - y) (ev i)) := by
  unfold divA
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm1 : ContDiff ℝ 1 (moll (d := d) ε) := (contDiff_moll ε).of_le (by exact_mod_cast le_top)
  have hD : ContDiff ℝ 1 fun t ↦ fderiv ℝ (moll (d := d) ε) t (ev i) :=
    (contDiff_fderiv_apply (contDiff_moll ε) (ev i)).of_le (by exact_mod_cast le_top)
  have h1 : ∀ z, fderiv ℝ (fun w ↦ moll ε (x - w)) z (ev i) = -fderiv ℝ (moll ε) (x - z) (ev i) :=
    fun z ↦ by rw [(hasFDerivAt_comp_sub_left_real hm1 x z).fderiv]; rfl
  simp_rw [h1]
  have hA : HasFDerivAt (a i) (fderiv ℝ (a i) y) y :=
    (((ha i).differentiable one_ne_zero) y).hasFDerivAt
  have hB : HasFDerivAt (fun z ↦ -fderiv ℝ (moll ε) (x - z) (ev i))
      (-(-(fderiv ℝ (fun t ↦ fderiv ℝ (moll ε) t (ev i)) (x - y)))) y :=
    (hasFDerivAt_comp_sub_left_real hD x y).neg
  rw [show (fun z ↦ a i z * -fderiv ℝ (moll ε) (x - z) (ev i)) =
      (a i) * (fun z ↦ -fderiv ℝ (moll ε) (x - z) (ev i)) from rfl, (hA.mul hB).fderiv]
  simp only [add_apply, smul_apply, neg_neg, smul_eq_mul]
  ring

lemma continuous_comp_sub {k : Rd → ℝ} (hk : Continuous k) (x : Rd) :
    Continuous fun y : Rd ↦ k (x - y) :=
  hk.comp (continuous_const.sub continuous_id)

lemma hasCompactSupport_comp_sub {k : Rd → ℝ} (hk : HasCompactSupport k) (x : Rd) :
    HasCompactSupport fun y : Rd ↦ k (x - y) :=
  hk.comp_homeomorph (Homeomorph.subLeft x)

/-- `∫ k(x - y) f(y) dy` against a real `C^∞_c` kernel is integrable for `f ∈ L¹_loc`. -/
lemma integrable_kernel_sub_mul {k : Rd → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    {f : Rd → ℂ} (hf : LocallyIntegrable f volume) (x : Rd) :
    Integrable (fun y : Rd ↦ (k (x - y) : ℂ) * f y) volume :=
  integrable_ofReal_mul (continuous_comp_sub hk x) (hasCompactSupport_comp_sub hkc x) hf

/-! ### The mollified equation -/

/-- **The mollified very weak equation.** If `s` is a very weak solution of `-L s = G - div H`
on `V` (`L = Σ ∂ᵢ(aᵢ ∂ᵢ ·)`, `aᵢ ∈ C¹`), then at every `x` with `closedBall x ε ⊆ V` the
mollification is a classical solution: `L (J_ε s)(x) = -J_ε G(x) + Σᵢ ∂ᵢ H^ε_i(x)`, with the
flux `H^ε_i = T^i_ε s + J_ε Hᵢ + J_ε((∂ᵢ aᵢ) s)` of `mollFlux`. -/
theorem divAC_mollify_eq {V : Set Rd} {a : Fin d → Rd → ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i))
    {s G : Rd → ℂ} {H : Fin d → Rd → ℂ} (hsol : IsVeryWeakSol V a s G H)
    (hs : LocallyIntegrable s volume) (hH : ∀ i, LocallyIntegrable (H i) volume)
    (has : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * s y) volume)
    (hdas : ∀ i, LocallyIntegrable (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) volume)
    {ε : ℝ} (hε : 0 < ε) {x : Rd} (hx : closedBall x ε ⊆ V) :
    divAC a (mollify ε s) x =
      -mollify ε G x + ∑ i, fderiv ℝ (mollFlux ε a s H i) x (ev i) := by
  have hρc : HasCompactSupport (moll (d := d) ε) := hasCompactSupport_moll hε
  have hJ : ∀ {f : Rd → ℂ}, LocallyIntegrable f volume → ContDiff ℝ 2 (mollify ε f) :=
    fun hf ↦ contDiff_mollify hε hf
  have hdJ : ∀ {f : Rd → ℂ}, LocallyIntegrable f volume → ∀ e : Rd,
      ContDiff ℝ 1 (fun z ↦ fderiv ℝ (mollify ε f) z e) := fun hf e ↦
    ((hJ hf).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have haC : ∀ i, ContDiff ℝ 1 (fun z ↦ (a i z : ℂ)) := fun i ↦
    Complex.ofRealCLM.contDiff.comp (ha i)
  have hTfun : ∀ i, friedrichsComm ε (a i) (ev i) s = fun z ↦
      (a i z : ℂ) * fderiv ℝ (mollify ε s) z (ev i) -
        fderiv ℝ (mollify ε fun y ↦ (a i y : ℂ) * s y) z (ev i) := fun i ↦
    funext fun z ↦ friedrichsComm_eq hε (ev i) hs (has i) z
  have hTd : ∀ i, DifferentiableAt ℝ (friedrichsComm ε (a i) (ev i) s) x := by
    intro i
    rw [hTfun i]
    exact ((((haC i).mul (hdJ hs (ev i))).sub (hdJ (has i) (ev i))).differentiable
      one_ne_zero) x
  have hdJd : ∀ {f : Rd → ℂ}, LocallyIntegrable f volume →
      DifferentiableAt ℝ (mollify ε f) x := fun hf ↦
    ((hJ hf).differentiable (by norm_num)) x
  -- left-hand side through the commutator
  have hL : divAC a (mollify ε s) x = ∑ i, (fderiv ℝ (friedrichsComm ε (a i) (ev i) s) x (ev i) +
      fderiv ℝ (fun z ↦ fderiv ℝ (mollify ε fun y ↦ (a i y : ℂ) * s y) z (ev i)) x (ev i)) := by
    unfold divAC
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun z ↦ (a i z : ℂ) * fderiv ℝ (mollify ε s) z (ev i)) =
        fun z ↦ friedrichsComm ε (a i) (ev i) s z +
          fderiv ℝ (mollify ε fun y ↦ (a i y : ℂ) * s y) z (ev i) := by
      rw [hTfun i]; funext z; ring
    rw [hfun, fderiv_fun_add (hTd i) (((hdJ (has i) (ev i)).differentiable one_ne_zero) x)]
    rfl
  -- right-hand side
  have hR : ∑ i, fderiv ℝ (mollFlux ε a s H i) x (ev i) =
      ∑ i, (fderiv ℝ (friedrichsComm ε (a i) (ev i) s) x (ev i) +
        fderiv ℝ (mollify ε (H i)) x (ev i) +
        fderiv ℝ (mollify ε fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) x (ev i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : mollFlux ε a s H i = fun z ↦
        (friedrichsComm ε (a i) (ev i) s z + mollify ε (H i) z) +
          mollify ε (fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) z := rfl
    rw [hfun, fderiv_fun_add ((hTd i).fun_add (hdJd (hH i))) (hdJd (hdas i)),
      fderiv_fun_add (hTd i) (hdJd (hH i))]
    rfl
  -- the very weak identity at the test function `φₓ(y) = moll ε (x - y)`
  have hφ := hsol (fun y ↦ moll ε (x - y))
    ((contDiff_moll ε).comp (contDiff_const.sub contDiff_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
      ((subset_tsupport _).trans (tsupport_moll_sub_subset hε x)))
    ((tsupport_moll_sub_subset hε x).trans hx)
  have hm1 : ContDiff ℝ 1 (moll (d := d) ε) := (contDiff_moll ε).of_le (by exact_mod_cast le_top)
  have h1 : ∀ (i : Fin d) z, fderiv ℝ (fun w ↦ moll ε (x - w)) z (ev i) =
      -fderiv ℝ (moll ε) (x - z) (ev i) :=
    fun i z ↦ by rw [(hasFDerivAt_comp_sub_left_real hm1 x z).fderiv]; rfl
  simp_rw [divA_moll_sub ha ε x, h1] at hφ
  -- kernels
  have hDc : ∀ i : Fin d, Continuous fun t : Rd ↦ fderiv ℝ (moll ε) t (ev i) := fun i ↦
    (contDiff_fderiv_apply (contDiff_moll ε) (ev i)).continuous
  have hDs : ∀ i : Fin d, HasCompactSupport fun t : Rd ↦ fderiv ℝ (moll ε) t (ev i) := fun i ↦
    hasCompactSupport_fderiv_apply hρc (ev i)
  have hD2c : ∀ i : Fin d, Continuous fun t : Rd ↦
      fderiv ℝ (fun t ↦ fderiv ℝ (moll ε) t (ev i)) t (ev i) := fun i ↦
    (contDiff_fderiv_apply (contDiff_fderiv_apply (contDiff_moll ε) (ev i)) (ev i)).continuous
  have hD2s : ∀ i : Fin d, HasCompactSupport fun t : Rd ↦
      fderiv ℝ (fun t ↦ fderiv ℝ (moll ε) t (ev i)) t (ev i) := fun i ↦
    hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hρc (ev i)) (ev i)
  -- rewrite the left side of the weak identity
  have hI1 : ∀ i : Fin d, Integrable (fun y : Rd ↦
      (fderiv ℝ (fun t ↦ fderiv ℝ (moll ε) t (ev i)) (x - y) (ev i) : ℂ) *
        ((a i y : ℂ) * s y)) volume := fun i ↦
    integrable_kernel_sub_mul (hD2c i) (hD2s i) (has i) x
  have hI2 : ∀ i : Fin d, Integrable (fun y : Rd ↦
      (fderiv ℝ (moll ε) (x - y) (ev i) : ℂ) * ((fderiv ℝ (a i) y (ev i) : ℂ) * s y)) volume :=
    fun i ↦ integrable_kernel_sub_mul (hDc i) (hDs i) (hdas i) x
  have hI3 : ∀ i : Fin d, Integrable (fun y : Rd ↦
      (fderiv ℝ (moll ε) (x - y) (ev i) : ℂ) * H i y) volume :=
    fun i ↦ integrable_kernel_sub_mul (hDc i) (hDs i) (hH i) x
  have hpt : ∀ y : Rd, s y * ((∑ i, (a i y *
      fderiv ℝ (fun t ↦ fderiv ℝ (moll ε) t (ev i)) (x - y) (ev i) -
        fderiv ℝ (a i) y (ev i) * fderiv ℝ (moll ε) (x - y) (ev i)) : ℝ) : ℂ) =
      (∑ i, (fderiv ℝ (fun t ↦ fderiv ℝ (moll ε) t (ev i)) (x - y) (ev i) : ℂ) *
        ((a i y : ℂ) * s y)) -
      ∑ i, (fderiv ℝ (moll ε) (x - y) (ev i) : ℂ) * ((fderiv ℝ (a i) y (ev i) : ℂ) * s y) := by
    intro y
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hpt] at hφ
  rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hI1 i)
      (integrable_finsetSum _ fun i _ ↦ hI2 i),
    integral_finsetSum _ fun i _ ↦ hI1 i, integral_finsetSum _ fun i _ ↦ hI2 i] at hφ
  have hpt3 : ∀ i : Fin d, (∫ y : Rd, H i y * ((-fderiv ℝ (moll ε) (x - y) (ev i) : ℝ) : ℂ)) =
      -fderiv ℝ (mollify ε (H i)) x (ev i) := by
    intro i
    rw [fderiv_mollify_apply hε (hH i), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    push_cast; ring
  have hG' : (∫ y : Rd, G y * (moll ε (x - y) : ℂ)) = mollify ε G x := by
    rw [mollify_apply]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [mul_comm]
  simp_rw [hpt3] at hφ
  rw [hG'] at hφ
  have hA1 : ∀ i : Fin d, (∫ y : Rd,
      (fderiv ℝ (fun t ↦ fderiv ℝ (moll ε) t (ev i)) (x - y) (ev i) : ℂ) *
        ((a i y : ℂ) * s y)) =
      fderiv ℝ (fun z ↦ fderiv ℝ (mollify ε fun y ↦ (a i y : ℂ) * s y) z (ev i)) x (ev i) :=
    fun i ↦ (fderiv_fderiv_mollify_apply hε (has i) x (ev i) (ev i)).symm
  have hA2 : ∀ i : Fin d, (∫ y : Rd,
      (fderiv ℝ (moll ε) (x - y) (ev i) : ℂ) * ((fderiv ℝ (a i) y (ev i) : ℂ) * s y)) =
      fderiv ℝ (mollify ε fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y) x (ev i) :=
    fun i ↦ (fderiv_mollify_apply hε (hdas i) x (ev i)).symm
  simp_rw [hA1, hA2] at hφ
  rw [hL, hR]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hφ ⊢
  linear_combination hφ

/-! ### Convergence of the mollified flux -/

/-- **The mollified flux converges to the original one:** for `s, Hᵢ ∈ L²` and `aᵢ ∈ C¹` bounded
with bounded derivative, `∫ ‖H^ε_i - Hᵢ‖² → 0` as `ε → 0⁺`. The Friedrichs limit
`T^i_ε s → -(∂ᵢ aᵢ) s` cancels `J_ε((∂ᵢ aᵢ) s) → (∂ᵢ aᵢ) s`. -/
theorem tendsto_mollFlux {a : Fin d → Rd → ℝ} {A : ℝ} {K : NNReal}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hA : ∀ i x, |a i x| ≤ A) (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K)
    {s : Rd → ℂ} {H : Fin d → Rd → ℂ} (hs : MemLp s 2 volume) (hH : ∀ i, MemLp (H i) 2 volume)
    (i : Fin d) :
    Tendsto (fun ε : ℝ ↦ ∫ x : Rd, ‖mollFlux ε a s H i x - H i x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  set b : Rd → ℂ := fun y ↦ (fderiv ℝ (a i) y (ev i) : ℂ) * s y
  have hDa : Continuous fun x ↦ fderiv ℝ (a i) x (ev i) :=
    ((ha i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb : MemLp b 2 volume := by
    refine hs.of_le_mul (c := K * ‖ev i‖)
      ((Complex.continuous_ofReal.comp hDa).aestronglyMeasurable.mul hs.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [b, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hK i x) (norm_nonneg _))) (norm_nonneg _)
  have h1 := tendsto_friedrichsComm (ha i) (hA i) (hK i) (ev i) hs
  have h2 := tendsto_integral_norm_sq_mollify_sub (hH i)
  have h3 := tendsto_integral_norm_sq_mollify_sub hb
  have hlim : Tendsto (fun ε : ℝ ↦
      3 * (∫ x : Rd,
        ‖friedrichsComm ε (a i) (ev i) s x + (fderiv ℝ (a i) x (ev i) : ℂ) * s x‖ ^ 2) +
      3 * (∫ x : Rd, ‖mollify ε (H i) x - H i x‖ ^ 2) +
      3 * (∫ x : Rd, ‖mollify ε b x - b x‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((h1.const_mul 3).add (h2.const_mul 3)).add (h3.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ε ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hLip : LipschitzWith K (a i) :=
    lipschitzWith_of_nnNorm_fderiv_le ((ha i).differentiable one_ne_zero) (hK i)
  have hT := (friedrichsComm_L2_bound hε hLip (ev i) hs).1
  have hJ1 : Integrable (fun x : Rd ↦ 3 *
      ‖friedrichsComm ε (a i) (ev i) s x + (fderiv ℝ (a i) x (ev i) : ℂ) * s x‖ ^ 2) volume :=
    (hT.add hb).norm.integrable_sq.const_mul 3
  have hJ2 : Integrable (fun x : Rd ↦ 3 * ‖mollify ε (H i) x - H i x‖ ^ 2) volume :=
    ((((memLp_mollify_and_integral_sq_le hε (hH i)).1).sub (hH i)).norm.integrable_sq).const_mul 3
  have hJ3 : Integrable (fun x : Rd ↦ 3 * ‖mollify ε b x - b x‖ ^ 2) volume :=
    ((((memLp_mollify_and_integral_sq_le hε hb).1).sub hb).norm.integrable_sq).const_mul 3
  have hJ12 : Integrable (fun x : Rd ↦ 3 *
      ‖friedrichsComm ε (a i) (ev i) s x + (fderiv ℝ (a i) x (ev i) : ℂ) * s x‖ ^ 2 +
      3 * ‖mollify ε (H i) x - H i x‖ ^ 2) volume := hJ1.add hJ2
  have hJ : Integrable (fun x : Rd ↦ 3 *
      ‖friedrichsComm ε (a i) (ev i) s x + (fderiv ℝ (a i) x (ev i) : ℂ) * s x‖ ^ 2 +
      3 * ‖mollify ε (H i) x - H i x‖ ^ 2 + 3 * ‖mollify ε b x - b x‖ ^ 2) volume :=
    hJ12.add hJ3
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hJ
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · have hsplit : mollFlux ε a s H i x - H i x =
        (friedrichsComm ε (a i) (ev i) s x + (fderiv ℝ (a i) x (ev i) : ℂ) * s x) +
          (mollify ε (H i) x - H i x) + (mollify ε b x - b x) := by
      simp only [mollFlux, b]; ring
    rw [hsplit]
    exact norm_add3_sq_le _ _ _
  · rw [integral_add hJ12 hJ3, integral_add hJ1 hJ2, integral_const_mul, integral_const_mul,
      integral_const_mul]

end MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D
