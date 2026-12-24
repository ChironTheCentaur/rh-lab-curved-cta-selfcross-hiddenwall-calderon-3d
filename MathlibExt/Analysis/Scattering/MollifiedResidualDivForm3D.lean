/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The mollified operator residual of a very weak solution tends to zero

DKSU rung 2, piece (c'). Let `s ∈ L²(ℝᵈ)` be a very weak solution of `L s = -G` on an open `V`
(`VeryWeakDivFormMollify3D.IsVeryWeakSol V a s G 0`, `L = Σᵢ ∂ᵢ(aᵢ ∂ᵢ ·)`, diagonal `C¹`
coefficients). Piece (d) (`CaccioppoliMollifyDiff3D.exists_weak_gradient_L2`) gives a weak
gradient `g ∈ L²(C)` on compacts `C ⊆ V`. With it:

* `fderiv_mollify_eq_of_weakGrad`: `∂ᵢ J_ε s = J_ε (1_C gᵢ)` at points `ε`-inside `C`.
* `divAC_mollify_add_eq`: at points `2ε`-inside `C`,
  `L (J_ε s) + J_ε G = Σᵢ ((∂ᵢ aᵢ) J_ε g̃ᵢ + T^i_ε g̃ᵢ)`, `g̃ᵢ = 1_C gᵢ`, `T^i_ε` the Friedrichs
  commutator of `aᵢ` in direction `eᵢ` (`FriedrichsCommutator3D.friedrichsComm`).
* `tendsto_setIntegral_residual_mollify`: on every compact `K` with `cthickening r K ⊆ C`,
  `∫_K ‖L (J_ε s) + J_ε G‖² → 0` as `ε → 0⁺`, because `T^i_ε g̃ᵢ → -(∂ᵢ aᵢ) g̃ᵢ` and
  `J_ε g̃ᵢ → g̃ᵢ` in `L²` (`tendsto_friedrichsComm`, `tendsto_integral_norm_sq_mollify_sub`).
  Capstone `tendsto_residual_mollify_of_veryWeak` combines it with piece (d).

So `J_ε s` are smooth quasimodes of `L` with `L²` residual `→ 0`: the input of the DKSU rung-1
quasimode bound (see `DKSUVeryWeakCTAIdentity3D`).

## Honest scope

Standard Friedrichs-lemma analysis, not new mathematics. Coefficients are global `C¹` functions
with global bounds; first-order data `H = 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D

open MeasureTheory Metric Real Set Topology Filter
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
open MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D
open MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D

variable {d : ℕ}

/-- `ℝᵈ` as Euclidean space. -/
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The weak-gradient property of `gᵢ` on `C` (the conclusion of `exists_weak_gradient_L2`). -/
def IsWeakDerivOn (s : EuclideanSpace ℝ (Fin d) → ℂ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) (gi : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ C →
    ∫ x, s x * (fderiv ℝ φ x (ev i) : ℂ) = -∫ x in C, gi x * (φ x : ℂ)

lemma fderiv_moll_sub_apply {ε : ℝ} (x y : Rd) (i : Fin d) :
    fderiv ℝ (fun w ↦ moll ε (x - w)) y (ev i) = -fderiv ℝ (moll ε) (x - y) (ev i) := by
  have hm1 : ContDiff ℝ 1 (moll (d := d) ε) := (contDiff_moll ε).of_le (by exact_mod_cast le_top)
  rw [(hasFDerivAt_comp_sub_left_real hm1 x y).fderiv]; rfl

lemma hasCompactSupport_moll_sub {ε : ℝ} (hε : 0 < ε) (x : Rd) :
    HasCompactSupport fun y : Rd ↦ moll ε (x - y) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
    ((subset_tsupport _).trans (tsupport_moll_sub_subset hε x))

lemma contDiff_moll_sub (ε : ℝ) (x : Rd) : ContDiff ℝ (⊤ : ℕ∞) fun y : Rd ↦ moll ε (x - y) :=
  (contDiff_moll ε).comp (contDiff_const.sub contDiff_id)

/-- `∫ k(x - y) (1_C g)(y) dy = ∫_C g(y) k(x - y) dy`. -/
lemma integral_indicator_mul {C : Set Rd} (hC : MeasurableSet C) (g : Rd → ℂ) (k : Rd → ℝ) :
    ∫ y, (k y : ℂ) * C.indicator g y = ∫ y in C, g y * (k y : ℂ) := by
  rw [← integral_indicator hC]
  congr 1; funext y
  by_cases hy : y ∈ C <;> simp [hy, mul_comm]

/-- **Derivative of a mollification through the weak gradient:** `∂ᵢ J_ε s = J_ε(1_C gᵢ)` at
every `z` with `closedBall z ε ⊆ C`. -/
theorem fderiv_mollify_eq_of_weakGrad {s : Rd → ℂ} (hs : LocallyIntegrable s volume)
    {C : Set Rd} (hCm : MeasurableSet C) {i : Fin d} {gi : Rd → ℂ} (hg : IsWeakDerivOn s C i gi)
    {ε : ℝ} (hε : 0 < ε) {z : Rd} (hz : closedBall z ε ⊆ C) :
    fderiv ℝ (mollify ε s) z (ev i) = mollify ε (C.indicator gi) z := by
  rw [fderiv_mollify_apply hε hs, mollify_apply, integral_indicator_mul hCm]
  have hφ := hg (fun y ↦ moll ε (z - y)) ((contDiff_moll_sub ε z).of_le (by exact_mod_cast le_top))
    (hasCompactSupport_moll_sub hε z) ((tsupport_moll_sub_subset hε z).trans hz)
  simp_rw [fderiv_moll_sub_apply] at hφ
  have h2 : (∫ y, s y * ((-fderiv ℝ (moll ε) (z - y) (ev i) : ℝ) : ℂ)) =
      -∫ y, (fderiv ℝ (moll ε) (z - y) (ev i) : ℂ) * s y := by
    rw [← integral_neg]; congr 1; funext y; push_cast; ring
  rw [h2] at hφ
  exact neg_injective hφ

/-- **The residual identity.** If `s` is a very weak solution of `L s = -G` on `V`, `gᵢ` is its
weak derivative on `C ⊆ V`, and `closedBall x (2ε) ⊆ C`, then
`L (J_ε s)(x) + J_ε G(x) = Σᵢ ((∂ᵢ aᵢ)(x) J_ε g̃ᵢ(x) + T^i_ε g̃ᵢ(x))` with `g̃ᵢ = 1_C gᵢ`. -/
theorem divAC_mollify_add_eq {V : Set Rd} {a : Fin d → Rd → ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i))
    {s G : Rd → ℂ} (hsol : IsVeryWeakSol V a s G 0) (hs : LocallyIntegrable s volume)
    {C : Set Rd} (hCm : MeasurableSet C) (hCV : C ⊆ V) {g : Fin d → Rd → ℂ}
    (hg : ∀ i, IsWeakDerivOn s C i (g i))
    (hgl : ∀ i, LocallyIntegrable (C.indicator (g i)) volume)
    (hagl : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * C.indicator (g i) y) volume)
    {ε : ℝ} (hε : 0 < ε) {x : Rd} (hx : closedBall x (2 * ε) ⊆ C) :
    divAC a (mollify ε s) x + mollify ε G x =
      ∑ i, ((fderiv ℝ (a i) x (ev i) : ℂ) * mollify ε (C.indicator (g i)) x +
        friedrichsComm ε (a i) (ev i) (C.indicator (g i)) x) := by
  set gt : Fin d → Rd → ℂ := fun i ↦ C.indicator (g i) with hgt
  have haC : ∀ i, ContDiff ℝ 1 (fun z ↦ (a i z : ℂ)) := fun i ↦
    Complex.ofRealCLM.contDiff.comp (ha i)
  have hJ : ∀ {f : Rd → ℂ}, LocallyIntegrable f volume → ContDiff ℝ 2 (mollify ε f) :=
    fun hf ↦ contDiff_mollify hε hf
  -- step 1: near `x`, `aᵢ ∂ᵢ J_ε s = aᵢ J_ε g̃ᵢ`
  have hloc : ∀ i, (fun z ↦ (a i z : ℂ) * fderiv ℝ (mollify ε s) z (ev i)) =ᶠ[𝓝 x]
      fun z ↦ (a i z : ℂ) * mollify ε (gt i) z := by
    intro i
    filter_upwards [ball_mem_nhds x hε] with z hz
    rw [fderiv_mollify_eq_of_weakGrad hs hCm (hg i) hε (fun y hy ↦ hx ?_)]
    rw [mem_closedBall] at hy ⊢
    rw [mem_ball] at hz
    linarith [dist_triangle y z x]
  have hstep : ∀ i, fderiv ℝ (fun z ↦ (a i z : ℂ) * fderiv ℝ (mollify ε s) z (ev i)) x (ev i) =
      (fderiv ℝ (a i) x (ev i) : ℂ) * mollify ε (gt i) x +
        friedrichsComm ε (a i) (ev i) (gt i) x +
        fderiv ℝ (mollify ε fun y ↦ (a i y : ℂ) * gt i y) x (ev i) := by
    intro i
    rw [(hloc i).fderiv_eq, fderiv_ofReal_mul_apply (ha i) ((hJ (hgl i)).of_le (by norm_num)),
      friedrichsComm_eq hε (ev i) (hgl i) (hagl i) x]
    ring
  -- step 2: `Σᵢ ∂ᵢ J_ε(aᵢ g̃ᵢ)(x) = -J_ε G(x)`, from the very weak equation at `ψ = moll ε (x - ·)`
  set ψ : Rd → ℝ := fun y ↦ moll ε (x - y) with hψdef
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_moll_sub ε x
  have hψc : HasCompactSupport ψ := hasCompactSupport_moll_sub hε x
  have hψx : tsupport ψ ⊆ closedBall x ε := tsupport_moll_sub_subset hε x
  have hεC : closedBall x ε ⊆ C :=
    (closedBall_subset_closedBall (by linarith)).trans hx
  set φ : Fin d → Rd → ℝ := fun i z ↦ a i z * fderiv ℝ ψ z (ev i) with hφdef
  have hDψ : ∀ i, ContDiff ℝ 1 fun z ↦ fderiv ℝ ψ z (ev i) := fun i ↦
    (contDiff_fderiv_apply hψ (ev i)).of_le (by exact_mod_cast le_top)
  have hφ1 : ∀ i, ContDiff ℝ 1 (φ i) := fun i ↦ (ha i).mul (hDψ i)
  have hφsupp : ∀ i, tsupport (φ i) ⊆ tsupport ψ := fun i ↦
    (tsupport_mul_subset_right).trans (tsupport_fderiv_apply_subset ℝ (ev i))
  have hφc : ∀ i, HasCompactSupport (φ i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact hψc ((subset_tsupport _).trans (hφsupp i))
  have hweak := hsol ψ hψ hψc ((hψx.trans hεC).trans hCV)
  simp only [Pi.zero_apply, zero_mul, integral_zero, Finset.sum_const_zero, sub_zero] at hweak
  have hdivA : ∀ y, (divA a ψ y : ℂ) = ∑ i, (fderiv ℝ (φ i) y (ev i) : ℂ) := fun y ↦ by
    simp [divA, φ]
  have hint : ∀ i, Integrable (fun y ↦ s y * (fderiv ℝ (φ i) y (ev i) : ℂ)) volume := fun i ↦ by
    have hc : Continuous fun y ↦ ((fderiv ℝ (φ i) y (ev i) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (((hφ1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hcs : HasCompactSupport fun y ↦ ((fderiv ℝ (φ i) y (ev i) : ℝ) : ℂ) :=
      (hasCompactSupport_fderiv_apply (hφc i) (ev i)).comp_left Complex.ofReal_zero
    simpa [smul_eq_mul] using hs.integrable_smul_right_of_hasCompactSupport hc hcs
  have hsum : ∫ y, s y * (divA a ψ y : ℂ) =
      ∑ i, -∫ y in C, g i y * (φ i y : ℂ) := by
    simp_rw [hdivA, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    exact Finset.sum_congr rfl fun i _ ↦ hg i (φ i) (hφ1 i) (hφc i)
      ((hφsupp i).trans (hψx.trans hεC))
  have hterm : ∀ i, fderiv ℝ (mollify ε fun y ↦ (a i y : ℂ) * gt i y) x (ev i) =
      -∫ y in C, g i y * (φ i y : ℂ) := by
    intro i
    rw [fderiv_mollify_apply hε (hagl i), ← integral_neg, ← integral_indicator hCm]
    congr 1; funext y
    by_cases hy : y ∈ C
    · simp only [hy, Set.indicator_of_mem, φ, hψdef, fderiv_moll_sub_apply]
      push_cast; ring
    · simp [hy]
  have hG : mollify ε G x = ∫ y, G y * (ψ y : ℂ) := by
    rw [mollify_apply]; congr 1; funext y; rw [mul_comm]
  have hfinal : ∑ i, fderiv ℝ (mollify ε fun y ↦ (a i y : ℂ) * gt i y) x (ev i) =
      -mollify ε G x := by
    simp_rw [hterm]; rw [← hsum, hweak, hG]
  unfold divAC
  simp_rw [hstep]
  rw [Finset.sum_add_distrib, hfinal]
  ring

/-! ### The residual tends to zero in `L²` -/

lemma norm_add_sq_le' (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_sub_sq_le u (-v); rwa [sub_neg_eq_add, norm_neg] at this

lemma norm_sum_sq_le (f : Fin d → ℂ) : ‖∑ i, f i‖ ^ 2 ≤ d * ∑ i, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i, f i‖ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun i ↦ ‖f i‖)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- One Friedrichs term: `∫ ‖(∂ᵢ aᵢ) J_ε g + T^i_ε g‖² → 0` for `g ∈ L²`. -/
theorem tendsto_integral_friedrichs_term {a : Rd → ℝ} {A : ℝ} {K : NNReal} (ha : ContDiff ℝ 1 a)
    (hA : ∀ x, |a x| ≤ A) (hK : ∀ x, ‖fderiv ℝ a x‖₊ ≤ K) (i : Fin d) {g : Rd → ℂ}
    (hg : MemLp g 2 volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x, ‖(fderiv ℝ a x (ev i) : ℂ) * mollify ε g x +
      friedrichsComm ε a (ev i) g x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hb : Continuous fun x ↦ fderiv ℝ a x (ev i) :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hbK : ∀ x, |fderiv ℝ a x (ev i)| ≤ K := abs_fderiv_apply_ev_le hK i
  have hbg : MemLp (fun x ↦ (fderiv ℝ a x (ev i) : ℂ) * g x) 2 volume :=
    memLp_ofReal_mul_of_bound hb hbK hg
  have h1 := tendsto_friedrichsComm ha hA hK (ev i) hg
  have h2 := tendsto_integral_norm_sq_mollify_sub hg
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * (K : ℝ) ^ 2 * (∫ x, ‖mollify ε g x - g x‖ ^ 2) +
      2 * ∫ x, ‖friedrichsComm ε a (ev i) g x + (fderiv ℝ a x (ev i) : ℂ) * g x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (h2.const_mul (2 * (K : ℝ) ^ 2)).add (h1.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ε ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hLip : LipschitzWith K a :=
    lipschitzWith_of_nnNorm_fderiv_le (ha.differentiable one_ne_zero) hK
  have hT := (friedrichsComm_L2_bound hε hLip (ev i) hg).1
  have hJ := (memLp_mollify_and_integral_sq_le hε hg).1
  have hI1 : Integrable (fun x ↦ ‖mollify ε g x - g x‖ ^ 2) volume := (hJ.sub hg).norm.integrable_sq
  have hI2 : Integrable (fun x ↦
      ‖friedrichsComm ε a (ev i) g x + (fderiv ℝ a x (ev i) : ℂ) * g x‖ ^ 2) volume :=
    (hT.add hbg).norm.integrable_sq
  have hI : Integrable (fun x ↦ 2 * (K : ℝ) ^ 2 * ‖mollify ε g x - g x‖ ^ 2 +
      2 * ‖friedrichsComm ε a (ev i) g x + (fderiv ℝ a x (ev i) : ℂ) * g x‖ ^ 2) volume :=
    (hI1.const_mul _).add (hI2.const_mul _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hI
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · have hsplit : (fderiv ℝ a x (ev i) : ℂ) * mollify ε g x + friedrichsComm ε a (ev i) g x =
        (fderiv ℝ a x (ev i) : ℂ) * (mollify ε g x - g x) +
          (friedrichsComm ε a (ev i) g x + (fderiv ℝ a x (ev i) : ℂ) * g x) := by ring
    rw [hsplit]
    refine (norm_add_sq_le' _ _).trans ?_
    simp only
    gcongr ?_ + _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← mul_assoc]
    have hb2 : |fderiv ℝ a x (ev i)| ^ 2 ≤ (K : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbK x) 2
    nlinarith [sq_nonneg ‖mollify ε g x - g x‖]
  · rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul, integral_const_mul]

/-- **Piece (c'): the mollified residual tends to zero.** For a very weak solution `s ∈ L²` of
`L s = -G` on `V` with weak gradient `g` on `C ⊆ V` (`1_C gᵢ ∈ L²`), coefficients `C¹`, bounded
with bounded derivatives, and `K` with `cthickening r K ⊆ C`:
`∫_K ‖L (J_ε s) + J_ε G‖² → 0` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_residual_mollify {V : Set Rd} {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {A : ℝ} {K : NNReal} (hAg : ∀ i x, |a i x| ≤ A)
    (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K)
    {s G : Rd → ℂ} (hsol : IsVeryWeakSol V a s G 0) (hs : MemLp s 2 volume)
    {C : Set Rd} (hCm : MeasurableSet C) (hCV : C ⊆ V) {g : Fin d → Rd → ℂ}
    (hg : ∀ i, IsWeakDerivOn s C i (g i)) (hgL : ∀ i, MemLp (C.indicator (g i)) 2 volume)
    {S : Set Rd} (hSm : MeasurableSet S) {r : ℝ} (hr : 0 < r) (hSC : cthickening r S ⊆ C) :
    Tendsto (fun ε : ℝ ↦ ∫ x in S, ‖divAC a (mollify ε s) x + mollify ε G x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  set gt : Fin d → Rd → ℂ := fun i ↦ C.indicator (g i)
  set u : ℝ → Fin d → Rd → ℂ := fun ε i x ↦
    (fderiv ℝ (a i) x (ev i) : ℂ) * mollify ε (gt i) x + friedrichsComm ε (a i) (ev i) (gt i) x
  have hlim : Tendsto (fun ε : ℝ ↦ (d : ℝ) * ∑ i, ∫ x, ‖u ε i x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦
      tendsto_integral_friedrichs_term (ha i) (hAg i) (hK i) i (hgL i)).const_mul (d : ℝ)
    simpa [u, gt] using this
  have hgl : ∀ i, LocallyIntegrable (gt i) volume := fun i ↦ (hgL i).locallyIntegrable (by norm_num)
  have hagl : ∀ i, LocallyIntegrable (fun y ↦ (a i y : ℂ) * gt i y) volume := fun i ↦
    (memLp_ofReal_mul_of_bound (ha i).continuous (hAg i) (hgL i)).locallyIntegrable (by norm_num)
  have hsl := hs.locallyIntegrable (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ε ↦ setIntegral_nonneg hSm fun _ _ ↦ sq_nonneg _) ?_
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2 * ε ≤ r := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < r / 2 by positivity))] with ε h1 h2
    exact ⟨h1, by simp only [mem_Iio] at h2; linarith⟩
  filter_upwards [hsmall] with ε ⟨hε, hεr⟩
  have hmem : ∀ i, MemLp (u ε i) 2 volume := fun i ↦ by
    have hb : Continuous fun x ↦ fderiv ℝ (a i) x (ev i) :=
      ((ha i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hLip : LipschitzWith K (a i) :=
      lipschitzWith_of_nnNorm_fderiv_le ((ha i).differentiable one_ne_zero) (hK i)
    exact (memLp_ofReal_mul_of_bound hb (abs_fderiv_apply_ev_le (hK i) i)
      (memLp_mollify_and_integral_sq_le hε (hgL i)).1).add
      (friedrichsComm_L2_bound hε hLip (ev i) (hgL i)).1
  have hsum : MemLp (fun x ↦ ∑ i, u ε i x) 2 volume := memLp_finsetSum _ fun i _ ↦ hmem i
  have heq : ∀ x ∈ S, ‖divAC a (mollify ε s) x + mollify ε G x‖ ^ 2 = ‖∑ i, u ε i x‖ ^ 2 :=
    fun x hx ↦ by
      rw [divAC_mollify_add_eq ha hsol hsl hCm hCV hg hgl hagl hε
        ((closedBall_subset_cthickening hx _).trans ((cthickening_mono hεr S).trans hSC))]
  calc ∫ x in S, ‖divAC a (mollify ε s) x + mollify ε G x‖ ^ 2
      = ∫ x in S, ‖∑ i, u ε i x‖ ^ 2 := setIntegral_congr_fun hSm heq
    _ ≤ ∫ x, ‖∑ i, u ε i x‖ ^ 2 :=
        setIntegral_le_integral hsum.norm.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    _ ≤ ∫ x, (d : ℝ) * ∑ i, ‖u ε i x‖ ^ 2 :=
        integral_mono hsum.norm.integrable_sq
          ((integrable_finsetSum _ fun i _ ↦ (hmem i).norm.integrable_sq).const_mul _)
          fun x ↦ norm_sum_sq_le _
    _ = (d : ℝ) * ∑ i, ∫ x, ‖u ε i x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hmem i).norm.integrable_sq]

/-- **Piece (c'), self-contained.** Hypotheses of piece (d) (`exists_weak_gradient_L2`) with
`H = 0`: a very weak solution `s ∈ L²` of `L s = -G` (`G ∈ L²`) on `V` has
`∫_S ‖L (J_ε s) + J_ε G‖² → 0` on every measurable `S` with `cthickening r S ⊆ C`, `C` compact
with `η = 1` on `C`. -/
theorem tendsto_residual_mollify_of_veryWeak {V : Set Rd} (hV : IsOpen V) {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {A : ℝ} {K : NNReal} (hA : 0 ≤ A) (hAg : ∀ i x, |a i x| ≤ A)
    (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K) {s G : Rd → ℂ}
    (hsol : IsVeryWeakSol V a s G 0) (hs : MemLp s 2 volume) (hG : MemLp G 2 volume)
    {η : Rd → ℝ} (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηV : tsupport η ⊆ V)
    {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (ha_ell : ∀ x ∈ tsupport η, ∀ i, l ≤ a i x)
    (hη : ∀ x ∈ tsupport η, |η x| ≤ 1) (hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ M)
    {C : Set Rd} (hC : IsCompact C) (hηC : ∀ x ∈ C, η x = 1)
    {S : Set Rd} (hSm : MeasurableSet S) {r : ℝ} (hr : 0 < r) (hSC : cthickening r S ⊆ C) :
    Tendsto (fun ε : ℝ ↦ ∫ x in S, ‖divAC a (mollify ε s) x + mollify ε G x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨g, hg⟩ := exists_weak_gradient_L2 hV ha hA hAg hK hsol hs hG
    (fun _ ↦ MemLp.zero) hη1 hηc hηV hl hM ha_ell hη hDη hC hηC
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  have hCV : C ⊆ V := fun x hx ↦ hηV (subset_tsupport _ (by simp [hηC x hx]))
  exact tendsto_setIntegral_residual_mollify ha hAg hK hsol hs hCm hCV (fun i ↦ (hg i).2)
    (fun i ↦ (memLp_indicator_iff_restrict hCm.nullMeasurableSet).mpr (hg i).1) hSm hr hSC

/-! ### Tools for passing to the limit in quasimode identities -/

/-- If `∫ ‖F n - F₀‖² → 0` then `∫ ‖F n‖²` is bounded. -/
theorem exists_bound_integral_sq_of_tendsto {μ : Measure Rd} {F : ℕ → Rd → ℂ} {F₀ : Rd → ℂ}
    (hF : ∀ n, MemLp (F n) 2 μ) (hF₀ : MemLp F₀ 2 μ)
    (hlim : Tendsto (fun n ↦ ∫ x, ‖F n x - F₀ x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ B, ∀ n, ∫ x, ‖F n x‖ ^ 2 ∂μ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hlim.bddAbove_range
  refine ⟨2 * B₀ + 2 * ∫ x, ‖F₀ x‖ ^ 2 ∂μ, fun n ↦ ?_⟩
  have hd : Integrable (fun x ↦ ‖F n x - F₀ x‖ ^ 2) μ := ((hF n).sub hF₀).norm.integrable_sq
  have h0 : Integrable (fun x ↦ ‖F₀ x‖ ^ 2) μ := hF₀.norm.integrable_sq
  calc ∫ x, ‖F n x‖ ^ 2 ∂μ ≤ ∫ x, (2 * ‖F n x - F₀ x‖ ^ 2 + 2 * ‖F₀ x‖ ^ 2) ∂μ := by
        refine integral_mono (hF n).norm.integrable_sq ((hd.const_mul 2).add (h0.const_mul 2))
          fun x ↦ ?_
        have := norm_add_sq_le' (F n x - F₀ x) (F₀ x)
        simpa using this
    _ = 2 * (∫ x, ‖F n x - F₀ x‖ ^ 2 ∂μ) + 2 * ∫ x, ‖F₀ x‖ ^ 2 ∂μ := by
        rw [integral_add (hd.const_mul 2) (h0.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by gcongr; exact hB₀ ⟨n, rfl⟩

/-- **Limit of a bilinear pairing.** If `F n → F₀` and `G n → G₀` in `L²(μ)` and `W` is bounded,
then `∫ W (F n) (G n) → ∫ W F₀ G₀`. -/
theorem tendsto_integral_mul_mul {μ : Measure Rd} {W : Rd → ℂ} {B : ℝ}
    (hW : AEStronglyMeasurable W μ) (hWB : ∀ x, ‖W x‖ ≤ B)
    {F G : ℕ → Rd → ℂ} {F₀ G₀ : Rd → ℂ} (hF : ∀ n, MemLp (F n) 2 μ) (hF₀ : MemLp F₀ 2 μ)
    (hG : ∀ n, MemLp (G n) 2 μ) (hG₀ : MemLp G₀ 2 μ)
    (hFl : Tendsto (fun n ↦ ∫ x, ‖F n x - F₀ x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hGl : Tendsto (fun n ↦ ∫ x, ‖G n x - G₀ x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, W x * F n x * G n x ∂μ) atTop (𝓝 (∫ x, W x * F₀ x * G₀ x ∂μ)) := by
  have hWm : ∀ {f : Rd → ℂ}, MemLp f 2 μ → MemLp (fun x ↦ W x * f x) 2 μ := fun {f} hf ↦
    hf.of_le_mul (c := B) (hW.mul hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hWB x) (norm_nonneg _))
  -- second factor moves, first fixed
  have h1 := tendsto_integral_mul_of_tendsto_L2 (hWm hF₀) hG hG₀ hGl
  -- first factor moves
  obtain ⟨BG, hBG⟩ := exists_bound_integral_sq_of_tendsto hG hG₀ hGl
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hWB 0)
  have hBG0 : 0 ≤ BG := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hBG 0)
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have hup : Tendsto (fun n ↦ (B * Real.sqrt BG) * (∫ x, ‖F n x - F₀ x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)))
      atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto.comp
      hFl).const_mul (B * Real.sqrt BG)
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using this
  have hdiff : Tendsto (fun n ↦ (∫ x, W x * F n x * G n x ∂μ) - ∫ x, W x * F₀ x * G n x ∂μ)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hd : MemLp (fun x ↦ W x * (F n x - F₀ x)) 2 μ := hWm ((hF n).sub hF₀)
    have hi1 : Integrable (fun x ↦ W x * F n x * G n x) μ := (hWm (hF n)).integrable_mul (hG n)
    have hi0 : Integrable (fun x ↦ W x * F₀ x * G n x) μ := (hWm hF₀).integrable_mul (hG n)
    rw [← integral_sub hi1 hi0]
    have hH := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun x ↦ W x * (F n x - F₀ x))
      (g := G n) hpq (by rw [h2]; exact hd) (by rw [h2]; exact hG n)
    have hsq1 : (∫ x, ‖W x * (F n x - F₀ x)‖ ^ (2 : ℝ) ∂μ) ≤
        B ^ 2 * ∫ x, ‖F n x - F₀ x‖ ^ 2 ∂μ := by
      simp only [Real.rpow_two]
      rw [← integral_const_mul]
      refine integral_mono hd.norm.integrable_sq
        (((hF n).sub hF₀).norm.integrable_sq.const_mul _) fun x ↦ ?_
      simp only [norm_mul, mul_pow]
      gcongr; exact hWB x
    have hsq2 : (∫ x, ‖G n x‖ ^ (2 : ℝ) ∂μ) ≤ BG := by simpa [Real.rpow_two] using hBG n
    have hI0 : 0 ≤ ∫ x, ‖F n x - F₀ x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    calc ‖∫ x, (W x * F n x * G n x - W x * F₀ x * G n x) ∂μ‖
        ≤ ∫ x, ‖W x * (F n x - F₀ x)‖ * ‖G n x‖ ∂μ := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          congr 1; funext x
          rw [← norm_mul]; congr 1; ring
      _ ≤ _ := hH
      _ ≤ (B ^ 2 * ∫ x, ‖F n x - F₀ x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * BG ^ (1 / (2 : ℝ)) := by
          gcongr
      _ = (B * Real.sqrt BG) * (∫ x, ‖F n x - F₀ x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hI0]
          simp only [← Real.sqrt_eq_rpow, Real.sqrt_sq hB0]
          ring
  have := hdiff.add h1
  simpa using this

/-- **Multiplier commutator.** For a continuous bounded `W` and `u ∈ L²`,
`∫ ‖J_ε (W u) - W J_ε u‖² → 0` as `ε → 0⁺`. -/
theorem tendsto_integral_mollify_mul_sub {W : Rd → ℂ} {B : ℝ} (hW : Continuous W)
    (hWB : ∀ x, ‖W x‖ ≤ B) {u : Rd → ℂ} (hu : MemLp u 2 volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x, ‖mollify ε (fun y ↦ W y * u y) x - W x * mollify ε u x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hWu : MemLp (fun y ↦ W y * u y) 2 volume :=
    hu.of_le_mul (c := B) (hW.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hWB x) (norm_nonneg _))
  have h1 := tendsto_integral_norm_sq_mollify_sub hWu
  have h2 := tendsto_integral_norm_sq_mollify_sub hu
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * (∫ x, ‖mollify ε (fun y ↦ W y * u y) x - W x * u x‖ ^ 2) +
      2 * B ^ 2 * ∫ x, ‖mollify ε u x - u x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.const_mul 2).add (h2.const_mul (2 * B ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ε ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hJ1 := (memLp_mollify_and_integral_sq_le hε hWu).1
  have hJ2 := (memLp_mollify_and_integral_sq_le hε hu).1
  have hWJ : MemLp (fun x ↦ W x * mollify ε u x) 2 volume :=
    hJ2.of_le_mul (c := B) (hW.aestronglyMeasurable.mul hJ2.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hWB x) (norm_nonneg _))
  have hI1 : Integrable (fun x ↦ ‖mollify ε (fun y ↦ W y * u y) x - W x * u x‖ ^ 2) volume :=
    (hJ1.sub hWu).norm.integrable_sq
  have hI2 : Integrable (fun x ↦ ‖mollify ε u x - u x‖ ^ 2) volume :=
    (hJ2.sub hu).norm.integrable_sq
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((hI1.const_mul 2).add (hI2.const_mul (2 * B ^ 2))) (Eventually.of_forall fun x ↦ ?_)).trans_eq
    (by rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI1.const_mul 2) (hI2.const_mul _)]; rfl)
  have hsplit : mollify ε (fun y ↦ W y * u y) x - W x * mollify ε u x =
      (mollify ε (fun y ↦ W y * u y) x - W x * u x) - W x * (mollify ε u x - u x) := by ring
  change ‖mollify ε (fun y ↦ W y * u y) x - W x * mollify ε u x‖ ^ 2 ≤
    2 * ‖mollify ε (fun y ↦ W y * u y) x - W x * u x‖ ^ 2 +
    2 * B ^ 2 * ‖mollify ε u x - u x‖ ^ 2
  rw [hsplit]
  refine (norm_sub_sq_le _ _).trans ?_
  rw [norm_mul, mul_pow]
  have hB : ‖W x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hWB x) 2
  nlinarith [sq_nonneg ‖mollify ε u x - u x‖]

/-- **`L²` bound of the mollified gradient on `C`** along `εₙ = 1/(n+1)`, under the hypotheses of
piece (d). -/
theorem exists_bound_integral_fderiv_mollify {V : Set Rd} (hV : IsOpen V) {a : Fin d → Rd → ℝ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) {A : ℝ} {K : NNReal} (hA : 0 ≤ A) (hAg : ∀ i x, |a i x| ≤ A)
    (hK : ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K) {s G : Rd → ℂ} {H : Fin d → Rd → ℂ}
    (hsol : IsVeryWeakSol V a s G H) (hs : MemLp s 2 volume) (hG : MemLp G 2 volume)
    (hH : ∀ i, MemLp (H i) 2 volume)
    {η : Rd → ℝ} (hη1 : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηV : tsupport η ⊆ V)
    {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (ha_ell : ∀ x ∈ tsupport η, ∀ i, l ≤ a i x)
    (hη : ∀ x ∈ tsupport η, |η x| ≤ 1) (hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ M)
    {C : Set Rd} (hC : IsCompact C) (hηC : ∀ x ∈ C, η x = 1) (i : Fin d) :
    ∃ B, ∀ n : ℕ, ∫ x in C, ‖fderiv ℝ (mollify (1 / ((n : ℝ) + 1)) s) x (ev i)‖ ^ 2 ≤ B := by
  obtain ⟨g, hg, hlim⟩ := exists_tendsto_fderiv_mollify hV ha hA hAg hK hsol hs hG hH hη1 hηc
    hηV hl hM ha_ell hη hDη hC hηC i
  have hsl := hs.locallyIntegrable (by norm_num)
  exact exists_bound_integral_sq_of_tendsto (fun n ↦ memLp_restrict_of_continuous hC
    ((((contDiff_mollify (by positivity) hsl (n := 1)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const))) hg hlim

end MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D
