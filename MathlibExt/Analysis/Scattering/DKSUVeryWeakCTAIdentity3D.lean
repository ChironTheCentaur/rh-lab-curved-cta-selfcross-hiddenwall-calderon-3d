/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D
public import MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D

/-!
# Equal weak DtN maps and very weak curved CTA solutions (3D)

DKSU rung 2, piece (e), closing rung 2. Rung 1
(`ConformalClassDtNToSchrodinger3D.cta_weak_dtn_schrodinger_quasimode_bound`) controls
`∫_{Q_L} e^{2μ} (q_{c₁} - q_{c₂}) v₁ v₂` for `C²` quasimodes `v_j`. The CGO solutions of
`DKSUAnisotropicCalderon3D.cta_carleman_weak_cgo_exists_3D` are only `L²`, solving the
equation very weakly. This file removes the gap.

## Main definitions

* `ctaDiag μ`: the diagonal of `A₀ = diag(e^{2μ(x₁, x₂)}, 1, 1)`.
* `IsVeryWeakCTASol V μ q u`: `u` solves `Δ_g u = q u` very weakly on `V`, i.e. for every real
  `φ ∈ C^∞_c(V)`, `∫ u · div(A₀ ∇φ) = ∫ e^{2μ} q u φ` (`e^{2μ} Δ_g = div(A₀ ∇ ·)`).

## Main result

* `cta_weak_dtn_veryWeak_exact`: under the hypotheses of `cta_weak_dtn_schrodinger_exact`,
  equal weak `H¹` DtN maps and very weak `L²(ℝ³)` solutions `u_j` of `Δ_g u_j = q_{c_j} u_j` on
  `ball 0 L` (which contains the closed box `Q_L`) give
  `∫_{Q_L} e^{2μ} (q_{c₁} - q_{c₂}) u₁ u₂ = 0`.

Proof: the mollifications `J_ε u_j` (`ε = 1/(n+1)`) are smooth quasimodes. Their Schrödinger
residual on `Q_L` tends to `0` in `L²` (piece (c'), `tendsto_residual_mollify_of_veryWeak`, plus
the multiplier commutator `tendsto_integral_mollify_mul_sub`), their crossed traces have
bounded `H¹(Q_L)` norm (piece (d), `exists_bound_integral_fderiv_mollify`), and
`J_ε u_j → u_j` in `L²` (`tendsto_integral_mul_mul`). The coefficient `e^{2μ}` is cut off far
from `Q_L` to make it globally bounded (`exists_ctaCut`).

## Honest scope

A standard step of Dos Santos Ferreira–Kenig–Salo–Uhlmann (2009), not new mathematics. This
file does not construct the CGOs, take `τ → ∞`, or derive the attenuated X-ray transform
(rung 3).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D

open MeasureTheory Metric Real Set Topology Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.FriedrichsCommutator3D
open MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D
open MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D
open MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D

/-! ## Section 1: the coefficient field and very weak solutions -/

/-- The diagonal of the DKSU tensor `A₀ = diag(e^{2μ(x₁, x₂)}, 1, 1)`. -/
noncomputable def ctaDiag (μ : R2 → ℝ) : Fin 3 → R3 → ℝ :=
  fun i x => if i = 0 then Real.exp (2 * μ (yz2 x)) else 1

/-- `u` solves the DKSU equation `Δ_g u = q u` very weakly on `V`: for every real `φ ∈ C^∞_c`
with `tsupport φ ⊆ V`, `∫ u · Σᵢ ∂ᵢ(A₀ᵢᵢ ∂ᵢ φ) = ∫ e^{2μ} q u φ`. -/
def IsVeryWeakCTASol (V : Set R3) (μ : R2 → ℝ) (q u : R3 → ℂ) : Prop :=
  IsVeryWeakSol V (ctaDiag μ) u (fun x => -(((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * q x * u x)) 0

lemma b3_eq_ev (i : Fin 3) : (b3 i : R3) = ev i := by
  simp [b3, ev, EuclideanSpace.basisFun_apply]

/-- `div(A₀ ∇v)` in `divAnisoOpND` form is `divAC (ctaDiag μ) v`. -/
lemma divAnisoOpND_cta_eq_divAC (μ : R2 → ℝ) (v : R3 → ℂ) (x : R3) :
    divAnisoOpND b3 (anisoRealToC (ctaAnisoMatR μ (fun _ => 1))) v x = divAC (ctaDiag μ) v x := by
  have hrow : ∀ i : Fin 3, (fun y => ∑ j : Fin 3,
      anisoRealToC (ctaAnisoMatR μ (fun _ => 1)) y i j * dirDeriv b3 j v y) =
      fun z => (ctaDiag μ i z : ℂ) * fderiv ℝ v z (ev i) := by
    intro i; funext y
    fin_cases i <;>
      simp [Fin.sum_univ_three, anisoRealToC, ctaAnisoMatR, ctaDiag, dirDeriv]
  unfold divAnisoOpND divAC
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrow i]
  simp [dirDeriv]

/-! ## Section 2: changing the coefficients away from the support of the tests -/

lemma divA_congr {a b : Fin 3 → R3 → ℝ} {U : Set R3} (hU : IsOpen U)
    (hab : ∀ i, EqOn (a i) (b i) U) {φ : R3 → ℝ} (hφU : tsupport φ ⊆ U) :
    divA a φ = divA b φ := by
  funext y
  unfold divA
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : (fun z => a i z * fderiv ℝ φ z (ev i)) =ᶠ[𝓝 y]
      fun z => b i z * fderiv ℝ φ z (ev i) := by
    by_cases hy : y ∈ U
    · filter_upwards [hU.mem_nhds hy] with z hz
      rw [hab i hz]
    · have hy' : y ∉ tsupport φ := fun h => hy (hφU h)
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy'] with z hz
      rw [fderiv_eq_zero_of_notMem_tsupport hz]
      simp
  rw [hev.fderiv_eq]

lemma isVeryWeakSol_congr {V : Set R3} (hV : IsOpen V) {a b : Fin 3 → R3 → ℝ}
    (hab : ∀ i, EqOn (a i) (b i) V) {s G : R3 → ℂ} {H : Fin 3 → R3 → ℂ}
    (h : IsVeryWeakSol V a s G H) : IsVeryWeakSol V b s G H := by
  intro φ hφ hφc hφV
  rw [← divA_congr hV hab hφV]
  exact h φ hφ hφc hφV

lemma divAC_congr_at {a b : Fin 3 → R3 → ℝ} {U : Set R3} (hU : IsOpen U)
    (hab : ∀ i, EqOn (a i) (b i) U) (v : R3 → ℂ) {x : R3} (hx : x ∈ U) :
    divAC a v x = divAC b v x := by
  unfold divAC
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : (fun z => (a i z : ℂ) * fderiv ℝ v z (ev i)) =ᶠ[𝓝 x]
      fun z => (b i z : ℂ) * fderiv ℝ v z (ev i) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    rw [hab i hz]
  rw [hev.fderiv_eq]

lemma continuous_divAC {a : Fin 3 → R3 → ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i)) {v : R3 → ℂ}
    (hv : ContDiff ℝ 2 v) : Continuous (divAC a v) := by
  unfold divAC
  refine continuous_finsetSum _ fun i _ => ?_
  have hf : ContDiff ℝ 1 (fun z => (a i z : ℂ) * fderiv ℝ v z (ev i)) :=
    (Complex.ofRealCLM.contDiff.comp (ha i)).mul
      ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma contDiff_expμ {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) :
    ContDiff ℝ 2 (fun x : R3 => Real.exp (2 * μ (yz2 x))) :=
  (contDiff_const.mul (hμ.comp (contDiff_yz2.of_le le_top))).exp

/-- **The cut-off coefficients.** `e^{2μ}` agrees on `closedBall 0 ρ` with a positive `C¹`
function that is globally bounded with bounded derivative. -/
lemma exists_ctaCut {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : Fin 3 → R3 → ℝ, (∀ i, ContDiff ℝ 1 (a i)) ∧ (∃ A, 0 ≤ A ∧ ∀ i x, |a i x| ≤ A) ∧
      (∃ K : NNReal, ∀ i x, ‖fderiv ℝ (a i) x‖₊ ≤ K) ∧
      (∀ i, EqOn (a i) (ctaDiag μ i) (closedBall 0 ρ)) ∧ (∀ i x, 0 < a i x) := by
  let χ : ContDiffBump (0 : R3) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  set h : R3 → ℝ := fun x => χ x * (Real.exp (2 * μ (yz2 x)) - 1) with hhdef
  have hh : ContDiff ℝ 2 h := χ.contDiff.mul ((contDiff_expμ hμ).sub contDiff_const)
  have hhc : HasCompactSupport h := χ.hasCompactSupport.mul_right
  obtain ⟨Bh, hBh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨Bd, hBd⟩ := (hh.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hhc.fderiv (𝕜 := ℝ))
  have hBh0 : 0 ≤ Bh := (norm_nonneg _).trans (hBh 0)
  refine ⟨fun i x => if i = 0 then 1 + h x else 1, fun i => ?_, ⟨1 + Bh, by linarith,
    fun i x => ?_⟩, ⟨Bd.toNNReal, fun i x => ?_⟩, fun i x hx => ?_,
    fun i x => ?_⟩
  · by_cases hi : i = 0
    · simp only [hi, ite_true]; exact contDiff_const.add (hh.of_le (by norm_num))
    · simp only [hi, ite_false]; exact contDiff_const
  · by_cases hi : i = 0
    · simp only [hi, ite_true]
      have := hBh x; rw [Real.norm_eq_abs] at this
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    · simp only [hi, ite_false, abs_one]; linarith
  · have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd 0)
    rw [← Real.toNNReal_coe (r := ‖_‖₊), coe_nnNorm]
    refine Real.toNNReal_le_toNNReal ?_
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      rw [fderiv_const_add]; exact hBd x
    · simp [hi, hBd0]
  · have h1 : χ x = 1 := χ.one_of_mem_closedBall hx
    by_cases hi : i = 0
    · simp only [hi, ite_true, ctaDiag, hhdef, h1]; ring
    · simp [hi, ctaDiag]
  · by_cases hi : i = 0
    · simp only [hi, ite_true, hhdef]
      have h0 : 0 ≤ χ x := χ.nonneg
      have h1 : χ x ≤ 1 := χ.le_one
      have he : 0 < Real.exp (2 * μ (yz2 x)) := Real.exp_pos _
      nlinarith [mul_pos (lt_min one_pos he) one_pos, min_le_left 1 (Real.exp (2 * μ (yz2 x))),
        min_le_right 1 (Real.exp (2 * μ (yz2 x)))]
    · simp [hi]

/-! ## Section 3: the Schrödinger potential in divergence form -/

/-- The DKSU potential times `e^{2μ}`: `W_c = e^{2μ} q_c = div(A₀ ∇√c) / √c`. -/
noncomputable abbrev ctaW (μ : R2 → ℝ) (c : R3 → ℝ) : R3 → ℂ :=
  confPotential (ctaAnisoMatR μ (fun _ => 1)) c

lemma ctaW_eq {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {c : R3 → ℝ} (hc : ContDiff ℝ 2 c)
    (hcpos : ∀ x, 0 < c x) (x : R3) :
    ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaPotential μ c x = ctaW μ c x :=
  (confPotential_cta hμ hc hcpos x).symm

lemma ctaW_eq_zero {μ : R2 → ℝ} {c : R3 → ℝ} {R : ℝ}
    (hsupp : tsupport (fun x => c x - 1) ⊆ closedBall (0 : R3) R) {x : R3}
    (hx : x ∉ closedBall (0 : R3) R) : ctaW μ c x = 0 := by
  set O : Set R3 := (tsupport fun x => c x - 1)ᶜ
  have hO : IsOpen O := (isClosed_tsupport _).isOpen_compl
  have hsq : ∀ z ∈ O, realCondSqrt c =ᶠ[𝓝 z] Function.const R3 (1 : ℂ) := fun z hz => by
    filter_upwards [hO.mem_nhds hz] with w hw
    have h0 : c w - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => c w - 1) hw
    have h1 : c w = 1 := by linarith
    simp [realCondSqrt, h1]
  have hxO : x ∈ O := fun h => hx (hsupp h)
  have hinner : ∀ i : Fin 3, (fun y => ∑ j : Fin 3, anisoRealToC (ctaAnisoMatR μ fun _ => 1) y i j *
      fderiv ℝ (realCondSqrt c) y (b3 j)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := fun i => by
    filter_upwards [hO.mem_nhds hxO] with z hz
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hsq z hz).fderiv_eq, fderiv_const]
    simp
  unfold ctaW confPotential divAnisoOpND dirDeriv
  rw [Finset.sum_eq_zero fun i _ => by rw [(hinner i).fderiv_eq]; simp]
  simp

lemma exists_bound_ctaW {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {c : R3 → ℝ} (hc : ContDiff ℝ 2 c)
    (hcpos : ∀ x, 0 < c x) {R : ℝ} (hsupp : tsupport (fun x => c x - 1) ⊆ closedBall (0 : R3) R) :
    Continuous (ctaW μ c) ∧ ∃ B, ∀ x, ‖ctaW μ c x‖ ≤ B := by
  have hcont : Continuous (ctaW μ c) :=
    continuous_confPotential (contDiff_ctaAnisoMatR_unit hμ) hc hcpos
  refine ⟨hcont, hcont.bounded_above_of_compact_support ?_⟩
  exact HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => ctaW_eq_zero hsupp hx

/-! ## Section 4: geometry of the box -/

lemma boxSetND_subset_closedBall {L : ℝ} (hL : 0 < L) :
    boxSetND b3 L ⊆ closedBall (0 : R3) (22 * L / 25) := fun x hx => by
  rw [mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (22 * L / 25) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
      have hk := hx k
      have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
      rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
    have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
    have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
    nlinarith only [h0, h1, h2, hL]
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq

lemma isCompact_closure_box_sub {L : ℝ} (hL : 0 < L) :
    boxSetND b3 L ⊆ ball (0 : R3) L := fun x hx => by
  have := boxSetND_subset_closedBall hL hx
  rw [mem_closedBall] at this; rw [mem_ball]; linarith

/-! ## Section 5: `H¹` bound of the crossed traces -/

/-- Under `L²(C)` bounds of `v n` and its first derivatives on a compact `C ⊇ Q_L`, the crossed
traces `c^{-1/2} v n` have bounded `H¹(Q_L)` gradient norm. -/
lemma exists_bound_h1GradNormSqC_trace {L : ℝ} (hL : 0 < L) {c : R3 → ℝ} (hc : ContDiff ℝ 2 c)
    (hcpos : ∀ x, 0 < c x) {v : ℕ → R3 → ℂ} (hv : ∀ n, ContDiff ℝ 2 (v n)) {C : Set R3}
    (hC : IsCompact C) (hQC : boxSetND b3 L ⊆ C) {B0 : ℝ}
    (hB0 : ∀ n, ∫ x in C, ‖v n x‖ ^ 2 ≤ B0) {B1 : Fin 3 → ℝ}
    (hB1 : ∀ n i, ∫ x in C, ‖fderiv ℝ (v n) x (ev i)‖ ^ 2 ≤ B1 i) :
    ∃ H, ∀ n, h1GradNormSqC L (embH1C L hL (fun z => (realCondSqrt c z)⁻¹ * v n z)
      ((contDiff_confTrace hc hcpos (hv n)).of_le (by norm_num))) ≤ H := by
  set p : R3 → ℂ := fun z => (realCondSqrt c z)⁻¹
  have hp : ContDiff ℝ 2 p := contDiff_inv_realCondSqrt hc hcpos
  obtain ⟨P0, hP0⟩ := hC.exists_bound_of_continuousOn hp.continuous.continuousOn
  have hDp : ∀ i : Fin 3, Continuous fun z => fderiv ℝ p z (ev i) := fun i =>
    (hp.continuous_fderiv (by norm_num)).clm_apply continuous_const
  choose P1 hP1 using fun i : Fin 3 => hC.exists_bound_of_continuousOn (hDp i).continuousOn
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  refine ⟨∑ i : Fin 3, (2 * P1 i ^ 2 * B0 + 2 * P0 ^ 2 * B1 i), fun n => ?_⟩
  set w : R3 → ℂ := fun z => p z * v n z with hwdef
  have hw : ContDiff ℝ 2 w := hp.mul (hv n)
  have hwd : ∀ x, DifferentiableAt ℝ w x := fun x => (hw.differentiable (by norm_num)) x
  have hDw : ∀ i : Fin 3, Continuous fun z => fderiv ℝ w z (ev i) := fun i =>
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDv : ∀ i : Fin 3, Continuous fun z => fderiv ℝ (v n) z (ev i) := fun i =>
    ((hv n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  -- the gradient norm is `∫_{Q_L} Σᵢ ‖∂ᵢ w‖²`
  have hgrad : h1GradNormSqC L (embH1C L hL w ((contDiff_confTrace hc hcpos (hv n)).of_le
      (by norm_num))) = ∫ x in boxSetND b3 L, ∑ i : Fin 3, ‖fderiv ℝ w x (ev i)‖ ^ 2 := by
    unfold h1GradNormSqC embH1C
    simp only
    erw [h1GradNormSq_embH1 hL, h1GradNormSq_embH1 hL]
    rw [← integral_add]
    · refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      simp only [gradVec]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (EuclideanSpace.single i 1 : R3) = ev i from rfl,
        fderiv_re_apply (hwd x), fderiv_im_apply (hwd x), Complex.sq_norm, Complex.normSq_apply]
      ring
    · exact integrableOn_boxSetND_of_continuous_real b3 L (continuous_finsetSum _ fun i _ =>
        ((Complex.continuous_re.comp (hDw i))).pow 2 |>.congr fun x => by
          simp only [gradVec, Function.comp_apply, Pi.pow_apply]
          rw [show (EuclideanSpace.single i 1 : R3) = ev i from rfl, fderiv_re_apply (hwd x)])
    · exact integrableOn_boxSetND_of_continuous_real b3 L (continuous_finsetSum _ fun i _ =>
        ((Complex.continuous_im.comp (hDw i))).pow 2 |>.congr fun x => by
          simp only [gradVec, Function.comp_apply, Pi.pow_apply]
          rw [show (EuclideanSpace.single i 1 : R3) = ev i from rfl, fderiv_im_apply (hwd x)])
  rw [hgrad]
  -- pointwise product rule bound on `C`
  have hpt : ∀ x ∈ C, ∑ i : Fin 3, ‖fderiv ℝ w x (ev i)‖ ^ 2 ≤
      ∑ i : Fin 3, (2 * P1 i ^ 2 * ‖v n x‖ ^ 2 + 2 * P0 ^ 2 * ‖fderiv ℝ (v n) x (ev i)‖ ^ 2) := by
    intro x hx
    refine Finset.sum_le_sum fun i _ => ?_
    have hprod : fderiv ℝ w x (ev i) =
        fderiv ℝ p x (ev i) * v n x + p x * fderiv ℝ (v n) x (ev i) := by
      have hpd : HasFDerivAt p (fderiv ℝ p x) x :=
        ((hp.differentiable (by norm_num)) x).hasFDerivAt
      have hvd : HasFDerivAt (v n) (fderiv ℝ (v n) x) x :=
        (((hv n).differentiable (by norm_num)) x).hasFDerivAt
      rw [show w = p * v n from rfl, (hpd.mul hvd).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hprod]
    refine (norm_add_sq_le' _ _).trans ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    have h1 : ‖fderiv ℝ p x (ev i)‖ ^ 2 ≤ P1 i ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hP1 i x hx) 2
    have h2 : ‖p x‖ ^ 2 ≤ P0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hP0 x hx) 2
    nlinarith [sq_nonneg ‖v n x‖, sq_nonneg ‖fderiv ℝ (v n) x (ev i)‖]
  have hcontR : Continuous fun x => ∑ i : Fin 3,
      (2 * P1 i ^ 2 * ‖v n x‖ ^ 2 + 2 * P0 ^ 2 * ‖fderiv ℝ (v n) x (ev i)‖ ^ 2) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_const.mul ((hv n).continuous.norm.pow 2)).add
        (continuous_const.mul ((hDv i).norm.pow 2))
  have hcontL : Continuous fun x => ∑ i : Fin 3, ‖fderiv ℝ w x (ev i)‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (hDw i).norm.pow 2
  calc ∫ x in boxSetND b3 L, ∑ i : Fin 3, ‖fderiv ℝ w x (ev i)‖ ^ 2
      ≤ ∫ x in C, ∑ i : Fin 3, ‖fderiv ℝ w x (ev i)‖ ^ 2 :=
        setIntegral_mono_set (hcontL.continuousOn.integrableOn_compact hC)
          (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
          (Eventually.of_forall fun x hx => hQC hx)
    _ ≤ ∫ x in C, ∑ i : Fin 3,
          (2 * P1 i ^ 2 * ‖v n x‖ ^ 2 + 2 * P0 ^ 2 * ‖fderiv ℝ (v n) x (ev i)‖ ^ 2) :=
        setIntegral_mono_on (hcontL.continuousOn.integrableOn_compact hC)
          (hcontR.continuousOn.integrableOn_compact hC) hCm hpt
    _ = ∑ i : Fin 3, (2 * P1 i ^ 2 * (∫ x in C, ‖v n x‖ ^ 2) +
          2 * P0 ^ 2 * ∫ x in C, ‖fderiv ℝ (v n) x (ev i)‖ ^ 2) := by
        rw [integral_finsetSum _ fun i _ => ?_]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_add, integral_const_mul, integral_const_mul]
          · exact (((hv n).continuous.norm.pow 2).continuousOn.integrableOn_compact hC).const_mul _
          · exact (((hDv i).norm.pow 2).continuousOn.integrableOn_compact hC).const_mul _
        · exact ((continuous_const.mul ((hv n).continuous.norm.pow 2)).add
            (continuous_const.mul ((hDv i).norm.pow 2))).continuousOn.integrableOn_compact hC
    _ ≤ ∑ i : Fin 3, (2 * P1 i ^ 2 * B0 + 2 * P0 ^ 2 * B1 i) := by
        gcongr with i
        · exact hB0 n
        · exact hB1 n i

/-! ## Section 6: the exact identity for very weak solutions -/

/-- **Rung 2 capstone: equal weak DtN maps and very weak curved CTA solutions.** Under the
hypotheses of `cta_weak_dtn_schrodinger_exact`, let `u₁, u₂ ∈ L²(ℝ³)` solve
`Δ_g u_j = q_{c_j} u_j` very weakly on `ball 0 L ⊇ Q_L` (`IsVeryWeakCTASol`). Then
`∫_{Q_L} e^{2μ} (q_{c₁} - q_{c₂}) u₁ u₂ = 0`. -/
theorem cta_weak_dtn_veryWeak_exact {R L c_min C_max : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {u₁ u₂ : R3 → ℂ} (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume)
    (hsol₁ : IsVeryWeakCTASol (Metric.ball 0 L) μ (ctaPotential μ c₁) u₁)
    (hsol₂ : IsVeryWeakCTASol (Metric.ball 0 L) μ (ctaPotential μ c₂) u₂) :
    ∫ x in boxSetND b3 L, ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        (ctaPotential μ c₁ x - ctaPotential μ c₂ x) * u₁ x * u₂ x = 0 := by
  set V : Set R3 := ball 0 L
  set Q : Set R3 := boxSetND b3 L
  have hVo : IsOpen V := isOpen_ball
  have hQm : MeasurableSet Q := measurableSet_boxSetND b3 L
  -- cut-off coefficients
  obtain ⟨a, ha, ⟨A, hA0, hAg⟩, ⟨K, hK⟩, haeq, hapos⟩ := exists_ctaCut hμ hL
  have haV : ∀ i, EqOn (ctaDiag μ i) (a i) V := fun i x hx =>
    (haeq i (ball_subset_closedBall hx)).symm
  -- the potentials
  obtain ⟨hW₁c, B₁, hB₁⟩ := exists_bound_ctaW hμ hc₁ hc₁pos hsupp₁
  obtain ⟨hW₂c, B₂, hB₂⟩ := exists_bound_ctaW hμ hc₂ hc₂pos hsupp₂
  -- very weak solutions with the cut-off coefficients and `G_j = -W_j u_j`
  have hsolW : ∀ {c : R3 → ℝ} {u : R3 → ℂ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
      IsVeryWeakCTASol V μ (ctaPotential μ c) u →
      IsVeryWeakSol V a u (fun x => -(ctaW μ c x * u x)) 0 := fun {c u} hc hcpos h => by
    have h' := isVeryWeakSol_congr hVo haV h
    have hG : (fun x => -(((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaPotential μ c x * u x)) =
        fun x => -(ctaW μ c x * u x) := by
      funext x; rw [← ctaW_eq hμ hc hcpos x]
    rwa [hG] at h'
  have hs₁ := hsolW hc₁ hc₁pos hsol₁
  have hs₂ := hsolW hc₂ hc₂pos hsol₂
  have hGL0 : ∀ {W : R3 → ℂ} {B : ℝ} {u : R3 → ℂ}, Continuous W → (∀ x, ‖W x‖ ≤ B) →
      MemLp u 2 volume → MemLp (fun x => W x * u x) 2 volume := fun {W B u} hW hWB hu =>
    hu.of_le_mul (c := B) (hW.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hWB x) (norm_nonneg _))
  have hGL : ∀ {W : R3 → ℂ} {B : ℝ} {u : R3 → ℂ}, Continuous W → (∀ x, ‖W x‖ ≤ B) →
      MemLp u 2 volume → MemLp (fun x => -(W x * u x)) 2 volume := fun hW hWB hu =>
    (hGL0 hW hWB hu).neg
  -- cutoff `η` and compact `C`
  let η : ContDiffBump (0 : R3) := ⟨9 * L / 10, 19 * L / 20, by positivity, by linarith⟩
  set C : Set R3 := closedBall 0 (9 * L / 10)
  have hC : IsCompact C := isCompact_closedBall _ _
  have hη1 : ContDiff ℝ 1 η := η.contDiff
  have hηc : HasCompactSupport η := η.hasCompactSupport
  have hηT : tsupport η = closedBall 0 (19 * L / 20) := η.tsupport_eq
  have hηV : tsupport η ⊆ V := by
    rw [hηT]; exact closedBall_subset_ball (by linarith)
  have hηC : ∀ x ∈ C, η x = 1 := fun x hx => η.one_of_mem_closedBall hx
  have hη : ∀ x ∈ tsupport η, |η x| ≤ 1 := fun x _ => by
    rw [abs_of_nonneg η.nonneg]; exact η.le_one
  obtain ⟨M, hM⟩ := hηc.isCompact.exists_bound_of_continuousOn
    (continuous_gradient_of_contDiff hη1).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM 0 (subset_tsupport _ (by simp [η.eventuallyEq_one.self_of_nhds])))
  have hDη : ∀ x ∈ tsupport η, ‖gradient η x‖ ≤ M := fun x hx => by
    simpa using hM x hx
  -- ellipticity on `tsupport η`
  have hne : (tsupport (η : R3 → ℝ)).Nonempty :=
    ⟨0, by rw [hηT]; simp only [mem_closedBall, dist_self]; positivity⟩
  choose x₀ hx₀ hmin using fun i => hηc.isCompact.exists_isMinOn hne (ha i).continuous.continuousOn
  set l : ℝ := min (a 0 (x₀ 0)) (min (a 1 (x₀ 1)) (a 2 (x₀ 2)))
  have hl : 0 < l := lt_min (hapos _ _) (lt_min (hapos _ _) (hapos _ _))
  have ha_ell : ∀ x ∈ tsupport η, ∀ i, l ≤ a i x := fun x hx i => by
    have := hmin i hx
    fin_cases i
    · exact (min_le_left _ _).trans this
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans this
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans this
  -- the sequence `εₙ = 1/(n+1)`
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hε : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => hεpos n⟩
  set v₁ : ℕ → R3 → ℂ := fun n => mollify (ε n) u₁
  set v₂ : ℕ → R3 → ℂ := fun n => mollify (ε n) u₂
  have hu₁l := hu₁.locallyIntegrable (by norm_num)
  have hu₂l := hu₂.locallyIntegrable (by norm_num)
  have hv₁ : ∀ n, ContDiff ℝ 2 (v₁ n) := fun n => contDiff_mollify (hεpos n) hu₁l
  have hv₂ : ∀ n, ContDiff ℝ 2 (v₂ n) := fun n => contDiff_mollify (hεpos n) hu₂l
  -- `Q ⊆ C` with room `L/100`
  have hQC : cthickening (L / 100) Q ⊆ C := by
    refine (cthickening_subset_of_subset _ (boxSetND_subset_closedBall hL)).trans ?_
    rw [cthickening_closedBall (by positivity) (by positivity)]
    exact closedBall_subset_closedBall (by linarith)
  have hQC' : Q ⊆ C := (self_subset_cthickening Q).trans hQC
  have hQV : Q ⊆ V := isCompact_closure_box_sub hL
  -- residuals → 0
  have hres : ∀ {c : R3 → ℝ} {u : R3 → ℂ} {B : ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
      (∀ x, ‖ctaW μ c x‖ ≤ B) → Continuous (ctaW μ c) → MemLp u 2 volume →
      IsVeryWeakSol V a u (fun x => -(ctaW μ c x * u x)) 0 →
      Tendsto (fun n => ∫ x in Q, ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        (ctaLaplacian μ (mollify (ε n) u) x - ctaPotential μ c x * mollify (ε n) u x)‖ ^ 2)
        atTop (𝓝 0) := fun {c u B} hc hcpos hWB hWc hu hs => by
    have hul := hu.locallyIntegrable (by norm_num)
    have hR := (tendsto_residual_mollify_of_veryWeak hVo ha hA0 hAg hK hs hu (hGL hWc hWB hu)
      hη1 hηc hηV hl hM0 ha_ell hη hDη hC hηC hQm (by positivity) hQC).comp hε
    have hCm := (tendsto_integral_mollify_mul_sub hWc hWB hu).comp hε
    have hlim : Tendsto (fun n => 2 * (∫ x in Q, ‖divAC a (mollify (ε n) u) x +
        mollify (ε n) (fun x => -(ctaW μ c x * u x)) x‖ ^ 2) +
        2 * ∫ x, ‖mollify (ε n) (fun y => ctaW μ c y * u y) x -
          ctaW μ c x * mollify (ε n) u x‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hR.const_mul 2).add (hCm.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => setIntegral_nonneg hQm fun _ _ => sq_nonneg _) fun n => ?_
    have hJ := contDiff_mollify (n := 2) (hεpos n) hul
    have hmol := (memLp_mollify_and_integral_sq_le (hεpos n) hu).1
    have hWu : MemLp (fun y => ctaW μ c y * u y) 2 volume := hGL0 hWc hWB hu
    have hcomm : MemLp (fun x => mollify (ε n) (fun y => ctaW μ c y * u y) x -
        ctaW μ c x * mollify (ε n) u x) 2 volume :=
      (memLp_mollify_and_integral_sq_le (hεpos n) hWu).1.sub
        (hmol.of_le_mul (c := B) (hWc.aestronglyMeasurable.mul hmol.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hWB x) (norm_nonneg _)))
    have hI1 : IntegrableOn (fun x => ‖divAC a (mollify (ε n) u) x +
        mollify (ε n) (fun x => -(ctaW μ c x * u x)) x‖ ^ 2) Q volume :=
      integrableOn_boxSetND_of_continuous_real b3 L
        (((continuous_divAC ha hJ).add (contDiff_mollify (n := 0) (hεpos n)
          ((hGL hWc hWB hu).locallyIntegrable (by norm_num))).continuous).norm.pow 2)
    have hI2 : Integrable (fun x => ‖mollify (ε n) (fun y => ctaW μ c y * u y) x -
        ctaW μ c x * mollify (ε n) u x‖ ^ 2) volume := hcomm.norm.integrable_sq
    have hneg : ∀ x, mollify (ε n) (fun x => -(ctaW μ c x * u x)) x =
        -mollify (ε n) (fun y => ctaW μ c y * u y) x := fun x => by
      have := mollify_const_mul (ε n) (-1) (fun y => ctaW μ c y * u y) x
      simpa using this
    have hpt0 : ∀ x ∈ Q, ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        (ctaLaplacian μ (mollify (ε n) u) x - ctaPotential μ c x * mollify (ε n) u x) =
        divAC a (mollify (ε n) u) x - ctaW μ c x * mollify (ε n) u x := fun x hx => by
      rw [← conf_schrodinger_cta hμ hc hcpos hJ x, divAnisoOpND_cta_eq_divAC,
        divAC_congr_at hVo haV _ (hQV hx)]
    calc ∫ x in Q, ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
          (ctaLaplacian μ (mollify (ε n) u) x - ctaPotential μ c x * mollify (ε n) u x)‖ ^ 2
        ≤ ∫ x in Q, (2 * ‖divAC a (mollify (ε n) u) x +
            mollify (ε n) (fun x => -(ctaW μ c x * u x)) x‖ ^ 2 +
          2 * ‖mollify (ε n) (fun y => ctaW μ c y * u y) x -
            ctaW μ c x * mollify (ε n) u x‖ ^ 2) := by
          refine setIntegral_mono_on ?_ ((hI1.const_mul 2).add (hI2.integrableOn.const_mul 2))
            hQm fun x hx => ?_
          · refine IntegrableOn.congr_fun (integrableOn_boxSetND_of_continuous_real b3 L
              (((continuous_divAC ha hJ).sub (hWc.mul hJ.continuous)).norm.pow 2))
              (fun x hx => ?_) hQm
            simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
            rw [hpt0 x hx]
          · have hpt : ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
                (ctaLaplacian μ (mollify (ε n) u) x - ctaPotential μ c x * mollify (ε n) u x) =
                (divAC a (mollify (ε n) u) x + mollify (ε n) (fun x => -(ctaW μ c x * u x)) x) +
                (mollify (ε n) (fun y => ctaW μ c y * u y) x - ctaW μ c x * mollify (ε n) u x) := by
              rw [hpt0 x hx, hneg]
              ring
            rw [hpt]
            exact norm_add_sq_le' _ _
      _ = 2 * (∫ x in Q, ‖divAC a (mollify (ε n) u) x +
            mollify (ε n) (fun x => -(ctaW μ c x * u x)) x‖ ^ 2) +
          2 * ∫ x in Q, ‖mollify (ε n) (fun y => ctaW μ c y * u y) x -
            ctaW μ c x * mollify (ε n) u x‖ ^ 2 := by
          rw [integral_add (hI1.const_mul 2) (hI2.integrableOn.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by
          have := setIntegral_le_integral (s := Q) hI2
            (Eventually.of_forall fun _ => sq_nonneg _)
          linarith
  have hδ₁ := hres hc₁ hc₁pos hB₁ hW₁c hu₁ hs₁
  have hδ₂ := hres hc₂ hc₂pos hB₂ hW₂c hu₂ hs₂
  -- `H¹` bounds of the crossed traces
  have hB0 : ∀ {u : R3 → ℂ}, MemLp u 2 volume →
      ∀ n, ∫ x in C, ‖mollify (ε n) u x‖ ^ 2 ≤ ∫ x, ‖u x‖ ^ 2 := fun {u} hu n =>
    (setIntegral_le_integral (memLp_mollify_and_integral_sq_le (hεpos n) hu).1.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).trans
      (memLp_mollify_and_integral_sq_le (hεpos n) hu).2
  choose D₁ hD₁ using fun i => exists_bound_integral_fderiv_mollify hVo ha hA0 hAg hK hs₁ hu₁
    (hGL hW₁c hB₁ hu₁) (fun _ => MemLp.zero) hη1 hηc hηV hl hM0 ha_ell hη hDη hC hηC i
  choose D₂ hD₂ using fun i => exists_bound_integral_fderiv_mollify hVo ha hA0 hAg hK hs₂ hu₂
    (hGL hW₂c hB₂ hu₂) (fun _ => MemLp.zero) hη1 hηc hηV hl hM0 ha_ell hη hDη hC hηC i
  obtain ⟨H₁, hH₁⟩ := exists_bound_h1GradNormSqC_trace hL hc₂ hc₂pos hv₁ hC hQC' (hB0 hu₁)
    (fun n i => hD₁ i n)
  obtain ⟨H₂, hH₂⟩ := exists_bound_h1GradNormSqC_trace hL hc₁ hc₁pos hv₂ hC hQC' (hB0 hu₂)
    (fun n i => hD₂ i n)
  set H := max H₁ H₂
  -- upper bound `Cc` of the conformal factors on `Q`
  obtain ⟨Cc₁, hCc₁⟩ := hC.exists_bound_of_continuousOn hc₁.continuous.continuousOn
  obtain ⟨Cc₂, hCc₂⟩ := hC.exists_bound_of_continuousOn hc₂.continuous.continuousOn
  set Cc := max (max Cc₁ Cc₂) 0
  have hCc : 0 ≤ Cc := le_max_right _ _
  have hc₁le : ∀ x ∈ Q, c₁ x ≤ Cc := fun x hx =>
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hCc₁ x (hQC' hx)).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  have hc₂le : ∀ x ∈ Q, c₂ x ≤ Cc := fun x hx =>
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hCc₂ x (hQC' hx)).trans
      ((le_max_right _ _).trans (le_max_left _ _)))
  -- the quasimode bound at each `n`
  set κ : ℝ := L ^ 2 / (12 * c_min ^ 2)
  set δ₁ : ℕ → ℝ := fun n => ∫ x in Q, ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
    (ctaLaplacian μ (v₁ n) x - ctaPotential μ c₁ x * v₁ n x)‖ ^ 2
  set δ₂ : ℕ → ℝ := fun n => ∫ x in Q, ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
    (ctaLaplacian μ (v₂ n) x - ctaPotential μ c₂ x * v₂ n x)‖ ^ 2
  set I : ℕ → ℂ := fun n => ∫ x in Q, ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
    (ctaPotential μ c₁ x - ctaPotential μ c₂ x) * v₁ n x * v₂ n x
  have hbound : ∀ n, ‖I n‖ ≤ 2 * C_max * Real.sqrt (κ * (Cc * δ₁ n)) * Real.sqrt H +
      2 * C_max * Real.sqrt (κ * (Cc * δ₂ n)) * Real.sqrt H := fun n =>
    cta_weak_dtn_schrodinger_quasimode_bound hL hRL hc_min hCc hμ hc₁ hc₂ hc₁pos hc₂pos
      hc₁le hc₂le hsupp₁ hsupp₂ hA₁ hA₂ hE₁ hE₂ hdtn (hv₁ n) (hv₂ n) le_rfl le_rfl
      ((hH₁ n).trans (le_max_left _ _)) ((hH₂ n).trans (le_max_right _ _))
  have hup : Tendsto (fun n => 2 * C_max * Real.sqrt (κ * (Cc * δ₁ n)) * Real.sqrt H +
      2 * C_max * Real.sqrt (κ * (Cc * δ₂ n)) * Real.sqrt H) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt (κ * (Cc * δ₁ n))) atTop (𝓝 0) := by
      simpa using ((hδ₁.const_mul Cc).const_mul κ).sqrt
    have h2 : Tendsto (fun n => Real.sqrt (κ * (Cc * δ₂ n))) atTop (𝓝 0) := by
      simpa using ((hδ₂.const_mul Cc).const_mul κ).sqrt
    simpa using (((h1.const_mul (2 * C_max)).mul_const (Real.sqrt H)).add
      ((h2.const_mul (2 * C_max)).mul_const (Real.sqrt H)))
  have hI0 : Tendsto I atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => norm_nonneg _) hbound
  -- `I n → ∫_Q e^{2μ} (q₁ - q₂) u₁ u₂`
  have hWdiff : ∀ x, ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
      (ctaPotential μ c₁ x - ctaPotential μ c₂ x) = ctaW μ c₁ x - ctaW μ c₂ x := fun x => by
    rw [← ctaW_eq hμ hc₁ hc₁pos x, ← ctaW_eq hμ hc₂ hc₂pos x]; ring
  have hL2 : ∀ {u : R3 → ℂ}, MemLp u 2 volume → Tendsto (fun n => ∫ x in Q,
      ‖mollify (ε n) u x - u x‖ ^ 2) atTop (𝓝 0) := fun {u} hu => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_integral_norm_sq_mollify_sub hu).comp hε)
      (fun n => setIntegral_nonneg hQm fun _ _ => sq_nonneg _) fun n => ?_
    exact setIntegral_le_integral
      (((memLp_mollify_and_integral_sq_le (hεpos n) hu).1.sub hu).norm.integrable_sq)
      (Eventually.of_forall fun _ => sq_nonneg _)
  have hIlim := tendsto_integral_mul_mul (μ := volume.restrict Q)
    (W := fun x => ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
      (ctaPotential μ c₁ x - ctaPotential μ c₂ x)) (B := B₁ + B₂)
    (by
      have : (fun x => ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
          (ctaPotential μ c₁ x - ctaPotential μ c₂ x)) = fun x => ctaW μ c₁ x - ctaW μ c₂ x :=
        funext hWdiff
      rw [this]; exact (hW₁c.sub hW₂c).aestronglyMeasurable)
    (fun x => by rw [hWdiff]; exact (norm_sub_le _ _).trans (add_le_add (hB₁ x) (hB₂ x)))
    (F := v₁) (G := v₂)
    (fun n => (memLp_mollify_and_integral_sq_le (hεpos n) hu₁).1.restrict Q) (hu₁.restrict Q)
    (fun n => (memLp_mollify_and_integral_sq_le (hεpos n) hu₂).1.restrict Q) (hu₂.restrict Q)
    (hL2 hu₁) (hL2 hu₂)
  exact tendsto_nhds_unique hIlim hI0

end MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D
