/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D

/-!
# Curved CTA CGO pairs from equal weak DtN maps (DKSU rung 3a, 3D)

DKSU rung 3, first half. `DKSUAnisotropicCalderon3D.dksu_cgo_pair_to_attenuated_xray_limit`
takes `τ → ∞` in the CGO identity, but assumes the identity (`hpair0`) and continuous
remainders. The remainders built by `cta_carleman_weak_cgo_exists_3D` are only `L²`. This file:

1. proves a smooth Green identity `∫ v · div(A₀∇φ) = ∫ div(A₀∇v) · φ`
   (`integral_mul_divA_eq`);
2. turns the weak Carleman solution on the doubled box `Q_{2L}` into a very weak `L²(ℝ³)`
   solution `u = 1_{Q_{2L}} e^{τ x₀} (b + r)` of `Δ_g u = q u` on `ball 0 L`, with
   `‖r‖_{L²(e^{2μ})} ≤ (L / |τ|) ‖e^{-τ x₀} (Δ_g - q)(e^{τ x₀} b)‖_{L²(e^{2μ})}`
   (`exists_veryWeak_cta_cgo`);
3. combines it with rung 2 (`cta_weak_dtn_veryWeak_exact`) to get the vanishing CGO identity
   `∫_{Q_L} dq (b₁ + r₁)(b₂ + r₂) e^{2μ} = 0` for every smooth amplitude pair
   (`exists_cta_cgo_pair_identity`);
4. proves the `τ → ∞` limit with `L²` remainders (`cgo_pair_limit_L2`), and the rung 3a
   capstone `cta_dtn_leading_limit_eq_zero`: equal DtN maps and amplitudes with bounded
   weighted `L²` norm and `O(√τ)` Carleman residual force the limit of the leading term to vanish.

Rung 3b (Gaussian-beam amplitudes along geodesics whose leading term tends to `√π` times
an attenuated X-ray integral) is not in this file.

## Honest scope

A standard step of Dos Santos Ferreira–Kenig–Salo–Uhlmann (2009), not new mathematics.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D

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
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.CaccioppoliMollifyDiff3D
open MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D
open MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D

/-! ## Section 1: smooth Green identity for `div(A∇·)` -/

/-- Green's identity on `ℝ³`: `∫ v · Σᵢ ∂ᵢ(aᵢ ∂ᵢ φ) = ∫ (Σᵢ ∂ᵢ(aᵢ ∂ᵢ v)) φ` for `C¹`
coefficients, a `C²` complex `v` and a real `C²` test `φ` with compact support. -/
theorem integral_mul_divA_eq {a : Fin 3 → R3 → ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i))
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, v x * (divA a φ x : ℂ) = ∫ x, divAC a v x * (φ x : ℂ) := by
  have hDφ : ∀ i : Fin 3, ContDiff ℝ 1 (fun z => fderiv ℝ φ z (ev i)) := fun i =>
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDv : ∀ i : Fin 3, ContDiff ℝ 1 (fun z => fderiv ℝ v z (ev i)) := fun i =>
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hψ : ∀ i : Fin 3, ContDiff ℝ 1 (fun z => a i z * fderiv ℝ φ z (ev i)) := fun i =>
    (ha i).mul (hDφ i)
  have hψc : ∀ i : Fin 3, HasCompactSupport (fun z => a i z * fderiv ℝ φ z (ev i)) := fun i =>
    (hasCompactSupport_fderiv_apply hφc (ev i)).mul_left
  have hF : ∀ i : Fin 3, ContDiff ℝ 1 (fun z => (a i z : ℂ) * fderiv ℝ v z (ev i)) := fun i =>
    (Complex.ofRealCLM.contDiff.comp (ha i)).mul (hDv i)
  -- each term
  have hterm : ∀ i : Fin 3,
      ∫ x, v x * ((fderiv ℝ (fun z => a i z * fderiv ℝ φ z (ev i)) x (ev i) : ℝ) : ℂ) =
        ∫ x, fderiv ℝ (fun z => (a i z : ℂ) * fderiv ℝ v z (ev i)) x (ev i) * (φ x : ℂ) := by
    intro i
    have h1 := integral_ofReal_mul_fderiv (hψ i) (hψc i) (hv.of_le (by norm_num)) (ev i)
    have h2 := integral_ofReal_mul_fderiv (hφ.of_le (by norm_num)) hφc (hF i) (ev i)
    have e1 : (∫ x, v x * ((fderiv ℝ (fun z => a i z * fderiv ℝ φ z (ev i)) x (ev i) : ℝ) : ℂ)) =
        -∫ x, ((a i x * fderiv ℝ φ x (ev i) : ℝ) : ℂ) * fderiv ℝ v x (ev i) := by
      rw [h1, neg_neg]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have e2 : (∫ x, ((a i x * fderiv ℝ φ x (ev i) : ℝ) : ℂ) * fderiv ℝ v x (ev i)) =
        ∫ x, ((fderiv ℝ φ x (ev i) : ℝ) : ℂ) * ((a i x : ℂ) * fderiv ℝ v x (ev i)) :=
      integral_congr_ae (Eventually.of_forall fun x => by push_cast; ring)
    rw [e1, e2, ← neg_eq_iff_eq_neg.mpr h2, neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hint_l : ∀ i : Fin 3, Integrable
      (fun x => v x * ((fderiv ℝ (fun z => a i z * fderiv ℝ φ z (ev i)) x (ev i) : ℝ) : ℂ)) := by
    intro i
    have hc : Continuous fun x => fderiv ℝ (fun z => a i z * fderiv ℝ φ z (ev i)) x (ev i) :=
      ((hψ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have := integrable_ofReal_mul_of_hasCompactSupport hc
      (hasCompactSupport_fderiv_apply (hψc i) (ev i)) hv.continuous
    exact this.congr (Eventually.of_forall fun x => by simp only; ring)
  have hint_r : ∀ i : Fin 3, Integrable
      (fun x => fderiv ℝ (fun z => (a i z : ℂ) * fderiv ℝ v z (ev i)) x (ev i) * (φ x : ℂ)) := by
    intro i
    have hc : Continuous fun x => fderiv ℝ (fun z => (a i z : ℂ) * fderiv ℝ v z (ev i)) x (ev i) :=
      ((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have := integrable_ofReal_mul_of_hasCompactSupport hφ.continuous hφc hc
    exact this.congr (Eventually.of_forall fun x => by simp only; ring)
  unfold divA divAC
  simp_rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hint_l i, integral_finsetSum _ fun i _ => hint_r i]
  exact Finset.sum_congr rfl fun i _ => hterm i

/-- The complexified operator on a real function is the real operator. -/
lemma divAC_ofReal {a : Fin 3 → R3 → ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i)) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : R3) :
    divAC a (fun z => (φ z : ℂ)) x = (divA a φ x : ℂ) := by
  have hfd : ∀ (g : R3 → ℝ), Differentiable ℝ g → ∀ z,
      fderiv ℝ (fun y => (g y : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ g z) := fun g hg z =>
    (Complex.ofRealCLM.hasFDerivAt.comp z (hg z).hasFDerivAt).fderiv
  have hrow : ∀ i : Fin 3, (fun z => (a i z : ℂ) * fderiv ℝ (fun y => (φ y : ℂ)) z (ev i)) =
      fun z => ((a i z * fderiv ℝ φ z (ev i) : ℝ) : ℂ) := by
    intro i; funext z
    rw [hfd φ (hφ.differentiable (by norm_num)) z]
    simp
  unfold divAC divA
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrow i, hfd _ (((ha i).mul ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const)).differentiable one_ne_zero) x]
  simp

/-- `divA a φ` vanishes off the support of `φ`. -/
lemma divA_eq_zero_of_notMem_tsupport {a : Fin 3 → R3 → ℝ} {φ : R3 → ℝ} {x : R3}
    (hx : x ∉ tsupport φ) : divA a φ x = 0 := by
  have hev : (fun z => φ z) =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd : ∀ᶠ z in 𝓝 x, fderiv ℝ φ z = 0 := by
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq.trans (fderiv_const_apply 0)
  unfold divA
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (fun z => a i z * fderiv ℝ φ z (ev i)) =ᶠ[𝓝 x] fun _ => 0 :=
    hfd.mono fun z hz => by simp [hz]
  rw [this.fderiv_eq]; simp

/-! ## Section 2: the doubled box, weights and `L²` bookkeeping -/

lemma coord_eq_inner (x : R3) (k : Fin 3) : x k = ⟪b3 k, x⟫ := by
  simp [b3, EuclideanSpace.inner_single_left]

/-- `ball 0 L ⊆ Q_{2L}`. -/
lemma ball_subset_boxSetND_two {L : ℝ} : ball (0 : R3) L ⊆ boxSetND b3 (2 * L) := fun x hx k => by
  rw [mem_ball, dist_zero_right] at hx
  have hk : |x k| ≤ ‖x‖ := by
    simpa using PiLp.norm_apply_le x k
  rw [← coord_eq_inner]
  constructor <;> [linarith [(abs_le.mp hk).1, neg_abs_le (x k), le_abs_self (x k)];
    linarith [le_abs_self (x k)]]

/-- A box face point lies outside `ball 0 L` when its fixed coordinate is `± L`. -/
lemma boxPoint_notMem_ball {L t : ℝ} (ht : |t| = L) (j : Fin 3) (y : Fin 2 → ℝ) :
    boxPoint b3 j t y ∉ ball (0 : R3) L := by
  rw [mem_ball, dist_zero_right, not_lt]
  have h := abs_real_inner_le_norm (b3 j) (boxPoint b3 j t y)
  rw [boxPoint_inner_same, (b3).orthonormal.1 j, one_mul, ht] at h
  exact h

lemma isFiniteMeasure_restrict_box (L : ℝ) : IsFiniteMeasure (volume.restrict (boxSetND b3 L)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  rcases le_or_gt L 0 with hL | hL
  · have : boxSetND b3 L = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx; have := hx 0; rw [mem_Ioc] at this; linarith [this.1, this.2]
    simp [this]
  · exact (measure_mono (boxSetND_subset_closedBall hL)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top

/-- Continuous functions are in `L²(Q_L)`. -/
lemma memLp_box_of_continuous {L : ℝ} (hL : 0 < L) {h : R3 → ℂ} (hh : Continuous h) :
    MemLp h 2 (volume.restrict (boxSetND b3 L)) :=
  (memLp_restrict_of_continuous (isCompact_closedBall (0 : R3) (22 * L / 25)) hh).mono_measure
    (Measure.restrict_mono (boxSetND_subset_closedBall hL) le_rfl)

/-- A continuous function is bounded on `Q_L`. -/
lemma exists_bound_box {L : ℝ} (hL : 0 < L) {h : R3 → ℝ} (hh : Continuous h) :
    ∃ C, ∀ x ∈ boxSetND b3 L, |h x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) (22 * L / 25)).exists_bound_of_continuousOn
    hh.continuousOn
  exact ⟨C, fun x hx => by simpa using hC x (boxSetND_subset_closedBall hL hx)⟩

/-- A continuous multiplier keeps `L²(Q_L)`. -/
lemma memLp_box_mul {L : ℝ} (hL : 0 < L) {m f : R3 → ℂ} (hm : Continuous m)
    (hf : MemLp f 2 (volume.restrict (boxSetND b3 L))) :
    MemLp (fun x => m x * f x) 2 (volume.restrict (boxSetND b3 L)) := by
  obtain ⟨C, hC⟩ := exists_bound_box hL hm.norm
  refine hf.of_le_mul (c := C) (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' (measurableSet_boxSetND b3 L)).mpr (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC x hx)) (norm_nonneg _)

lemma exp_two_mul_eq_sq (z : ℝ) : Real.exp (2 * z) = Real.exp z ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

lemma continuous_expμ {μ : R2 → ℝ} (hμ : Continuous μ) :
    Continuous (fun x : R3 => Real.exp (μ (yz2 x))) :=
  Real.continuous_exp.comp (hμ.comp contDiff_yz2.continuous)

lemma continuous_exp_x0 (τ : ℝ) : Continuous (fun x : R3 => Complex.exp (((τ * x 0 : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous))

lemma continuous_ctaLaplacian {μ : R2 → ℝ} (hμ : Continuous μ) {v : R3 → ℂ}
    (hv : ContDiff ℝ 2 v) : Continuous (ctaLaplacian μ v) := by
  have hd : ∀ j : Fin 3, Continuous (dirDeriv b3 j (dirDeriv b3 j v)) := fun j =>
    ((contDiff_dirDeriv b3 j hv).continuous_fderiv one_ne_zero).clm_apply continuous_const
  unfold ctaLaplacian
  exact (hd 0).add ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (hμ.comp contDiff_yz2.continuous)))).mul ((hd 1).add (hd 2)))

/-! ## Section 3: the Carleman weak CGO is a very weak solution -/

lemma contDiff_ctaDiag {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) (i : Fin 3) :
    ContDiff ℝ 1 (ctaDiag μ i) := by
  by_cases hi : i = 0
  · have : ctaDiag μ i = fun x => Real.exp (2 * μ (yz2 x)) := funext fun x => by simp [ctaDiag, hi]
    rw [this]; exact (contDiff_expμ hμ).of_le one_le_two
  · have : ctaDiag μ i = fun _ => 1 := funext fun x => by simp [ctaDiag, hi]
    rw [this]; exact contDiff_const

/-- `e^{2μ} Δ_g v = div(A₀ ∇ v)`. -/
lemma expμ_mul_ctaLaplacian {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {v : R3 → ℂ}
    (hv : ContDiff ℝ 2 v) (x : R3) :
    ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaLaplacian μ v x = divAC (ctaDiag μ) v x := by
  rw [← divAnisoOpND_cta_unit_eq (hμ.of_le one_le_two) hv x]
  exact divAnisoOpND_cta_eq_divAC μ v x

/-- Real version: `e^{2μ} Δ_g φ = div(A₀ ∇ φ)` for real `φ`. -/
lemma expμ_mul_ctaLaplacian_ofReal {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : R3) :
    ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaLaplacian μ (fun y => (φ y : ℂ)) x =
      (divA (ctaDiag μ) φ x : ℂ) := by
  rw [expμ_mul_ctaLaplacian hμ (show ContDiff ℝ 2 (fun y => (φ y : ℂ)) from
    Complex.ofRealCLM.contDiff.comp hφ) x]
  exact divAC_ofReal (contDiff_ctaDiag hμ) hφ x

lemma exp_neg_mul_exp (z : ℝ) :
    Complex.exp (((-z : ℝ) : ℂ)) * Complex.exp ((z : ℝ) : ℂ) = 1 := by
  rw [← Complex.exp_add]; push_cast; simp

/-- A function times a real test function vanishes near points off the test's support. -/
lemma mul_ofReal_eventuallyEq_zero {g : R3 → ℂ} {φ : R3 → ℝ} {p : R3} (hp : p ∉ tsupport φ) :
    (fun x => g x * (φ x : ℂ)) =ᶠ[𝓝 p] fun _ => 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hp).mono fun x hx => by simp [hx]

/-- **Carleman weak CGO ⇒ very weak solution.** For `C²` `v` (think `v = e^{τ x₀} b`), the
remainder `r` of `cta_carleman_weak_cgo_exists_3D` on the doubled box `Q_{2L}` (with `-τ` and
`conj q`), rescaled by `e^{-μ}` and conjugated, makes
`u = 1_{Q_{2L}} (v + e^{τ x₀} r)` a very weak solution of `Δ_g u = q u` on `ball 0 L`, with
`‖r‖_{L²(e^{2μ})} ≤ (L / |τ|) ‖e^{-τ x₀} (Δ_g v - q v)‖_{L²(e^{2μ})}`. -/
theorem exists_veryWeak_cta_cgo {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {q : R3 → ℂ} (hq : Continuous q)
    (hq_bd : ∀ x ∈ boxSetND b3 (2 * L), ‖q x‖ ≤ M) {τ : ℝ} (hτ : τ ≠ 0)
    (hτ_big : L * M ≤ |τ|) {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) :
    ∃ r : R3 → ℂ, MemLp r 2 (volume.restrict (boxSetND b3 (2 * L))) ∧
      Real.sqrt (∫ x in boxSetND b3 (2 * L), ‖r x‖ ^ 2 * Real.exp (2 * μ (yz2 x))) ≤
        L / |τ| * Real.sqrt (∫ x in boxSetND b3 (2 * L),
          ‖Complex.exp (((-(τ * x 0) : ℝ) : ℂ)) * (ctaLaplacian μ v x - q x * v x)‖ ^ 2 *
            Real.exp (2 * μ (yz2 x))) ∧
      IsVeryWeakCTASol (ball 0 L) μ q ((boxSetND b3 (2 * L)).indicator
        (fun x => v x + Complex.exp (((τ * x 0 : ℝ) : ℂ)) * r x)) := by
  set Q2 : Set R3 := boxSetND b3 (2 * L) with hQ2
  set ν : Measure R3 := volume.restrict Q2 with hν
  have hQm : MeasurableSet Q2 := measurableSet_boxSetND b3 _
  have h2L : 0 < 2 * L := by positivity
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_box _
  set E : R3 → ℝ := fun x => Real.exp (μ (yz2 x)) with hE
  have hE_c : Continuous E := continuous_expμ hμ.continuous
  have hE_pos : ∀ x, 0 < E x := fun x => Real.exp_pos _
  have hE2 : ∀ x, Real.exp (2 * μ (yz2 x)) = E x ^ 2 := fun x => exp_two_mul_eq_sq _
  set S : R3 → ℂ := fun x =>
    Complex.exp (((-(τ * x 0) : ℝ) : ℂ)) * (ctaLaplacian μ v x - q x * v x) with hS
  have hS_c : Continuous S := by
    have h := continuous_exp_x0 (-τ)
    refine (h.congr fun x => by push_cast; ring_nf).mul
      ((continuous_ctaLaplacian hμ.continuous hv).sub (hq.mul hv.continuous))
  set F : R3 → ℂ := fun x => -((E x : ℂ) * star (S x)) with hF
  have hF_c : Continuous F :=
    ((Complex.continuous_ofReal.comp hE_c).mul (continuous_star.comp hS_c)).neg
  have hF_m : MemLp F 2 ν := memLp_box_of_continuous h2L hF_c
  obtain ⟨r₀, hr₀n, hr₀⟩ := cta_carleman_weak_cgo_exists_3D (L := 2 * L) (M_q := M) h2L hM hμ
    (q := fun x => star (q x)) (continuous_star.comp hq)
    (fun x hx => by simpa using hq_bd x hx) (τ := -τ) (neg_ne_zero.mpr hτ)
    (by rw [abs_neg]; linarith [show 2 * L / 2 * M = L * M by ring]) (hF_m.toLp F)
  set r : R3 → ℂ := fun x => ((E x)⁻¹ : ℂ) * star ((r₀ : R3 → ℂ) x) with hr
  have hEi_c : Continuous fun x => ((E x : ℂ))⁻¹ :=
    (Complex.continuous_ofReal.comp hE_c).inv₀ fun x => by simpa using (hE_pos x).ne'
  have hr_m : MemLp r 2 ν := memLp_box_mul h2L hEi_c (Lp.memLp r₀).star
  refine ⟨r, hr_m, ?_, ?_⟩
  · -- the norm bound
    have hnr : ∫ x in Q2, ‖r x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) = ‖r₀‖ ^ 2 := by
      have hpt : ∀ x, ‖r x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) = ‖(r₀ : R3 → ℂ) x‖ ^ 2 := fun x => by
        have hn : ‖r x‖ = (E x)⁻¹ * ‖(r₀ : R3 → ℂ) x‖ := by
          simp only [hr, norm_mul, norm_inv, norm_star, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hE_pos x)]
        rw [hn, hE2]
        field_simp [(hE_pos x).ne']
      simp_rw [hpt]
      rw [integral_norm_sq_eq_toReal_sq (Lp.memLp r₀), Lp.norm_def]
    have hnf : ‖hF_m.toLp F‖ ^ 2 = ∫ x in Q2, ‖S x‖ ^ 2 * Real.exp (2 * μ (yz2 x)) := by
      rw [Lp.norm_toLp, ← integral_norm_sq_eq_toReal_sq hF_m]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hF, norm_neg, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hE_pos x), hE2]
      ring
    rw [hnr, Real.sqrt_sq (norm_nonneg _), ← hnf, Real.sqrt_sq (norm_nonneg _)]
    refine hr₀n.trans_eq ?_
    rw [abs_neg]; congr 1; field_simp
  · -- the very weak equation
    intro φ hφ hφc hsupp
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    set eτ : R3 → ℂ := fun x => Complex.exp (((τ * x 0 : ℝ) : ℂ)) with heτ
    set e2 : R3 → ℂ := fun x => ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) with he2
    set g : R3 → ℂ := fun x => (divA (ctaDiag μ) φ x : ℂ) with hg
    set φC : R3 → ℂ := fun x => (φ x : ℂ) with hφC
    have heτ_c : Continuous eτ := continuous_exp_x0 τ
    have he2_c : Continuous e2 := Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)))
    have hφC_c : Continuous φC := Complex.continuous_ofReal.comp hφ.continuous
    have hg_c : Continuous g :=
      (continuous_divAC (contDiff_ctaDiag hμ) (Complex.ofRealCLM.contDiff.comp hφ2)).congr
        fun x => divAC_ofReal (contDiff_ctaDiag hμ) hφ2 x
    have hdv_c : Continuous (divAC (ctaDiag μ) v) := continuous_divAC (contDiff_ctaDiag hμ) hv
    -- the test function of the Carleman identity
    set w : R3 → ℂ := fun x => eτ x * φC x with hw
    have heτ_d : ContDiff ℝ 3 eτ := Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff))
    have hw_d : ContDiff ℝ 3 w :=
      heτ_d.mul (Complex.ofRealCLM.contDiff.comp (hφ.of_le (WithTop.coe_le_coe.mpr le_top)))
    have hface : ∀ p : R3, p ∉ ball (0 : R3) L → w p = 0 ∧ dirDeriv b3 0 w p = 0 := by
      intro p hp
      have hev := mul_ofReal_eventuallyEq_zero (g := eτ) (fun h => hp (hsupp h))
      refine ⟨hev.eq_of_nhds, ?_⟩
      unfold dirDeriv; rw [hev.fderiv_eq]; simp
    have hL1 : |2 * L / 2| = L := by rw [show 2 * L / 2 = L by ring, abs_of_pos hL]
    have hL2 : |-(2 * L) / 2| = L := by
      rw [show -(2 * L) / 2 = -L by ring, abs_neg, abs_of_pos hL]
    have hwB : VanishesCarlemanBdry (2 * L) w :=
      ⟨fun j y _ => ⟨(hface _ (boxPoint_notMem_ball hL1 j y)).1,
          (hface _ (boxPoint_notMem_ball hL2 j y)).1⟩,
        fun y _ => ⟨(hface _ (boxPoint_notMem_ball hL1 0 y)).2,
          (hface _ (boxPoint_notMem_ball hL2 0 y)).2⟩⟩
    have hcar := hr₀ w hw_d hwB
    -- pointwise forms of the two sides
    have hP : ∀ x, ctaCarlemanOp μ (-τ) w x = eτ x * ctaLaplacian μ φC x := fun x => by
      have h := ctaCarlemanOp_conj_eq μ (-τ) (hw_d.of_le (by norm_num)) x
      have hfun : (fun y => Complex.exp (((-τ * y 0 : ℝ) : ℂ)) * w y) = φC := funext fun y => by
        simp only [hw, heτ, ← mul_assoc]
        rw [← Complex.exp_add]; push_cast; ring_nf; simp
      rw [hfun, show -(-τ * x 0) = τ * x 0 by ring] at h
      exact h.symm
    have hLpt : ∀ x, star ((r₀ : R3 → ℂ) x) * (((Real.exp (μ (yz2 x)) : ℝ) : ℂ) *
        (ctaCarlemanOp μ (-τ) w x - star (star (q x)) * w x)) =
        r x * eτ x * (g x - e2 x * q x * φC x) := fun x => by
      have hsr : star ((r₀ : R3 → ℂ) x) = (E x : ℂ) * r x := by
        simp only [hr]; field_simp [show (E x : ℂ) ≠ 0 by exact_mod_cast (hE_pos x).ne']
      have hgx : g x = e2 x * ctaLaplacian μ φC x :=
        (expμ_mul_ctaLaplacian_ofReal hμ hφ2 x).symm
      rw [show ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) = (E x : ℂ) from rfl, hP, hsr, star_star, hgx]
      simp only [he2, hE2, hw]
      push_cast; ring
    have hRpt : ∀ x, star (F x) * (((Real.exp (μ (yz2 x)) : ℝ) : ℂ) * w x) =
        -((divAC (ctaDiag μ) v x - e2 x * q x * v x) * φC x) := fun x => by
      rw [← expμ_mul_ctaLaplacian hμ hv x,
        show ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) = (E x : ℂ) from rfl]
      have h1 := exp_neg_mul_exp (τ * x 0)
      simp only [hF, hS, hw, heτ, he2, hE2, star_neg, star_mul', Complex.star_def,
        Complex.conj_ofReal, Complex.conj_conj]
      push_cast at h1 ⊢
      linear_combination (-((E x : ℂ)) ^ 2 * (ctaLaplacian μ v x - q x * v x) * φC x) * h1
    have hcar' : ∫ x in Q2, r x * eτ x * (g x - e2 x * q x * φC x) =
        -∫ x in Q2, (divAC (ctaDiag μ) v x - e2 x * q x * v x) * φC x := by
      rw [← integral_neg]
      have h := hcar
      rw [integral_congr_ae (Eventually.of_forall hLpt)] at h
      rw [h]
      refine integral_congr_ae ((hF_m.coeFn_toLp).mono fun x hx => ?_)
      simp only
      rw [hx, hRpt]
    -- Green's identity, restricted to `Q_{2L}`
    have hsuppQ : tsupport φ ⊆ Q2 := hsupp.trans ball_subset_boxSetND_two
    have hoff : ∀ x ∉ Q2, φ x = 0 ∧ divA (ctaDiag μ) φ x = 0 := fun x hx =>
      ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (hsuppQ h)),
        divA_eq_zero_of_notMem_tsupport (fun h => hx (hsuppQ h))⟩
    have hG := integral_mul_divA_eq (contDiff_ctaDiag hμ) hv hφ2 hφc
    have hG' : ∫ x in Q2, v x * g x = ∫ x in Q2, divAC (ctaDiag μ) v x * φC x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [hg, (hoff x hx).2],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [hφC, (hoff x hx).1]]
      exact hG
    -- integrability on `Q_{2L}`
    have hint_c : ∀ {h : R3 → ℂ}, Continuous h → Integrable h ν := fun hh =>
      (memLp_box_of_continuous h2L hh).integrable one_le_two
    have hint_r : ∀ {m : R3 → ℂ}, Continuous m → Integrable (fun x => m x * r x) ν := fun hm =>
      (memLp_box_mul h2L hm hr_m).integrable one_le_two
    have I1 : Integrable (fun x => v x * g x) ν := hint_c (hv.continuous.mul hg_c)
    have I2 : Integrable (fun x => eτ x * r x * g x) ν :=
      (hint_r (heτ_c.mul hg_c)).congr 
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    have I3 : Integrable (fun x => e2 x * q x * v x * φC x) ν :=
      hint_c (((he2_c.mul hq).mul hv.continuous).mul hφC_c)
    have I4 : Integrable (fun x => e2 x * q x * (eτ x * r x) * φC x) ν :=
      (hint_r (((he2_c.mul hq).mul heτ_c).mul hφC_c)).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    have I5 : Integrable (fun x => divAC (ctaDiag μ) v x * φC x) ν := hint_c (hdv_c.mul hφC_c)
    have eL : ∫ x in Q2, (v x + eτ x * r x) * g x =
        (∫ x in Q2, v x * g x) + ∫ x in Q2, eτ x * r x * g x := by
      rw [← integral_add I1 I2]; congr 1; funext x; ring
    have eR : ∫ x in Q2, e2 x * q x * (v x + eτ x * r x) * φC x =
        (∫ x in Q2, e2 x * q x * v x * φC x) + ∫ x in Q2, e2 x * q x * (eτ x * r x) * φC x := by
      rw [← integral_add I3 I4]; congr 1; funext x; ring
    have eC : ∫ x in Q2, r x * eτ x * (g x - e2 x * q x * φC x) =
        (∫ x in Q2, eτ x * r x * g x) - ∫ x in Q2, e2 x * q x * (eτ x * r x) * φC x := by
      rw [← integral_sub I2 I4]; congr 1; funext x; ring
    have eD : ∫ x in Q2, (divAC (ctaDiag μ) v x - e2 x * q x * v x) * φC x =
        (∫ x in Q2, divAC (ctaDiag μ) v x * φC x) - ∫ x in Q2, e2 x * q x * v x * φC x := by
      rw [← integral_sub I5 I3]; congr 1; funext x; ring
    -- the very weak equation, as set integrals over `Q_{2L}`
    have hUL : ∫ x, (Q2.indicator (fun x => v x + eτ x * r x)) x * g x =
        ∫ x in Q2, (v x + eτ x * r x) * g x := by
      rw [← integral_indicator hQm]; congr 1; funext x
      by_cases hx : x ∈ Q2 <;> simp [Set.indicator, hx]
    have hUR : ∫ x, e2 x * q x * (Q2.indicator (fun x => v x + eτ x * r x)) x * φC x =
        ∫ x in Q2, e2 x * q x * (v x + eτ x * r x) * φC x := by
      rw [← integral_indicator hQm]; congr 1; funext x
      by_cases hx : x ∈ Q2 <;> simp [Set.indicator, hx]
    simp only [Pi.zero_apply, zero_mul, integral_zero, Finset.sum_const_zero, sub_zero, neg_mul,
      integral_neg, neg_neg]
    change ∫ x, (Q2.indicator (fun x => v x + eτ x * r x)) x * g x =
      ∫ x, e2 x * q x * (Q2.indicator (fun x => v x + eτ x * r x)) x * φC x
    rw [hUL, hUR, eL, eR]
    rw [eC, eD] at hcar'
    linear_combination hcar' + hG'

/-! ## Section 4: the weighted Cauchy–Schwarz pairing and the `L²` `τ → ∞` limit -/

/-- The weighted `L²(Q_L, e^{2μ} dx)` norm. -/
noncomputable def wNorm (L : ℝ) (μ : R2 → ℝ) (f : R3 → ℂ) : ℝ :=
  Real.sqrt (∫ x in boxSetND b3 L, ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x)))

lemma integrable_norm_sq_mul_exp {L : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : Continuous μ)
    {f : R3 → ℂ} (hf : MemLp f 2 (volume.restrict (boxSetND b3 L))) :
    Integrable (fun x => ‖f x‖ ^ 2 * Real.exp (2 * μ (yz2 x)))
      (volume.restrict (boxSetND b3 L)) := by
  have hEf := memLp_box_mul hL (Complex.continuous_ofReal.comp (continuous_expμ hμ)) hf
  have h := hEf.integrable_norm_rpow (by norm_num) (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Function.comp_apply, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), exp_two_mul_eq_sq]
  ring

/-- **Weighted Cauchy–Schwarz on `Q_L`.** For `L²(Q_L)` functions `f, g` and `|dq| ≤ M`,
`dq f g e^{2μ}` is integrable and `|∫ dq f g e^{2μ}| ≤ M ‖f‖_{L²(e^{2μ})} ‖g‖_{L²(e^{2μ})}`. -/
theorem weighted_pairing_le {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) {μ : R2 → ℝ} (hμ : Continuous μ)
    {dq : R3 → ℂ} (hdq : Continuous dq) (hdq_bd : ∀ x ∈ boxSetND b3 L, ‖dq x‖ ≤ M)
    {f g : R3 → ℂ} (hf : MemLp f 2 (volume.restrict (boxSetND b3 L)))
    (hg : MemLp g 2 (volume.restrict (boxSetND b3 L))) :
    Integrable (fun x => dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
        (volume.restrict (boxSetND b3 L)) ∧
      ‖∫ x in boxSetND b3 L, dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤
        M * wNorm L μ f * wNorm L μ g := by
  set Q : Set R3 := boxSetND b3 L
  set ν : Measure R3 := volume.restrict Q
  have hQm : MeasurableSet Q := measurableSet_boxSetND b3 L
  set E : R3 → ℂ := fun x => ((Real.exp (μ (yz2 x)) : ℝ) : ℂ)
  have hE_c : Continuous E := Complex.continuous_ofReal.comp (continuous_expμ hμ)
  have hF := memLp_box_mul hL hE_c hf
  have hG := memLp_box_mul hL hE_c hg
  have hFG : Integrable (fun x => E x * f x * (E x * g x)) ν := by
    have := hF.integrable_mul hG
    exact this.congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply])
  have hpt : ∀ x, dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) =
      dq x * (E x * f x * (E x * g x)) := fun x => by
    simp only [E, exp_two_mul_eq_sq]; push_cast; ring
  have hint : Integrable (fun x => dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) ν := by
    simp_rw [hpt]
    obtain ⟨C, hC⟩ := exists_bound_box hL hdq.norm
    refine hFG.bdd_mul (c := C) hdq.aestronglyMeasurable ?_
    exact (ae_restrict_iff' hQm).mpr (Eventually.of_forall fun x hx =>
      (le_abs_self _).trans (hC x hx))
  refine ⟨hint, ?_⟩
  have hnorm_le : ∫ x in Q, ‖dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤
      M * ∫ x in Q, ‖E x * f x‖ * ‖E x * g x‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint.norm ?_ hQm fun x hx => ?_
    · exact (hF.norm.integrable_mul hG.norm).const_mul M |>.congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply])
    · rw [hpt, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hdq_bd x hx) (by positivity)
  have hhol := integral_mul_norm_le_Lp_mul_Lq (μ := ν) (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (by simpa using hF) (by simpa using hG)
  have hsq : ∀ (h : R3 → ℂ), (∫ x in Q, ‖E x * h x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = wNorm L μ h := by
    intro h
    rw [← Real.sqrt_eq_rpow, wNorm]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Real.rpow_two, norm_mul, E, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), exp_two_mul_eq_sq]
    ring
  rw [hsq, hsq] at hhol
  calc ‖∫ x in Q, dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖
      ≤ ∫ x in Q, ‖dq x * f x * g x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ M * ∫ x in Q, ‖E x * f x‖ * ‖E x * g x‖ := hnorm_le
    _ ≤ M * (wNorm L μ f * wNorm L μ g) := mul_le_mul_of_nonneg_left hhol hM
    _ = M * wNorm L μ f * wNorm L μ g := by ring

/-- **`τ → ∞` limit of a CGO pair with `L²` remainders.** If eventually the CGO identity
`∫_{Q_L} dq (b₁ + r₁)(b₂ + r₂) e^{2μ} = 0` holds, `‖b_j‖_{L²(e^{2μ})} ≤ B` and
`‖r_j‖_{L²(e^{2μ})} ≤ C_r / √τ`, and the leading term tends to `ℓ`, then `ℓ = 0`.
Unlike `dksu_cgo_pair_to_attenuated_xray_limit`, the remainders need only be in `L²(Q_L)`. -/
theorem cgo_pair_limit_L2 {L M B C_r : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hB : 0 ≤ B) (hCr : 0 ≤ C_r)
    {μ : R2 → ℝ} (hμ : Continuous μ) {dq : R3 → ℂ} (hdq : Continuous dq)
    (hdq_bd : ∀ x ∈ boxSetND b3 L, ‖dq x‖ ≤ M) {b₁ b₂ r₁ r₂ : ℝ → R3 → ℂ}
    (hmem : ∀ᶠ τ in atTop, MemLp (b₁ τ) 2 (volume.restrict (boxSetND b3 L)) ∧
      MemLp (b₂ τ) 2 (volume.restrict (boxSetND b3 L)) ∧
      MemLp (r₁ τ) 2 (volume.restrict (boxSetND b3 L)) ∧
      MemLp (r₂ τ) 2 (volume.restrict (boxSetND b3 L)))
    (hpair0 : ∀ᶠ τ in atTop, ∫ x in boxSetND b3 L,
      dq x * (b₁ τ x + r₁ τ x) * (b₂ τ x + r₂ τ x) * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) = 0)
    (hb : ∀ᶠ τ in atTop, wNorm L μ (b₁ τ) ≤ B ∧ wNorm L μ (b₂ τ) ≤ B)
    (hr : ∀ᶠ τ in atTop, wNorm L μ (r₁ τ) ≤ C_r / Real.sqrt τ ∧
      wNorm L μ (r₂ τ) ≤ C_r / Real.sqrt τ)
    {ℓ : ℂ} (hlead : Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
      dq x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) atTop (𝓝 ℓ)) :
    ℓ = 0 := by
  set lead : ℝ → ℂ := fun τ => ∫ x in boxSetND b3 L,
    dq x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)
  have hbound : ∀ᶠ τ in atTop, ‖lead τ‖ ≤ M * (2 * B * C_r + C_r ^ 2) / Real.sqrt τ := by
    filter_upwards [hmem, hpair0, hb, hr, eventually_ge_atTop (1 : ℝ)] with τ hm hp hbτ hrτ hτ1
    obtain ⟨m₁, m₂, n₁, n₂⟩ := hm
    have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (by linarith)
    have hsq1 : 1 ≤ Real.sqrt τ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ1
    have P := fun {f g : R3 → ℂ} (hf : MemLp f 2 (volume.restrict (boxSetND b3 L)))
      (hg : MemLp g 2 (volume.restrict (boxSetND b3 L))) =>
      weighted_pairing_le hL hM hμ hdq hdq_bd hf hg
    obtain ⟨i11, _⟩ := P m₁ m₂
    obtain ⟨i12, e12⟩ := P m₁ n₂
    obtain ⟨i21, e21⟩ := P n₁ m₂
    obtain ⟨i22, e22⟩ := P n₁ n₂
    have hsplit : (∫ x in boxSetND b3 L,
        dq x * (b₁ τ x + r₁ τ x) * (b₂ τ x + r₂ τ x) * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) =
        lead τ + (∫ x in boxSetND b3 L,
          dq x * b₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) +
        (∫ x in boxSetND b3 L, dq x * r₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) +
        (∫ x in boxSetND b3 L, dq x * r₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) := by
      set e : R3 → ℂ := fun x => ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)
      have j2 : Integrable (fun x => dq x * b₁ τ x * b₂ τ x * e x +
          dq x * b₁ τ x * r₂ τ x * e x) (volume.restrict (boxSetND b3 L)) := i11.add i12
      have j3 : Integrable (fun x => dq x * b₁ τ x * b₂ τ x * e x +
          dq x * b₁ τ x * r₂ τ x * e x + dq x * r₁ τ x * b₂ τ x * e x)
          (volume.restrict (boxSetND b3 L)) := j2.add i21
      have hc : (∫ x in boxSetND b3 L, dq x * (b₁ τ x + r₁ τ x) * (b₂ τ x + r₂ τ x) * e x) =
          ∫ x in boxSetND b3 L, (dq x * b₁ τ x * b₂ τ x * e x + dq x * b₁ τ x * r₂ τ x * e x +
            dq x * r₁ τ x * b₂ τ x * e x + dq x * r₁ τ x * r₂ τ x * e x) :=
        integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
      rw [hc, integral_add j3 i22, integral_add j2 i21, integral_add i11 i12]
    rw [hp] at hsplit
    have hlead_eq : lead τ = -((∫ x in boxSetND b3 L,
          dq x * b₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) +
        (∫ x in boxSetND b3 L, dq x * r₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) +
        (∫ x in boxSetND b3 L, dq x * r₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))) := by
      linear_combination -hsplit
    have hw0 : ∀ f, 0 ≤ wNorm L μ f := fun f => Real.sqrt_nonneg _
    have k12 : M * wNorm L μ (b₁ τ) * wNorm L μ (r₂ τ) ≤ M * B * (C_r / Real.sqrt τ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbτ.1 hM) hrτ.2 (hw0 _) (by positivity)
    have k21 : M * wNorm L μ (r₁ τ) * wNorm L μ (b₂ τ) ≤ M * (C_r / Real.sqrt τ) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrτ.1 hM) hbτ.2 (hw0 _) (by positivity)
    have k22 : M * wNorm L μ (r₁ τ) * wNorm L μ (r₂ τ) ≤
        M * (C_r / Real.sqrt τ) * (C_r / Real.sqrt τ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrτ.1 hM) hrτ.2 (hw0 _) (by positivity)
    have hcc : C_r / Real.sqrt τ * (C_r / Real.sqrt τ) ≤ C_r ^ 2 / Real.sqrt τ := by
      rw [div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hsq (by nlinarith)
    rw [hlead_eq, norm_neg]
    calc _ ≤ ‖∫ x in boxSetND b3 L,
            dq x * b₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ +
          ‖∫ x in boxSetND b3 L, dq x * r₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ +
          ‖∫ x in boxSetND b3 L, dq x * r₁ τ x * r₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ :=
          norm_add₃_le
      _ ≤ M * B * (C_r / Real.sqrt τ) + M * (C_r / Real.sqrt τ) * B +
          M * (C_r ^ 2 / Real.sqrt τ) := by
          have := mul_le_mul_of_nonneg_left hcc hM
          linarith [e12.trans k12, e21.trans k21, e22.trans k22,
            show M * (C_r / Real.sqrt τ) * (C_r / Real.sqrt τ) =
              M * (C_r / Real.sqrt τ * (C_r / Real.sqrt τ)) by ring]
      _ = M * (2 * B * C_r + C_r ^ 2) / Real.sqrt τ := by ring
  have hzero : Tendsto lead atTop (𝓝 0) := by
    have hlim : Tendsto (fun τ : ℝ => M * (2 * B * C_r + C_r ^ 2) / Real.sqrt τ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop)
    exact squeeze_zero_norm' hbound hlim
  exact tendsto_nhds_unique hlead hzero

/-! ## Section 5: the CGO identity from equal DtN maps, and the rung 3a capstone -/

lemma boxSetND_subset_two {L : ℝ} (hL : 0 < L) : boxSetND b3 L ⊆ boxSetND b3 (2 * L) :=
  fun _ hx => (isCompact_closure_box_sub hL).trans ball_subset_boxSetND_two hx

lemma contDiff_exp_x0_mul (τ : ℝ) {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (fun x => Complex.exp (((τ * x 0 : ℝ) : ℂ)) * b x) :=
  (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff))).mul hb

/-- The conjugated residual of `v = e^{τ x₀} b` is the Carleman residual `P_τ b - q b`. -/
lemma conj_residual_eq (μ : R2 → ℝ) (τ : ℝ) {q b : R3 → ℂ} (hb : ContDiff ℝ 2 b) (x : R3) :
    Complex.exp (((-(τ * x 0) : ℝ) : ℂ)) *
        (ctaLaplacian μ (fun y => Complex.exp (((τ * y 0 : ℝ) : ℂ)) * b y) x -
          q x * (Complex.exp (((τ * x 0 : ℝ) : ℂ)) * b x)) =
      ctaCarlemanOp μ τ b x - q x * b x := by
  rw [mul_sub, ctaCarlemanOp_conj_eq μ τ hb x]
  have h1 := exp_neg_mul_exp (τ * x 0)
  linear_combination (-(q x * b x)) * h1

/-- **The CGO identity from equal weak DtN maps.** Under the hypotheses of rung 2's
`cta_weak_dtn_veryWeak_exact`, for `L |q_{c_j}| ≤ L M ≤ |τ|` on `Q_{2L}` and ANY `C²` amplitudes
`b₁, b₂`, there are remainders `r₁, r₂ ∈ L²(Q_{2L})` with
`‖r₁‖ ≤ (L / |τ|) ‖P_τ b₁ - q_{c₁} b₁‖`, `‖r₂‖ ≤ (L / |τ|) ‖P_{-τ} b₂ - q_{c₂} b₂‖`
(weighted `L²(Q_{2L}, e^{2μ})` norms) and
`∫_{Q_L} (q_{c₁} - q_{c₂}) (b₁ + r₁)(b₂ + r₂) e^{2μ} = 0`: AH34's `hpair0`. -/
theorem exists_cta_cgo_pair_identity {R L c_min C_max M : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM : 0 ≤ M)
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
    (hq₁ : Continuous (ctaPotential μ c₁)) (hq₂ : Continuous (ctaPotential μ c₂))
    (hq₁_bd : ∀ x ∈ boxSetND b3 (2 * L), ‖ctaPotential μ c₁ x‖ ≤ M)
    (hq₂_bd : ∀ x ∈ boxSetND b3 (2 * L), ‖ctaPotential μ c₂ x‖ ≤ M)
    {τ : ℝ} (hτ : τ ≠ 0) (hτ_big : L * M ≤ |τ|)
    {b₁ b₂ : R3 → ℂ} (hb₁ : ContDiff ℝ 2 b₁) (hb₂ : ContDiff ℝ 2 b₂) :
    ∃ r₁ r₂ : R3 → ℂ, MemLp r₁ 2 (volume.restrict (boxSetND b3 (2 * L))) ∧
      MemLp r₂ 2 (volume.restrict (boxSetND b3 (2 * L))) ∧
      wNorm (2 * L) μ r₁ ≤
        L / |τ| * wNorm (2 * L) μ (fun x => ctaCarlemanOp μ τ b₁ x - ctaPotential μ c₁ x * b₁ x) ∧
      wNorm (2 * L) μ r₂ ≤
        L / |τ| * wNorm (2 * L) μ
          (fun x => ctaCarlemanOp μ (-τ) b₂ x - ctaPotential μ c₂ x * b₂ x) ∧
      ∫ x in boxSetND b3 L, (ctaPotential μ c₁ x - ctaPotential μ c₂ x) *
          (b₁ x + r₁ x) * (b₂ x + r₂ x) * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) = 0 := by
  set Q2 : Set R3 := boxSetND b3 (2 * L)
  have h2L : 0 < 2 * L := by positivity
  have hQm : MeasurableSet Q2 := measurableSet_boxSetND b3 _
  set v₁ : R3 → ℂ := fun x => Complex.exp (((τ * x 0 : ℝ) : ℂ)) * b₁ x
  set v₂ : R3 → ℂ := fun x => Complex.exp (((-τ * x 0 : ℝ) : ℂ)) * b₂ x
  obtain ⟨r₁, hr₁m, hr₁n, hsol₁⟩ := exists_veryWeak_cta_cgo hL hM hμ hq₁ hq₁_bd hτ hτ_big
    (contDiff_exp_x0_mul τ hb₁)
  obtain ⟨r₂, hr₂m, hr₂n, hsol₂⟩ := exists_veryWeak_cta_cgo hL hM hμ hq₂ hq₂_bd
    (neg_ne_zero.mpr hτ) (by rwa [abs_neg]) (contDiff_exp_x0_mul (-τ) hb₂)
  refine ⟨r₁, r₂, hr₁m, hr₂m, ?_, ?_, ?_⟩
  · refine hr₁n.trans_eq ?_
    simp only [wNorm]
    congr 3; funext x
    rw [conj_residual_eq μ τ hb₁ x]
  · refine hr₂n.trans_eq ?_
    simp only [wNorm, abs_neg]
    congr 3; funext x
    rw [conj_residual_eq μ (-τ) hb₂ x]
  · have hmem : ∀ {σ : ℝ} {v r : R3 → ℂ}, Continuous v → MemLp r 2 (volume.restrict Q2) →
        MemLp (Q2.indicator fun x => v x + Complex.exp (((σ * x 0 : ℝ) : ℂ)) * r x) 2 volume :=
      fun {σ v r} hv hr => (memLp_indicator_iff_restrict hQm.nullMeasurableSet).mpr
        ((memLp_box_of_continuous h2L hv).add (memLp_box_mul h2L (continuous_exp_x0 σ) hr))
    have h := cta_weak_dtn_veryWeak_exact hL hRL hc_min hμ hc₁ hc₂ hc₁pos hc₂pos hsupp₁ hsupp₂
      hA₁ hA₂ hE₁ hE₂ hdtn (hmem (contDiff_exp_x0_mul τ hb₁).continuous hr₁m)
      (hmem (contDiff_exp_x0_mul (-τ) hb₂).continuous hr₂m) hsol₁ hsol₂
    rw [← h]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
    have hx2 : x ∈ Q2 := boxSetND_subset_two hL hx
    simp only [Set.indicator_of_mem hx2]
    have h1 := exp_neg_mul_exp (τ * x 0)
    have h2 : Complex.exp (((-τ * x 0 : ℝ) : ℂ)) = Complex.exp (((-(τ * x 0) : ℝ) : ℂ)) := by
      congr 2; ring
    rw [h2]
    linear_combination (-(((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
      (ctaPotential μ c₁ x - ctaPotential μ c₂ x) * (b₁ x + r₁ x) * (b₂ x + r₂ x))) * h1

/-- **DKSU rung 3a capstone.** Under the hypotheses of rung 2 (equal weak `H¹` DtN maps of the
curved CTA conductivities `c₁, c₂`), let `b₁ τ, b₂ τ` (`τ ≥ 1`) be `C²` amplitudes with bounded
weighted norm `‖b_j τ‖_{L²(Q_L, e^{2μ})} ≤ B` and Carleman residuals
`‖P_τ b₁ - q_{c₁} b₁‖, ‖P_{-τ} b₂ - q_{c₂} b₂‖ ≤ C √τ` in `L²(Q_{2L}, e^{2μ})`. If the leading
term `∫_{Q_L} (q_{c₁} - q_{c₂}) b₁ b₂ e^{2μ}` tends to `ℓ`, then `ℓ = 0`. With Gaussian-beam
amplitudes (rung 3b) `ℓ = √π κ ×` an attenuated geodesic X-ray integral, giving AH58's `hxray`. -/
theorem cta_dtn_leading_limit_eq_zero {R L c_min C_max M B C : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM : 0 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C)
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
    (hq₁ : Continuous (ctaPotential μ c₁)) (hq₂ : Continuous (ctaPotential μ c₂))
    (hq₁_bd : ∀ x ∈ boxSetND b3 (2 * L), ‖ctaPotential μ c₁ x‖ ≤ M)
    (hq₂_bd : ∀ x ∈ boxSetND b3 (2 * L), ‖ctaPotential μ c₂ x‖ ≤ M)
    {b₁ b₂ : ℝ → R3 → ℂ}
    (hb_c : ∀ τ ≥ 1, ContDiff ℝ 2 (b₁ τ) ∧ ContDiff ℝ 2 (b₂ τ))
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
  set τ₀ : ℝ := max 1 (L * M)
  have hex : ∀ τ : ℝ, ∃ r₁ r₂ : R3 → ℂ, τ₀ ≤ τ →
      MemLp r₁ 2 (volume.restrict (boxSetND b3 (2 * L))) ∧
      MemLp r₂ 2 (volume.restrict (boxSetND b3 (2 * L))) ∧
      wNorm (2 * L) μ r₁ ≤ L / |τ| * wNorm (2 * L) μ
        (fun x => ctaCarlemanOp μ τ (b₁ τ) x - ctaPotential μ c₁ x * b₁ τ x) ∧
      wNorm (2 * L) μ r₂ ≤ L / |τ| * wNorm (2 * L) μ
        (fun x => ctaCarlemanOp μ (-τ) (b₂ τ) x - ctaPotential μ c₂ x * b₂ τ x) ∧
      ∫ x in boxSetND b3 L, (ctaPotential μ c₁ x - ctaPotential μ c₂ x) *
          (b₁ τ x + r₁ x) * (b₂ τ x + r₂ x) * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) = 0 := by
    intro τ
    by_cases hτ : τ₀ ≤ τ
    · have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
      have hτpos : 0 < τ := by linarith
      obtain ⟨r₁, r₂, h⟩ := exists_cta_cgo_pair_identity hL hRL hc_min hM hμ hc₁ hc₂ hc₁pos
        hc₂pos hsupp₁ hsupp₂ hA₁ hA₂ hE₁ hE₂ hdtn hq₁ hq₂ hq₁_bd hq₂_bd hτpos.ne'
        (by rw [abs_of_pos hτpos]; exact (le_max_right _ _).trans hτ)
        (hb_c τ hτ1).1 (hb_c τ hτ1).2
      exact ⟨r₁, r₂, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hτ⟩
  choose r₁ r₂ hr using hex
  have hQsub := Measure.restrict_mono (μ := (volume : Measure R3)) (boxSetND_subset_two hL) le_rfl
  have hwmono : ∀ {f : R3 → ℂ}, MemLp f 2 (volume.restrict (boxSetND b3 (2 * L))) →
      wNorm L μ f ≤ wNorm (2 * L) μ f := fun {f} hf => by
    unfold wNorm
    refine Real.sqrt_le_sqrt (setIntegral_mono_set
      (integrable_norm_sq_mul_exp (by positivity) hμ.continuous hf)
      (Eventually.of_forall fun x => by positivity)
      (Eventually.of_forall (boxSetND_subset_two hL)))
  have hevτ : ∀ᶠ τ in atTop, τ₀ ≤ τ := eventually_ge_atTop τ₀
  refine cgo_pair_limit_L2 (M := 2 * M) (C_r := L * C) hL (by positivity) hB (by positivity)
    hμ.continuous (hq₁.sub hq₂) (fun x hx => (norm_sub_le _ _).trans (by
      linarith [hq₁_bd x (boxSetND_subset_two hL hx), hq₂_bd x (boxSetND_subset_two hL hx)]))
    (b₁ := b₁) (b₂ := b₂) (r₁ := r₁) (r₂ := r₂) ?_ ?_ ?_ ?_ hlead
  · filter_upwards [hevτ] with τ hτ
    have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
    obtain ⟨m₁, m₂, -⟩ := hr τ hτ
    exact ⟨memLp_box_of_continuous hL (hb_c τ hτ1).1.continuous,
      memLp_box_of_continuous hL (hb_c τ hτ1).2.continuous,
      m₁.mono_measure hQsub, m₂.mono_measure hQsub⟩
  · filter_upwards [hevτ] with τ hτ
    exact (hr τ hτ).2.2.2.2
  · filter_upwards [hevτ] with τ hτ
    exact hb_bd τ ((le_max_left _ _).trans hτ)
  · filter_upwards [hevτ] with τ hτ
    have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
    have hτpos : 0 < τ := by linarith
    obtain ⟨m₁, m₂, n₁, n₂, -⟩ := hr τ hτ
    have hsq : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτpos).ne'
    have hkey : L / |τ| * (C * Real.sqrt τ) = L * C / Real.sqrt τ := by
      rw [abs_of_pos hτpos]
      field_simp
      rw [Real.sq_sqrt hτpos.le]
      ring
    have hL' : 0 ≤ L / |τ| := by positivity
    exact ⟨(hwmono m₁).trans (n₁.trans ((mul_le_mul_of_nonneg_left (hres τ hτ1).1 hL').trans_eq
        hkey)),
      (hwmono m₂).trans (n₂.trans ((mul_le_mul_of_nonneg_left (hres τ hτ1).2 hL').trans_eq
        hkey))⟩

end MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D
