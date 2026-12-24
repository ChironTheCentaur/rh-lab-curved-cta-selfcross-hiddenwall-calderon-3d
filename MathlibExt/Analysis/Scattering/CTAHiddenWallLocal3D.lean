/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Curved Calderón with an inaccessible side wall: the potentials (Kenig–Salo, Theorem 2.2)

`CTAHiddenWallXRay3D.hiddenWall_xray_eq_zero` gives the vanishing of the attenuated ray integrals
of `q₁ - q₂` for every real attenuation, over geodesics that never meet the hidden wall. This file
turns them into `q₁ = q₂` over any set `O` of transversal points on which the **unattenuated**
local ray transform is injective (`LocalRayInjective`), as in Kenig–Salo, arXiv:1211.1054,
Theorem 2.2: the `k`-th `λ`-derivative at `λ = 0` gives the ray integrals of the `k`-th moment in
`x₀`, once the lower moments vanish along the geodesics.

## Main results

* `hiddenWall_potential_eq_of_localRayInjective`: `q_{c₁} = q_{c₂}` over `O`.

## Honest scope

`LocalRayInjective` is a hypothesis, exactly as in the paper. It is known for flat metrics
(Helgason) and simple real-analytic metrics (Krishnan). For a general smooth transversal metric in
two dimensions it is not known, and nothing here proves it. The conclusion is about the potentials
`q_c = Δ_g √c / √c`, not yet about `c`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D

open MeasureTheory Real Set Filter Topology Metric
open scoped NNReal
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D
open MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallCGOPair3D
open MathlibExt.Analysis.Scattering.CTAHiddenWallXRay3D

/-! ## Moments -/

/-- If `∫ e^{λ z} f = 0` for all real `λ`, with `z` bounded, then all moments `∫ z^k f` vanish. -/
lemma moments_eq_zero {X : Type*} [MeasurableSpace X] {ν : Measure X} {z f : X → ℂ}
    (hz : AEStronglyMeasurable z ν) (hf : Integrable f ν) {B : ℝ} (hB : ∀ x, ‖z x‖ ≤ B)
    (h : ∀ lam : ℝ, ∫ x, Complex.exp (lam * z x) * f x ∂ν = 0) (k : ℕ) :
    ∫ x, z x ^ k * f x ∂ν = 0 := by
  have hexpm : ∀ lam : ℝ, AEStronglyMeasurable (fun x => Complex.exp (lam * z x)) ν := fun lam =>
    Complex.continuous_exp.comp_aestronglyMeasurable (hz.const_mul _)
  have hexpb : ∀ (lam : ℝ) x, ‖Complex.exp (lam * z x)‖ ≤ Real.exp (|lam| * B) := fun lam x => by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  have key : ∀ (n : ℕ) (lam : ℝ), ∫ x, z x ^ n * Complex.exp (lam * z x) * f x ∂ν = 0 := by
    intro n
    induction n with
    | zero => intro lam; simpa using h lam
    | succ n ih =>
      intro lam
      have hint : ∀ (j : ℕ) (l : ℝ),
          Integrable (fun x => z x ^ j * Complex.exp (l * z x) * f x) ν := fun j l => by
        refine hf.bdd_mul (c := B ^ j * Real.exp (|l| * B)) ((hz.pow j).mul (hexpm l))
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hB x) _) (hexpb l x) (norm_nonneg _)
          (pow_nonneg ((norm_nonneg _).trans (hB x)) _)
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (𝕜 := ℝ)
        (F := fun l x => z x ^ n * Complex.exp (((l : ℝ) : ℂ) * z x) * f x)
        (F' := fun l x => z x ^ (n + 1) * Complex.exp (((l : ℝ) : ℂ) * z x) * f x)
        (x₀ := lam) (s := ball lam 1)
        (bound := fun x => |B| ^ (n + 1) * Real.exp ((|lam| + 1) * |B|) * ‖f x‖)
        (ball_mem_nhds lam one_pos)
        (Eventually.of_forall fun l => (hint n l).aestronglyMeasurable) (hint n lam)
        (hint (n + 1) lam).aestronglyMeasurable
        (Eventually.of_forall fun x l hl => ?_) (hf.norm.const_mul _)
        (Eventually.of_forall fun x l _ => ?_)).2
      · have h0 : (fun l : ℝ => ∫ x, z x ^ n * Complex.exp ((l : ℂ) * z x) * f x ∂ν) =
            fun _ => 0 := funext ih
        rw [h0] at hd
        exact hd.unique (hasDerivAt_const lam 0)
      · have hl' : |l| ≤ |lam| + 1 := by
          rw [mem_ball, Real.dist_eq] at hl
          have := abs_sub_abs_le_abs_sub l lam; linarith
        rw [norm_mul, norm_mul, norm_pow]
        have hB' := (hB x).trans (le_abs_self B)
        refine mul_le_mul_of_nonneg_right (mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hB' _) ((hexpb l x).trans (Real.exp_le_exp.mpr ?_))
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left (le_abs_self B) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hl' (abs_nonneg _))
      · have h1 : HasDerivAt (fun l : ℝ => (l : ℂ) * z x) (z x) l := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := l)).mul_const (z x)
        have h2 := ((h1.cexp).const_mul (z x ^ n)).mul_const (f x)
        convert h2 using 1
        ring
  simpa using key k 0

/-- A continuous function on `[a, b]` all of whose moments vanish is zero. -/
lemma eq_zero_of_moments {a b : ℝ} (hab : a < b) {g : ℝ → ℂ} (hg : Continuous g)
    (h : ∀ k : ℕ, ∫ x in a..b, (x : ℂ) ^ k * g x = 0) : ∀ x ∈ Icc a b, g x = 0 := by
  -- the real case
  have real : ∀ {r : ℝ → ℝ}, Continuous r → (∀ k : ℕ, ∫ x in a..b, x ^ k * r x = 0) →
      ∀ x ∈ Icc a b, r x = 0 := by
    intro r hr hk
    have hpoly : ∀ p : Polynomial ℝ, ∫ x in a..b, p.eval x * r x = 0 := by
      intro p
      simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum fun i _ =>
        (by fun_prop : Continuous fun x => p.coeff i * x ^ i * r x).intervalIntegrable _ _]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul, hk i, mul_zero]
    set A : ℝ := ∫ x in a..b, |r x| with hA
    have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab.le fun x _ => abs_nonneg _
    have hsq : ∫ x in a..b, r x * r x = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
        (intervalIntegral.integral_nonneg hab.le fun x _ => mul_self_nonneg _)
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b r hr.continuousOn
        (ε / (A + 1)) (by positivity)
      have e : ∫ x in a..b, r x * r x = ∫ x in a..b, (r x - p.eval x) * r x := by
        have : ∀ x, (r x - p.eval x) * r x = r x * r x - p.eval x * r x := fun x => by ring
        simp_rw [this]
        have i1 : Continuous fun x => r x * r x := hr.mul hr
        have i2 : Continuous fun x => p.eval x * r x := p.continuous.mul hr
        rw [intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
          hpoly, sub_zero]
      have h1 : ∫ x in a..b, (r x - p.eval x) * r x ≤ ∫ x in a..b, ε / (A + 1) * |r x| := by
        refine intervalIntegral.integral_mono_on hab.le
          (((hr.sub p.continuous).mul hr).intervalIntegrable _ _)
          ((continuous_const.mul hr.abs).intervalIntegrable _ _) fun x hx => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_sub_comm]; exact (hp x hx).le
      rw [intervalIntegral.integral_const_mul, ← hA] at h1
      have h2 : ε / (A + 1) * A ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      rw [e]; linarith
    intro x hx
    by_contra hne
    have hpos : 0 < ∫ x in a..b, r x * r x :=
      intervalIntegral.integral_pos hab (hr.mul hr).continuousOn
        (fun y _ => mul_self_nonneg _) ⟨x, hx, mul_self_pos.mpr hne⟩
    linarith
  intro x hx
  have hcomm : ∀ k : ℕ, (∫ y in a..b, y ^ k * (g y).re = 0) ∧
      ∫ y in a..b, y ^ k * (g y).im = 0 := by
    intro k
    have hi : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ k * g y) volume a b :=
      ((Complex.continuous_ofReal.pow k).mul hg).intervalIntegrable _ _
    have e1 := Complex.reCLM.intervalIntegral_comp_comm hi
    have e2 := Complex.imCLM.intervalIntegral_comp_comm hi
    rw [h k, map_zero] at e1 e2
    refine ⟨?_, ?_⟩
    · rw [← e1]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [Complex.reCLM_apply]
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    · rw [← e2]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [Complex.imCLM_apply]
      rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]
  exact Complex.ext (real (Complex.continuous_re.comp hg) (fun k => (hcomm k).1) x hx)
    (real (Complex.continuous_im.comp hg) (fun k => (hcomm k).2) x hx)

/-! ## The local ray transform -/

/-- The closed transversal square `M₀ = [-L/2, L/2]²`. -/
def sq (L : ℝ) : Set R2 := {y | |y 0| ≤ L / 2 ∧ |y 1| ≤ L / 2}

/-- A function on the physical side `y₀ > -L/2`, extended by zero behind the hidden wall. -/
noncomputable def phys (L : ℝ) (h : R2 → ℂ) (y : R2) : ℂ := if -L / 2 < y 0 then h y else 0

/-- **Admissible geodesics for `O`**: they start over `[-L, L]²`, leave it both ways, never meet
the hidden wall, and run inside `O` as long as they are over `M₀`. -/
def IsAdmissible (L : ℝ) {μ : R2 → ℝ} {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField μ)) (O : Set R2) (p : R3) : Prop :=
  |p 0| ≤ L ∧ |p 1| ≤ L ∧ (ExitsBothWays L fun t => xy2 (geodesicFlow2D hM hK t p)) ∧
    (AvoidsHiddenWall L fun t => xy2 (geodesicFlow2D hM hK t p)) ∧
    ∀ t, xy2 (geodesicFlow2D hM hK t p) ∈ sq L → xy2 (geodesicFlow2D hM hK t p) ∈ O

/-- **Injectivity of the local ray transform on `O`** (the hypothesis of Kenig–Salo Theorem 2.2):
a continuous `h` that vanishes off `M₀` on the physical side and has zero integral along every
admissible geodesic for `O` vanishes on `O ∩ M₀`, off the hidden wall. -/
def LocalRayInjective (L : ℝ) {μ : R2 → ℝ} {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField μ)) (O : Set R2) : Prop :=
  ∀ h : R2 → ℂ, Continuous h → (∀ y, -L / 2 < y 0 → y ∉ sq L → h y = 0) →
    (∀ p, IsAdmissible L hM hK O p →
      ∫ t : ℝ, phys L h (xy2 (geodesicFlow2D hM hK t p)) = 0) →
    ∀ y ∈ O, y ∈ sq L → -L / 2 < y 0 → h y = 0

/-- The `k`-th moment of `f` in `x₀` over `[-L/2, L/2]`. -/
noncomputable def momX0 (L : ℝ) (f : R3 → ℂ) (k : ℕ) (y : R2) : ℂ :=
  ∫ x₀ in (-L / 2)..(L / 2), (x₀ : ℂ) ^ k * f (mk3 x₀ (y 0) (y 1))

lemma continuous_momX0 (L : ℝ) {f : R3 → ℂ} (hf : Continuous f) (k : ℕ) :
    Continuous (momX0 L f k) := by
  unfold momX0
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (y : R2) x₀ => (x₀ : ℂ) ^ k * f (mk3 x₀ (y 0) (y 1))) ?_ _ _
  refine ((Complex.continuous_ofReal.comp continuous_snd).pow k).mul (hf.comp ?_)
  unfold mk3; fun_prop

/-- **From all attenuated ray integrals to the ray integral of the next moment.** Let
`F(λ) = ∫ e^{λt} (phys f)^(λ, γ(t)) dt` vanish for all real `λ`, with `γ` leaving the support of
`f` both ways. If the moments of order `< k` vanish along `γ`, then `∫ m_k(γ(t)) dt = 0`. -/
lemma integral_moment_eq_zero {L : ℝ} (hL : 0 < L) {f : R3 → ℂ} (hf : Continuous f)
    {γ : ℝ → R2} (hγ : Continuous γ) {u v : ℝ}
    (hout : ∀ t, t ∉ Icc u v → ∀ x₀, -L / 2 < γ t 0 → f (mk3 x₀ (γ t 0) (γ t 1)) = 0)
    (h : ∀ lam : ℝ, ∫ t : ℝ, ((Real.exp (lam * t) : ℝ) : ℂ) * partialFourierX0 L
      (fun x => if -L / 2 < x 1 then f x else 0) lam (γ t) = 0)
    (k : ℕ) (hlow : ∀ j < k, ∀ t, phys L (momX0 L f j) (γ t) = 0) :
    ∫ t : ℝ, phys L (momX0 L f k) (γ t) = 0 := by
  set I : Set ℝ := Ioc (-L / 2) (L / 2) with hI
  have hLL : -L / 2 ≤ L / 2 := by linarith
  set ν : Measure (ℝ × ℝ) := (volume.restrict (Icc u v)).prod (volume.restrict I) with hν
  set F : ℝ × ℝ → ℂ := fun w =>
    if -L / 2 < γ w.1 0 then f (mk3 w.2 (γ w.1 0) (γ w.1 1)) else 0 with hF
  have hc0 : Continuous fun t => γ t 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp hγ
  have hc1 : Continuous fun t => γ t 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp hγ
  have hfc : Continuous fun w : ℝ × ℝ => f (mk3 w.2 (γ w.1 0) (γ w.1 1)) := by
    refine hf.comp ?_
    unfold mk3; fun_prop
  have hS : MeasurableSet {w : ℝ × ℝ | -L / 2 < γ w.1 0} :=
    (isOpen_lt continuous_const (hc0.comp continuous_fst)).measurableSet
  have hFm : Measurable F := Measurable.ite hS hfc.measurable measurable_const
  have hνr : ν = volume.restrict (Icc u v ×ˢ I) := by
    rw [hν, Measure.prod_restrict]; rfl
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hνr, Measure.restrict_apply_univ]
    exact ((isCompact_Icc.isBounded.prod (isBounded_Ioc _ _))).measure_lt_top
  have hSm : MeasurableSet (Icc u v ×ˢ I) := measurableSet_Icc.prod measurableSet_Ioc
  obtain ⟨Cf, hCf⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc u v ×ˢ Icc (-L / 2) (L / 2))).exists_bound_of_continuousOn hfc.continuousOn
  have hFi : Integrable F ν := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (max Cf 0) ?_
    rw [hνr]
    refine (ae_restrict_iff' hSm).mpr (Eventually.of_forall fun w hw => ?_)
    simp only [hF]
    split_ifs
    · exact (hCf w ⟨hw.1, Ioc_subset_Icc_self hw.2⟩).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  -- the complex attenuation, truncated to be bounded everywhere
  set z : ℝ × ℝ → ℂ := (Icc u v ×ˢ I).indicator
    (fun w => (w.1 : ℂ) + Complex.I * (w.2 : ℂ)) with hz
  have hzc : Continuous fun w : ℝ × ℝ => (w.1 : ℂ) + Complex.I * (w.2 : ℂ) := by fun_prop
  have hzm : AEStronglyMeasurable z ν :=
    (hzc.measurable.indicator hSm).aestronglyMeasurable
  obtain ⟨Bz, hBz⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc u v ×ˢ Icc (-L / 2) (L / 2))).exists_bound_of_continuousOn hzc.continuousOn
  have hzb : ∀ w, ‖z w‖ ≤ max Bz 0 := fun w => by
    by_cases hw : w ∈ Icc u v ×ˢ I
    · rw [hz, indicator_of_mem hw]
      exact (hBz w ⟨hw.1, Ioc_subset_Icc_self hw.2⟩).trans (le_max_left _ _)
    · rw [hz, indicator_of_notMem hw, norm_zero]; exact le_max_right _ _
  have hzae : ∀ {G : ℂ → ℝ × ℝ → ℂ}, ∫ w, G (z w) w ∂ν =
      ∫ w, G ((w.1 : ℂ) + Complex.I * (w.2 : ℂ)) w ∂ν := fun {G} => by
    rw [hνr]
    refine setIntegral_congr_fun hSm fun w hw => ?_
    simp only [hz, indicator_of_mem hw]
  -- integrals over `ν` as iterated integrals
  have hiter : ∀ {g : ℝ × ℝ → ℂ}, Continuous g →
      ∫ w, g w * F w ∂ν = ∫ t in Icc u v, ∫ x₀ in I, g (t, x₀) * F (t, x₀) := fun {g} hg => by
    refine integral_prod _ ?_
    obtain ⟨Cg, hCg⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc u v ×ˢ Icc (-L / 2) (L / 2))).exists_bound_of_continuousOn hg.continuousOn
    refine hFi.bdd_mul (c := Cg) hg.aestronglyMeasurable ?_
    rw [← hν, hνr]
    exact (ae_restrict_iff' hSm).mpr (Eventually.of_forall fun w hw =>
      hCg w ⟨hw.1, Ioc_subset_Icc_self hw.2⟩)
  have hexp : ∀ lam : ℝ, ∫ w, Complex.exp (lam * z w) * F w ∂ν = 0 := fun lam => by
    rw [hzae (G := fun ζ w => Complex.exp (lam * ζ) * F w), hiter (by fun_prop), ← h lam,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    by_cases ht : t ∈ Icc u v
    · rw [indicator_of_mem ht]
      unfold partialFourierX0
      rw [intervalIntegral.integral_of_le hLL, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
      simp only [hF, mk3_apply_1]
      rw [← mul_assoc]
      congr 1
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    · rw [indicator_of_notMem ht]
      symm
      have h0 : partialFourierX0 L (fun x => if -L / 2 < x 1 then f x else 0) lam (γ t) = 0 := by
        unfold partialFourierX0
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans
          (by simp)
        simp only [mk3_apply_1]
        by_cases hs : -L / 2 < γ t 0
        · simp [hs, hout t ht x₀ hs]
        · simp [hs]
      rw [h0, mul_zero]
  have hk := moments_eq_zero hzm hFi hzb hexp k
  rw [hzae (G := fun ζ w => ζ ^ k * F w), hiter (by fun_prop)] at hk
  -- the inner integral is a combination of moments
  have hin : ∀ t : ℝ, ∫ x₀ in I, ((t : ℂ) + Complex.I * (x₀ : ℂ)) ^ k * F (t, x₀) =
      Complex.I ^ k * phys L (momX0 L f k) (γ t) := by
    intro t
    have hmom : ∀ j, ∫ x₀ in I, (x₀ : ℂ) ^ j * F (t, x₀) = phys L (momX0 L f j) (γ t) := by
      intro j
      unfold phys momX0
      simp only [hF]
      split_ifs with hs
      · rw [intervalIntegral.integral_of_le hLL]
      · simp
    have hFt : Integrable (fun x₀ => F (t, x₀)) (volume.restrict I) := by
      simp only [hF]
      split_ifs with hs
      · exact ((hfc.comp (Continuous.prodMk_right t)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      · exact integrable_zero _ _ _
    have hji : ∀ j, Integrable (fun x₀ : ℝ => (x₀ : ℂ) ^ j * F (t, x₀)) (volume.restrict I) :=
      fun j => by
        obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := -L / 2) (b := L / 2)).exists_bound_of_continuousOn
          (Complex.continuous_ofReal.pow j).continuousOn
        refine hFt.bdd_mul (c := Cg) (Complex.continuous_ofReal.pow j).aestronglyMeasurable ?_
        exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun w hw =>
          hCg w (Ioc_subset_Icc_self hw))
    have hbin : ∀ x₀ : ℝ, ((t : ℂ) + Complex.I * (x₀ : ℂ)) ^ k * F (t, x₀) =
        ∑ j ∈ Finset.range (k + 1), (Complex.I ^ j * (t : ℂ) ^ (k - j) * (k.choose j : ℂ)) *
          ((x₀ : ℂ) ^ j * F (t, x₀)) := fun x₀ => by
      rw [add_comm, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring
    simp_rw [hbin]
    rw [integral_finsetSum _ fun j _ => (hji j).const_mul _, Finset.sum_range_succ,
      Finset.sum_eq_zero fun j hj => by
        rw [integral_const_mul, hmom j, hlow j (Finset.mem_range.mp hj) t, mul_zero],
      zero_add, integral_const_mul, hmom k]
    simp
  simp_rw [hin] at hk
  rw [integral_const_mul] at hk
  have hk' := (mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ Complex.I_ne_zero)
  rw [← hk', setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_]
  unfold phys momX0
  split_ifs with hs
  · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans (by simp)
    simp only [hout t ht x₀ hs, mul_zero]
  · rfl

/-- **Kenig–Salo Theorem 2.2 with a hidden side wall, curved CTA metrics in 3D.** Under the
hypotheses of `hiddenWall_xray_eq_zero`, if the local ray transform is injective on `O`, then
`q_{c₁} = q_{c₂}` at every point of the open cube whose transversal part lies in `O`. -/
theorem hiddenWall_potential_eq_of_localRayInjective {R L c_min C_max : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) {μ : R2 → ℝ} (hμ : ContDiff ℝ (5 : ℕ) μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {O : Set R2} (hO : LocalRayInjective L hM hK O) :
    ∀ x : R3, (∀ j, x j ∈ Ioo (-L / 2) (L / 2)) → yz2 x ∈ O →
      ctaPotential μ c₁ x = ctaPotential μ c₂ x := by
  set f : R3 → ℂ := fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x with hf
  have hfc : Continuous f := (continuous_ctaPotential hμ.continuous hc₁ hc₁pos).sub
    (continuous_ctaPotential hμ.continuous hc₂ hc₂pos)
  have hf0 : ∀ (y : R2) (x₀ : ℝ), -L / 2 < y 0 → y ∉ sq L → f (mk3 x₀ (y 0) (y 1)) = 0 := by
    intro y x₀ h1 h2
    have h3 : R < |y 1| ∨ R < y 0 := by
      by_contra hn
      rw [not_or, not_lt, not_lt] at hn
      exact h2 ⟨abs_le.mpr ⟨by linarith, by linarith [hn.2]⟩, by linarith [hn.1]⟩
    simp only [hf]
    rw [ctaPotential_eq_zero_of_collar hcol₁ (Or.inr h3),
      ctaPotential_eq_zero_of_collar hcol₂ (Or.inr h3), sub_zero]
  have hm0 : ∀ (k : ℕ) (y : R2), -L / 2 < y 0 → y ∉ sq L → momX0 L f k y = 0 := by
    intro k y h1 h2
    unfold momX0
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x₀ _ => ?_).trans (by simp)
    simp only [hf0 y x₀ h1 h2, mul_zero]
  have hmom : ∀ k : ℕ, ∀ y ∈ O, y ∈ sq L → -L / 2 < y 0 → momX0 L f k y = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      refine hO _ (continuous_momX0 L hfc k) (hm0 k) fun p hp => ?_
      obtain ⟨hp0, hp1, hexit, havoid, hin⟩ := hp
      obtain ⟨a', b', hback, hfwd⟩ := id hexit
      have hγ : Continuous fun t => xy2 (geodesicFlow2D hM hK t p) :=
        continuous_iff_continuousAt.mpr fun t =>
          (CTAGaussianBeamCrossings3D.hasDerivAt_traj hM hK p t).continuousAt
      refine integral_moment_eq_zero hL hfc hγ (u := a') (v := b') (fun t ht x₀ h1 => ?_)
        (fun lam => hiddenWall_xray_eq_zero hL hRL hc_min hμ hM hK hW hc₁ hc₂ hc₁pos hc₂pos hcol₁
          hcol₂ hA₁ hA₂ hE₁ hE₂ hdtn lam hp0 hp1 hexit havoid) k fun j hj t => ?_
      · refine hf0 _ x₀ h1 fun hs => ?_
        have hs' : |xy2 (geodesicFlow2D hM hK t p) 0| ≤ L ∧
            |xy2 (geodesicFlow2D hM hK t p) 1| ≤ L :=
          ⟨hs.1.trans (by linarith), hs.2.trans (by linarith)⟩
        rcases le_or_gt t a' with h | h
        · exact hback t h hs'
        · refine hfwd t (le_of_not_ge fun h' => ht ⟨h.le, h'⟩) hs'
      · unfold phys
        split_ifs with hs
        · by_cases hq : xy2 (geodesicFlow2D hM hK t p) ∈ sq L
          · exact ih j hj _ (hin t hq) hq hs
          · exact hm0 j _ hs hq
        · rfl
  intro x hx hxO
  have hysq : yz2 x ∈ sq L :=
    ⟨abs_le.mpr ⟨by rw [yz2_apply_0]; linarith [(hx 1).1], by rw [yz2_apply_0]; exact (hx 1).2.le⟩,
      abs_le.mpr ⟨by rw [yz2_apply_1]; linarith [(hx 2).1], by rw [yz2_apply_1]; exact (hx 2).2.le⟩⟩
  have hg : Continuous fun x₀ : ℝ => f (mk3 x₀ (x 1) (x 2)) := by
    refine hfc.comp ?_
    unfold mk3; fun_prop
  have h0 := eq_zero_of_moments (by linarith : -L / 2 < L / 2) hg
    (fun k => hmom k (yz2 x) hxO hysq (hx 1).1) (x 0) (Ioo_subset_Icc_self (hx 0))
  have hxe : mk3 (x 0) (x 1) (x 2) = x := by ext j; fin_cases j <;> rfl
  simp only [hxe] at h0
  exact sub_eq_zero.mp h0

end MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D
