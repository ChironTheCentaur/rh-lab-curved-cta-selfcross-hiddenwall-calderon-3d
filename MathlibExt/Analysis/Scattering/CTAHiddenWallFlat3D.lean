/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D

/-!
# The hidden side wall over a flat transversal metric: no ray hypothesis

For `μ = 0` the hypothesis `LocalRayInjective` of
`CTAHiddenWallLocal3D.hiddenWall_potential_eq_of_localRayInjective` is **proved**, with
`O` the whole plane, using only lines that never meet the hidden wall.

The argument is elementary. The lines are `y₀ = c + s y₁` with `|s| < 1` and `c > -L/2 + |s| L/2`.
If the integrals of `h` over all of them vanish, so do those of `∫_{y₀}^∞ h`; differentiating these
in `s` gives the integrals of `y₁ h`. By induction every moment of `h` along the lines vanishes, and
at `s = 0` this gives `h = 0`.

## Main results

* `localRayInjective_flat`: local ray injectivity for `μ = 0` and lines off the hidden wall.
* `hiddenWall_potential_eq_flat`: for `μ = 0`, equal hidden-face DtN data give `q_{c₁} = q_{c₂}` in
  the whole open cube, with no ray-transform hypothesis.

This shows that the conditional theorem is not empty. The flat case itself is classical
(Helgason's support theorem); no curved instance of `LocalRayInjective` is proved here.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D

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
open MathlibExt.Analysis.Scattering.CTAHiddenWallLocal3D

/-! ## The moment recursion for straight lines -/

/-- One step of the moment recursion for straight lines. If `H` vanishes for `x > a` and its
integrals over all lines `x = c + s t` that stay in `x > -a` over `|t| ≤ a` vanish, then so do those
of `t H`: differentiate the integrals of `∫_x^∞ H` in the slope `s`. -/
lemma flat_step {a : ℝ} (ha : 0 < a) {H : ℝ → ℝ → ℂ} (hH : Continuous fun w : ℝ × ℝ => H w.1 w.2)
    (h0 : ∀ x t, a < x → H x t = 0)
    (h : ∀ c s : ℝ, |s| < 1 → -a + |s| * a < c → ∫ t in (-a)..a, H (c + s * t) t = 0) :
    ∀ c s : ℝ, |s| < 1 → -a + |s| * a < c → ∫ t in (-a)..a, (t : ℂ) * H (c + s * t) t = 0 := by
  intro c s hs hc
  set X : ℝ := |c| + 3 * a with hX
  have hcX : c ≤ X := by rw [hX]; linarith [le_abs_self c]
  have hX2 : 3 * a ≤ X := by rw [hX]; linarith [abs_nonneg c]
  set G : ℝ → ℝ → ℂ := fun σ t => ∫ u in (c + σ * t)..X, H u t with hG
  have hHt : ∀ t, Continuous fun u => H u t := fun t => hH.comp (Continuous.prodMk_left t)
  -- the integrals of the primitive vanish
  have hφ : ∀ σ : ℝ, |σ| < 1 → -a + |σ| * a < c → ∫ t in (-a)..a, G σ t = 0 := by
    intro σ hσ hσc
    have e1 : ∀ t ∈ uIcc (-a) a, G σ t = ∫ w in c..X, H (w + σ * t) t := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have hst : |σ * t| ≤ a := by
        rw [abs_mul]
        have : |t| ≤ a := abs_le.mpr ht
        nlinarith [abs_nonneg σ, abs_nonneg t]
      rw [intervalIntegral.integral_comp_add_right (fun u => H u t)]
      have hz : ∫ u in X..(X + σ * t), H u t = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun u hu => ?_).trans
          (by simp)
        refine h0 u t ?_
        have h1 := hu.1
        have h2 : X - a ≤ min X (X + σ * t) :=
          le_min (by linarith) (by linarith [neg_abs_le (σ * t)])
        have h3 : X - a ≤ u := h2.trans h1
        linarith
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hHt t).intervalIntegrable (μ := volume) (c + σ * t) X)
        ((hHt t).intervalIntegrable (μ := volume) X (X + σ * t))
      rw [← hadd, hz, add_zero]
    rw [intervalIntegral.integral_congr e1, intervalIntegral_intervalIntegral_swap]
    · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun w hw => ?_).trans
        (by simp)
      rw [uIcc_of_le hcX] at hw
      exact h w σ hσ (hσc.trans_le hw.1)
    · have hc2 : Continuous (Function.uncurry fun t w => H (w + σ * t) t) :=
        hH.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 + σ * p.1, p.1))
      exact (hc2.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hGc : ∀ σ : ℝ, Continuous (G σ) := fun σ => by
    have h1 : G σ = fun t => (∫ u in (0 : ℝ)..X, H u t) - ∫ u in (0 : ℝ)..(c + σ * t), H u t :=
      funext fun t => (intervalIntegral.integral_interval_sub_left
        ((hHt t).intervalIntegrable _ _) ((hHt t).intervalIntegrable _ _)).symm
    have hsw : Continuous (Function.uncurry fun t u => H u t) := hH.comp continuous_swap
    rw [h1]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hsw
      continuous_const).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hsw (by fun_prop))
  -- a bound for `H`
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := c - a) (b := c + a)).prod
    (isCompact_Icc (a := -a) (b := a))).exists_bound_of_continuousOn hH.continuousOn
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (𝕜 := ℝ) (F := G) (F' := fun σ t => -((t : ℂ) * H (c + σ * t) t)) (x₀ := s) (a := -a) (b := a)
    (s := {σ | |σ| < 1}) (bound := fun _ => a * B)
    ((isOpen_lt continuous_abs continuous_const).mem_nhds hs)
    (Eventually.of_forall fun σ => ?_) ?_ ?_ (Eventually.of_forall fun t ht σ hσ => ?_)
    intervalIntegrable_const (Eventually.of_forall fun t _ σ _ => ?_)).2
  · have hev : (fun σ => ∫ t in (-a)..a, G σ t) =ᶠ[𝓝 s] fun _ => 0 := by
      have o1 : ∀ᶠ σ in 𝓝 s, |σ| < 1 := (isOpen_lt continuous_abs continuous_const).mem_nhds hs
      have o2 : ∀ᶠ σ in 𝓝 s, -a + |σ| * a < c :=
        (isOpen_lt (by fun_prop : Continuous fun σ : ℝ => -a + |σ| * a)
          continuous_const).mem_nhds hc
      filter_upwards [o1, o2] with σ h1 h2 using hφ σ h1 h2
    have h1 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (0 : ℂ))
    rw [intervalIntegral.integral_neg, neg_eq_zero] at h1
    exact h1
  · exact (hGc σ).aestronglyMeasurable
  · exact (hGc s).intervalIntegrable _ _
  · refine Continuous.aestronglyMeasurable (Continuous.neg ?_)
    exact Complex.continuous_ofReal.mul
      (hH.comp (by fun_prop : Continuous fun t : ℝ => (c + s * t, t)))
  · rw [uIoc_of_le (by linarith)] at ht
    have hta : |t| ≤ a := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hσt : |σ * t| ≤ a := by
      rw [abs_mul]
      have : |σ| < 1 := hσ
      nlinarith [abs_nonneg σ, abs_nonneg t]
    have h1 := hB (c + σ * t, t) ⟨⟨by linarith [(abs_le.mp hσt).1],
      by linarith [(abs_le.mp hσt).2]⟩, ⟨ht.1.le, ht.2⟩⟩
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hta h1 (norm_nonneg _) ha.le
  · have h1 : HasDerivAt (fun σ : ℝ => c + σ * t) t σ := by
      simpa using ((hasDerivAt_id σ).mul_const t).const_add c
    have h2 := intervalIntegral.integral_hasDerivAt_left
      ((hHt t).intervalIntegrable (μ := volume) (c + σ * t) X)
      ((hHt t).stronglyMeasurableAtFilter _ _) (hHt t).continuousAt
    have h3 := h2.scomp σ h1
    refine h3.congr_deriv ?_
    rw [Complex.real_smul, mul_neg]

/-- All moments along the lines vanish. -/
lemma flat_moments {a : ℝ} (ha : 0 < a) {H : ℝ → ℝ → ℂ} (hH : Continuous fun w : ℝ × ℝ => H w.1 w.2)
    (h0 : ∀ x t, a < x → H x t = 0)
    (h : ∀ c s : ℝ, |s| < 1 → -a + |s| * a < c → ∫ t in (-a)..a, H (c + s * t) t = 0) (k : ℕ) :
    ∀ c s : ℝ, |s| < 1 → -a + |s| * a < c → ∫ t in (-a)..a, (t : ℂ) ^ k * H (c + s * t) t = 0 := by
  induction k with
  | zero =>
    intro c s hs hc
    simp only [pow_zero, one_mul]
    exact h c s hs hc
  | succ k ih =>
    have h1 := flat_step ha (H := fun x t => (t : ℂ) ^ k * H x t)
      (((Complex.continuous_ofReal.comp continuous_snd).pow k).mul hH)
      (fun x t hx => by simp only [h0 x t hx, mul_zero]) ih
    intro c s hs hc
    rw [← h1 c s hs hc]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring

/-! ## The flat geodesic flow -/

lemma geodesicVecField_zero : geodesicVecField (0 : R2 → ℝ) =
    fun p : R3 => mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0 := by
  have h0c : (0 : R2 → ℝ) = Function.const R2 (0 : ℝ) := rfl
  funext p
  have hd0 : d2 0 (0 : R2 → ℝ) (xy2 p) = 0 := by unfold d2; rw [h0c, fderiv_const]; rfl
  have hd1 : d2 1 (0 : R2 → ℝ) (xy2 p) = 0 := by unfold d2; rw [h0c, fderiv_const]; rfl
  simp [geodesicVecField, hd0, hd1]

/-- The flat vector field has bounded derivatives of every order. -/
lemma isBoundedContDiff_flat (n : ℕ) : IsBoundedContDiff n (geodesicVecField (0 : R2 → ℝ)) := by
  rw [geodesicVecField_zero]
  set g : ℝ → R3 := fun θ => mk3 (Real.cos θ) (Real.sin θ) 0 with hg
  have hcd : ContDiff ℝ n g := by
    have h : g = fun θ => Real.cos θ • b3 0 + Real.sin θ • b3 1 := by
      funext θ; ext j; fin_cases j <;> simp [hg, mk3, b3]
    rw [h]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have h1 : IsBoundedContDiff n g := by
    refine ⟨hcd, fun k hk => ?_⟩
    have hper : Function.Periodic (iteratedFDeriv ℝ k g) (2 * Real.pi) := fun θ => by
      have hcomp : (fun τ => g (τ + 2 * Real.pi)) = g := by
        funext τ; simp only [hg, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have htr := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) k (2 * Real.pi) θ
      rw [hcomp] at htr
      exact htr.symm
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      (hcd.continuous_iteratedFDeriv (m := k) (by exact_mod_cast hk)).continuousOn
    refine ⟨C, fun θ => ?_⟩
    obtain ⟨θ₀, hθ₀, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
    rw [he]
    exact hC θ₀ (Ico_subset_Icc_self hθ₀)
  exact isBoundedContDiff_comp_clm_right (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ) h1

lemma geodesicFlow2D_flat {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField (0 : R2 → ℝ) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (0 : R2 → ℝ))) (t : ℝ) (p : R3) :
    geodesicFlow2D hM hK t p =
      mk3 (p 0 + t * Real.cos (p 2)) (p 1 + t * Real.sin (p 2)) (p 2) := by
  set γ : ℝ → R3 := fun s => mk3 (p 0 + s * Real.cos (p 2)) (p 1 + s * Real.sin (p 2)) (p 2)
    with hγ
  have hγd : ∀ s, HasDerivAt γ (geodesicVecField (0 : R2 → ℝ) (γ s)) s := fun s => by
    have hlin : γ = fun s => p + s • mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0 := by
      funext s; ext j; fin_cases j <;> simp [hγ, mk3]
    rw [geodesicVecField_zero]
    have hd : HasDerivAt (fun s : ℝ => p + s • mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0)
        (mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0) s := by
      simpa using ((hasDerivAt_id s).smul_const _).const_add p
    rw [← hlin] at hd
    exact hd
  have hγ0 : γ 0 = p := by ext j; fin_cases j <;> simp [hγ, mk3]
  exact (odeGlobalFlow_unique hM hK hγ0 hγd t).symm

/-! ## Local ray injectivity -/

/-- **Local ray injectivity over a flat transversal metric**, from the lines that never meet the
hidden wall. -/
theorem localRayInjective_flat {L : ℝ} (hL : 0 < L) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (0 : R2 → ℝ) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (0 : R2 → ℝ))) :
    LocalRayInjective L hM hK univ := by
  intro h hh hsq hray y _ hy hyw
  set a : ℝ := L / 2 with ha
  have ha0 : 0 < a := by positivity
  have hLa : -L / 2 = -a := by rw [ha]; ring
  set H : ℝ → ℝ → ℂ := fun x t => h (mk2 x t) with hHdef
  have hH : Continuous fun w : ℝ × ℝ => H w.1 w.2 := by
    refine hh.comp ?_
    unfold mk2; fun_prop
  have hoff : ∀ x t, -a < x → (a < x ∨ a < |t|) → H x t = 0 := by
    intro x t h1 h2
    refine hsq _ (by rw [hLa, mk2_apply_0]; exact h1) fun hs => ?_
    have h3 : |x| ≤ a := by simpa using hs.1
    have h4 : |t| ≤ a := by simpa using hs.2
    rcases h2 with h2 | h2
    · linarith [le_abs_self x]
    · linarith
  have hbase : ∀ c s : ℝ, |s| < 1 → -a + |s| * a < c →
      ∫ t in (-a)..a, H (c + s * t) t = 0 := by
    intro c s hs hc
    have hst : ∀ t, |t| ≤ a → |s * t| ≤ |s| * a := fun t ht => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg s)
    have hsa : |s| * a < a := by nlinarith
    have hpos : ∀ t, |t| ≤ a → -a < c + s * t := fun t ht => by
      linarith [(abs_le.mp (hst t ht)).1]
    rcases le_or_gt c L with hcL | hcL
    swap
    · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun t ht => ?_).trans
        (by simp)
      rw [uIcc_of_le (by linarith)] at ht
      have h1 := (abs_le.mp (hst t (abs_le.mpr ht))).1
      exact hoff _ _ (hpos t (abs_le.mpr ht)) (Or.inl (by linarith))
    set N : ℝ := Real.sqrt (1 + s ^ 2) with hN
    have hN0 : 0 < N := Real.sqrt_pos.mpr (by positivity)
    set p : R3 := mk3 c 0 (π / 2 - Real.arctan s) with hp
    have htr : ∀ t, xy2 (geodesicFlow2D hM hK t p) = mk2 (c + s * (t / N)) (t / N) := fun t => by
      rw [geodesicFlow2D_flat]
      have e1 : Real.cos (p 2) = s / N := by
        rw [hp, mk3_apply_2, Real.cos_pi_div_two_sub, Real.sin_arctan]
      have e2 : Real.sin (p 2) = 1 / N := by
        rw [hp, mk3_apply_2, Real.sin_pi_div_two_sub, Real.cos_arctan]
      rw [e1, e2]
      ext j; fin_cases j
      · change p 0 + t * (s / N) = c + s * (t / N)
        rw [hp, mk3_apply_0]; ring
      · change p 1 + t * (1 / N) = t / N
        rw [hp, mk3_apply_1]; ring
    have hadm : IsAdmissible L hM hK univ p := by
      refine ⟨?_, ?_, ⟨-((L + 1) * N), (L + 1) * N, fun t ht hn => ?_, fun t ht hn => ?_⟩,
        fun t hn => ?_, fun t _ => mem_univ _⟩
      · rw [hp, mk3_apply_0]
        exact abs_le.mpr ⟨by linarith [mul_nonneg (abs_nonneg s) ha0.le], hcL⟩
      · rw [hp, mk3_apply_1, abs_zero]; exact hL.le
      · have h1 := hn.2
        simp only [htr, mk2_apply_1] at h1
        have h2 : t / N ≤ -(L + 1) := by rw [div_le_iff₀ hN0]; linarith
        linarith [(abs_le.mp h1).1]
      · have h1 := hn.2
        simp only [htr, mk2_apply_1] at h1
        have h2 : L + 1 ≤ t / N := by rwa [le_div_iff₀ hN0]
        linarith [(abs_le.mp h1).2]
      · simp only [htr, mk2_apply_0, mk2_apply_1] at hn
        have h1 := hpos (t / N) hn.2
        rw [hn.1, hLa] at h1
        exact lt_irrefl _ h1
    have hr := hray p hadm
    simp only [htr] at hr
    set g : ℝ → ℂ := fun r => phys L h (mk2 (c + s * r) r) with hg
    have hr' : ∫ r, g r = 0 := by
      have h1 := Measure.integral_comp_div g N
      rw [show ∫ x, g (x / N) = 0 from hr] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (abs_pos.mpr hN0.ne').ne'
    rw [← hr', ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-a) a) fun r hrn => ?_,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun r hrm => ?_
      have h1 := hpos r (abs_le.mpr ⟨hrm.1.le, hrm.2⟩)
      simp only [hg, phys, mk2_apply_0, hLa, h1, ite_true, hHdef]
    · simp only [hg, phys, mk2_apply_0, hLa]
      split_ifs with h1
      · exact hoff _ _ h1 (Or.inr (not_le.mp fun h2 => hrn (abs_le.mp h2)))
      · rfl
  have hy0 : -a < y 0 := by rw [← hLa]; exact hyw
  have hye : mk2 (y 0) (y 1) = y := by ext j; fin_cases j <;> rfl
  have hfin := eq_zero_of_moments (by linarith : -a < a)
    (g := fun t => H (y 0) t) (hH.comp (Continuous.prodMk_right (y 0))) (fun k => by
      have h1 := flat_moments ha0 hH (fun x t hx => hoff x t (by linarith) (Or.inl hx)) hbase k
        (y 0) 0 (by simp) (by simpa using hy0)
      simpa using h1) (y 1) (abs_le.mp hy.2)
  simpa only [hHdef, hye] using hfin

/-- **Calderón's problem with an unmeasured face, flat transversal metric.** For `μ = 0`, let the
`C²` conductivities `c₁, c₂ > 0` equal `1` in a collar of the five accessible faces of `Q_L`, with
nothing assumed near the hidden face `{x₁ = -L/2}`. If the weak DtN pairings agree on data and
tests vanishing on the hidden face, the potentials `Δ√c_j / √c_j` agree in the open cube. -/
theorem hiddenWall_potential_eq_flat {R L c_min C_max : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR (0 : R2 → ℝ) c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR (0 : R2 → ℝ) c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (0 : R2 → ℝ) c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (0 : R2 → ℝ) c₂))
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂) :
    ∀ x : R3, (∀ j, x j ∈ Ioo (-L / 2) (L / 2)) →
      ctaPotential (0 : R2 → ℝ) c₁ x = ctaPotential (0 : R2 → ℝ) c₂ x := by
  obtain ⟨M, K, hM, hK, -⟩ := flat_metric_satisfies_flow_hypotheses hL
  exact fun x hx => hiddenWall_potential_eq_of_localRayInjective hL hRL hc_min contDiff_const
    hM hK (isBoundedContDiff_flat 5) hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂ hA₁ hA₂ hE₁ hE₂ hdtn
    (localRayInjective_flat hL hM hK) x hx (mem_univ _)

end MathlibExt.Analysis.Scattering.CTAHiddenWallFlat3D
