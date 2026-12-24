/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D

/-!
# Partial DtN data with one hidden face: the Schrödinger pairing

The physical domain is the cube `Q_L`. Its face `{x₁ = -L/2}` is **hidden**: the Dirichlet data
vanish on it and the Neumann data are not measured on it. This is the data set of Kenig–Salo
(arXiv:1211.1054, Theorem 2.1) for an inaccessible part `Γ_i` of the side wall `ℝ × ∂M₀`:
Dirichlet data supported in, and Neumann data measured on, the accessible part.

* `HasEqualHiddenFaceDtN`: the weak `H¹(Q_L)` DtN pairings agree on all `C²` traces `g, h` that
  vanish on the hidden face. Implied by, and weaker than, `HasEqualWeakH1AnisoDtN`
  (`HasEqualWeakH1AnisoDtN.hiddenFace`).
* `KnownOffHiddenFace R c`: `c = 1` near the five accessible faces. There is **no** collar at
  the hidden face, where `c` and its normal derivative are arbitrary.
* `conformal_liouville_hiddenFace`: the Liouville identity with no condition on `c` at the hidden
  face, for functions that vanish there.
* `hiddenFace_schrodinger_bound`: equal hidden-face data give
  `|∫ (Q₁ - Q₂) v₁ v₂| ≤ K (√δ₁ √(δ₂ + N₂) + √δ₂ √(δ₁ + N₁))` for `C²` functions `v_j` that vanish
  on the hidden face, with squared `L²` residuals `≤ δ_j` and squared `L²` norms `≤ N_j`. Only `L²`
  norms of the `v_j` enter, so it passes to `L²` limits without a gradient bound.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D

/-! ## The data and the collar -/

lemma inner_b3 (i : Fin 3) (x : R3) : ⟪b3 i, x⟫ = x i := by
  simp [b3, EuclideanSpace.inner_single_left]

/-- **Equal weak DtN data with the face `{x₁ = -L/2}` hidden.** -/
def HasEqualHiddenFaceDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    (∀ x, x 1 = -L / 2 → g x = 0) → (∀ x, x 1 = -L / 2 → h x = 0) →
    weakAnisoDtNPairing hL hc_min hA₁ hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min hA₂ hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))

/-- Full data contain the hidden-face data. -/
theorem _root_.MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.HasEqualWeakH1AnisoDtN.hiddenFace
    {L c_min C_max : ℝ} {hL : 0 < L} {hc_min : 0 < c_min} {A₁ A₂ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hE₁ : IsAnisoElliptic c_min C_max A₁} {hE₂ : IsAnisoElliptic c_min C_max A₂}
    (h : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂) :
    HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂ :=
  fun g k hg hk _ _ => h g k hg hk

/-- `c = 1` in a collar of the five accessible faces of `Q_L` (`R < L/2`). Nothing is assumed
about `c` near the hidden face `{x₁ = -L/2}`. -/
def KnownOffHiddenFace (R : ℝ) (c : R3 → ℝ) : Prop :=
  ∀ x : R3, (R < |x 0| ∨ R < |x 2| ∨ R < x 1) → c x = 1

lemma KnownOffHiddenFace.eventually_one {R L : ℝ} (hRL : 2 * R < L) {c : R3 → ℝ}
    (hc : KnownOffHiddenFace R c) {x : R3}
    (hx : |x 0| = L / 2 ∨ |x 2| = L / 2 ∨ x 1 = L / 2) :
    ∀ᶠ z in 𝓝 x, realCondSqrt c z = 1 := by
  have hcont : ∀ i : Fin 3, Continuous fun z : R3 => z i := fun i =>
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous
  have h1 : ∀ᶠ z in 𝓝 x, R < |z 0| ∨ R < |z 2| ∨ R < z 1 := by
    rcases hx with h | h | h
    · exact ((hcont 0).abs.continuousAt.eventually_const_lt
        (show R < |x 0| by rw [h]; linarith)).mono fun z hz => Or.inl hz
    · exact ((hcont 2).abs.continuousAt.eventually_const_lt
        (show R < |x 2| by rw [h]; linarith)).mono fun z hz => Or.inr (Or.inl hz)
    · exact ((hcont 1).continuousAt.eventually_const_lt
        (show R < x 1 by rw [h]; linarith)).mono fun z hz => Or.inr (Or.inr hz)
  filter_upwards [h1] with z hz
  simp [realCondSqrt, hc z hz]

/-- A point of a face plane lies on the hidden plane or on an accessible one. -/
lemma face_cases {L : ℝ} {x : R3} (hx : ∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) :
    x 1 = -L / 2 ∨ (|x 0| = L / 2 ∨ |x 2| = L / 2 ∨ x 1 = L / 2) := by
  obtain ⟨j, hj⟩ := hx
  rw [inner_b3] at hj
  fin_cases j
  · exact Or.inr (Or.inl hj)
  · rcases abs_cases (x 1) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inr (Or.inr (Or.inr (by simpa [h] using hj)))
    · refine Or.inl ?_
      have : |x 1| = L / 2 := hj
      rw [h] at this; linarith
  · exact Or.inr (Or.inr (Or.inl hj))

/-! ## The Liouville identity without a collar at the hidden face -/

/-- **Conformal Liouville identity with a hidden face.** As
`conformal_liouville_bilin_identity_C`, but `∇√c` need not vanish on the hidden face: there the
boundary term is killed by `a = 0`. -/
theorem conformal_liouville_hiddenFace {L : ℝ} (hL : 0 < L) {A₀ A : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (hsym : ∀ x, (A₀ x).IsSymm)
    {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x)
    (hconf : ∀ x, A x = c x • A₀ x) {R : ℝ} (hRL : 2 * R < L)
    (hcol : KnownOffHiddenFace R c)
    {a b : R3 → ℂ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (ha0 : ∀ x : R3, x 1 = -L / 2 → a x = 0) :
    ∫ x in boxSetND b3 L,
        ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A x i j *
            dirDeriv b3 i (fun z => (realCondSqrt c z)⁻¹ * a z) x *
            dirDeriv b3 j (fun z => (realCondSqrt c z)⁻¹ * b z) x =
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A₀ x i j * dirDeriv b3 i a x * dirDeriv b3 j b x) +
        ∫ x in boxSetND b3 L, confPotential A₀ c x * a x * b x := by
  set s : R3 → ℂ := realCondSqrt c with hs_def
  set M : AnisoMat 3 := anisoRealToC A₀ with hM_def
  have hs : ContDiff ℝ 2 s := contDiff_realCondSqrt hc hcpos
  have hsne : ∀ x, s x ≠ 0 := realCondSqrt_ne_zero hcpos
  have hsinv : ContDiff ℝ 2 (fun z => (s z)⁻¹) := contDiff_inv_realCondSqrt hc hcpos
  have hM : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => M x i j) := contDiff_anisoRealToC hA₀
  have hMsym : ∀ x (i j : Fin 3), M x i j = M x j i := fun x i j => by
    simp only [hM_def, anisoRealToC]; rw [(hsym x).apply i j]
  set w : R3 → ℂ := fun z => (s z)⁻¹ * a z * b z with hw_def
  have hw : ContDiff ℝ 2 w := (hsinv.mul ha).mul hb
  have hgr := box_aniso_greens_first_identity_ND b3 hL hM hw hs
  have hflux0 : boxAnisoOutwardFluxND b3 L M w s = 0 := by
    unfold boxAnisoOutwardFluxND
    refine Finset.sum_eq_zero fun i _ => ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
    have hterm : ∀ t : ℝ, |t| = L / 2 → w (boxPoint b3 i t y) *
        (∑ j : Fin 3, M (boxPoint b3 i t y) i j * dirDeriv b3 j s (boxPoint b3 i t y)) = 0 := by
      intro t ht
      rcases face_cases (face_of_boxPoint i ht y) with h | h
      · simp [hw_def, ha0 _ h]
      · have hd : ∀ j : Fin 3, dirDeriv b3 j s (boxPoint b3 i t y) = 0 := fun j => by
          have h1 : s =ᶠ[𝓝 (boxPoint b3 i t y)] fun _ => 1 := hcol.eventually_one hRL h
          unfold dirDeriv
          rw [h1.fderiv_eq]; simp
        simp [hd]
    rw [hterm (L / 2) (abs_of_pos (by linarith)),
      hterm (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]), sub_zero]
  rw [hflux0] at hgr
  have hpt : ∀ x : R3,
      (∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A x i j *
            dirDeriv b3 i (fun z => (s z)⁻¹ * a z) x *
            dirDeriv b3 j (fun z => (s z)⁻¹ * b z) x) =
        (∑ i : Fin 3, ∑ j : Fin 3, M x i j * dirDeriv b3 i a x * dirDeriv b3 j b x) -
          ∑ i : Fin 3, ∑ j : Fin 3, M x i j * dirDeriv b3 i w x * dirDeriv b3 j s x := by
    intro x
    have hsx := hsne x
    have hda : ∀ i : Fin 3, dirDeriv b3 i (fun z => (s z)⁻¹ * a z) x =
        -((s x) ^ 2)⁻¹ * dirDeriv b3 i s x * a x + (s x)⁻¹ * dirDeriv b3 i a x := fun i => by
      rw [dirDeriv_mul b3 i (hsinv.differentiable (by norm_num) x)
        (ha.differentiable (by norm_num) x), dirDeriv_inv_of_ne hs hsne i x]
    have hdb : ∀ i : Fin 3, dirDeriv b3 i (fun z => (s z)⁻¹ * b z) x =
        -((s x) ^ 2)⁻¹ * dirDeriv b3 i s x * b x + (s x)⁻¹ * dirDeriv b3 i b x := fun i => by
      rw [dirDeriv_mul b3 i (hsinv.differentiable (by norm_num) x)
        (hb.differentiable (by norm_num) x), dirDeriv_inv_of_ne hs hsne i x]
    have hdw : ∀ i : Fin 3, dirDeriv b3 i w x =
        (-((s x) ^ 2)⁻¹ * dirDeriv b3 i s x * a x + (s x)⁻¹ * dirDeriv b3 i a x) * b x +
          (s x)⁻¹ * a x * dirDeriv b3 i b x := fun i => by
      rw [hw_def, dirDeriv_mul b3 i ((hsinv.mul ha).differentiable (by norm_num) x)
        (hb.differentiable (by norm_num) x), hda i]
    have hA : ∀ i j : Fin 3, anisoRealToC A x i j = s x ^ 2 * M x i j := fun i j =>
      anisoRealToC_of_conf hcpos hconf x i j
    simp only [hA, hda, hdb, hdw, Fin.sum_univ_three]
    rw [hMsym x 1 0, hMsym x 2 0, hMsym x 2 1]
    field_simp
    ring
  have hcont_ab : Continuous (fun x =>
      ∑ i : Fin 3, ∑ j : Fin 3, M x i j * dirDeriv b3 i a x * dirDeriv b3 j b x) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hM i j).continuous.mul (continuous_dirDeriv b3 i ha)).mul (continuous_dirDeriv b3 j hb)
  have hcont_ws : Continuous (fun x =>
      ∑ i : Fin 3, ∑ j : Fin 3, M x i j * dirDeriv b3 i w x * dirDeriv b3 j s x) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hM i j).continuous.mul (continuous_dirDeriv b3 i hw)).mul (continuous_dirDeriv b3 j hs)
  have hcont_div : Continuous (divAnisoOpND b3 M s) := continuous_divAnisoOpND hM hs
  have hcont_wd : Continuous (fun x => w x * divAnisoOpND b3 M s x) := hw.continuous.mul hcont_div
  have hint_ab := integrableOn_boxSetND_of_continuous b3 L hcont_ab
  have hint_ws := integrableOn_boxSetND_of_continuous b3 L hcont_ws
  have hint_wd := integrableOn_boxSetND_of_continuous b3 L hcont_wd
  have hgr' : (∫ x in boxSetND b3 L,
      ∑ i : Fin 3, ∑ j : Fin 3, M x i j * dirDeriv b3 i w x * dirDeriv b3 j s x) =
      -∫ x in boxSetND b3 L, w x * divAnisoOpND b3 M s x := by
    rw [integral_add hint_wd hint_ws] at hgr
    linear_combination hgr
  have hwd_eq : ∀ x, w x * divAnisoOpND b3 M s x = confPotential A₀ c x * a x * b x := fun x => by
    simp only [hw_def, confPotential, hs_def, hM_def]
    field_simp [hsne x]
  calc ∫ x in boxSetND b3 L,
        ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A x i j *
            dirDeriv b3 i (fun z => (realCondSqrt c z)⁻¹ * a z) x *
            dirDeriv b3 j (fun z => (realCondSqrt c z)⁻¹ * b z) x
      = ∫ x in boxSetND b3 L,
          ((∑ i : Fin 3, ∑ j : Fin 3, M x i j * dirDeriv b3 i a x * dirDeriv b3 j b x) -
            ∑ i : Fin 3, ∑ j : Fin 3, M x i j * dirDeriv b3 i w x * dirDeriv b3 j s x) :=
        setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x
    _ = (∫ x in boxSetND b3 L,
            ∑ i : Fin 3, ∑ j : Fin 3, M x i j * dirDeriv b3 i a x * dirDeriv b3 j b x) +
          ∫ x in boxSetND b3 L, w x * divAnisoOpND b3 M s x := by
        rw [integral_sub hint_ab hint_ws, hgr']; ring
    _ = _ := by
        congr 1
        exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hwd_eq x

/-! ## Lift errors in `L²` -/

lemma divAnisoOpND_re_im {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (x : R3) :
    divAnisoOpND b3 (anisoRealToC A) v x =
      (divAnisoOpR A (fun z => (v z).re) x : ℂ) +
        Complex.I * (divAnisoOpR A (fun z => (v z).im) x : ℂ) := by
  have hvr : ContDiff ℝ 2 (fun x => (v x).re) := Complex.reCLM.contDiff.comp hv
  have hvi : ContDiff ℝ 2 (fun x => (v x).im) := Complex.imCLM.contDiff.comp hv
  have hvr_c : ContDiff ℝ 2 (fun z => ((v z).re : ℂ)) := Complex.ofRealCLM.contDiff.comp hvr
  have hvi_c : ContDiff ℝ 2 (fun z => ((v z).im : ℂ)) := Complex.ofRealCLM.contDiff.comp hvi
  have hAc : ∀ i j : Fin 3, ContDiff ℝ 1 (fun z => anisoRealToC A z i j) := fun i j =>
    (Complex.ofRealCLM.contDiff.comp (hA i j)).of_le (by norm_num)
  have hdir_v : ∀ j : Fin 3, dirDeriv b3 j v =
      fun z => dirDeriv b3 j (fun w => ((v w).re : ℂ)) z +
        Complex.I * dirDeriv b3 j (fun w => ((v w).im : ℂ)) z := fun j => by
    funext z; unfold dirDeriv
    have hv_eq : v = (fun w => ((v w).re : ℂ)) + (Complex.I • fun w => ((v w).im : ℂ)) :=
      funext fun w => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hv_eq, fderiv_add (hvr_c.differentiable (by norm_num) z)
      ((hvi_c.differentiable (by norm_num) z).const_smul Complex.I),
      fderiv_const_smul (hvi_c.differentiable (by norm_num) z)]
    simp [smul_eq_mul]
  have hterm_c : ∀ (w : R3 → ℂ), ContDiff ℝ 2 w → ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j w y) x :=
    fun w hw i => DifferentiableAt.fun_sum fun j _ =>
      ((hAc i j).differentiable one_ne_zero x).mul
        ((ContinuousLinearMap.apply ℝ ℂ (b3 j)).differentiableAt.comp x
          (((contDiff_succ_iff_fderiv.mp hw).2.2).differentiable one_ne_zero x))
  rw [← divAnisoOpND_ofReal_eq (fun i j => (hA i j).of_le (by norm_num)) hvr x,
    ← divAnisoOpND_ofReal_eq (fun i j => (hA i j).of_le (by norm_num)) hvi x]
  unfold divAnisoOpND
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : (fun y => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j v y) =
      (fun y => ∑ j : Fin 3, anisoRealToC A y i j *
        dirDeriv b3 j (fun w => ((v w).re : ℂ)) y) +
      Complex.I • (fun y => ∑ j : Fin 3, anisoRealToC A y i j *
        dirDeriv b3 j (fun w => ((v w).im : ℂ)) y) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdir_v j]; ring
  rw [hinner]
  change (fderiv ℝ ((fun y => ∑ j : Fin 3, anisoRealToC A y i j *
      dirDeriv b3 j (fun w => ((v w).re : ℂ)) y) +
    Complex.I • (fun y => ∑ j : Fin 3, anisoRealToC A y i j *
      dirDeriv b3 j (fun w => ((v w).im : ℂ)) y)) x) (b3 i) = _
  rw [fderiv_add (hterm_c _ hvr_c i) ((hterm_c _ hvi_c i).const_smul Complex.I),
    fderiv_const_smul (hterm_c _ hvi_c i)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rfl

lemma continuous_divAnisoOpR {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) : Continuous (divAnisoOpR A v) := by
  unfold divAnisoOpR
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h1 : ContDiff ℝ 1 (fun z => A z i j) := (hA i j).of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (fun z => gradVec v z j) := by
    have hv' : ContDiff ℝ 1 (fun z => fderiv ℝ v z) := by
      simpa [Nat.cast_one] using (contDiff_succ_iff_fderiv.mp hv).2.2
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp hv'
  have hprod : ContDiff ℝ 1 (fun z => A z i j * gradVec v z j) := h1.mul h2
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    (hprod.continuous_fderiv one_ne_zero)

/-- `L²(Q_L)` size of the residual of the real and imaginary parts. -/
lemma integral_divAnisoOpR_sq_le {L : ℝ} {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j)) {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) :
    (∫ x in boxSetND b3 L, (divAnisoOpR A (fun z => (v z).re) x) ^ 2) ≤
        (∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2) ∧
      (∫ x in boxSetND b3 L, (divAnisoOpR A (fun z => (v z).im) x) ^ 2) ≤
        ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 := by
  have hvr : ContDiff ℝ 2 (fun x => (v x).re) := Complex.reCLM.contDiff.comp hv
  have hvi : ContDiff ℝ 2 (fun x => (v x).im) := Complex.imCLM.contDiff.comp hv
  have hn : ∀ x, ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 =
      (divAnisoOpR A (fun z => (v z).re) x) ^ 2 + (divAnisoOpR A (fun z => (v z).im) x) ^ 2 :=
    fun x => by
      rw [divAnisoOpND_re_im hA hv x, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hr := continuous_divAnisoOpR hA hvr
  have hi := continuous_divAnisoOpR hA hvi
  have hc : Continuous fun x => ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 := by
    simp_rw [hn]; exact (hr.pow 2).add (hi.pow 2)
  have hI := integrableOn_boxSetND_of_continuous_real b3 L hc
  refine ⟨setIntegral_mono (integrableOn_boxSetND_of_continuous_real b3 L (hr.pow 2)) hI
      fun x => ?_,
    setIntegral_mono (integrableOn_boxSetND_of_continuous_real b3 L (hi.pow 2)) hI fun x => ?_⟩
  · simp only [hn]; nlinarith [sq_nonneg (divAnisoOpR A (fun z => (v z).im) x)]
  · simp only [hn]; nlinarith [sq_nonneg (divAnisoOpR A (fun z => (v z).re) x)]

/-- `|a_A(e, w)| ≤ ‖e‖_{L²} ‖div (A ∇ w)‖_{L²}` for `e ∈ H¹₀(Q_L)` and `w ∈ C²`. -/
lemma abs_h1AnisoBilin_H10_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {e : H1Box3 L} (he : e ∈ H10Box3 L hL)
    {w : R3 → ℝ} (hw : ContDiff ℝ 2 w) :
    |h1AnisoBilin L A e (embH1 L hL w (hw.of_le (by norm_num)))| ≤
      Real.sqrt (h1ValNormSq L e) *
        Real.sqrt (∫ x in boxSetND b3 L, (divAnisoOpR A w x) ^ 2) := by
  have hdc : Continuous (divAnisoOpR A w) := continuous_divAnisoOpR hA hw
  let D : Lp ℝ 2 (μBox3 L) := (memLp_two_μBox3_of_continuous L hdc).toLp (divAnisoOpR A w)
  have hg := h1AnisoBilin_embH1_eq_neg_div hL hc_min hA hE hw he
  have h1 : h1AnisoBilin L A e (embH1 L hL w (hw.of_le (by norm_num))) = -⟪D, h1ValLp L e⟫ := by
    rw [h1AnisoBilin_symm (fun x => (hE x).1), hg, MeasureTheory.L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hdc).coeFn_toLp,
      valProjCLM.coeFn_compLp e.1] with x h1 h2
    change divAnisoOpR A w x * (e.1 x 0) = inner ℝ (D x) ((valProjCLM.compLp e.1) x)
    rw [h1, h2]; simp [valProjCLM, mul_comm]
  have h2 : ‖D‖ ^ 2 = ∫ x in boxSetND b3 L, (divAnisoOpR A w x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hdc).coeFn_toLp] with x hx
    change inner ℝ (D x) (D x) = _
    rw [hx]; simp [sq]
  rw [h1, abs_neg, ← h2, Real.sqrt_sq (norm_nonneg _), h1ValNormSq, Real.sqrt_sq (norm_nonneg _),
    mul_comm]
  exact abs_real_inner_le_norm _ _

/-- `L²` error of the weak lift of a `C²` quasimode. -/
lemma sqrt_h1ValNormSq_lift_sub_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) :
    Real.sqrt (h1ValNormSq L (weakAnisoDirichletLift hL hc_min (fun i j => (hA i j).continuous) hE
        (embH1 L hL v (hv.of_le (by norm_num))) - embH1 L hL v (hv.of_le (by norm_num)))) ≤
      L ^ 2 / (12 * c_min) * Real.sqrt (∫ x in boxSetND b3 L, (divAnisoOpR A v x) ^ 2) := by
  have h1 := h10_poincare_ineq hL (weakAnisoDirichletLift_sub_mem hL hc_min
    (fun i j => (hA i j).continuous) hE (embH1 L hL v (hv.of_le (by norm_num))))
  have h2 := aniso_box_H1_apriori_est_weak hL hc_min hA hE hv
  set I := ∫ x in boxSetND b3 L, (divAnisoOpR A v x) ^ 2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ L ^ 2 / 12))
  have h4 : L ^ 2 / 12 * (L ^ 2 / (12 * c_min ^ 2) * I) = (L ^ 2 / (12 * c_min)) ^ 2 * I := by
    field_simp
  rw [h4] at h3
  refine (Real.sqrt_le_sqrt h3).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Lift error paired with a `C²` function, in `L²` terms.** -/
theorem norm_h1AnisoBilinC_lift_err_le_L2 {L c_min C_max ε ρ : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {u w : R3 → ℂ} (hu : ContDiff ℝ 2 u)
    (hw : ContDiff ℝ 2 w)
    (hres : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) u x‖ ^ 2 ≤ ε)
    (hresw : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) w x‖ ^ 2 ≤ ρ) :
    ‖h1AnisoBilinC L A (weakAnisoDirichletLiftC hL hc_min (fun i j => (hA i j).continuous) hE
        (embH1C L hL u (hu.of_le (by norm_num)))) (embH1C L hL w (hw.of_le (by norm_num))) -
      h1AnisoBilinC L A (embH1C L hL u (hu.of_le (by norm_num)))
        (embH1C L hL w (hw.of_le (by norm_num)))‖ ≤
      4 * (L ^ 2 / (12 * c_min)) * Real.sqrt ε * Real.sqrt ρ := by
  have hAc : ∀ i j : Fin 3, Continuous (fun x => A x i j) := fun i j => (hA i j).continuous
  have hur : ContDiff ℝ 2 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hu
  have hui : ContDiff ℝ 2 (fun x => (u x).im) := Complex.imCLM.contDiff.comp hu
  have hwr : ContDiff ℝ 2 (fun x => (w x).re) := Complex.reCLM.contDiff.comp hw
  have hwi : ContDiff ℝ 2 (fun x => (w x).im) := Complex.imCLM.contDiff.comp hw
  obtain ⟨ir, ii⟩ := integral_divAnisoOpR_sq_le (L := L) hA hu
  obtain ⟨jr, ji⟩ := integral_divAnisoOpR_sq_le (L := L) hA hw
  set K := L ^ 2 / (12 * c_min)
  have hK : 0 ≤ K := by positivity
  have one : ∀ {f k : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hk : ContDiff ℝ 2 k),
      ∫ x in boxSetND b3 L, (divAnisoOpR A f x) ^ 2 ≤ ε →
      ∫ x in boxSetND b3 L, (divAnisoOpR A k x) ^ 2 ≤ ρ →
      |h1AnisoBilin L A (weakAnisoDirichletLift hL hc_min hAc hE
          (embH1 L hL f (hf.of_le (by norm_num)))) (embH1 L hL k (hk.of_le (by norm_num))) -
        h1AnisoBilin L A (embH1 L hL f (hf.of_le (by norm_num)))
          (embH1 L hL k (hk.of_le (by norm_num)))| ≤ K * Real.sqrt ε * Real.sqrt ρ := by
    intro f k hf hk h1 h2
    rw [← h1AnisoBilin_sub_left hc_min hAc hE]
    refine (abs_h1AnisoBilin_H10_le hL hc_min hA hE
      (weakAnisoDirichletLift_sub_mem hL hc_min hAc hE _) hk).trans ?_
    refine mul_le_mul ((sqrt_h1ValNormSq_lift_sub_le hL hc_min hA hE hf).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hK)) (Real.sqrt_le_sqrt h2)
      (Real.sqrt_nonneg _) (by positivity)
  have e1 := one hur hwr (ir.trans hres) (jr.trans hresw)
  have e2 := one hui hwi (ii.trans hres) (ji.trans hresw)
  have e3 := one hur hwi (ir.trans hres) (ji.trans hresw)
  have e4 := one hui hwr (ii.trans hres) (jr.trans hresw)
  unfold h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  dsimp only
  set T := K * Real.sqrt ε * Real.sqrt ρ
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.sub_im,
    Complex.add_im, Complex.mul_im, one_mul, zero_add]
  rw [abs_le] at e1 e2 e3 e4
  have h1 : |(h1AnisoBilin L A (weakAnisoDirichletLift hL hc_min hAc hE (embH1 L hL
      (fun x => (u x).re) (hur.of_le (by norm_num)))) (embH1 L hL (fun x => (w x).re)
        (hwr.of_le (by norm_num))) - h1AnisoBilin L A (weakAnisoDirichletLift hL hc_min hAc hE
      (embH1 L hL (fun x => (u x).im) (hui.of_le (by norm_num)))) (embH1 L hL
        (fun x => (w x).im) (hwi.of_le (by norm_num)))) -
      (h1AnisoBilin L A (embH1 L hL (fun x => (u x).re) (hur.of_le (by norm_num)))
        (embH1 L hL (fun x => (w x).re) (hwr.of_le (by norm_num))) -
      h1AnisoBilin L A (embH1 L hL (fun x => (u x).im) (hui.of_le (by norm_num)))
        (embH1 L hL (fun x => (w x).im) (hwi.of_le (by norm_num))))| ≤ 2 * T := by
    rw [abs_le]; constructor <;> linarith
  have h2 : |(h1AnisoBilin L A (weakAnisoDirichletLift hL hc_min hAc hE (embH1 L hL
      (fun x => (u x).re) (hur.of_le (by norm_num)))) (embH1 L hL (fun x => (w x).im)
        (hwi.of_le (by norm_num))) + h1AnisoBilin L A (weakAnisoDirichletLift hL hc_min hAc hE
      (embH1 L hL (fun x => (u x).im) (hui.of_le (by norm_num)))) (embH1 L hL
        (fun x => (w x).re) (hwr.of_le (by norm_num)))) -
      (h1AnisoBilin L A (embH1 L hL (fun x => (u x).re) (hur.of_le (by norm_num)))
        (embH1 L hL (fun x => (w x).im) (hwi.of_le (by norm_num))) +
      h1AnisoBilin L A (embH1 L hL (fun x => (u x).im) (hui.of_le (by norm_num)))
        (embH1 L hL (fun x => (w x).re) (hwr.of_le (by norm_num))))| ≤ 2 * T := by
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ 2 * T + 2 * T := add_le_add h1 h2
    _ = _ := by ring

/-! ## The Schrödinger pairing -/

/-- Equal hidden-face pairings give equal complex pairings on `C²` complex traces that vanish
on the hidden face. -/
theorem h1AnisoBilinC_lift_eq_of_hiddenFace {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hg₁0 : ∀ x : R3, x 1 = -L / 2 → g₁ x = 0) (hg₂0 : ∀ x : R3, x 1 = -L / 2 → g₂ x = 0) :
    h1AnisoBilinC L A₁ (weakAnisoDirichletLiftC hL hc_min hA₁ hE₁
        (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) (embH1C L hL g₂ (hg₂.of_le (by norm_num))) =
      h1AnisoBilinC L A₂ (weakAnisoDirichletLiftC hL hc_min hA₂ hE₂
        (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) (embH1C L hL g₂ (hg₂.of_le (by norm_num))) := by
  have hg1r : ContDiff ℝ 2 (fun x => (g₁ x).re) := Complex.reCLM.contDiff.comp hg₁
  have hg1i : ContDiff ℝ 2 (fun x => (g₁ x).im) := Complex.imCLM.contDiff.comp hg₁
  have hg2r : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hg2i : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  unfold h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  have hrr := hdtn _ _ hg1r hg2r (fun x hx => by simp [hg₁0 x hx])
    (fun x hx => by simp [hg₂0 x hx])
  have hii := hdtn _ _ hg1i hg2i (fun x hx => by simp [hg₁0 x hx])
    (fun x hx => by simp [hg₂0 x hx])
  have hri := hdtn _ _ hg1r hg2i (fun x hx => by simp [hg₁0 x hx])
    (fun x hx => by simp [hg₂0 x hx])
  have hir := hdtn _ _ hg1i hg2r (fun x hx => by simp [hg₁0 x hx])
    (fun x hx => by simp [hg₂0 x hx])
  unfold weakAnisoDtNPairing at hrr hii hri hir
  rw [hrr, hii, hri, hir]

/-- **Equal hidden-face data bound the Schrödinger pairing**, for `C²` quasimodes that vanish on
the hidden face, in terms of `L²` residuals only. -/
theorem hiddenFace_quasimode_bound {R L c_min C_max ε₁ ε₂ ρ₁ ρ₂ : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) {A₀ A₁ A₂ : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (hsym : ∀ x, (A₀ x).IsSymm)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hconf₁ : ∀ x, A₁ x = c₁ x • A₀ x) (hconf₂ : ∀ x, A₂ x = c₂ x • A₀ x)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    (hv₁0 : ∀ x : R3, x 1 = -L / 2 → v₁ x = 0) (hv₂0 : ∀ x : R3, x 1 = -L / 2 → v₂ x = 0)
    (hres₁ : ∫ x in boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A₁) (fun z => (realCondSqrt c₁ z)⁻¹ * v₁ z) x‖ ^ 2 ≤ ε₁)
    (hres₂ : ∫ x in boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A₂) (fun z => (realCondSqrt c₂ z)⁻¹ * v₂ z) x‖ ^ 2 ≤ ε₂)
    (hW₁ : ∫ x in boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A₂) (fun z => (realCondSqrt c₂ z)⁻¹ * v₁ z) x‖ ^ 2 ≤ ρ₁)
    (hW₂ : ∫ x in boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A₁) (fun z => (realCondSqrt c₁ z)⁻¹ * v₂ z) x‖ ^ 2 ≤ ρ₂) :
    ‖∫ x in boxSetND b3 L, (confPotential A₀ c₁ x - confPotential A₀ c₂ x) * v₁ x * v₂ x‖ ≤
      4 * (L ^ 2 / (12 * c_min)) * Real.sqrt ε₁ * Real.sqrt ρ₂ +
        4 * (L ^ 2 / (12 * c_min)) * Real.sqrt ε₂ * Real.sqrt ρ₁ := by
  have hA₁c2 := contDiff_of_conf hA₀ hc₁ hconf₁
  have hA₂c2 := contDiff_of_conf hA₀ hc₂ hconf₂
  have hsym₁ : ∀ x, (A₁ x).IsSymm := fun x => (hE₁ x).1
  have hsym₂ : ∀ x, (A₂ x).IsSymm := fun x => (hE₂ x).1
  set u₁ : R3 → ℂ := fun z => (realCondSqrt c₁ z)⁻¹ * v₁ z
  set u₂ : R3 → ℂ := fun z => (realCondSqrt c₂ z)⁻¹ * v₂ z
  set w₁ : R3 → ℂ := fun z => (realCondSqrt c₂ z)⁻¹ * v₁ z
  set w₂ : R3 → ℂ := fun z => (realCondSqrt c₁ z)⁻¹ * v₂ z
  have hu₁ : ContDiff ℝ 2 u₁ := contDiff_confTrace hc₁ hc₁pos hv₁
  have hu₂ : ContDiff ℝ 2 u₂ := contDiff_confTrace hc₂ hc₂pos hv₂
  have hw₁ : ContDiff ℝ 2 w₁ := contDiff_confTrace hc₂ hc₂pos hv₁
  have hw₂ : ContDiff ℝ 2 w₂ := contDiff_confTrace hc₁ hc₁pos hv₂
  have hbdry : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) →
      x 1 = -L / 2 ∨ (realCondSqrt c₁ x = 1 ∧ realCondSqrt c₂ x = 1) := by
    intro x hx
    rcases face_cases hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(hcol₁.eventually_one hRL h).self_of_nhds,
        (hcol₂.eventually_one hRL h).self_of_nhds⟩
  have htr₂ : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) → u₂ x = w₂ x := fun x hx => by
    rcases hbdry x hx with h | h
    · simp only [u₂, w₂, hv₂0 x h, mul_zero]
    · simp only [u₂, w₂, h.1, h.2]
  have htr₁ : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) → u₁ x = w₁ x := fun x hx => by
    rcases hbdry x hx with h | h
    · simp only [u₁, w₁, hv₁0 x h, mul_zero]
    · simp only [u₁, w₁, h.1, h.2]
  set g1 := embH1C L hL u₁ (hu₁.of_le (by norm_num))
  set g2 := embH1C L hL u₂ (hu₂.of_le (by norm_num))
  set W1 := embH1C L hL w₁ (hw₁.of_le (by norm_num))
  set W2 := embH1C L hL w₂ (hw₂.of_le (by norm_num))
  set U1 := weakAnisoDirichletLiftC hL hc_min hA₁ hE₁ g1
  set U2 := weakAnisoDirichletLiftC hL hc_min hA₂ hE₂ g2
  -- the two DtN pairings, rewritten through the crossed traces
  have hpair1 : h1AnisoBilinC L A₁ U1 g2 = h1AnisoBilinC L A₁ U1 W2 :=
    h1AnisoBilinC_lift_congr_right hL hc_min hA₁ hE₁ g1 hu₂ hw₂ htr₂
  have hsymC : ∀ (B : AnisoMatR 3), (∀ x, (B x).IsSymm) → ∀ a b : H1Box3C L,
      h1AnisoBilinC L B a b = h1AnisoBilinC L B b a := fun B hB a b => by
    unfold h1AnisoBilinC
    rw [h1AnisoBilin_symm hB a.1 b.1, h1AnisoBilin_symm hB a.2 b.2,
      h1AnisoBilin_symm hB a.1 b.2, h1AnisoBilin_symm hB a.2 b.1]
    exact congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * (b : ℂ)) rfl (add_comm _ _)
  have hpair2 : h1AnisoBilinC L A₂ (weakAnisoDirichletLiftC hL hc_min hA₂ hE₂ g1) g2 =
      h1AnisoBilinC L A₂ W1 U2 := by
    have hDsym : h1AnisoBilinC L A₂ (weakAnisoDirichletLiftC hL hc_min hA₂ hE₂ g1) g2 =
        h1AnisoBilinC L A₂ U2 g1 := by
      have hs := fun a b => weakAnisoDtNPairing_symm hL hc_min hA₂ hE₂ a b
      unfold h1AnisoBilinC weakAnisoDirichletLiftC
      have h11 := hs g1.1 g2.1
      have h22 := hs g1.2 g2.2
      have h12 := hs g1.1 g2.2
      have h21 := hs g1.2 g2.1
      unfold weakAnisoDtNPairing at h11 h22 h12 h21
      rw [h11, h22, h12, h21]
      exact congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * (b : ℂ)) rfl (add_comm _ _)
    rw [hDsym, h1AnisoBilinC_lift_congr_right hL hc_min hA₂ hE₂ g2 hu₁ hw₁ htr₁,
      hsymC A₂ hsym₂]
  have hdtnC := h1AnisoBilinC_lift_eq_of_hiddenFace hL hc_min hA₁ hA₂ hE₁ hE₂ hdtn hu₁ hu₂
    (fun x hx => by simp only [u₁, hv₁0 x hx, mul_zero])
    (fun x hx => by simp only [u₂, hv₂0 x hx, mul_zero])
  have hzero : h1AnisoBilinC L A₁ U1 W2 - h1AnisoBilinC L A₂ W1 U2 = 0 := by
    rw [← hpair1, ← hpair2]
    exact sub_eq_zero.mpr hdtnC
  -- exact conformal Liouville difference on the quasimode traces
  have hcl : h1AnisoBilinC L A₁ g1 W2 - h1AnisoBilinC L A₂ W1 g2 =
      ∫ x in boxSetND b3 L, (confPotential A₀ c₁ x - confPotential A₀ c₂ x) * v₁ x * v₂ x := by
    rw [h1AnisoBilinC_embH1C hL hA₁ (hu₁.of_le (by norm_num)) (hw₂.of_le (by norm_num)),
      h1AnisoBilinC_embH1C hL hA₂ (hw₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)),
      conformal_liouville_hiddenFace hL hA₀ hsym hc₁ hc₁pos hconf₁ hRL hcol₁ hv₁ hv₂ hv₁0,
      conformal_liouville_hiddenFace hL hA₀ hsym hc₂ hc₂pos hconf₂ hRL hcol₂ hv₁ hv₂ hv₁0]
    have hi : ∀ {c : R3 → ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
        IntegrableOn (fun x => confPotential A₀ c x * v₁ x * v₂ x) (boxSetND b3 L) volume :=
      fun hc hcp => integrableOn_boxSetND_of_continuous b3 L
        (((continuous_confPotential hA₀ hc hcp).mul hv₁.continuous).mul hv₂.continuous)
    rw [add_sub_add_left_eq_sub, ← integral_sub (hi hc₁ hc₁pos) (hi hc₂ hc₂pos)]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
  have herr1 := norm_h1AnisoBilinC_lift_err_le_L2 hL hc_min hA₁c2 hE₁ hu₁ hw₂ hres₁ hW₂
  have herr2' := norm_h1AnisoBilinC_lift_err_le_L2 hL hc_min hA₂c2 hE₂ hu₂ hw₁ hres₂ hW₁
  have herr2 : ‖h1AnisoBilinC L A₂ W1 U2 - h1AnisoBilinC L A₂ W1 g2‖ ≤
      4 * (L ^ 2 / (12 * c_min)) * Real.sqrt ε₂ * Real.sqrt ρ₁ := by
    rw [hsymC A₂ hsym₂ W1 U2, hsymC A₂ hsym₂ W1 g2]; exact herr2'
  have hdecomp : (∫ x in boxSetND b3 L,
      (confPotential A₀ c₁ x - confPotential A₀ c₂ x) * v₁ x * v₂ x) =
      -(h1AnisoBilinC L A₁ U1 W2 - h1AnisoBilinC L A₁ g1 W2) +
        (h1AnisoBilinC L A₂ W1 U2 - h1AnisoBilinC L A₂ W1 g2) := by
    rw [← hcl]; linear_combination hzero
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add herr1 herr2

/-- **Schrödinger form.** With `Q_j = ∇·(A₀∇√c_j)/√c_j`, hidden-face data equal and `v_j ∈ C²`
zero on the hidden face, `∫_{Q_L} (Q₁ - Q₂) v₁ v₂` is controlled by the `L²` residuals
`∇·(A₀ ∇v_j) - Q_j v_j` and the `L²` norms of the `v_j`, with a constant independent of `v_j`. -/
theorem hiddenFace_schrodinger_bound {R L c_min C_max : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) {A₀ A₁ A₂ : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (hsym : ∀ x, (A₀ x).IsSymm)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hconf₁ : ∀ x, A₁ x = c₁ x • A₀ x) (hconf₂ : ∀ x, A₂ x = c₂ x • A₀ x)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v₁ v₂ : R3 → ℂ) (δ₁ δ₂ N₁ N₂ : ℝ), ContDiff ℝ 2 v₁ → ContDiff ℝ 2 v₂ →
      (∀ x : R3, x 1 = -L / 2 → v₁ x = 0) → (∀ x : R3, x 1 = -L / 2 → v₂ x = 0) →
      ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A₀) v₁ x - confPotential A₀ c₁ x * v₁ x‖ ^ 2 ≤ δ₁ →
      ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A₀) v₂ x - confPotential A₀ c₂ x * v₂ x‖ ^ 2 ≤ δ₂ →
      ∫ x in boxSetND b3 L, ‖v₁ x‖ ^ 2 ≤ N₁ → ∫ x in boxSetND b3 L, ‖v₂ x‖ ^ 2 ≤ N₂ →
      ‖∫ x in boxSetND b3 L, (confPotential A₀ c₁ x - confPotential A₀ c₂ x) * v₁ x * v₂ x‖ ≤
        K * (Real.sqrt δ₁ * Real.sqrt (δ₂ + N₂) + Real.sqrt δ₂ * Real.sqrt (δ₁ + N₁)) := by
  have hQ₁ := continuous_confPotential hA₀ hc₁ hc₁pos
  have hQ₂ := continuous_confPotential hA₀ hc₂ hc₂pos
  obtain ⟨M, hM⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (hQ₁.sub hQ₂).continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    hc₁.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    hc₂.continuous.continuousOn
  set Cc : ℝ := max 0 (max C₁ C₂)
  have hCc : 0 ≤ Cc := le_max_left _ _
  have hc₁le : ∀ x ∈ boxSetND b3 L, c₁ x ≤ Cc := fun x hx =>
    (le_abs_self _).trans ((hC₁ x (boxSetND_subset_closedBox3 L hx)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hc₂le : ∀ x ∈ boxSetND b3 L, c₂ x ≤ Cc := fun x hx =>
    (le_abs_self _).trans ((hC₂ x (boxSetND_subset_closedBox3 L hx)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  -- the crossed residuals
  have cross : ∀ {c c' : R3 → ℝ} {v : R3 → ℂ} {δ N : ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
      ContDiff ℝ 2 c' → (∀ x, 0 < c' x) → ContDiff ℝ 2 v →
      (∀ x ∈ boxSetND b3 L, ‖confPotential A₀ c' x - confPotential A₀ c x‖ ≤ M) →
      ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c x * v x‖ ^ 2 ≤ δ →
      ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 ≤ N →
      ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c' x * v x‖ ^ 2 ≤
          2 * (1 + M ^ 2) * (δ + N) := by
    intro c c' v δ N hc hcp hc' hcp' hv hMx h1 h2
    have hr : ∀ {k : R3 → ℝ}, ContDiff ℝ 2 k → (∀ x, 0 < k x) → Continuous fun x =>
        ‖divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ k x * v x‖ ^ 2 :=
      fun hk hkp => (((continuous_divAnisoOpND (contDiff_anisoRealToC hA₀) hv).sub
        ((continuous_confPotential hA₀ hk hkp).mul hv.continuous)).norm).pow 2
    have i1 := integrableOn_boxSetND_of_continuous_real b3 L (hr hc hcp)
    have i2 : IntegrableOn (fun x => ‖v x‖ ^ 2) (boxSetND b3 L) :=
      integrableOn_boxSetND_of_continuous_real b3 L (hv.continuous.norm.pow 2)
    have hstep : ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c' x * v x‖ ^ 2 ≤
        2 * (∫ x in boxSetND b3 L,
          ‖divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c x * v x‖ ^ 2) +
          2 * M ^ 2 * ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul _) (i2.const_mul _)]
      refine setIntegral_mono_on (integrableOn_boxSetND_of_continuous_real b3 L (hr hc' hcp'))
        ((i1.const_mul _).add (i2.const_mul _)) (measurableSet_boxSetND b3 L) fun x hx => ?_
      set p := divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c x * v x
      have e : divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c' x * v x =
          p - (confPotential A₀ c' x - confPotential A₀ c x) * v x := by simp only [p]; ring
      have h3 : ‖p - (confPotential A₀ c' x - confPotential A₀ c x) * v x‖ ≤
          ‖p‖ + M * ‖v x‖ := (norm_sub_le _ _).trans (by
        rw [norm_mul]; gcongr; exact hMx x hx)
      rw [e]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg (‖p‖ - M * ‖v x‖)]
    have hδ : 0 ≤ δ := (integral_nonneg fun x => by positivity).trans h1
    have hN : 0 ≤ N := (integral_nonneg fun x => by positivity).trans h2
    have h5 : 2 * M ^ 2 * (∫ x in boxSetND b3 L, ‖v x‖ ^ 2) ≤ 2 * M ^ 2 * N :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith [mul_nonneg (sq_nonneg M) hδ]
  set G : ℝ := Cc * (2 * (1 + M ^ 2)) with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨4 * (L ^ 2 / (12 * c_min)) * Real.sqrt Cc * Real.sqrt G, by positivity,
    fun v₁ v₂ δ₁ δ₂ N₁ N₂ hv₁ hv₂ hv₁0 hv₂0 h₁ h₂ hN₁ hN₂ => ?_⟩
  have hb := hiddenFace_quasimode_bound hL hRL hc_min hA₀ hsym hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂
    hconf₁ hconf₂ hA₁ hA₂ hE₁ hE₂ hdtn hv₁ hv₂ hv₁0 hv₂0
    ((conformal_residual_le hA₀ hsym hc₁ hc₁pos hconf₁ hc₁le hv₁).trans
      (mul_le_mul_of_nonneg_left h₁ hCc))
    ((conformal_residual_le hA₀ hsym hc₂ hc₂pos hconf₂ hc₂le hv₂).trans
      (mul_le_mul_of_nonneg_left h₂ hCc))
    ((conformal_residual_le hA₀ hsym hc₂ hc₂pos hconf₂ hc₂le hv₁).trans
      (mul_le_mul_of_nonneg_left (cross hc₁ hc₁pos hc₂ hc₂pos hv₁ (fun x hx => by
        rw [norm_sub_rev]; exact hM x (boxSetND_subset_closedBox3 L hx)) h₁ hN₁) hCc))
    ((conformal_residual_le hA₀ hsym hc₁ hc₁pos hconf₁ hc₁le hv₂).trans
      (mul_le_mul_of_nonneg_left (cross hc₂ hc₂pos hc₁ hc₁pos hv₂ (fun x hx =>
        hM x (boxSetND_subset_closedBox3 L hx)) h₂ hN₂) hCc))
  refine hb.trans_eq ?_
  rw [show ∀ t, Cc * (2 * (1 + M ^ 2) * t) = G * t from fun t => by rw [hG]; ring,
    show ∀ t, Cc * (2 * (1 + M ^ 2) * t) = G * t from fun t => by rw [hG]; ring,
    Real.sqrt_mul hCc, Real.sqrt_mul hCc, Real.sqrt_mul hG0, Real.sqrt_mul hG0]
  ring

end MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D
