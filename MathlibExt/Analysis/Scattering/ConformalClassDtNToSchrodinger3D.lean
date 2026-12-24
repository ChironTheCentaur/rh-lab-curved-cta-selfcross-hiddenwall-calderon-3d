/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
public import MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D

/-!
# Weak `H¹` DtN Data in a Fixed Conformal Class → Schrödinger Pairing Identity (3D)

Rung 1 of the DKSU end-to-end ladder: it turns equal weak `H¹(Q_L)` Dirichlet-to-Neumann maps
of two anisotropic conductivities in one conformal class, `A_j = c_j A₀`, into a statement about
the Schrödinger potentials `Q_j = ∇·(A₀ ∇√c_j) / √c_j` tested against `C²` quasimodes.

## Main results

* `conformal_liouville_bilin_identity_C`: for a fixed symmetric `C²` matrix field `A₀`, a
  positive `C²` factor `c` whose square root has zero gradient on `∂Q_L`, and `C²` functions
  `a, b`,
  `∫_{Q_L} c A₀ ∇(c^{-1/2} a) · ∇(c^{-1/2} b) = ∫_{Q_L} A₀ ∇a · ∇b + ∫_{Q_L} Q_c a b`.
* `divAnisoOpND_conf_liouville`: the pointwise Liouville identity
  `∇·(c A₀ ∇(c^{-1/2} v)) = √c (∇·(A₀ ∇v) - Q_c v)`.
* `conformal_weak_dtn_quasimode_bound`: if `A_j = c_j A₀` with `c_j = 1` off a ball of radius
  `R`, `2 R < L`, and `HasEqualWeakH1AnisoDtN` holds, then for every pair of `C²` functions
  `v₁, v₂`,
  `‖∫_{Q_L} (Q₁ - Q₂) v₁ v₂‖ ≤ 2 C_max √H (√(κ ε₁) + √(κ ε₂))`, `κ = L² / (12 c_min²)`,
  where `ε_j` bounds the `L²(Q_L)` conductivity residual of `c_j^{-1/2} v_j` and `H` bounds the
  `H¹` gradient norms of the crossed traces `c₂^{-1/2} v₁`, `c₁^{-1/2} v₂`.
* `conformal_weak_dtn_schrodinger_quasimode_bound`: the same bound with the residual measured in
  Schrödinger form, `‖∇·(A₀ ∇v_j) - Q_j v_j‖²`, times an upper bound `C_c` of `c_j`.
* `conformal_weak_dtn_schrodinger_exact`: exact `C²` solutions of `∇·(A₀ ∇v_j) = Q_j v_j`
  give `∫_{Q_L} (Q₁ - Q₂) v₁ v₂ = 0`.
* `cta_weak_dtn_schrodinger_quasimode_bound`, `cta_weak_dtn_schrodinger_exact`: the curved CTA
  case `A₀ = diag(e^{2μ(x₁, x₂)}, 1, 1)`, where `Q_j = e^{2μ} q_{c_j}` with the DKSU potential
  `q_c = Δ_g(√c) / √c` (`ctaPotential`) and the Schrödinger operator is `e^{2μ}(Δ_g - q_c)`.

## Honest scope

This is a formalization of a standard step of Dos Santos Ferreira–Kenig–Salo–Uhlmann (2009), not
new mathematics. Data are the proved weak `H¹(Q_L)` DtN pairings for `C²` traces. Conductivities
are known (equal to `A₀`) near `∂Q_L`. The quasimodes `v_j` are arbitrary `C²` functions: this
file does not construct CGO solutions, does not take the large-parameter limit and does not
derive the attenuated geodesic X-ray transform (the `hxray` input of AH58). Those are the next
rungs.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D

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
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)

/-! ## Section 0: The conformal class, its potential and boundary behaviour -/

section ConformalClass

/-- The conformal multiple `c A₀` of a real matrix field `A₀`. -/
noncomputable def confMat (A₀ : AnisoMatR 3) (c : R3 → ℝ) : AnisoMatR 3 :=
  fun x => c x • A₀ x

/-- The Schrödinger potential of the conformal factor `c` relative to `A₀`:
`Q_c = ∇·(A₀ ∇√c) / √c`. -/
noncomputable def confPotential (A₀ : AnisoMatR 3) (c : R3 → ℝ) (x : R3) : ℂ :=
  divAnisoOpND b3 (anisoRealToC A₀) (realCondSqrt c) x / realCondSqrt c x

/-- The full gradient of `s` vanishes on every face of `∂Q_L`. -/
def GradVanishesOnBdry (L : ℝ) (s : R3 → ℂ) : Prop :=
  ∀ (i j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    dirDeriv b3 j s (boxPoint b3 i (L / 2) y) = 0 ∧
    dirDeriv b3 j s (boxPoint b3 i (-L / 2) y) = 0

lemma confMat_apply (A₀ : AnisoMatR 3) (c : R3 → ℝ) (x : R3) (i j : Fin 3) :
    confMat A₀ c x i j = c x * A₀ x i j := by
  simp [confMat]

lemma contDiff_confMat {n : WithTop ℕ∞} {A₀ : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ n (fun x => A₀ x i j)) {c : R3 → ℝ} (hc : ContDiff ℝ n c)
    (i j : Fin 3) : ContDiff ℝ n (fun x => confMat A₀ c x i j) := by
  simp only [confMat_apply]
  exact hc.mul (hA₀ i j)

lemma contDiff_of_conf {n : WithTop ℕ∞} {A₀ A : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ n (fun x => A₀ x i j)) {c : R3 → ℝ} (hc : ContDiff ℝ n c)
    (hconf : ∀ x, A x = c x • A₀ x) (i j : Fin 3) : ContDiff ℝ n (fun x => A x i j) := by
  have h : (fun x => A x i j) = fun x => confMat A₀ c x i j := funext fun x => by
    rw [hconf x]; rfl
  rw [h]; exact contDiff_confMat hA₀ hc i j

lemma anisoRealToC_of_conf {A₀ A : AnisoMatR 3} {c : R3 → ℝ} (hcpos : ∀ x, 0 < c x)
    (hconf : ∀ x, A x = c x • A₀ x) (x : R3) (i j : Fin 3) :
    anisoRealToC A x i j = realCondSqrt c x ^ 2 * anisoRealToC A₀ x i j := by
  rw [realCondSqrt_sq hcpos x]
  simp [anisoRealToC, hconf x]

lemma contDiff_inv_realCondSqrt {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x) :
    ContDiff ℝ 2 (fun z => (realCondSqrt c z)⁻¹) := by
  rw [contDiff_iff_contDiffAt]; intro z
  exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hcpos z)).comp z
    (contDiff_realCondSqrt hc hcpos).contDiffAt

lemma contDiff_confTrace {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (fun z => (realCondSqrt c z)⁻¹ * v z) :=
  (contDiff_inv_realCondSqrt hc hcpos).mul hv

/-- The anisotropic divergence of a `C²` function against a `C²` matrix field is continuous. -/
lemma continuous_divAnisoOpND {M : AnisoMat 3} (hM : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => M x i j))
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) : Continuous (divAnisoOpND b3 M u) := by
  unfold divAnisoOpND
  refine continuous_finsetSum _ fun i _ => ?_
  have hf : ContDiff ℝ 1 (fun y => ∑ j : Fin 3, M y i j * dirDeriv b3 j u y) :=
    ContDiff.sum fun j _ => ((hM i j).of_le (by norm_num)).mul (contDiff_dirDeriv b3 j hu)
  exact (ContinuousLinearMap.apply ℝ ℂ (b3 i)).continuous.comp (hf.continuous_fderiv one_ne_zero)

lemma contDiff_anisoRealToC {A₀ : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (i j : Fin 3) :
    ContDiff ℝ 2 (fun x => anisoRealToC A₀ x i j) :=
  Complex.ofRealCLM.contDiff.comp (hA₀ i j)

lemma continuous_confPotential {A₀ : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) {c : R3 → ℝ} (hc : ContDiff ℝ 2 c)
    (hcpos : ∀ x, 0 < c x) : Continuous (confPotential A₀ c) :=
  (continuous_divAnisoOpND (contDiff_anisoRealToC hA₀) (contDiff_realCondSqrt hc hcpos)).div
    (contDiff_realCondSqrt hc hcpos).continuous (realCondSqrt_ne_zero hcpos)

/-- Continuous real functions are integrable on `Q_L`. -/
lemma integrableOn_boxSetND_of_continuous_real (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    {f : R3 → ℝ} (hf : Continuous f) : IntegrableOn f (boxSetND b L) volume := by
  have hsub : boxSetND b L ⊆
      boxCoordEquiv b '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2)) := by
    intro x hx
    refine ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
    rw [boxCoordEquiv_apply]
    have hrepr : WithLp.toLp 2 (fun j => ⟪b j, x⟫) = b.repr x := by
      ext j; rw [b.repr_apply_apply]
    rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
  have hK : IsCompact
      (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)))
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

/-- A point of a face of `∂Q_L` lies outside `closedBall 0 R` when `2 R < L`. -/
lemma notMem_closedBall_of_face {R L : ℝ} (hRL : 2 * R < L) {x : R3}
    (hx : ∃ i : Fin 3, |⟪b3 i, x⟫| = L / 2) : x ∉ Metric.closedBall (0 : R3) R := fun hb => by
  obtain ⟨i, ht⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have hcs : |⟪b3 i, x⟫| ≤ R := by
    calc |⟪b3 i, x⟫| ≤ ‖b3 i‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [b3.orthonormal.1 i, one_mul]
      _ ≤ R := hb
  rw [ht] at hcs
  linarith

lemma face_of_boxPoint {L : ℝ} (i : Fin 3) {t : ℝ} (ht : |t| = L / 2) (y : Fin 2 → ℝ) :
    ∃ j : Fin 3, |⟪b3 j, boxPoint b3 i t y⟫| = L / 2 :=
  ⟨i, by rw [boxPoint_inner_same, ht]⟩

/-- If `c = 1` off `closedBall 0 R` with `2 R < L`, then `√c` is locally `1` near `∂Q_L`. -/
lemma realCondSqrt_eventually_one {R L : ℝ} (hRL : 2 * R < L) {c : R3 → ℝ}
    (hsupp : tsupport (fun x => c x - 1) ⊆ Metric.closedBall (0 : R3) R) {x : R3}
    (hxf : ∃ i : Fin 3, |⟪b3 i, x⟫| = L / 2) :
    realCondSqrt c =ᶠ[𝓝 x] Function.const R3 (1 : ℂ) := by
  have hx : x ∉ tsupport (fun x => c x - 1) := fun h =>
    notMem_closedBall_of_face hRL hxf (hsupp h)
  have hopen : IsOpen (tsupport (fun z => c z - 1))ᶜ := (isClosed_tsupport _).isOpen_compl
  filter_upwards [hopen.mem_nhds hx] with z hz
  have h0 : c z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => c w - 1) hz
  have h1 : c z = 1 := by linarith
  simp [realCondSqrt, h1]

lemma gradVanishesOnBdry_of_tsupport {R L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) {c : R3 → ℝ}
    (hsupp : tsupport (fun x => c x - 1) ⊆ Metric.closedBall (0 : R3) R) :
    GradVanishesOnBdry L (realCondSqrt c) := by
  intro i j y _
  have hloc : ∀ t : ℝ, |t| = L / 2 → dirDeriv b3 j (realCondSqrt c) (boxPoint b3 i t y) = 0 :=
    fun t ht => by
      unfold dirDeriv
      rw [(realCondSqrt_eventually_one hRL hsupp (face_of_boxPoint i ht y)).fderiv_eq,
        fderiv_const]
      simp
  exact ⟨hloc (L / 2) (abs_of_pos (by linarith)),
    hloc (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩

lemma realCondSqrt_eq_one_of_face {R L : ℝ} (hRL : 2 * R < L) {c : R3 → ℝ}
    (hsupp : tsupport (fun x => c x - 1) ⊆ Metric.closedBall (0 : R3) R) {x : R3}
    (hxf : ∃ i : Fin 3, |⟪b3 i, x⟫| = L / 2) : realCondSqrt c x = 1 :=
  (realCondSqrt_eventually_one hRL hsupp hxf).self_of_nhds

end ConformalClass

/-! ## Section 1: Conformal Liouville identities -/

section ConformalLiouville

/-- Derivative of `1 / s` along `b3 j`. -/
lemma dirDeriv_inv_of_ne {s : R3 → ℂ} (hs : ContDiff ℝ 2 s) (hsne : ∀ x, s x ≠ 0) (j : Fin 3)
    (x : R3) : dirDeriv b3 j (fun z => (s z)⁻¹) x = -((s x) ^ 2)⁻¹ * dirDeriv b3 j s x := by
  unfold dirDeriv
  have hcomp : HasFDerivAt (fun z => (s z)⁻¹) ((-(s x ^ 2)⁻¹ : ℂ) • fderiv ℝ s x) x := by
    have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-(s x ^ 2)⁻¹) (s x) := hasDerivAt_inv (hsne x)
    have h2 :=
      (h1.hasFDerivAt.restrictScalars ℝ).comp x (hs.differentiable (by norm_num) x).hasFDerivAt
    exact h2.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [mul_comm])
  rw [hcomp.fderiv]
  rfl

/-- **Conformal bilinear Liouville identity on `Q_L`.** For a symmetric `C²` matrix field `A₀`,
a positive `C²` factor `c` with `∇√c = 0` on `∂Q_L`, and `C²` functions `a, b`,
`∫ c A₀ ∇(c^{-1/2} a) · ∇(c^{-1/2} b) = ∫ A₀ ∇a · ∇b + ∫ Q_c a b`. -/
theorem conformal_liouville_bilin_identity_C {L : ℝ} (hL : 0 < L) {A₀ A : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (hsym : ∀ x, (A₀ x).IsSymm)
    {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x)
    (hconf : ∀ x, A x = c x • A₀ x) (hgrad : GradVanishesOnBdry L (realCondSqrt c))
    {a b : R3 → ℂ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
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
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    simp only [(hgrad i _ y hy).1, (hgrad i _ y hy).2, mul_zero, Finset.sum_const_zero,
      sub_self]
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

/-- **Pointwise conformal Liouville identity:**
`∇·(c A₀ ∇(c^{-1/2} v)) = √c (∇·(A₀ ∇v) - Q_c v)` for symmetric `C²` `A₀`. -/
theorem divAnisoOpND_conf_liouville {A₀ A : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (hsym : ∀ x, (A₀ x).IsSymm)
    {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x)
    (hconf : ∀ x, A x = c x • A₀ x) {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (x : R3) :
    divAnisoOpND b3 (anisoRealToC A) (fun z => (realCondSqrt c z)⁻¹ * v z) x =
      realCondSqrt c x *
        (divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c x * v x) := by
  set A₀c : AnisoMat 3 := anisoRealToC A₀ with hA₀c_def
  set s : R3 → ℂ := realCondSqrt c with hs_def
  have hs : ContDiff ℝ 2 s := contDiff_realCondSqrt hc hcpos
  have hsne : ∀ y, s y ≠ 0 := realCondSqrt_ne_zero hcpos
  have hA₀_c2 : ∀ i j : Fin 3, ContDiff ℝ 2 (fun y => A₀c y i j) := contDiff_anisoRealToC hA₀
  have hA₀_sym : ∀ y (i j : Fin 3), A₀c y i j = A₀c y j i := fun y i j => by
    simp only [hA₀c_def, anisoRealToC]; rw [(hsym y).apply i j]
  have hstep : ∀ i : Fin 3,
      (fun y => ∑ j : Fin 3, anisoRealToC A y i j *
          dirDeriv b3 j (fun z => (s z)⁻¹ * v z) y) =
      fun y => s y * (∑ j : Fin 3, A₀c y i j * dirDeriv b3 j v y) -
        v y * (∑ j : Fin 3, A₀c y i j * dirDeriv b3 j s y) := fun i => by
    funext y
    have hq : ∀ j : Fin 3, dirDeriv b3 j (fun z => (s z)⁻¹ * v z) y =
        -((s y) ^ 2)⁻¹ * dirDeriv b3 j s y * v y + (s y)⁻¹ * dirDeriv b3 j v y := fun j => by
      rw [dirDeriv_mul b3 j ((contDiff_inv_realCondSqrt hc hcpos).differentiable (by norm_num) y)
        (hv.differentiable (by norm_num) y), dirDeriv_inv_of_ne hs hsne j y]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [anisoRealToC_of_conf hcpos hconf y i j, hq j]
    have hsn := hsne y
    field_simp
    ring
  have hdiv_eq : divAnisoOpND b3 (anisoRealToC A) (fun y => (s y)⁻¹ * v y) x =
      s x * divAnisoOpND b3 A₀c v x - v x * divAnisoOpND b3 A₀c s x := by
    unfold divAnisoOpND
    simp_rw [hstep]
    have hdiff : ∑ i : Fin 3, dirDeriv b3 i
        (fun y => s y * (∑ j : Fin 3, A₀c y i j * dirDeriv b3 j v y) -
          v y * (∑ j : Fin 3, A₀c y i j * dirDeriv b3 j s y)) x =
        ∑ i : Fin 3,
          (dirDeriv b3 i s x * (∑ j : Fin 3, A₀c x i j * dirDeriv b3 j v x) +
            s x * dirDeriv b3 i (fun y => ∑ j : Fin 3, A₀c y i j * dirDeriv b3 j v y) x -
            (dirDeriv b3 i v x * (∑ j : Fin 3, A₀c x i j * dirDeriv b3 j s x) +
              v x * dirDeriv b3 i (fun y => ∑ j : Fin 3, A₀c y i j * dirDeriv b3 j s y) x)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let fv : R3 → ℂ := fun y => ∑ j : Fin 3, A₀c y i j * dirDeriv b3 j v y
      let fs : R3 → ℂ := fun y => ∑ j : Fin 3, A₀c y i j * dirDeriv b3 j s y
      have hfv : DifferentiableAt ℝ fv x :=
        (ContDiff.sum fun j _ => ((hA₀_c2 i j).of_le (by norm_num)).mul
          (contDiff_dirDeriv b3 j hv)).differentiable one_ne_zero x
      have hfs : DifferentiableAt ℝ fs x :=
        (ContDiff.sum fun j _ => ((hA₀_c2 i j).of_le (by norm_num)).mul
          (contDiff_dirDeriv b3 j hs)).differentiable one_ne_zero x
      have hsx : DifferentiableAt ℝ s x := hs.differentiable (by norm_num) x
      have hvx : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
      have hsfv : DifferentiableAt ℝ (fun y => s y * fv y) x := hsx.mul hfv
      have hvfs : DifferentiableAt ℝ (fun y => v y * fs y) x := hvx.mul hfs
      change dirDeriv b3 i (fun y => s y * fv y - v y * fs y) x = _
      rw [dirDeriv_sub b3 i hsfv hvfs,
        dirDeriv_mul b3 i hsx hfv, dirDeriv_mul b3 i hvx hfs]
    rw [hdiff]
    have hcross : ∑ i : Fin 3, dirDeriv b3 i s x * (∑ j : Fin 3, A₀c x i j * dirDeriv b3 j v x) =
        ∑ i : Fin 3, dirDeriv b3 i v x * (∑ j : Fin 3, A₀c x i j * dirDeriv b3 j s x) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hA₀_sym x j i]; ring
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcross]; ring
  change divAnisoOpND b3 (anisoRealToC A) (fun y => (s y)⁻¹ * v y) x = _
  rw [hdiv_eq]
  unfold confPotential
  rw [← hs_def, ← hA₀c_def]
  have hsn := hsne x
  field_simp

end ConformalLiouville

/-! ## Section 2: Equal weak DtN maps → quasimode bound on the Schrödinger pairing -/

section DtNToSchrodinger

/-- Equal real weak DtN pairings give equal complex pairings on `C²` complex traces. -/
theorem h1AnisoBilinC_lift_eq_of_hasEqualWeakH1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) :
    h1AnisoBilinC L A₁ (weakAnisoDirichletLiftC hL hc_min hA₁ hE₁
        (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) (embH1C L hL g₂ (hg₂.of_le (by norm_num))) =
      h1AnisoBilinC L A₂ (weakAnisoDirichletLiftC hL hc_min hA₂ hE₂
        (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) (embH1C L hL g₂ (hg₂.of_le (by norm_num))) := by
  have hg1r : ContDiff ℝ 2 (fun x => (g₁ x).re) := Complex.reCLM.contDiff.comp hg₁
  have hg1i : ContDiff ℝ 2 (fun x => (g₁ x).im) := Complex.imCLM.contDiff.comp hg₁
  have hg2r : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hg2i : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  unfold h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  have hrr := hdtn _ _ hg1r hg2r
  have hii := hdtn _ _ hg1i hg2i
  have hri := hdtn _ _ hg1r hg2i
  have hir := hdtn _ _ hg1i hg2r
  unfold weakAnisoDtNPairing at hrr hii hri hir
  rw [hrr, hii, hri, hir]

/-- Replacing the second argument by one with the same boundary trace does not change the
pairing against a weak `A`-harmonic lift. -/
theorem h1AnisoBilinC_lift_congr_right {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3C L) {u w : R3 → ℂ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (htr : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) → u x = w x) :
    h1AnisoBilinC L A (weakAnisoDirichletLiftC hL hc_min hA hE g)
        (embH1C L hL u (hu.of_le (by norm_num))) =
      h1AnisoBilinC L A (weakAnisoDirichletLiftC hL hc_min hA hE g)
        (embH1C L hL w (hw.of_le (by norm_num))) := by
  have hmem : ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ 2 (fun x => f (u x)))
      (hf' : ContDiff ℝ 2 (fun x => f (w x))),
      embH1 L hL (fun x => f (u x)) (hf.of_le (by norm_num)) -
        embH1 L hL (fun x => f (w x)) (hf'.of_le (by norm_num)) ∈ H10Box3 L hL :=
    fun f hf hf' => embH1_sub_mem_H10Box3_of_sameBdryTrace hL hf hf' fun j y _ =>
      ⟨congrArg f (htr _ ⟨j, by rw [boxPoint_inner_same, abs_of_pos (by linarith)]⟩),
       congrArg f (htr _ ⟨j, by rw [boxPoint_inner_same, neg_div, abs_neg,
         abs_of_pos (by linarith)]⟩)⟩
  have hmem_re := hmem Complex.re (Complex.reCLM.contDiff.comp hu)
    (Complex.reCLM.contDiff.comp hw)
  have hmem_im := hmem Complex.im (Complex.imCLM.contDiff.comp hu)
    (Complex.imCLM.contDiff.comp hw)
  have hsub_zero : ∀ (a : H1Box3 L),
      (∀ φ ∈ H10Box3 L hL, h1AnisoBilin L A a φ = 0) →
      ∀ b₁ b₂ : H1Box3 L, b₁ - b₂ ∈ H10Box3 L hL →
        h1AnisoBilin L A a b₁ = h1AnisoBilin L A a b₂ := by
    intro a ha b₁ b₂ hbm
    have h0 := ha (b₁ - b₂) hbm
    rw [h1AnisoBilin_sub_right hc_min hA hE] at h0
    linarith
  have hhar1 := weakAnisoDirichletLift_harmonic hL hc_min hA hE g.1
  have hhar2 := weakAnisoDirichletLift_harmonic hL hc_min hA hE g.2
  unfold h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  dsimp only
  rw [hsub_zero _ hhar1 _ _ hmem_re, hsub_zero _ hhar2 _ _ hmem_im,
    hsub_zero _ hhar1 _ _ hmem_im, hsub_zero _ hhar2 _ _ hmem_re]

/-- Bilinear form error from replacing a lift by its quasimode trace. -/
theorem norm_h1AnisoBilinC_lift_err_le {L c_min C_max ε H : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {u : R3 → ℂ} (hu : ContDiff ℝ 2 u)
    (hres : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) u x‖ ^ 2 ≤ ε)
    (W : H1Box3C L) (hW : h1GradNormSqC L W ≤ H) :
    ‖h1AnisoBilinC L A (weakAnisoDirichletLiftC hL hc_min (fun i j => (hA i j).continuous) hE
        (embH1C L hL u (hu.of_le (by norm_num)))) W -
      h1AnisoBilinC L A (embH1C L hL u (hu.of_le (by norm_num))) W‖ ≤
      2 * C_max * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * ε) * Real.sqrt H := by
  set g := embH1C L hL u (hu.of_le (by norm_num))
  set U := weakAnisoDirichletLiftC hL hc_min (fun i j => (hA i j).continuous) hE g
  have hAc : ∀ i j : Fin 3, Continuous (fun x => A x i j) := fun i j => (hA i j).continuous
  have hC_nn : 0 ≤ C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2; linarith
  have hap : h1GradNormSqC L (U.1 - g.1, U.2 - g.2) ≤ L ^ 2 / (12 * c_min ^ 2) * ε :=
    (aniso_box_H1_apriori_est_weak_C hL hc_min hA hE hu).trans
      (mul_le_mul_of_nonneg_left hres (by positivity))
  have hsub : h1AnisoBilinC L A U W - h1AnisoBilinC L A g W =
      h1AnisoBilinC L A (U.1 - g.1, U.2 - g.2) W := by
    unfold h1AnisoBilinC
    simp only [h1AnisoBilin_sub_left hc_min hAc hE]
    push_cast; ring
  rw [hsub]
  exact (norm_h1AnisoBilinC_le hc_min hAc hE _ W).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hap) (by positivity))
      (Real.sqrt_le_sqrt hW) (Real.sqrt_nonneg _) (by positivity))

/-- **Equal weak `H¹` DtN maps in a conformal class bound the Schrödinger pairing.**
Let `A₀` be a symmetric `C²` matrix field and `A_j = c_j A₀` with `C²` factors `c_j > 0`,
`c_j = 1` off `closedBall 0 R`, `2 R < L`, both uniformly elliptic. If the weak `H¹(Q_L)` DtN
maps of `A₁, A₂` agree, then for all `C²` functions `v₁, v₂`
`‖∫_{Q_L} (Q₁ - Q₂) v₁ v₂‖ ≤ 2 C_max √(κ ε₁) √H + 2 C_max √(κ ε₂) √H`,
`κ = L² / (12 c_min²)`, where `ε_j` bounds `‖∇·(A_j ∇(c_j^{-1/2} v_j))‖²_{L²(Q_L)}` and `H`
bounds the gradient norms of `c₂^{-1/2} v₁` and `c₁^{-1/2} v₂`. -/
theorem conformal_weak_dtn_quasimode_bound {R L c_min C_max ε₁ ε₂ H : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) {A₀ A₁ A₂ : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (hsym : ∀ x, (A₀ x).IsSymm)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hconf₁ : ∀ x, A₁ x = c₁ x • A₀ x) (hconf₂ : ∀ x, A₂ x = c₂ x • A₀ x)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    (hres₁ : ∫ x in boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A₁) (fun z => (realCondSqrt c₁ z)⁻¹ * v₁ z) x‖ ^ 2 ≤ ε₁)
    (hres₂ : ∫ x in boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A₂) (fun z => (realCondSqrt c₂ z)⁻¹ * v₂ z) x‖ ^ 2 ≤ ε₂)
    (hW₁ : h1GradNormSqC L (embH1C L hL (fun z => (realCondSqrt c₂ z)⁻¹ * v₁ z)
      ((contDiff_confTrace hc₂ hc₂pos hv₁).of_le (by norm_num))) ≤ H)
    (hW₂ : h1GradNormSqC L (embH1C L hL (fun z => (realCondSqrt c₁ z)⁻¹ * v₂ z)
      ((contDiff_confTrace hc₁ hc₁pos hv₂).of_le (by norm_num))) ≤ H) :
    ‖∫ x in boxSetND b3 L, (confPotential A₀ c₁ x - confPotential A₀ c₂ x) * v₁ x * v₂ x‖ ≤
      2 * C_max * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * ε₁) * Real.sqrt H +
        2 * C_max * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * ε₂) * Real.sqrt H := by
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
      realCondSqrt c₁ x = 1 ∧ realCondSqrt c₂ x = 1 := by
    intro x hx
    exact ⟨realCondSqrt_eq_one_of_face hRL hsupp₁ hx, realCondSqrt_eq_one_of_face hRL hsupp₂ hx⟩
  have htr₂ : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) → u₂ x = w₂ x := fun x hx => by
    simp only [u₂, w₂, (hbdry x hx).1, (hbdry x hx).2]
  have htr₁ : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) → u₁ x = w₁ x := fun x hx => by
    simp only [u₁, w₁, (hbdry x hx).1, (hbdry x hx).2]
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
  have hdtnC := h1AnisoBilinC_lift_eq_of_hasEqualWeakH1 hL hc_min hA₁ hA₂ hE₁ hE₂ hdtn hu₁ hu₂
  have hzero : h1AnisoBilinC L A₁ U1 W2 - h1AnisoBilinC L A₂ W1 U2 = 0 := by
    rw [← hpair1, ← hpair2]
    exact sub_eq_zero.mpr hdtnC
  -- exact conformal Liouville difference on the quasimode traces
  have hcl : h1AnisoBilinC L A₁ g1 W2 - h1AnisoBilinC L A₂ W1 g2 =
      ∫ x in boxSetND b3 L, (confPotential A₀ c₁ x - confPotential A₀ c₂ x) * v₁ x * v₂ x := by
    rw [h1AnisoBilinC_embH1C hL hA₁ (hu₁.of_le (by norm_num)) (hw₂.of_le (by norm_num)),
      h1AnisoBilinC_embH1C hL hA₂ (hw₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)),
      conformal_liouville_bilin_identity_C hL hA₀ hsym hc₁ hc₁pos hconf₁
        (gradVanishesOnBdry_of_tsupport hL hRL hsupp₁) hv₁ hv₂,
      conformal_liouville_bilin_identity_C hL hA₀ hsym hc₂ hc₂pos hconf₂
        (gradVanishesOnBdry_of_tsupport hL hRL hsupp₂) hv₁ hv₂]
    have hi : ∀ {c : R3 → ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
        IntegrableOn (fun x => confPotential A₀ c x * v₁ x * v₂ x) (boxSetND b3 L) volume :=
      fun hc hcp => integrableOn_boxSetND_of_continuous b3 L
        (((continuous_confPotential hA₀ hc hcp).mul hv₁.continuous).mul hv₂.continuous)
    rw [add_sub_add_left_eq_sub, ← integral_sub (hi hc₁ hc₁pos) (hi hc₂ hc₂pos)]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
  have herr1 := norm_h1AnisoBilinC_lift_err_le hL hc_min hA₁c2 hE₁ hu₁ hres₁ W2 hW₂
  have herr2' := norm_h1AnisoBilinC_lift_err_le hL hc_min hA₂c2 hE₂ hu₂ hres₂ W1 hW₁
  have herr2 : ‖h1AnisoBilinC L A₂ W1 U2 - h1AnisoBilinC L A₂ W1 g2‖ ≤
      2 * C_max * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * ε₂) * Real.sqrt H := by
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

end DtNToSchrodinger

/-! ## Section 3: Schrödinger-form residuals and exact solutions -/

section SchrodingerForm

/-- The conductivity residual of `c^{-1/2} v` is controlled by the Schrödinger residual of `v`. -/
theorem conformal_residual_le {L Cc : ℝ} {A₀ A : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (hsym : ∀ x, (A₀ x).IsSymm)
    {c : R3 → ℝ} (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x)
    (hconf : ∀ x, A x = c x • A₀ x) (hcle : ∀ x ∈ boxSetND b3 L, c x ≤ Cc)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) :
    ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A) (fun z => (realCondSqrt c z)⁻¹ * v z) x‖ ^ 2 ≤
      Cc * ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c x * v x‖ ^ 2 := by
  have hcont : Continuous (fun x =>
      divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c x * v x) :=
    (continuous_divAnisoOpND (contDiff_anisoRealToC hA₀) hv).sub
      ((continuous_confPotential hA₀ hc hcpos).mul hv.continuous)
  have hcontR : Continuous (fun x =>
      ‖divAnisoOpND b3 (anisoRealToC A₀) v x - confPotential A₀ c x * v x‖ ^ 2) :=
    (continuous_norm.comp hcont).pow 2
  have hcontL : Continuous (fun x =>
      ‖divAnisoOpND b3 (anisoRealToC A) (fun z => (realCondSqrt c z)⁻¹ * v z) x‖ ^ 2) :=
    (continuous_norm.comp (continuous_divAnisoOpND
      (fun i j => contDiff_anisoRealToC (contDiff_of_conf hA₀ hc hconf) i j)
      (contDiff_confTrace hc hcpos hv))).pow 2
  have hiR := integrableOn_boxSetND_of_continuous_real b3 L hcontR
  have hiL := integrableOn_boxSetND_of_continuous_real b3 L hcontL
  rw [← integral_const_mul]
  refine setIntegral_mono_on hiL (hiR.const_mul Cc) (measurableSet_boxSetND b3 L) fun x hx => ?_
  rw [divAnisoOpND_conf_liouville hA₀ hsym hc hcpos hconf hv x, norm_mul, mul_pow]
  have hns : ‖realCondSqrt c x‖ ^ 2 = c x := by
    have := realCondSqrt_sq hcpos x
    rw [← norm_pow, this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hcpos x)]
  rw [hns]
  exact mul_le_mul_of_nonneg_right (hcle x hx) (sq_nonneg _)

/-- **Schrödinger-form quasimode bound.** Under the hypotheses of
`conformal_weak_dtn_quasimode_bound`, with `c_j ≤ C_c` on `Q_L` and
`‖∇·(A₀ ∇v_j) - Q_j v_j‖²_{L²(Q_L)} ≤ δ_j`,
`‖∫ (Q₁ - Q₂) v₁ v₂‖ ≤ 2 C_max √(κ C_c δ₁) √H + 2 C_max √(κ C_c δ₂) √H`. -/
theorem conformal_weak_dtn_schrodinger_quasimode_bound {R L c_min C_max Cc δ₁ δ₂ H : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hCc : 0 ≤ Cc)
    {A₀ A₁ A₂ : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (hsym : ∀ x, (A₀ x).IsSymm)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hc₁le : ∀ x ∈ boxSetND b3 L, c₁ x ≤ Cc) (hc₂le : ∀ x ∈ boxSetND b3 L, c₂ x ≤ Cc)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hconf₁ : ∀ x, A₁ x = c₁ x • A₀ x) (hconf₂ : ∀ x, A₂ x = c₂ x • A₀ x)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    (hsch₁ : ∫ x in boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A₀) v₁ x - confPotential A₀ c₁ x * v₁ x‖ ^ 2 ≤ δ₁)
    (hsch₂ : ∫ x in boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC A₀) v₂ x - confPotential A₀ c₂ x * v₂ x‖ ^ 2 ≤ δ₂)
    (hW₁ : h1GradNormSqC L (embH1C L hL (fun z => (realCondSqrt c₂ z)⁻¹ * v₁ z)
      ((contDiff_confTrace hc₂ hc₂pos hv₁).of_le (by norm_num))) ≤ H)
    (hW₂ : h1GradNormSqC L (embH1C L hL (fun z => (realCondSqrt c₁ z)⁻¹ * v₂ z)
      ((contDiff_confTrace hc₁ hc₁pos hv₂).of_le (by norm_num))) ≤ H) :
    ‖∫ x in boxSetND b3 L, (confPotential A₀ c₁ x - confPotential A₀ c₂ x) * v₁ x * v₂ x‖ ≤
      2 * C_max * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * (Cc * δ₁)) * Real.sqrt H +
        2 * C_max * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * (Cc * δ₂)) * Real.sqrt H :=
  conformal_weak_dtn_quasimode_bound hL hRL hc_min hA₀ hsym hc₁ hc₂ hc₁pos hc₂pos hsupp₁ hsupp₂
    hconf₁ hconf₂ hA₁ hA₂ hE₁ hE₂ hdtn hv₁ hv₂
    ((conformal_residual_le hA₀ hsym hc₁ hc₁pos hconf₁ hc₁le hv₁).trans
      (mul_le_mul_of_nonneg_left hsch₁ hCc))
    ((conformal_residual_le hA₀ hsym hc₂ hc₂pos hconf₂ hc₂le hv₂).trans
      (mul_le_mul_of_nonneg_left hsch₂ hCc))
    hW₁ hW₂

/-- **Exact form.** If equal weak `H¹` DtN maps hold in the conformal class and
`v_j ∈ C²` solve `∇·(A₀ ∇v_j) = Q_j v_j` on `Q_L`, then `∫_{Q_L} (Q₁ - Q₂) v₁ v₂ = 0`. -/
theorem conformal_weak_dtn_schrodinger_exact {R L c_min C_max : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {A₀ A₁ A₂ : AnisoMatR 3}
    (hA₀ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₀ x i j)) (hsym : ∀ x, (A₀ x).IsSymm)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hconf₁ : ∀ x, A₁ x = c₁ x • A₀ x) (hconf₂ : ∀ x, A₂ x = c₂ x • A₀ x)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    (hsol₁ : ∀ x ∈ boxSetND b3 L,
      divAnisoOpND b3 (anisoRealToC A₀) v₁ x = confPotential A₀ c₁ x * v₁ x)
    (hsol₂ : ∀ x ∈ boxSetND b3 L,
      divAnisoOpND b3 (anisoRealToC A₀) v₂ x = confPotential A₀ c₂ x * v₂ x) :
    ∫ x in boxSetND b3 L, (confPotential A₀ c₁ x - confPotential A₀ c₂ x) * v₁ x * v₂ x = 0 := by
  have hres : ∀ {c : R3 → ℝ} {A : AnisoMatR 3} {v : R3 → ℂ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
      (∀ x, A x = c x • A₀ x) → ContDiff ℝ 2 v →
      (∀ x ∈ boxSetND b3 L,
        divAnisoOpND b3 (anisoRealToC A₀) v x = confPotential A₀ c x * v x) →
      ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A) (fun z => (realCondSqrt c z)⁻¹ * v z) x‖ ^ 2 ≤ 0 :=
    fun hc hcp hconf hv hsol => by
      rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) (g := fun _ => (0 : ℝ))
        fun x hx => by
          rw [divAnisoOpND_conf_liouville hA₀ hsym hc hcp hconf hv x, hsol x hx]; simp]
      simp
  have hb := conformal_weak_dtn_quasimode_bound (H := max
      (h1GradNormSqC L (embH1C L hL (fun z => (realCondSqrt c₂ z)⁻¹ * v₁ z)
        ((contDiff_confTrace hc₂ hc₂pos hv₁).of_le (by norm_num))))
      (h1GradNormSqC L (embH1C L hL (fun z => (realCondSqrt c₁ z)⁻¹ * v₂ z)
        ((contDiff_confTrace hc₁ hc₁pos hv₂).of_le (by norm_num)))))
    hL hRL hc_min hA₀ hsym hc₁ hc₂ hc₁pos hc₂pos hsupp₁ hsupp₂ hconf₁ hconf₂ hA₁ hA₂ hE₁ hE₂
    hdtn hv₁ hv₂ (hres hc₁ hc₁pos hconf₁ hv₁ hsol₁) (hres hc₂ hc₂pos hconf₂ hv₂ hsol₂)
    (le_max_left _ _) (le_max_right _ _)
  simp only [mul_zero, Real.sqrt_zero, zero_mul, add_zero] at hb
  exact norm_le_zero_iff.mp hb

end SchrodingerForm

/-! ## Section 4: The curved CTA case `A₀ = diag(e^{2μ(x₁, x₂)}, 1, 1)` -/

section CTA

lemma ctaAnisoMatR_eq_conf (μ : R2 → ℝ) (c : R3 → ℝ) (x : R3) :
    ctaAnisoMatR μ c x = c x • ctaAnisoMatR μ (fun _ => 1) x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ctaAnisoMatR]

lemma ctaAnisoMatR_unit_isSymm (μ : R2 → ℝ) (x : R3) :
    (ctaAnisoMatR μ (fun _ => 1) x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [ctaAnisoMatR]

/-- In the CTA class the conformal potential is `e^{2μ} q_c`, `q_c = Δ_g(√c) / √c`. -/
lemma confPotential_cta {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {c : R3 → ℝ} (hc : ContDiff ℝ 2 c)
    (hcpos : ∀ x, 0 < c x) (x : R3) :
    confPotential (ctaAnisoMatR μ (fun _ => 1)) c x =
      ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaPotential μ c x := by
  unfold confPotential ctaPotential
  change divAnisoOpND b3 (ctaAnisoMat μ (fun _ => 1)) (realCondSqrt c) x / realCondSqrt c x = _
  rw [divAnisoOpND_cta_unit_eq (hμ.of_le (by norm_num)) (contDiff_realCondSqrt hc hcpos) x,
    mul_div_assoc]

/-- In the CTA class the Schrödinger residual is `e^{2μ} (Δ_g v - q_c v)`. -/
lemma conf_schrodinger_cta {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {c : R3 → ℝ}
    (hc : ContDiff ℝ 2 c) (hcpos : ∀ x, 0 < c x) {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (x : R3) :
    divAnisoOpND b3 (anisoRealToC (ctaAnisoMatR μ (fun _ => 1))) v x -
        confPotential (ctaAnisoMatR μ (fun _ => 1)) c x * v x =
      ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * (ctaLaplacian μ v x - ctaPotential μ c x * v x) := by
  change divAnisoOpND b3 (ctaAnisoMat μ (fun _ => 1)) v x - _ = _
  rw [divAnisoOpND_cta_unit_eq (hμ.of_le (by norm_num)) hv x, confPotential_cta hμ hc hcpos x]
  ring

lemma contDiff_ctaAnisoMatR_unit {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) (i j : Fin 3) :
    ContDiff ℝ 2 (fun x => ctaAnisoMatR μ (fun _ => 1) x i j) :=
  contDiff_ctaAnisoMatR hμ contDiff_const i j

/-- **Curved CTA quasimode bound from equal weak `H¹` DtN maps.** For
`A_j = c_j diag(e^{2μ}, 1, 1)` with `c_j = 1` off `closedBall 0 R`, `2 R < L`, `c_j ≤ C_c` on
`Q_L`, equal weak `H¹(Q_L)` DtN maps give, for all `C²` `v₁, v₂` with DKSU residuals
`‖e^{2μ} (Δ_g v_j - q_{c_j} v_j)‖²_{L²(Q_L)} ≤ δ_j`,
`‖∫_{Q_L} e^{2μ} (q_{c₁} - q_{c₂}) v₁ v₂‖ ≤ 2 C_max √H (√(κ C_c δ₁) + √(κ C_c δ₂))`. -/
theorem cta_weak_dtn_schrodinger_quasimode_bound {R L c_min C_max Cc δ₁ δ₂ H : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hCc : 0 ≤ Cc)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hc₁le : ∀ x ∈ boxSetND b3 L, c₁ x ≤ Cc) (hc₂le : ∀ x ∈ boxSetND b3 L, c₂ x ≤ Cc)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ c₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    (hsch₁ : ∫ x in boxSetND b3 L, ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
      (ctaLaplacian μ v₁ x - ctaPotential μ c₁ x * v₁ x)‖ ^ 2 ≤ δ₁)
    (hsch₂ : ∫ x in boxSetND b3 L, ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
      (ctaLaplacian μ v₂ x - ctaPotential μ c₂ x * v₂ x)‖ ^ 2 ≤ δ₂)
    (hW₁ : h1GradNormSqC L (embH1C L hL (fun z => (realCondSqrt c₂ z)⁻¹ * v₁ z)
      ((contDiff_confTrace hc₂ hc₂pos hv₁).of_le (by norm_num))) ≤ H)
    (hW₂ : h1GradNormSqC L (embH1C L hL (fun z => (realCondSqrt c₁ z)⁻¹ * v₂ z)
      ((contDiff_confTrace hc₁ hc₁pos hv₂).of_le (by norm_num))) ≤ H) :
    ‖∫ x in boxSetND b3 L, ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        (ctaPotential μ c₁ x - ctaPotential μ c₂ x) * v₁ x * v₂ x‖ ≤
      2 * C_max * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * (Cc * δ₁)) * Real.sqrt H +
        2 * C_max * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * (Cc * δ₂)) * Real.sqrt H := by
  have hres : ∀ {c : R3 → ℝ} {v : R3 → ℂ} {δ : ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
      ContDiff ℝ 2 v →
      (∫ x in boxSetND b3 L, ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        (ctaLaplacian μ v x - ctaPotential μ c x * v x)‖ ^ 2 ≤ δ) →
      ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC (ctaAnisoMatR μ (fun _ => 1))) v x -
        confPotential (ctaAnisoMatR μ (fun _ => 1)) c x * v x‖ ^ 2 ≤ δ :=
    fun hc hcp hv h => by
      simp_rw [conf_schrodinger_cta hμ hc hcp hv]; exact h
  have hb := conformal_weak_dtn_schrodinger_quasimode_bound hL hRL hc_min hCc
    (contDiff_ctaAnisoMatR_unit hμ) (ctaAnisoMatR_unit_isSymm μ) hc₁ hc₂ hc₁pos hc₂pos
    hc₁le hc₂le hsupp₁ hsupp₂ (ctaAnisoMatR_eq_conf μ c₁) (ctaAnisoMatR_eq_conf μ c₂)
    hA₁ hA₂ hE₁ hE₂ hdtn hv₁ hv₂ (hres hc₁ hc₁pos hv₁ hsch₁) (hres hc₂ hc₂pos hv₂ hsch₂) hW₁ hW₂
  refine le_of_eq_of_le ?_ hb
  congr 1
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  rw [confPotential_cta hμ hc₁ hc₁pos x, confPotential_cta hμ hc₂ hc₂pos x]
  ring

/-- **Curved CTA exact form.** Equal weak `H¹` DtN maps and `C²` solutions of the DKSU
Schrödinger equations `Δ_g v_j = q_{c_j} v_j` on `Q_L` give
`∫_{Q_L} e^{2μ} (q_{c₁} - q_{c₂}) v₁ v₂ = 0`. -/
theorem cta_weak_dtn_schrodinger_exact {R L c_min C_max : ℝ}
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
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    (hsol₁ : ∀ x ∈ boxSetND b3 L, ctaLaplacian μ v₁ x = ctaPotential μ c₁ x * v₁ x)
    (hsol₂ : ∀ x ∈ boxSetND b3 L, ctaLaplacian μ v₂ x = ctaPotential μ c₂ x * v₂ x) :
    ∫ x in boxSetND b3 L, ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        (ctaPotential μ c₁ x - ctaPotential μ c₂ x) * v₁ x * v₂ x = 0 := by
  have hsol : ∀ {c : R3 → ℝ} {v : R3 → ℂ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) → ContDiff ℝ 2 v →
      (∀ x ∈ boxSetND b3 L, ctaLaplacian μ v x = ctaPotential μ c x * v x) →
      ∀ x ∈ boxSetND b3 L, divAnisoOpND b3 (anisoRealToC (ctaAnisoMatR μ (fun _ => 1))) v x =
        confPotential (ctaAnisoMatR μ (fun _ => 1)) c x * v x :=
    fun hc hcp hv h x hx => by
      have := conf_schrodinger_cta hμ hc hcp hv x
      rw [h x hx, sub_self, mul_zero] at this
      exact sub_eq_zero.mp this
  have h0 := conformal_weak_dtn_schrodinger_exact hL hRL hc_min (contDiff_ctaAnisoMatR_unit hμ)
    (ctaAnisoMatR_unit_isSymm μ) hc₁ hc₂ hc₁pos hc₂pos hsupp₁ hsupp₂
    (ctaAnisoMatR_eq_conf μ c₁) (ctaAnisoMatR_eq_conf μ c₂) hA₁ hA₂ hE₁ hE₂ hdtn hv₁ hv₂
    (hsol hc₁ hc₁pos hv₁ hsol₁) (hsol hc₂ hc₂pos hv₂ hsol₂)
  rw [← h0]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  rw [confPotential_cta hμ hc₁ hc₁pos x, confPotential_cta hμ hc₂ hc₂pos x]
  ring

end CTA

end MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D
