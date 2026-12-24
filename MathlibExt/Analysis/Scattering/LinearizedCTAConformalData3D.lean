/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D
public import MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D

/-!
# Linearized data of a conformal perturbation of a product metric (`AH103`, part 1)

The background is `A₀ = diag(e^{2μ(x₁, x₂)}, 1, 1)`, the conductivity of `g₀ = dx₀² + e^{2μ}|dx'|²`,
and the perturbation is `f A₀` with `f` real, `C²` and supported in `closedBall 0 R`, `2R < L`.

* `norm_bilinC_diff_le`: zero data of `A' - A` (on weak `A`-solutions) bounds
  `∫ (A' - A)∇v₁ · ∇v₂` by the `A`-residuals of arbitrary `C²` functions `v₁, v₂`.
* `two_mul_integral_conformal`: for `C²` functions,
  `2 ∫ f A₀∇v₁·∇v₂ = ∫ e^{2μ} (Δ_g f v₁ v₂ - f (v₁ Δ_g v₂ + v₂ Δ_g v₁))`.
* `exists_smooth_approx`: a very weak `L²` solution of `Δ_g u = 0` is an `L²(Q_L)` limit of `C²`
  functions with residual tending to `0` and bounded gradient norm.
* `integral_laplacian_mul_eq_zero` (**main result**): zero linearized data gives
  `∫_{Q_L} e^{2μ} (Δ_g f) u₁ u₂ = 0` for all very weak `L²` solutions of `Δ_g u = 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D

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
open MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D
open MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D

/-! ## Quasimode bound for the linearized data -/

section Quasimode

variable {L c_min C_max : ℝ} {A A' : AnisoMatR 3}

/-- `A'` and `A` have the same pairings on all weak `A`-solutions with `C²` traces. For
`A' = A + t S` this says that the linearized data of `S` at `A` vanish. -/
def HasZeroDataDiff (hL : 0 < L) (hc : 0 < c_min)
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c_min C_max A)
    (A' : AnisoMatR 3) : Prop :=
  ∀ (g₁ g₂ : R3 → ℂ) (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
    h1AnisoBilinC L A'
        (weakAnisoDirichletLiftC hL hc hA hE (embH1C L hL g₁ (hg₁.of_le (by norm_num))))
        (weakAnisoDirichletLiftC hL hc hA hE (embH1C L hL g₂ (hg₂.of_le (by norm_num)))) =
      h1AnisoBilinC L A
        (weakAnisoDirichletLiftC hL hc hA hE (embH1C L hL g₁ (hg₁.of_le (by norm_num))))
        (weakAnisoDirichletLiftC hL hc hA hE (embH1C L hL g₂ (hg₂.of_le (by norm_num))))

/-- Splitting both arguments of the complex bilinear form. -/
lemma bilinC_split (hc : 0 < c_min) {B : AnisoMatR 3}
    (hB : ∀ i j : Fin 3, Continuous (fun x => B x i j)) (hE : IsAnisoElliptic c_min C_max B)
    (U V g h : H1Box3C L) :
    h1AnisoBilinC L B U V = h1AnisoBilinC L B g h +
      h1AnisoBilinC L B (U.1 - g.1, U.2 - g.2) h + h1AnisoBilinC L B g (V.1 - h.1, V.2 - h.2) +
        h1AnisoBilinC L B (U.1 - g.1, U.2 - g.2) (V.1 - h.1, V.2 - h.2) := by
  unfold h1AnisoBilinC
  simp only [h1AnisoBilin_sub_left hc hB hE, h1AnisoBilin_sub_right hc hB hE]
  push_cast
  ring

/-- **Quasimode bound.** If `A' - A` has zero data on weak `A`-solutions, then for `C²`
functions `v₁, v₂` with `A`-residuals `≤ ε₁, ε₂` and gradient norms `≤ H₁, H₂`,
`|∫ (A' - A)∇v₁·∇v₂| ≤ 4C (√(κε₁)√H₂ + √H₁√(κε₂) + √(κε₁)√(κε₂))`, `κ = L²/(12 c²)`. -/
theorem norm_bilinC_diff_le (hL : 0 < L) (hc : 0 < c_min)
    (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hA' : ∀ i j : Fin 3, Continuous (fun x => A' x i j))
    (hE : IsAnisoElliptic c_min C_max A) (hE' : IsAnisoElliptic c_min C_max A')
    (h0 : HasZeroDataDiff hL hc (fun i j => (hA i j).continuous) hE A')
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) {ε₁ ε₂ H₁ H₂ : ℝ}
    (hr₁ : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) v₁ x‖ ^ 2 ≤ ε₁)
    (hr₂ : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) v₂ x‖ ^ 2 ≤ ε₂)
    (hH₁ : h1GradNormSqC L (embH1C L hL v₁ (hv₁.of_le (by norm_num))) ≤ H₁)
    (hH₂ : h1GradNormSqC L (embH1C L hL v₂ (hv₂.of_le (by norm_num))) ≤ H₂) :
    ‖h1AnisoBilinC L A' (embH1C L hL v₁ (hv₁.of_le (by norm_num)))
          (embH1C L hL v₂ (hv₂.of_le (by norm_num))) -
        h1AnisoBilinC L A (embH1C L hL v₁ (hv₁.of_le (by norm_num)))
          (embH1C L hL v₂ (hv₂.of_le (by norm_num)))‖ ≤
      4 * C_max * (√(L ^ 2 / (12 * c_min ^ 2) * ε₁) * √H₂ +
        √H₁ * √(L ^ 2 / (12 * c_min ^ 2) * ε₂) +
        √(L ^ 2 / (12 * c_min ^ 2) * ε₁) * √(L ^ 2 / (12 * c_min ^ 2) * ε₂)) := by
  have hAc : ∀ i j : Fin 3, Continuous (fun x => A x i j) := fun i j => (hA i j).continuous
  have hC : 0 ≤ C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2; linarith
  set g := embH1C L hL v₁ (hv₁.of_le (by norm_num))
  set h := embH1C L hL v₂ (hv₂.of_le (by norm_num))
  set U := weakAnisoDirichletLiftC hL hc hAc hE g with hU
  set V := weakAnisoDirichletLiftC hL hc hAc hE h with hV
  set e : H1Box3C L := (U.1 - g.1, U.2 - g.2)
  set e' : H1Box3C L := (V.1 - h.1, V.2 - h.2)
  have he : h1GradNormSqC L e ≤ L ^ 2 / (12 * c_min ^ 2) * ε₁ :=
    (aniso_box_H1_apriori_est_weak_C hL hc hA hE hv₁).trans
      (mul_le_mul_of_nonneg_left hr₁ (by positivity))
  have he' : h1GradNormSqC L e' ≤ L ^ 2 / (12 * c_min ^ 2) * ε₂ :=
    (aniso_box_H1_apriori_est_weak_C hL hc hA hE hv₂).trans
      (mul_le_mul_of_nonneg_left hr₂ (by positivity))
  have hD : ∀ (a b : H1Box3C L) {α β : ℝ}, h1GradNormSqC L a ≤ α → h1GradNormSqC L b ≤ β →
      ‖h1AnisoBilinC L A' a b - h1AnisoBilinC L A a b‖ ≤ 4 * C_max * (√α * √β) := by
    intro a b α β ha hb
    have k1 := norm_h1AnisoBilinC_le hc hA' hE' a b
    have k2 := norm_h1AnisoBilinC_le hc hAc hE a b
    have k3 : √(h1GradNormSqC L a) * √(h1GradNormSqC L b) ≤ √α * √β :=
      mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    have k4 := mul_le_mul_of_nonneg_left k3 hC
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hz := h0 v₁ v₂ hv₁ hv₂
  have s1 := bilinC_split hc hA' hE' U V g h
  have s2 := bilinC_split hc hAc hE U V g h
  have hdec : h1AnisoBilinC L A' g h - h1AnisoBilinC L A g h =
      -((h1AnisoBilinC L A' e h - h1AnisoBilinC L A e h) +
        (h1AnisoBilinC L A' g e' - h1AnisoBilinC L A g e') +
        (h1AnisoBilinC L A' e e' - h1AnisoBilinC L A e e')) := by
    have hz' : h1AnisoBilinC L A' U V = h1AnisoBilinC L A U V := hz
    linear_combination hz' - s1 + s2
  rw [hdec, norm_neg]
  refine (norm_add₃_le).trans ?_
  have t1 := hD e h he hH₂
  have t2 := hD g e' hH₁ he'
  have t3 := hD e e' he he'
  linarith

end Quasimode

/-! ## The conformal identity for `C²` functions -/

section Conformal

/-- Product rule for `dirDeriv`. -/
lemma dirDeriv_mul_of_diff (i : Fin 3) {a b : R3 → ℂ} {x : R3} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    dirDeriv b3 i (a * b) x = dirDeriv b3 i a x * b x + a x * dirDeriv b3 i b x := by
  unfold dirDeriv
  rw [(ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

variable {μ : R2 → ℝ} {f : R3 → ℝ} {R L : ℝ}

/-- The background conductivity `A₀ = diag(e^{2μ}, 1, 1)`. -/
noncomputable abbrev ctaUnit (μ : R2 → ℝ) : AnisoMatR 3 := ctaAnisoMatR μ (fun _ => 1)

/-- `f` as a complex function. -/
noncomputable abbrev toC (f : R3 → ℝ) : R3 → ℂ := fun x => (f x : ℂ)

lemma contDiff_toC {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) : ContDiff ℝ n (toC f) :=
  Complex.ofRealCLM.contDiff.comp hf

lemma continuous_expTwo (hμ : Continuous μ) :
    Continuous (fun x : R3 => ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (hμ.comp contDiff_yz2.continuous)))

lemma toC_eventually_zero (hRL : 2 * R < L) (hs : tsupport f ⊆ closedBall (0 : R3) R) {x : R3}
    (hx : ∃ i : Fin 3, |⟪b3 i, x⟫| = L / 2) : toC f =ᶠ[𝓝 x] fun _ => 0 := by
  have hn : x ∉ tsupport f := fun h => notMem_closedBall_of_face hRL hx (hs h)
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with z hz
  simp [image_eq_zero_of_notMem_tsupport hz]

lemma flux_eq_zero_of_left (hL : 0 < L) {M : AnisoMat 3} {w u : R3 → ℂ}
    (hw : ∀ x : R3, (∃ i : Fin 3, |⟪b3 i, x⟫| = L / 2) → w x = 0) :
    boxAnisoOutwardFluxND b3 L M w u = 0 := by
  unfold boxAnisoOutwardFluxND
  refine Finset.sum_eq_zero fun i _ => ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  rw [hw _ (face_of_boxPoint i (abs_of_pos (by linarith)) y),
    hw _ (face_of_boxPoint i (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]) y)]
  simp

lemma flux_eq_zero_of_right (hL : 0 < L) {M : AnisoMat 3} {w u : R3 → ℂ}
    (hu : ∀ x : R3, (∃ i : Fin 3, |⟪b3 i, x⟫| = L / 2) → u =ᶠ[𝓝 x] fun _ => 0) :
    boxAnisoOutwardFluxND b3 L M w u = 0 := by
  have hd : ∀ x : R3, (∃ i : Fin 3, |⟪b3 i, x⟫| = L / 2) → ∀ j, dirDeriv b3 j u x = 0 :=
    fun x hx j => by unfold dirDeriv; rw [(hu x hx).fderiv_eq]; simp
  unfold boxAnisoOutwardFluxND
  refine Finset.sum_eq_zero fun i _ => ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  simp only [hd _ (face_of_boxPoint i (abs_of_pos (by linarith)) y),
    hd _ (face_of_boxPoint i (show |(-L / 2)| = L / 2 by
      rw [neg_div, abs_neg, abs_of_pos (by linarith)]) y),
    mul_zero, Finset.sum_const_zero, sub_self]

/-- **The conformal identity.** For `C²` functions `v₁, v₂` and `f ∈ C²` supported in
`closedBall 0 R`, `2R < L`:
`2 ∫_{Q_L} f A₀∇v₁·∇v₂ = ∫_{Q_L} e^{2μ} (Δ_g f v₁v₂ - f (v₁ Δ_g v₂ + v₂ Δ_g v₁))`. -/
theorem two_mul_integral_conformal (hL : 0 < L) (hRL : 2 * R < L) (hμ : ContDiff ℝ 2 μ)
    (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ closedBall (0 : R3) R) {v₁ v₂ : R3 → ℂ}
    (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) :
    2 * ∫ x in boxSetND b3 L, toC f x * ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC (ctaUnit μ) x i j * dirDeriv b3 i v₁ x * dirDeriv b3 j v₂ x =
      ∫ x in boxSetND b3 L, ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        (ctaLaplacian μ (toC f) x * v₁ x * v₂ x -
          toC f x * (v₁ x * ctaLaplacian μ v₂ x + v₂ x * ctaLaplacian μ v₁ x)) := by
  set F := toC f with hFdef
  set M : AnisoMat 3 := anisoRealToC (ctaUnit μ) with hMdef
  have hF : ContDiff ℝ 2 F := contDiff_toC hf
  have hM : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => M x i j) :=
    contDiff_anisoRealToC (contDiff_ctaAnisoMatR_unit hμ)
  have hMs : ∀ x (i j : Fin 3), M x i j = M x j i := fun x i j =>
    congrArg (fun r : ℝ => (r : ℂ)) ((ctaAnisoMatR_unit_isSymm μ x).apply j i)
  have hF0 := fun (x : R3) hx => toC_eventually_zero (f := f) hRL hs (x := x) hx
  have g1 := box_aniso_greens_first_identity_ND b3 hL hM (hv₁.mul hv₂) hF
  have g2 := box_aniso_greens_first_identity_ND b3 hL hM (hF.mul hv₂) hv₁
  have g3 := box_aniso_greens_first_identity_ND b3 hL hM (hF.mul hv₁) hv₂
  rw [flux_eq_zero_of_right hL hF0] at g1
  rw [flux_eq_zero_of_left hL fun x hx => by
    rw [show F x = 0 from (hF0 x hx).self_of_nhds, zero_mul]] at g2 g3
  have hdiv : ∀ {v : R3 → ℂ}, ContDiff ℝ 2 v → ∀ x, divAnisoOpND b3 M v x =
      ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaLaplacian μ v x := fun hv x =>
    divAnisoOpND_cta_unit_eq (hμ.of_le (by norm_num)) hv x
  have hcont : ∀ {w u : R3 → ℂ}, ContDiff ℝ 2 w → ContDiff ℝ 2 u → IntegrableOn (fun x =>
      w x * divAnisoOpND b3 M u x + ∑ i : Fin 3, ∑ j : Fin 3,
        M x i j * dirDeriv b3 i w x * dirDeriv b3 j u x) (boxSetND b3 L) volume := by
    intro w u hw hu
    exact integrableOn_boxSetND_of_continuous b3 L
      ((hw.continuous.mul (continuous_divAnisoOpND hM hu)).add
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((hM i j).continuous.mul (continuous_dirDeriv b3 i hw)).mul
            (continuous_dirDeriv b3 j hu)))
  have key := integral_sub ((hcont (hF.mul hv₂) hv₁).add (hcont (hF.mul hv₁) hv₂))
    (hcont (hv₁.mul hv₂) hF)
  have key2 := integral_add (hcont (hF.mul hv₂) hv₁) (hcont (hF.mul hv₁) hv₂)
  simp only [Pi.add_apply] at key
  rw [key2, g1, g2, g3] at key
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub]
  · refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (key.trans (by simp))
    have hd : ∀ {a b : R3 → ℂ}, ContDiff ℝ 2 a → ContDiff ℝ 2 b → ∀ i,
        dirDeriv b3 i (fun y => a y * b y) x = dirDeriv b3 i a x * b x + a x * dirDeriv b3 i b x :=
      fun ha hb i => dirDeriv_mul_of_diff i (ha.differentiable (by norm_num) x)
        (hb.differentiable (by norm_num) x)
    simp only [hd hF hv₁, hd hF hv₂, hd hv₁ hv₂, hdiv hF, hdiv hv₁, hdiv hv₂,
      Fin.sum_univ_three]
    rw [hMs x 1 0, hMs x 2 0, hMs x 2 1]
    ring
  · refine (integrableOn_boxSetND_of_continuous b3 L ?_).const_mul 2
    exact hF.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hM i j).continuous.mul (continuous_dirDeriv b3 i hv₁)).mul (continuous_dirDeriv b3 j hv₂))
  · have hl := fun {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) => continuous_ctaLaplacian hμ.continuous hv
    exact integrableOn_boxSetND_of_continuous b3 L
      ((continuous_expTwo hμ.continuous).mul
        ((((hl hF).mul hv₁.continuous).mul hv₂.continuous).sub
          (hF.continuous.mul ((hv₁.continuous.mul (hl hv₂)).add (hv₂.continuous.mul (hl hv₁))))))

end Conformal

/-! ## Smooth approximation of very weak solutions of `Δ_g u = 0` -/

section Approx

variable {μ : R2 → ℝ} {L : ℝ}

/-- A very weak `L²` solution `u` of `Δ_g u = 0` on `ball 0 L ⊇ Q_L` is an `L²(Q_L)` limit of `C²`
functions whose residual `div(A₀∇v)` tends to `0` in `L²(Q_L)` and whose gradient norms are
bounded. -/
theorem exists_smooth_approx (hL : 0 < L) (hμ : ContDiff ℝ 2 μ) {u : R3 → ℂ}
    (hu : MemLp u 2 volume) (hsol : IsVeryWeakCTASol (ball 0 L) μ 0 u) :
    ∃ (v : ℕ → R3 → ℂ) (hv : ∀ n, ContDiff ℝ 2 (v n)) (H : ℝ),
      Tendsto (fun n => ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC (ctaUnit μ)) (v n) x‖ ^ 2) atTop (𝓝 0) ∧
      (∀ n, h1GradNormSqC L (embH1C L hL (v n) ((hv n).of_le (by norm_num))) ≤ H) ∧
      (∀ n, MemLp (v n) 2 volume) ∧
      Tendsto (fun n => ∫ x in boxSetND b3 L, ‖v n x - u x‖ ^ 2) atTop (𝓝 0) := by
  set V : Set R3 := ball 0 L
  set Q : Set R3 := boxSetND b3 L
  have hVo : IsOpen V := isOpen_ball
  have hQm : MeasurableSet Q := measurableSet_boxSetND b3 L
  obtain ⟨a, ha, ⟨A, hA0, hAg⟩, ⟨K, hK⟩, haeq, hapos⟩ := exists_ctaCut hμ hL
  have haV : ∀ i, EqOn (ctaDiag μ i) (a i) V := fun i x hx =>
    (haeq i (ball_subset_closedBall hx)).symm
  have hs : IsVeryWeakSol V a u (fun _ => (0 : ℂ)) 0 := by
    have h' := isVeryWeakSol_congr hVo haV hsol
    have hG : (fun x => -(((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * (0 : R3 → ℂ) x * u x)) =
        fun _ => (0 : ℂ) := by funext x; simp
    rwa [hG] at h'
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
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hε : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => hεpos n⟩
  have hul := hu.locallyIntegrable (by norm_num)
  have hv : ∀ n, ContDiff ℝ 2 (mollify (ε n) u) := fun n => contDiff_mollify (hεpos n) hul
  have hQC : cthickening (L / 100) Q ⊆ C := by
    refine (cthickening_subset_of_subset _ (boxSetND_subset_closedBall hL)).trans ?_
    rw [cthickening_closedBall (by positivity) (by positivity)]
    exact closedBall_subset_closedBall (by linarith)
  have hQC' : Q ⊆ C := (self_subset_cthickening Q).trans hQC
  have hQV : Q ⊆ V := isCompact_closure_box_sub hL
  have hG0 : MemLp (fun _ : R3 => (0 : ℂ)) 2 volume := MemLp.zero
  have hR := (tendsto_residual_mollify_of_veryWeak hVo ha hA0 hAg hK hs hu hG0
    hη1 hηc hηV hl hM0 ha_ell hη hDη hC hηC hQm (by positivity) hQC).comp hε
  choose D hD using fun i => exists_bound_integral_fderiv_mollify hVo ha hA0 hAg hK hs hu
    hG0 (fun _ => MemLp.zero) hη1 hηc hηV hl hM0 ha_ell hη hDη hC hηC i
  have hB0 : ∀ n, ∫ x in C, ‖mollify (ε n) u x‖ ^ 2 ≤ ∫ x, ‖u x‖ ^ 2 := fun n =>
    (setIntegral_le_integral (memLp_mollify_and_integral_sq_le (hεpos n) hu).1.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).trans
      (memLp_mollify_and_integral_sq_le (hεpos n) hu).2
  obtain ⟨H, hH⟩ := exists_bound_h1GradNormSqC_trace hL (c := fun _ => 1) contDiff_const
    (fun _ => one_pos) hv hC hQC' hB0 (fun n i => hD i n)
  refine ⟨fun n => mollify (ε n) u, hv, H, ?_, fun n => ?_,
    fun n => (memLp_mollify_and_integral_sq_le (hεpos n) hu).1, ?_⟩
  · refine hR.congr fun n => ?_
    refine setIntegral_congr_fun hQm fun x hx => ?_
    have h0 : mollify (ε n) (fun _ : R3 => (0 : ℂ)) x = 0 := by
      have := mollify_const_mul (ε n) 0 (fun _ : R3 => (0 : ℂ)) x
      simpa using this
    simp only [h0, add_zero]
    rw [divAnisoOpND_cta_eq_divAC, divAC_congr_at hVo haV _ (hQV hx)]
  · have h1 := hH n
    have he : (fun z => (realCondSqrt (fun _ : R3 => (1 : ℝ)) z)⁻¹ * mollify (ε n) u z) =
        mollify (ε n) u := by
      funext z; simp [realCondSqrt]
    simp only [he] at h1
    exact h1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_integral_norm_sq_mollify_sub hu).comp hε)
      (fun n => setIntegral_nonneg hQm fun _ _ => sq_nonneg _) fun n => ?_
    exact setIntegral_le_integral
      (((memLp_mollify_and_integral_sq_le (hεpos n) hu).1.sub hu).norm.integrable_sq)
      (Eventually.of_forall fun _ => sq_nonneg _)

end Approx

/-! ## The exact identity for very weak solutions -/

section Identity

variable {μ : R2 → ℝ} {f : R3 → ℝ} {R L c_min C_max t : ℝ}

/-- `(1 + t f) A₀ - A₀ = t f A₀` at the level of the bilinear form of `C¹` functions. -/
lemma bilinC_conformal_sub (hL : 0 < L) (hμ : ContDiff ℝ 2 μ) (hf : ContDiff ℝ 2 f)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) :
    h1AnisoBilinC L (ctaAnisoMatR μ (fun x => 1 + t * f x))
        (embH1C L hL v₁ (hv₁.of_le (by norm_num))) (embH1C L hL v₂ (hv₂.of_le (by norm_num))) -
      h1AnisoBilinC L (ctaUnit μ) (embH1C L hL v₁ (hv₁.of_le (by norm_num)))
        (embH1C L hL v₂ (hv₂.of_le (by norm_num))) =
      (t : ℂ) * ∫ x in boxSetND b3 L, toC f x * ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC (ctaUnit μ) x i j * dirDeriv b3 i v₁ x * dirDeriv b3 j v₂ x := by
  have h1 : ContDiff ℝ 2 (fun x : R3 => 1 + t * f x) := contDiff_const.add (contDiff_const.mul hf)
  have hc : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ (fun x => 1 + t * f x) x i j) :=
    fun i j => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
      (contDiff_zero.mpr h1.continuous) i j).continuous
  have hc0 : ∀ i j : Fin 3, Continuous (fun x => ctaUnit μ x i j) :=
    fun i j => (contDiff_ctaAnisoMatR_unit hμ i j).continuous
  rw [h1AnisoBilinC_embH1C hL hc, h1AnisoBilinC_embH1C hL hc0, ← integral_const_mul,
    ← integral_sub]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : anisoRealToC (ctaAnisoMatR μ (fun x => 1 + t * f x)) x i j =
        (1 + (t : ℂ) * (f x : ℂ)) * anisoRealToC (ctaUnit μ) x i j := by
      simp only [anisoRealToC, ctaUnit, ctaAnisoMatR, Matrix.of_apply]
      push_cast; ring
    rw [this]; ring
  · exact integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((Complex.continuous_ofReal.comp (hc i j)).mul
        (continuous_dirDeriv b3 i hv₁)).mul (continuous_dirDeriv b3 j hv₂))
  · exact integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((Complex.continuous_ofReal.comp (hc0 i j)).mul
        (continuous_dirDeriv b3 i hv₁)).mul (continuous_dirDeriv b3 j hv₂))

lemma toC_eq_zero (hs : tsupport f ⊆ closedBall (0 : R3) R) {x : R3}
    (hx : x ∉ closedBall (0 : R3) R) : toC f x = 0 := by
  simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]

/-- `Δ_g f` vanishes off the support ball of `f`. -/
lemma ctaLaplacian_toC_eq_zero (hs : tsupport f ⊆ closedBall (0 : R3) R) {x : R3}
    (hx : x ∉ closedBall (0 : R3) R) : ctaLaplacian μ (toC f) x = 0 := by
  have hO : IsOpen (closedBall (0 : R3) R)ᶜ := isClosed_closedBall.isOpen_compl
  have h0 : ∀ z ∈ (closedBall (0 : R3) R)ᶜ, toC f =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hO.mem_nhds hz] with w hw using toC_eq_zero hs hw
  have h1 : ∀ i : Fin 3, dirDeriv b3 i (toC f) =ᶠ[𝓝 x] fun _ => 0 := fun i => by
    filter_upwards [hO.mem_nhds hx] with z hz
    unfold dirDeriv; rw [(h0 z hz).fderiv_eq]; simp
  have h2 : ∀ i : Fin 3, dirDeriv b3 i (dirDeriv b3 i (toC f)) x = 0 := fun i => by
    rw [dirDeriv, (h1 i).fderiv_eq]; simp
  simp [ctaLaplacian, h2]

/-- **Main identity.** If the linearized data of the conformal perturbation `f A₀` vanish (in the
form: the data of `(1 + t f) A₀ - A₀` vanish on weak `A₀`-solutions for one `t ≠ 0`), then
`∫_{Q_L} e^{2μ} (Δ_g f) u₁ u₂ = 0` for all very weak `L²` solutions of `Δ_g u = 0`. -/
theorem integral_laplacian_mul_eq_zero (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c_min)
    (hμ : ContDiff ℝ 2 μ) (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ closedBall (0 : R3) R)
    (ht : t ≠ 0) (hE : IsAnisoElliptic c_min C_max (ctaUnit μ))
    (hE' : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ (fun x => 1 + t * f x)))
    (h0 : HasZeroDataDiff hL hc (fun i j => (contDiff_ctaAnisoMatR_unit hμ i j).continuous) hE
      (ctaAnisoMatR μ (fun x => 1 + t * f x)))
    {u₁ u₂ : R3 → ℂ} (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume)
    (hsol₁ : IsVeryWeakCTASol (ball 0 L) μ 0 u₁) (hsol₂ : IsVeryWeakCTASol (ball 0 L) μ 0 u₂) :
    ∫ x in boxSetND b3 L, ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaLaplacian μ (toC f) x *
      u₁ x * u₂ x = 0 := by
  set Q : Set R3 := boxSetND b3 L
  obtain ⟨v₁, hv₁, H₁, hr₁, hH₁, hm₁, hl₁⟩ := exists_smooth_approx hL hμ hu₁ hsol₁
  obtain ⟨v₂, hv₂, H₂, hr₂, hH₂, hm₂, hl₂⟩ := exists_smooth_approx hL hμ hu₂ hsol₂
  set A := ctaUnit μ with hAdef
  set P : (R3 → ℂ) → R3 → ℂ := fun v => divAnisoOpND b3 (anisoRealToC A) v with hPdef
  have hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j) := contDiff_ctaAnisoMatR_unit hμ
  have hF : ContDiff ℝ 2 (toC f) := contDiff_toC hf
  have hPc : ∀ {v : R3 → ℂ}, ContDiff ℝ 2 v → Continuous (P v) := fun hv =>
    continuous_divAnisoOpND (contDiff_anisoRealToC hA) hv
  have hPe : ∀ {v : R3 → ℂ}, ContDiff ℝ 2 v → ∀ x, P v x =
      ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) * ctaLaplacian μ v x := fun hv x =>
    divAnisoOpND_cta_unit_eq (hμ.of_le (by norm_num)) hv x
  have h1 : ContDiff ℝ 2 (fun x : R3 => 1 + t * f x) := contDiff_const.add (contDiff_const.mul hf)
  have hA' : ∀ i j : Fin 3, Continuous (fun x => ctaAnisoMatR μ (fun x => 1 + t * f x) x i j) :=
    fun i j => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
      (contDiff_zero.mpr h1.continuous) i j).continuous
  -- the quadratic form tends to zero
  set J : ℕ → ℂ := fun n => ∫ x in Q, toC f x * ∑ i : Fin 3, ∑ j : Fin 3,
    anisoRealToC A x i j * dirDeriv b3 i (v₁ n) x * dirDeriv b3 j (v₂ n) x with hJdef
  have hJ : Tendsto J atTop (𝓝 0) := by
    set κ := L ^ 2 / (12 * c_min ^ 2)
    have hb : ∀ n, ‖(t : ℂ) * J n‖ ≤ 4 * C_max *
        (√(κ * ∫ x in Q, ‖P (v₁ n) x‖ ^ 2) * √H₂ + √H₁ * √(κ * ∫ x in Q, ‖P (v₂ n) x‖ ^ 2) +
          √(κ * ∫ x in Q, ‖P (v₁ n) x‖ ^ 2) * √(κ * ∫ x in Q, ‖P (v₂ n) x‖ ^ 2)) := fun n => by
      rw [hJdef]
      simp only
      rw [← bilinC_conformal_sub hL hμ hf (hv₁ n) (hv₂ n)]
      exact norm_bilinC_diff_le hL hc hA hA' hE hE' h0 (hv₁ n) (hv₂ n) le_rfl le_rfl
        (hH₁ n) (hH₂ n)
    have s1 : Tendsto (fun n => √(κ * ∫ x in Q, ‖P (v₁ n) x‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (hr₁.const_mul κ).sqrt
    have s2 : Tendsto (fun n => √(κ * ∫ x in Q, ‖P (v₂ n) x‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (hr₂.const_mul κ).sqrt
    have hup := (((s1.mul_const (√H₂)).add (s2.const_mul (√H₁))).add (s1.mul s2)).const_mul
      (4 * C_max)
    have h2 : Tendsto (fun n => (t : ℂ) * J n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hup)
        (fun _ => norm_nonneg _) hb
    have h3 := h2.const_mul ((t : ℂ)⁻¹)
    simp only [mul_zero] at h3
    refine h3.congr fun n => ?_
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_mul]
  -- bounded multipliers
  obtain ⟨Bf, hBf⟩ := hF.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => toC_eq_zero hs hx)
  obtain ⟨BP, hBP⟩ := (hPc hF).bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
      rw [hPe hF, ctaLaplacian_toC_eq_zero hs hx, mul_zero])
  have hz : ∀ {v : ℕ → R3 → ℂ}, Tendsto (fun n => ∫ x in Q, ‖P (v n) x‖ ^ 2) atTop (𝓝 0) →
      Tendsto (fun n => ∫ x in Q, ‖P (v n) x - (fun _ => (0 : ℂ)) x‖ ^ 2) atTop (𝓝 0) :=
    fun h => by simpa using h
  have hc1 := tendsto_integral_mul_mul (μ := volume.restrict Q) (W := toC f) (B := Bf)
    hF.continuous.aestronglyMeasurable hBf (F := v₁) (F₀ := u₁) (G₀ := fun _ => (0 : ℂ))
    (fun n => (hm₁ n).restrict Q) (hu₁.restrict Q)
    (fun n => memLp_box_of_continuous hL (hPc (hv₂ n))) MemLp.zero hl₁ (hz hr₂)
  have hc2 := tendsto_integral_mul_mul (μ := volume.restrict Q) (W := toC f) (B := Bf)
    hF.continuous.aestronglyMeasurable hBf (F := v₂) (F₀ := u₂) (G₀ := fun _ => (0 : ℂ))
    (fun n => (hm₂ n).restrict Q) (hu₂.restrict Q)
    (fun n => memLp_box_of_continuous hL (hPc (hv₁ n))) MemLp.zero hl₂ (hz hr₁)
  have hc3 := tendsto_integral_mul_mul (μ := volume.restrict Q) (W := P (toC f)) (B := BP)
    (hPc hF).aestronglyMeasurable hBP
    (fun n => (hm₁ n).restrict Q) (hu₁.restrict Q)
    (fun n => (hm₂ n).restrict Q) (hu₂.restrict Q) hl₁ hl₂
  have hid : ∀ n, ∫ x in Q, P (toC f) x * v₁ n x * v₂ n x = 2 * J n +
      ((∫ x in Q, toC f x * v₁ n x * P (v₂ n) x) + ∫ x in Q, toC f x * v₂ n x * P (v₁ n) x) :=
    fun n => by
    rw [hJdef]
    simp only
    rw [two_mul_integral_conformal hL hRL hμ hf hs (hv₁ n) (hv₂ n), ← integral_add,
      ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [hPe hF, hPe (hv₁ n), hPe (hv₂ n)]; ring
    · have hl := fun {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) => continuous_ctaLaplacian hμ.continuous hv
      exact integrableOn_boxSetND_of_continuous b3 L
        ((continuous_expTwo hμ.continuous).mul
          ((((hl hF).mul (hv₁ n).continuous).mul (hv₂ n).continuous).sub
            (hF.continuous.mul (((hv₁ n).continuous.mul (hl (hv₂ n))).add
              ((hv₂ n).continuous.mul (hl (hv₁ n)))))))
    · exact (integrableOn_boxSetND_of_continuous b3 L
        ((hF.continuous.mul (hv₁ n).continuous).mul (hPc (hv₂ n)))).add
        (integrableOn_boxSetND_of_continuous b3 L
          ((hF.continuous.mul (hv₂ n).continuous).mul (hPc (hv₁ n))))
    · exact integrableOn_boxSetND_of_continuous b3 L
        ((hF.continuous.mul (hv₁ n).continuous).mul (hPc (hv₂ n)))
    · exact integrableOn_boxSetND_of_continuous b3 L
        ((hF.continuous.mul (hv₂ n).continuous).mul (hPc (hv₁ n)))
  have hlim : Tendsto (fun n => ∫ x in Q, P (toC f) x * v₁ n x * v₂ n x) atTop (𝓝 0) := by
    simp_rw [hid]
    simpa using (hJ.const_mul 2).add (hc1.add hc2)
  have := tendsto_nhds_unique hc3 hlim
  rw [← this]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [hPe hF])

/-- **Leading term.** Under the hypotheses of `integral_laplacian_mul_eq_zero`, the limit of
`∫ (Δ_g f) b₁ b₂ e^{2μ}` along amplitudes with Carleman residual `O(√τ)` is `0`. -/
theorem leading_limit_eq_zero (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c_min)
    (hμ : ContDiff ℝ 2 μ) (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ closedBall (0 : R3) R)
    (ht : t ≠ 0) (hE : IsAnisoElliptic c_min C_max (ctaUnit μ))
    (hE' : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ (fun x => 1 + t * f x)))
    (h0 : HasZeroDataDiff hL hc (fun i j => (contDiff_ctaAnisoMatR_unit hμ i j).continuous) hE
      (ctaAnisoMatR μ (fun x => 1 + t * f x)))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {b₁ b₂ : ℝ → R3 → ℂ}
    (hb_c : ∀ τ ≥ 1, ContDiff ℝ 2 (b₁ τ) ∧ ContDiff ℝ 2 (b₂ τ))
    (hb_bd : ∀ τ ≥ 1, wNorm L μ (b₁ τ) ≤ B ∧ wNorm L μ (b₂ τ) ≤ B)
    (hres : ∀ τ ≥ 1, wNorm (2 * L) μ (ctaCarlemanOp μ τ (b₁ τ)) ≤ C * √τ ∧
      wNorm (2 * L) μ (ctaCarlemanOp μ (-τ) (b₂ τ)) ≤ C * √τ)
    {ℓ : ℂ} (hlead : Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L,
      ctaLaplacian μ (toC f) x * b₁ τ x * b₂ τ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ))
      atTop (𝓝 ℓ)) : ℓ = 0 := by
  have h2L : 0 < 2 * L := by positivity
  set Q2 : Set R3 := boxSetND b3 (2 * L)
  have hQm : MeasurableSet Q2 := measurableSet_boxSetND b3 _
  have hdq : Continuous (ctaLaplacian μ (toC f)) :=
    continuous_ctaLaplacian hμ.continuous (contDiff_toC hf)
  -- the pair of exponential solutions
  have hex : ∀ τ : ℝ, ∃ r₁ r₂ : R3 → ℂ, 1 ≤ τ →
      MemLp r₁ 2 (volume.restrict Q2) ∧ MemLp r₂ 2 (volume.restrict Q2) ∧
      wNorm (2 * L) μ r₁ ≤ L / |τ| * wNorm (2 * L) μ (ctaCarlemanOp μ τ (b₁ τ)) ∧
      wNorm (2 * L) μ r₂ ≤ L / |τ| * wNorm (2 * L) μ (ctaCarlemanOp μ (-τ) (b₂ τ)) ∧
      ∫ x in boxSetND b3 L, ctaLaplacian μ (toC f) x * (b₁ τ x + r₁ x) * (b₂ τ x + r₂ x) *
        ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) = 0 := by
    intro τ
    by_cases hτ1 : 1 ≤ τ
    swap
    · exact ⟨0, 0, fun h => absurd h hτ1⟩
    have hτ : τ ≠ 0 := by linarith
    obtain ⟨hb₁, hb₂⟩ := hb_c τ hτ1
    have hq0 : Continuous (0 : R3 → ℂ) := continuous_const
    obtain ⟨r₁, hr₁m, hr₁n, hsol₁⟩ := exists_veryWeak_cta_cgo hL le_rfl hμ hq0
      (fun x _ => by simp) hτ (by simp) (contDiff_exp_x0_mul τ hb₁)
    obtain ⟨r₂, hr₂m, hr₂n, hsol₂⟩ := exists_veryWeak_cta_cgo hL le_rfl hμ hq0
      (fun x _ => by simp) (neg_ne_zero.mpr hτ) (by simp) (contDiff_exp_x0_mul (-τ) hb₂)
    refine ⟨r₁, r₂, fun _ => ⟨hr₁m, hr₂m, ?_, ?_, ?_⟩⟩
    · refine hr₁n.trans_eq ?_
      simp only [wNorm]
      congr 3; funext x
      rw [conj_residual_eq μ τ hb₁ x]; simp
    · refine hr₂n.trans_eq ?_
      simp only [wNorm, abs_neg]
      congr 3; funext x
      rw [conj_residual_eq μ (-τ) hb₂ x]; simp
    · have hmem : ∀ {σ : ℝ} {v r : R3 → ℂ}, Continuous v → MemLp r 2 (volume.restrict Q2) →
          MemLp (Q2.indicator fun x => v x + Complex.exp (((σ * x 0 : ℝ) : ℂ)) * r x) 2 volume :=
        fun {σ v r} hv hr => (memLp_indicator_iff_restrict hQm.nullMeasurableSet).mpr
          ((memLp_box_of_continuous h2L hv).add (memLp_box_mul h2L (continuous_exp_x0 σ) hr))
      have h := integral_laplacian_mul_eq_zero hL hRL hc hμ hf hs ht hE hE' h0
        (hmem (contDiff_exp_x0_mul τ hb₁).continuous hr₁m)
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
        ctaLaplacian μ (toC f) x * (b₁ τ x + r₁ x) * (b₂ τ x + r₂ x))) * h1
  choose r₁ r₂ hr using hex
  have hQsub := Measure.restrict_mono (μ := (volume : Measure R3)) (boxSetND_subset_two hL) le_rfl
  have hwmono : ∀ {f : R3 → ℂ}, MemLp f 2 (volume.restrict Q2) →
      wNorm L μ f ≤ wNorm (2 * L) μ f := fun {f} hf => by
    unfold wNorm
    refine Real.sqrt_le_sqrt (setIntegral_mono_set
      (integrable_norm_sq_mul_exp (by positivity) hμ.continuous hf)
      (Eventually.of_forall fun x => by positivity)
      (Eventually.of_forall (boxSetND_subset_two hL)))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) (22 * L / 25)).exists_bound_of_continuousOn
    hdq.continuousOn
  have hevτ : ∀ᶠ τ : ℝ in atTop, 1 ≤ τ := eventually_ge_atTop 1
  refine cgo_pair_limit_L2 (M := max M 0) (C_r := L * C) hL (le_max_right _ _) hB (by positivity)
    hμ.continuous hdq
    (fun x hx => (hM x (boxSetND_subset_closedBall hL hx)).trans (le_max_left _ _))
    (b₁ := b₁) (b₂ := b₂) (r₁ := r₁) (r₂ := r₂) ?_ ?_ ?_ ?_ hlead
  · filter_upwards [hevτ] with τ hτ1
    obtain ⟨m₁, m₂, -⟩ := hr τ hτ1
    exact ⟨memLp_box_of_continuous hL (hb_c τ hτ1).1.continuous,
      memLp_box_of_continuous hL (hb_c τ hτ1).2.continuous,
      m₁.mono_measure hQsub, m₂.mono_measure hQsub⟩
  · filter_upwards [hevτ] with τ hτ
    exact (hr τ hτ).2.2.2.2
  · filter_upwards [hevτ] with τ hτ
    exact hb_bd τ hτ
  · filter_upwards [hevτ] with τ hτ1
    have hτpos : 0 < τ := by linarith
    obtain ⟨m₁, m₂, n₁, n₂, -⟩ := hr τ hτ1
    have hsq : √τ ≠ 0 := (Real.sqrt_pos.mpr hτpos).ne'
    have hkey : L / |τ| * (C * √τ) = L * C / √τ := by
      rw [abs_of_pos hτpos]
      field_simp
      rw [Real.sq_sqrt hτpos.le]
      ring
    have hfac : 0 ≤ L / |τ| := by positivity
    exact ⟨(hwmono m₁).trans (n₁.trans ((mul_le_mul_of_nonneg_left (hres τ hτ1).1 hfac).trans_eq
      hkey)), (hwmono m₂).trans (n₂.trans ((mul_le_mul_of_nonneg_left (hres τ hτ1).2 hfac).trans_eq
      hkey))⟩

end Identity

end MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D
