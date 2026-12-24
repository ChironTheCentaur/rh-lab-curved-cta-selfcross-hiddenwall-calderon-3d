/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D
public import MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D

/-!
# Linearized Calderón at a product metric, general symmetric directions (`AH103`, part 10)

Background `A₀ = diag(e^{2μ(x₁, x₂)}, 1, 1)`, perturbation a continuous symmetric matrix field `H`
supported in `closedBall 0 R`, `2R < L`.

* `HasZeroLinearizedData`: the derivative of the weak `H¹(Q_L)` DtN pairing at `A₀` in the
  direction `H` vanishes on `C²` traces.
* `attenuated_tensor_ray_eq_zero`: then all attenuated ray integrals of the symbol
  `e^{-2μ} ∑ H_{il} ζ_i ζ_l`, `ζ = dx₀ - i e^{μ}(cos θ dx₁ + sin θ dx₂)`, vanish.
* `linearized_axial_injective`: on the class `diag(f e^{2μ} + h, f, f)` zero data force
  `f = h = 0`.
* `attenuated_tensor_ray_eq_zero_witness`, `linearized_axial_injective_witness`: the geometric
  hypotheses discharged for `μ = boundedHypConfFactor (1/100)`, `L = 1`.

The first theorem is a necessary condition on `H`. That the condition implies that `H` is a gauge
direction (injectivity of the mixed transform modulo gauge) is not proved here; only the
two-function class above is settled.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.LinearizedCTATensor3D

open MeasureTheory Real Set Filter Topology Metric
open scoped NNReal
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamPairLimit3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChartBridge3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamJacobi
open MathlibExt.Analysis.Scattering.DKSUCGOPairLimitL2_3D
open MathlibExt.Analysis.Scattering.DKSUCurvedCalderonNoXray3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamGlue3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeOverlap3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamPartition1D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamPairIntegral3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCross3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamGradient3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D
open MathlibExt.Analysis.Scattering.CTACarlemanCaccioppoli3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensorPairs3D
open MathlibExt.Analysis.Scattering.LinearizedCTAConformalData3D
open MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D
open MathlibExt.Analysis.Scattering.ConformalClassDtNToSchrodinger3D
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
open MathlibExt.Analysis.Scattering.MollifiedResidualDivForm3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LinearizedCTABeamPairs3D
open MathlibExt.Analysis.Scattering.CTAAttenuatedXRayInjective3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D
open MathlibExt.Analysis.Scattering.LinearizedCTATensorRay3D
open MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D

/-! ## From the derivative of the DtN pairing to equal data -/

section Derivative

variable {μ : R2 → ℝ} {H : AnisoMatR 3} {R L c_min C_max : ℝ}

/-- The linearized DtN data of the direction `H` at `A₀ = diag(e^{2μ}, 1, 1)` vanish: for all `C²`
real traces `g, k`, the weak `H¹(Q_L)` DtN pairing of `A₀ + t H` has derivative `0` at `t = 0`. -/
def HasZeroLinearizedData (hL : 0 < L) (μ : R2 → ℝ) (H : AnisoMatR 3) : Prop :=
  ∀ (g k : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hk : ContDiff ℝ 2 k),
    HasDerivAt (fun t : ℝ => dtnPairing L (fun x => ctaUnit μ x + t • H x)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL k (hk.of_le (by norm_num)))) 0 0

lemma abs_quad_le {B : Matrix (Fin 3) (Fin 3) ℝ} {M : ℝ} (hB : ∀ i j, |B i j| ≤ M)
    (v : Fin 3 → ℝ) : |dotProduct v (B.mulVec v)| ≤ 3 * M * ∑ i : Fin 3, v i ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hB 0 0)
  have h1 : |dotProduct v (B.mulVec v)| ≤ ∑ i : Fin 3, ∑ j : Fin 3, M * (|v i| * |v j|) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    calc |v i| * (|B i j| * |v j|) = |B i j| * (|v i| * |v j|) := by ring
      _ ≤ M * (|v i| * |v j|) := mul_le_mul_of_nonneg_right (hB i j) (by positivity)
  refine h1.trans ?_
  simp only [Fin.sum_univ_three]
  have h2 : (|v 0| + |v 1| + |v 2|) ^ 2 ≤ 3 * (|v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2) := by
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 1| - |v 2|), sq_nonneg (|v 0| - |v 2|)]
  simp only [sq_abs] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hM]

/-- A continuous matrix field vanishing off `closedBall 0 R` has bounded entries. -/
lemma exists_entry_bound (hH : ∀ i j, Continuous fun x => H x i j)
    (hHR : ∀ x : R3, R < ‖x‖ → H x = 0) : ∃ N, 0 ≤ N ∧ ∀ x i j, |H x i j| ≤ N := by
  have hbd : ∀ i j : Fin 3, ∃ N, ∀ x, |H x i j| ≤ N := fun i j => by
    obtain ⟨N, hN⟩ := (hH i j).bounded_above_of_compact_support
      (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
        rw [mem_closedBall, dist_zero_right, not_le] at hx
        simp [hHR x hx])
    exact ⟨N, fun x => by simpa using hN x⟩
  choose N hN using hbd
  refine ⟨∑ i, ∑ j, |N i j|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    abs_nonneg _, fun x i j => ((hN i j x).trans (le_abs_self _)).trans ?_⟩
  refine (Finset.single_le_sum (f := fun j => |N i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, |N i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- Zero linearized data give, for one small `t > 0`, equal pairings of `A₀ + t H` and `A₀` on weak
`A₀`-solutions. -/
theorem exists_zeroDataDiff (hL : 0 < L) (hc : 0 < c_min) (hμ : ContDiff ℝ 2 μ)
    (hE₀ : IsAnisoElliptic c_min C_max (ctaUnit μ)) (hH : ∀ i j, Continuous fun x => H x i j)
    (hHs : ∀ x, (H x).IsSymm) (hHR : ∀ x : R3, R < ‖x‖ → H x = 0)
    (hdata : HasZeroLinearizedData hL μ H) :
    ∃ (t : ℝ) (hc' : 0 < c_min / 2) (hE : IsAnisoElliptic (c_min / 2) (C_max + c_min / 2)
      (ctaUnit μ)), t ≠ 0 ∧
      IsAnisoElliptic (c_min / 2) (C_max + c_min / 2) (ctaPert μ H t) ∧
      HasZeroDataDiff hL hc' (fun i j => (contDiff_ctaAnisoMatR_unit hμ i j).continuous) hE
        (ctaPert μ H t) := by
  obtain ⟨N, hN0, hN⟩ := exists_entry_bound hH hHR
  set t : ℝ := c_min / (6 * (N + 1)) with ht
  have htpos : 0 < t := by positivity
  have htN : t * (3 * N) ≤ c_min / 2 := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hc' : 0 < c_min / 2 := by positivity
  have hsq : ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, v i ^ 2 := fun v =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hE : IsAnisoElliptic (c_min / 2) (C_max + c_min / 2) (ctaUnit μ) := fun x =>
    ⟨(hE₀ x).1, fun v => by
      obtain ⟨h1, h2⟩ := (hE₀ x).2 v
      have := mul_nonneg hc'.le (hsq v)
      constructor <;> linarith⟩
  have hE' : IsAnisoElliptic (c_min / 2) (C_max + c_min / 2) (ctaPert μ H t) := fun x => by
    refine ⟨(hE₀ x).1.add ((hHs x).smul t), fun v => ?_⟩
    obtain ⟨h1, h2⟩ := (hE₀ x).2 v
    have e : dotProduct v ((ctaPert μ H t x).mulVec v) =
        dotProduct v ((ctaUnit μ x).mulVec v) + t * dotProduct v ((H x).mulVec v) := by
      simp only [ctaPert, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have hq := abs_quad_le (hN x) v
    have hb : |t * dotProduct v ((H x).mulVec v)| ≤ c_min / 2 * ∑ i : Fin 3, v i ^ 2 := by
      rw [abs_mul, abs_of_pos htpos]
      calc t * |dotProduct v ((H x).mulVec v)| ≤ t * (3 * N * ∑ i : Fin 3, v i ^ 2) :=
            mul_le_mul_of_nonneg_left hq htpos.le
        _ = t * (3 * N) * ∑ i : Fin 3, v i ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right htN (hsq v)
    obtain ⟨h3, h4⟩ := abs_le.mp hb
    rw [e]
    constructor <;> linarith
  refine ⟨t, hc', hE, htpos.ne', hE', ?_⟩
  have hAc : ∀ i j : Fin 3, Continuous (fun x => ctaUnit μ x i j) :=
    fun i j => (contDiff_ctaAnisoMatR_unit hμ i j).continuous
  have hAc' := continuous_ctaPert hμ.continuous hH t
  have hEm := isMeasurableAnisoElliptic_of_continuous (L := L) hAc hE
  have hEm' := isMeasurableAnisoElliptic_of_continuous (L := L) hAc' hE'
  have hHb : IsBddSymmPert L N H := ⟨fun i j => (hH i j).aestronglyMeasurable,
    Eventually.of_forall fun x => ⟨hHs x, hN x⟩⟩
  have hz : ∀ (g k : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hk : ContDiff ℝ 2 k),
      h1AnisoBilin L (ctaPert μ H t)
          (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL g (hg.of_le (by norm_num))))
          (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL k (hk.of_le (by norm_num)))) =
        h1AnisoBilin L (ctaUnit μ)
          (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL g (hg.of_le (by norm_num))))
          (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL k (hk.of_le (by norm_num)))) := by
    intro g k hg hk
    have h1 := (hasDerivAt_dtnPairing hL hc' hEm hN0 hHb (embH1 L hL k (hk.of_le (by norm_num)))
      (embH1 L hL g (hg.of_le (by norm_num)))).unique (hdata k g hk hg)
    rw [weakAnisoDirichletLiftMeas_eq_continuous hL hc' hAc hE,
      weakAnisoDirichletLiftMeas_eq_continuous hL hc' hAc hE] at h1
    have h2 := h1AnisoBilin_sub_mat_meas hL hc' hEm' hEm
      (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL g (hg.of_le (by norm_num))))
      (weakAnisoDirichletLift hL hc' hAc hE (embH1 L hL k (hk.of_le (by norm_num))))
    have h3 : (fun x => ctaPert μ H t x - ctaUnit μ x) = fun x => t • H x := by
      funext x; simp only [ctaPert, add_sub_cancel_left]
    have h4 : ∀ u v : H1Box3 L, h1AnisoBilin L (fun x => t • H x) u v =
        t * h1AnisoBilin L H u v := fun u v => by
      unfold h1AnisoBilin
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h3, h4, h1, mul_zero] at h2
    linarith
  intro g₁ g₂ hg₁ hg₂
  have re := fun {g : R3 → ℂ} (hg : ContDiff ℝ 2 g) => Complex.reCLM.contDiff.comp hg
  have im := fun {g : R3 → ℂ} (hg : ContDiff ℝ 2 g) => Complex.imCLM.contDiff.comp hg
  have e1 := hz _ _ (re hg₁) (re hg₂)
  have e2 := hz _ _ (im hg₁) (im hg₂)
  have e3 := hz _ _ (re hg₁) (im hg₂)
  have e4 := hz _ _ (im hg₁) (re hg₂)
  unfold h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at e1 e2 e3 e4
  simp only [e1, e2, e3, e4]

end Derivative

/-! ## The ray transform of a kernel direction -/

section Kernel

variable {μ : R2 → ℝ} {H : AnisoMatR 3} {R L T c_min C_max : ℝ}

/-- **Kernel of the linearized problem, general symmetric directions.** Background
`A₀ = diag(e^{2μ}, 1, 1)`. If the linearized weak `H¹(Q_L)` DtN data of a continuous symmetric
matrix field `H`, supported in `closedBall 0 R`, `2R < L`, vanish, then for every `lam` and every
unit-speed trajectory of `e^{2μ} dx'²` started over `[-L, L]²` the `lam`-attenuated integral of the
`x₀`-Fourier transform of `e^{-2μ} ∑ H_{il} ζ_i ζ_l`, `ζ = dx₀ - i e^{μ}(cos θ dx₁ + sin θ dx₂)`,
is `0`. Trajectories may cross themselves. -/
theorem attenuated_tensor_ray_eq_zero (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c_min)
    (hμ : ContDiff ℝ (5 : ℕ) μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hesc : HasUniformEscapeTime L T hM hK) (hnt : HasNonTrappingExit L hM hK)
    (hE₀ : IsAnisoElliptic c_min C_max (ctaUnit μ)) (hH : ∀ i j, Continuous fun x => H x i j)
    (hHs : ∀ x, (H x).IsSymm) (hHR : ∀ x : R3, R < ‖x‖ → H x = 0)
    (hdata : HasZeroLinearizedData hL μ H) (lam : ℝ) (p : R3) (hp0 : |p 0| ≤ L)
    (hp1 : |p 1| ≤ L) :
    ∫ s in (-T)..T, ((Real.exp (lam * s) : ℝ) : ℂ) *
      partialFourierX0 L (raySymbol μ (matC H) ((geodesicFlow2D hM hK s p) 2)) lam
        (xy2 (geodesicFlow2D hM hK s p)) = 0 := by
  obtain ⟨t, hc', hE, ht, hE', h0⟩ :=
    exists_zeroDataDiff hL hc (hμ.of_le (by norm_num)) hE₀ hH hHs hHR hdata
  exact attenuated_tensor_ray_eq_zero_of_zeroDataDiff hL hRL hc' hμ hM hK hW hesc hnt hH hHR ht
    hE hE' h0 lam p hp0 hp1

end Kernel

/-! ## Injectivity on `f A₀ + h dx₀ ⊗ dx₀` -/

section Injective

variable {μ : R2 → ℝ} {f h : R3 → ℝ} {R L T c_min C_max : ℝ}

/-- The direction `f A₀ + h e₀ e₀ᵀ`, that is `diag(f e^{2μ} + h, f, f)`. -/
noncomputable def axialPert (μ : R2 → ℝ) (f h : R3 → ℝ) : AnisoMatR 3 := fun x =>
  f x • ctaUnit μ x + h x • Matrix.diagonal ![1, 0, 0]

/-- The conformal part has zero symbol, since `ζ` is null for `g`; the symbol of `axialPert μ f h`
is `e^{-2μ} h`. -/
lemma raySymbol_axialPert (μ : R2 → ℝ) (f h : R3 → ℝ) (φ : ℝ) (x : R3) :
    raySymbol μ (matC (axialPert μ f h)) φ x =
      ((h x * Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) := by
  have h1 : ((Real.exp (μ (yz2 x)) : ℝ) : ℂ) ^ 2 = ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; norm_num
  have h2 : ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
      Complex.ofReal_one]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  unfold raySymbol
  rw [Complex.ofReal_mul]
  congr 1
  simp only [matC, axialPert, complexCovec, ctaUnit, ctaAnisoMatR, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  simp [Matrix.diagonal]
  push_cast at h1 h2
  linear_combination ((f x : ℂ) * Complex.I ^ 2 * (Complex.cos φ ^ 2 + Complex.sin φ ^ 2)) * h1 +
    ((f x : ℂ) * Complex.I ^ 2 * Complex.exp (2 * (μ (yz2 x) : ℂ))) * h2 +
    ((f x : ℂ) * Complex.exp (2 * (μ (yz2 x) : ℂ))) * hI

lemma continuous_axialPert (hμ : Continuous μ) (hf : Continuous f) (hh : Continuous h)
    (i j : Fin 3) : Continuous fun x => axialPert μ f h x i j := by
  have hA : Continuous fun x => ctaUnit μ x i j :=
    (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ)
      (contDiff_zero.mpr continuous_const) i j).continuous
  exact (hf.mul hA).add (hh.mul continuous_const)

lemma isSymm_axialPert (μ : R2 → ℝ) (f h : R3 → ℝ) (x : R3) : (axialPert μ f h x).IsSymm :=
  ((ctaAnisoMatR_unit_isSymm μ x).smul _).add ((Matrix.isSymm_diagonal _).smul _)

/-- **Injectivity on the two-function class `diag(f e^{2μ} + h, f, f)`.** Under the geometric
hypotheses of `linearized_conformal_injective`, for `f ∈ C⁵`, `h ∈ C³` supported in
`closedBall 0 R`, `2R < L`: zero linearized DtN data of `f A₀ + h e₀ e₀ᵀ` force `f = h = 0`. The
directions with `h ≠ 0` are not multiples of `A₀`. -/
theorem linearized_axial_injective (hL : 0 < L) (hRL : 2 * R < L) (hc : 0 < c_min)
    (hμ : ContDiff ℝ (5 : ℕ) μ)
    (hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK) (hnt : HasNonTrappingExit L hM hK)
    (hE₀ : IsAnisoElliptic c_min C_max (ctaUnit μ))
    (hf : ContDiff ℝ 5 f) (hfs : tsupport f ⊆ closedBall (0 : R3) R)
    (hh : ContDiff ℝ 3 h) (hhs : tsupport h ⊆ closedBall (0 : R3) R)
    (hdata : HasZeroLinearizedData hL μ (axialPert μ f h)) : ∀ x, f x = 0 ∧ h x = 0 := by
  have hf0 : ∀ x : R3, R < ‖x‖ → f x = 0 := fun x hx => eq_zero_of_notMem hfs hx
  have hh0 : ∀ x : R3, R < ‖x‖ → h x = 0 := fun x hx => eq_zero_of_notMem hhs hx
  set dq : R3 → ℂ := fun x => ((h x * Real.exp (-(2 * μ (yz2 x))) : ℝ) : ℂ) with hdq
  have hdq3 : ContDiff ℝ 3 dq := Complex.ofRealCLM.contDiff.comp
    (hh.mul (contDiff_const.mul
      ((hμ.of_le (by norm_num)).comp (contDiff_yz2.of_le le_top))).neg.exp)
  have hz : ∀ x ∈ boxSetND b3 L, dq x = 0 := by
    refine eq_zero_of_attenuated_xray hL (hμ.of_le (by norm_num)) hK_curv hM hK
      (isBoundedContDiff_of_le (by norm_num) hW) hconv hesc hdq3 (fun x hx => ?_)
      fun lam _ p hp0 hp1 => ?_
    · have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
      have h2 : |x 2| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 2
      have hR : R < ‖x‖ := by
        rw [not_and_or, not_lt, not_lt] at hx
        rcases hx with hx | hx <;> linarith
      simp [hdq, hh0 x hR]
    · have key := attenuated_tensor_ray_eq_zero hL hRL hc hμ hM hK hW hesc hnt hE₀
        (continuous_axialPert hμ.continuous hf.continuous hh.continuous) (isSymm_axialPert μ f h)
        (fun x hx => by simp [axialPert, hf0 x hx, hh0 x hx]) hdata lam p hp0 hp1
      have e : ∀ φ, raySymbol μ (matC (axialPert μ f h)) φ = dq := fun φ =>
        funext (raySymbol_axialPert μ f h φ)
      simpa only [e] using key
  have hhz : ∀ x, h x = 0 := fun x => by
    by_cases hx : R < ‖x‖
    · exact hh0 x hx
    · have hxQ : x ∈ boxSetND b3 L := fun i => by
        have hi : ⟪b3 i, x⟫ = x i := by simp [b3, EuclideanSpace.inner_single_left]
        have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
        rw [hi]
        constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, not_lt.mp hx]
      have h1 : h x * Real.exp (-(2 * μ (yz2 x))) = 0 := Complex.ofReal_eq_zero.mp (hz x hxQ)
      exact (mul_eq_zero.mp h1).resolve_right (Real.exp_pos _).ne'
  have hfz := linearized_conformal_injective hL hRL hc hμ hK_curv hM hK hW hconv hesc hnt hE₀ hf hfs
    (fun g k hg hk => by simpa [axialPert, hhz] using hdata g k hg hk)
  exact fun x => ⟨hfz x, hhz x⟩

end Injective

/-! ## An explicit background -/

section Witness

/-- `attenuated_tensor_ray_eq_zero` with no geometric hypothesis:
`μ = boundedHypConfFactor (1/100)`, `L = 1`. The flow bounds `M, K` and the
escape time `T` are produced by the theorem. -/
theorem attenuated_tensor_ray_eq_zero_witness {R : ℝ} (hRL : 2 * R < 1) {H : AnisoMatR 3}
    (hH : ∀ i j, Continuous fun x => H x i j) (hHs : ∀ x, (H x).IsSymm)
    (hHR : ∀ x : R3, R < ‖x‖ → H x = 0)
    (hdata : HasZeroLinearizedData zero_lt_one (boundedHypConfFactor (1 / 100)) H) :
    ∃ (T : ℝ) (M K : ℝ≥0) (hM : ∀ p, ‖geodesicVecField (boundedHypConfFactor (1 / 100)) p‖ ≤ M)
      (hK : LipschitzWith K (geodesicVecField (boundedHypConfFactor (1 / 100)))),
      HasUniformEscapeTime 1 T hM hK ∧
      ∀ (lam : ℝ) (p : R3), |p 0| ≤ 1 → |p 1| ≤ 1 →
        ∫ s in (-T)..T, ((Real.exp (lam * s) : ℝ) : ℂ) *
          partialFourierX0 1 (raySymbol (boundedHypConfFactor (1 / 100)) (matC H)
            ((geodesicFlow2D hM hK s p) 2)) lam (xy2 (geodesicFlow2D hM hK s p)) = 0 := by
  obtain ⟨M, K, hM, hK, _, _, _, hesc⟩ :=
    boundedHypConfFactor_satisfies_flow_hypotheses (ε := 1 / 100) (L := 1)
      (by norm_num) (by norm_num) zero_lt_one (by norm_num)
  exact ⟨_, M, K, hM, hK, hesc, fun lam p hp0 hp1 =>
    attenuated_tensor_ray_eq_zero zero_lt_one hRL (by norm_num)
      ((boundedHypConfFactor_contDiff (1 / 100)).of_le le_top) hM hK
      (boundedHypConfFactor_vecField_boundedContDiff (by norm_num) 5) hesc
      (boundedHypConfFactor_hasNonTrappingExit hM hK) boundedHypConfFactor_elliptic hH hHs hHR
      hdata lam p hp0 hp1⟩

/-- `linearized_axial_injective` with no geometric hypothesis: `μ = boundedHypConfFactor (1/100)`,
`L = 1`. -/
theorem linearized_axial_injective_witness {R : ℝ} (hRL : 2 * R < 1) {f h : R3 → ℝ}
    (hf : ContDiff ℝ 5 f) (hfs : tsupport f ⊆ closedBall (0 : R3) R)
    (hh : ContDiff ℝ 3 h) (hhs : tsupport h ⊆ closedBall (0 : R3) R)
    (hdata : HasZeroLinearizedData zero_lt_one (boundedHypConfFactor (1 / 100))
      (axialPert (boundedHypConfFactor (1 / 100)) f h)) : ∀ x, f x = 0 ∧ h x = 0 := by
  obtain ⟨M, K, hM, hK, _, hKneg, hconv, hesc⟩ :=
    boundedHypConfFactor_satisfies_flow_hypotheses (ε := 1 / 100) (L := 1)
      (by norm_num) (by norm_num) zero_lt_one (by norm_num)
  exact linearized_axial_injective zero_lt_one hRL (by norm_num)
    ((boundedHypConfFactor_contDiff (1 / 100)).of_le le_top)
    (fun x hx y hy => (hKneg x hx y hy).le) hM hK
    (boundedHypConfFactor_vecField_boundedContDiff (by norm_num) 5) hconv hesc
    (boundedHypConfFactor_hasNonTrappingExit hM hK) boundedHypConfFactor_elliptic hf hfs hh hhs
    hdata

end Witness

end MathlibExt.Analysis.Scattering.LinearizedCTATensor3D
