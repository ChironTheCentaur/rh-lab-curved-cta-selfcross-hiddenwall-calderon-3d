/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D

/-!
# Injectivity of the small-parameter attenuated X-ray transform on a product (`AH103`, part 3)

`eq_zero_of_attenuated_xray`: on a non-positively curved, convex, uniformly escaping
`(ℝ², e^{2μ}δ)`, a `C³` function `dq` on `ℝ³`, zero outside the `x'`-square of side `L`, vanishes
on `Q_L` as soon as the attenuated geodesic X-ray transforms of its `x₀`-Fourier transforms vanish
for `|λ| < 1/T`. The proof is steps 3 and 4 of
`nonvacuous_dksu_curved_anisotropic_calderon_3D_H1` for a general `dq`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAAttenuatedXRayInjective3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal NNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D
  (boxBdry3 openBox3 faceIso faceIso_apply faceIso_symm_apply faceIso_mem_openBox3_iff
   vanishesBoxBdryR_comp_faceIso vanishesBoxBdryR_comp_faceIso_symm)
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D

/-- Vanishing attenuated X-ray transforms for small `λ` force `dq = 0` on `Q_L`. -/
theorem eq_zero_of_attenuated_xray {L T : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK)
    {dq : R3 → ℂ} (hdq_c3 : ContDiff ℝ 3 dq)
    (hdq_out : ∀ x : R3, ¬ (|x 1| < L / 2 ∧ |x 2| < L / 2) → dq x = 0)
    (hxray : ∀ lam : ℝ, |lam| < 1 / T → ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
        partialFourierX0 L dq lam (xy2 (geodesicFlow2D hM hK t p)) = 0) :
    ∀ x ∈ boxSetND b3 L, dq x = 0 := by
  have hT : 0 < T := hesc.1
  -- Step 3: Build transport solutions + automatic geodesic-flow Poincaré for |λ| < 1 / T!
  have hW_c1 : IsBoundedContDiff 1 (geodesicVecField μ) :=
    ⟨hW_c3.1.of_le (by norm_num), fun k hk => hW_c3.2 k (hk.trans (by norm_num))⟩
  have hpot_trans : ∀ lam : ℝ, |lam| < 1 / T →
      (∃ u_re : R3 → ℝ, ContDiff ℝ 3 u_re ∧ IsPestovAdmissible L u_re ∧
        smNormSq L μ (vfV u_re) ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_re)) ∧
        smNormSq L μ u_re ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ u_re) ∧
        ∀ p : R3, vfX μ u_re p + lam * u_re p = -(partialFourierX0 L dq lam (xy2 p)).re) ∧
      (∃ u_im : R3 → ℝ, ContDiff ℝ 3 u_im ∧ IsPestovAdmissible L u_im ∧
        smNormSq L μ (vfV u_im) ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_im)) ∧
        smNormSq L μ u_im ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ u_im) ∧
        ∀ p : R3, vfX μ u_im p + lam * u_im p = -(partialFourierX0 L dq lam (xy2 p)).im) := by
    intro lam hlam
    -- partialFourierX0 L dq lam is ContDiff ℝ 3 on R2
    have hpf_c3 : ContDiff ℝ 3 (fun y : R2 => partialFourierX0 L dq lam y) := by
      have harg : ContDiff ℝ 3 (fun q : R2 × ℝ =>
          Complex.exp (Complex.I * ((lam * q.2 : ℝ) : ℂ)) * dq (mk3 q.2 (q.1 0) (q.1 1))) := by
        have hmk : ContDiff ℝ 3 (fun q : R2 × ℝ => mk3 q.2 (q.1 0) (q.1 1)) := by
          have heq : (fun q : R2 × ℝ => mk3 q.2 (q.1 0) (q.1 1)) =
              fun q => q.2 • b3 0 + q.1 0 • b3 1 + q.1 1 • b3 2 := by
            funext q; ext i; fin_cases i <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
          rw [heq]
          exact ((contDiff_snd.smul contDiff_const).add
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp
              contDiff_fst).smul contDiff_const)).add
            (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp
              contDiff_fst).smul contDiff_const)
        have hexp : ContDiff ℝ 3 (fun q : R2 × ℝ =>
            Complex.exp (Complex.I * ((lam * q.2 : ℝ) : ℂ))) :=
          (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
            (contDiff_const.mul contDiff_snd))).cexp
        exact hexp.mul (hdq_c3.comp hmk)
      exact harg.parametric_intervalIntegral
    have hpf_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) →
        partialFourierX0 L dq lam (xy2 p) = 0 := fun p hp => by
      unfold partialFourierX0
      refine (intervalIntegral.integral_congr fun x₀ _ => ?_).trans intervalIntegral.integral_zero
      rw [hdq_out (mk3 x₀ (xy2 p 0) (xy2 p 1)) (by simpa [mk3, xy2] using hp), mul_zero]
    -- Helper: lift any linear projection (re or im) through flow-integral passage + Poincaré
    have hbuild : ∀ (proj : ℂ →L[ℝ] ℝ),
        ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
          smNormSq L μ (vfV u) ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u)) ∧
          smNormSq L μ u ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ u) ∧
          ∀ p : R3, vfX μ u p + lam * u p = -proj (partialFourierX0 L dq lam (xy2 p)) := by
      intro proj
      let F : R3 → ℝ := fun p => proj (partialFourierX0 L dq lam (xy2 p))
      have hF : ContDiff ℝ 3 F := proj.contDiff.comp (hpf_c3.comp (contDiff_xy2.of_le le_top))
      have hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p := fun p => by
        dsimp only [F]; congr 2; ext i; fin_cases i <;> simp [xy2, mk2, mk3]
      have hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0 := fun p hp => by
        dsimp only [F]; rw [hpf_supp p hp, map_zero]
      have hFxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∫ t in (-T)..T, Real.exp (lam * t) * F (geodesicFlow2D hM hK t p) = 0 := by
        intro p hp0 hp1
        have hC := hxray lam hlam p hp0 hp1
        have hcontC : Continuous (fun t : ℝ => ((Real.exp (lam * t) : ℝ) : ℂ) *
            partialFourierX0 L dq lam (xy2 (geodesicFlow2D hM hK t p))) :=
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
            ((hpf_c3.continuous.comp contDiff_xy2.continuous).comp
              ((odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id)))
        have hcomm := proj.intervalIntegral_comp_comm
          (hcontC.intervalIntegrable (μ := volume) (-T) T)
        rw [hC, map_zero] at hcomm
        have hfun : (fun t : ℝ => proj (((Real.exp (lam * t) : ℝ) : ℂ) *
              partialFourierX0 L dq lam (xy2 (geodesicFlow2D hM hK t p)))) =
            fun t : ℝ => Real.exp (lam * t) * F (geodesicFlow2D hM hK t p) := by
          funext t; dsimp only [F]
          have : ((Real.exp (lam * t) : ℝ) : ℂ) *
              partialFourierX0 L dq lam (xy2 (geodesicFlow2D hM hK t p)) =
            (Real.exp (lam * t)) •
              partialFourierX0 L dq lam (xy2 (geodesicFlow2D hM hK t p)) := by
            rw [Complex.real_smul]
          rw [this, map_smul, smul_eq_mul]
        rwa [hfun] at hcomm
      obtain ⟨u, hu, hadm, hu_supp, htrans⟩ :=
        attenuated_geodesic_flow_transport_solution_of_vanishing_xray hL lam hM hK hW_c3 hconv hesc
          hF hF_per hF_supp hFxray
      have hu_per : ∀ p : R3, u (p + mk3 0 0 (2 * Real.pi)) = u p := fun p => by
        have hp : p = mk3 (p 0) (p 1) (p 2) := by ext i; fin_cases i <;> simp [mk3]
        have hpa : p + mk3 0 0 (2 * Real.pi) = mk3 (p 0) (p 1) (p 2 + 2 * Real.pi) := by
          ext i; fin_cases i <;> simp [mk3]
        rw [hpa, hadm.1, ← hp]
      have hpoinU := geodesic_flow_poincare_2D hL (hμ.of_le (by norm_num)) hM hK hW_c1 hesc
        (hu.of_le (by norm_num)) hu_per hu_supp
      -- For vfV u: ContDiff ℝ 2, 2π-periodic, vanishes outside (-L/2, L/2)² × ℝ!
      have hu' : ContDiff ℝ ((2 : ℕ) + 1 : ℕ) u := hu
      have hVu_c2 : ContDiff ℝ 2 (vfV u) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 2)).contDiff.comp
          (contDiff_succ_iff_fderiv.mp hu').2.2
      have hVu_per : ∀ p : R3, vfV u (p + mk3 0 0 (2 * Real.pi)) = vfV u p := fun p => by
        have hshift : (fun q : R3 => u (q + mk3 0 0 (2 * Real.pi))) = u := funext hu_per
        have hfd : fderiv ℝ u (p + mk3 0 0 (2 * Real.pi)) = fderiv ℝ u p := by
          have h1 : fderiv ℝ (fun q : R3 => u (q + mk3 0 0 (2 * Real.pi))) p =
              fderiv ℝ u (p + mk3 0 0 (2 * Real.pi)) :=
            ((hu.differentiable (by norm_num) _).hasFDerivAt.comp p
              ((hasFDerivAt_id p).add_const (mk3 0 0 (2 * Real.pi)))).fderiv
          rw [hshift] at h1; exact h1.symm
        unfold vfV dR; rw [hfd]
      have hVu_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → vfV u p = 0 := fun p hp => by
        have hline0 : (fun t : ℝ => u (p + t • b3 2)) = fun _ => 0 := funext fun t =>
          hu_supp (p + t • b3 2) (by simpa [b3, EuclideanSpace.basisFun_apply] using hp)
        have hd1 : HasDerivAt (fun t : ℝ => u (p + t • b3 2)) (vfV u p) 0 := by
          have hl : HasDerivAt (fun t : ℝ => p + t • b3 2) (b3 2) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 2)).const_add p
          have hfd : HasFDerivAt u (fderiv ℝ u p) (p + (0 : ℝ) • b3 2) := by
            simpa using (hu.differentiable (by norm_num) p).hasFDerivAt
          exact hfd.comp_hasDerivAt 0 hl
        have hd2 : HasDerivAt (fun t : ℝ => u (p + t • b3 2)) 0 0 := by
          rw [hline0]; exact hasDerivAt_const 0 0
        exact hd1.unique hd2
      have hpoinV := geodesic_flow_poincare_2D hL (hμ.of_le (by norm_num)) hM hK hW_c1 hesc
        hVu_c2 hVu_per hVu_supp
      exact ⟨u, hu, hadm, hpoinV, hpoinU, htrans⟩
    exact ⟨hbuild Complex.reCLM, hbuild Complex.imCLM⟩
  -- Step 4: Invoke dksu_curved_anisotropic_calderon_3D_uniqueness with ε = 1 / T, D = √2 T!
  have hεD : (1 / T) ^ 2 * (Real.sqrt 2 * T) ^ 2 ≤ 2 := by
    have heq : (1 / T) ^ 2 * (Real.sqrt 2 * T) ^ 2 = 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hT.ne']
    linarith
  have hpf_c : ∀ lam : ℝ, Continuous (fun y : R2 => partialFourierX0 L dq lam y) := fun lam => by
    unfold partialFourierX0
    have harg : Continuous (fun p : R2 × ℝ =>
        Complex.exp (Complex.I * ((lam * p.2 : ℝ) : ℂ)) * dq (mk3 p.2 (p.1 0) (p.1 1))) := by
      have hmk : Continuous (fun p : R2 × ℝ => mk3 p.2 (p.1 0) (p.1 1)) := by
        have h : (fun p : R2 × ℝ => mk3 p.2 (p.1 0) (p.1 1)) =
            fun p => p.2 • b3 0 + p.1 0 • b3 1 + p.1 1 • b3 2 := by
          funext p; ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [h]; fun_prop
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))).mul
          (hdq_c3.continuous.comp hmk)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' harg _ _
  -- Step 1: Pestov attenuated X-ray injectivity kills `partialFourierX0` for `|lam| < 1 / T`
  have hpf0 : ∀ lam : ℝ, |lam| < 1 / T → ∀ y : R2,
      y 0 ∈ Set.Icc (-L / 2) (L / 2) → y 1 ∈ Set.Icc (-L / 2) (L / 2) →
      partialFourierX0 L dq lam y = 0 := fun lam hlam y hy0 hy1 => by
    have hsmall : lam ^ 2 * (√2 * T) ^ 2 < 2 := by
      have hlam2 : lam ^ 2 < (1 / T) ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos (div_pos one_pos hT)])
      nlinarith [show 0 < (√2 * T) ^ 2 by positivity]
    obtain ⟨⟨u_re, hu_re, hadm_re, hpV_re, hpU_re, htr_re⟩,
      ⟨u_im, hu_im, hadm_im, hpV_im, hpU_im, htr_im⟩⟩ := hpot_trans lam hlam
    have hre0 := attenuated_xray_injective_small_param_2D hL hsmall hμ hK_curv hu_re hadm_re hpV_re
      hpU_re (Complex.continuous_re.comp (hpf_c lam)) htr_re (y 0) hy0 (y 1) hy1
    have him0 := attenuated_xray_injective_small_param_2D hL hsmall hμ hK_curv hu_im hadm_im hpV_im
      hpU_im (Complex.continuous_im.comp (hpf_c lam)) htr_im (y 0) hy0 (y 1) hy1
    have hy_eq : mk2 (y 0) (y 1) = y := by ext j; fin_cases j <;> simp [mk2]
    rw [hy_eq] at hre0 him0
    exact Complex.ext hre0 him0
  intro x hx
  have hcx : ∀ k : Fin 3, x k ∈ Set.Icc (-L / 2) (L / 2) := fun k => by
    have hk := hx k
    have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
    rw [hi] at hk; exact Set.Ioc_subset_Icc_self hk
  have hdq0 := partialFourierX0_eq_zero_of_small_interval hL (div_pos one_pos hT)
    hdq_c3.continuous (yz2 x)
    (fun lam hlam => hpf0 lam hlam (yz2 x) (hcx 1) (hcx 2)) (x 0) (hcx 0)
  have hmk_x : mk3 (x 0) (yz2 x 0) (yz2 x 1) = x := by ext j; fin_cases j <;> simp [mk3, yz2]
  rwa [hmk_x] at hdq0

end MathlibExt.Analysis.Scattering.CTAAttenuatedXRayInjective3D
