/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D

/-!
# Pointwise residual of the curved CTA Gaussian beam (DKSU rung 3b-2d)

Let `θ : R2 → ℝ × ℝ` be a `C²` map (the inverse of the tube chart, `θ(y) = (t, s)`), `H` a `C²`
Riccati solution and `α` a `C²` transport amplitude. The Gaussian beam is
`b(x) = e^{iτΨ(x)} · e^{iλx₀} α(t)` with `Ψ(x) = ψ(θ(yz2 x))` and `ψ(t, s) = t + H(t) s² / 2`.
This file assembles rungs 3b-1 (`ctaCarlemanOp_beam`), 3b-2a (eikonal and transport bounds)
and 3b-2b (chain rule through `θ`) into the pointwise bound on `P_τ b`:

* `ctaCarlemanOp_tubeBeam`: the exact identity
  `P_τ b = e^{iτΨ} e^{iλx₀} (τ² (1 − eik) α + τ · transport + Δ_g-part)`, where the eikonal
  term is `tubeEikonal g¹¹ g¹² g²² s H H'` and the inverse metric is `chartInvMetric`.
* `ctaLaplacian_tubePsi`: `Δ_g Ψ = g¹¹ H'' s²/2 + 2 g¹² H' s + g²² H + L¹ (1 + H' s²/2) + L² H s`.
* `norm_tubeLap_sub_le`: `|Δ_g Ψ − H| ≤ lapConst · |s|`.
* `norm_ctaCarlemanOp_tubeBeam_le`: under the Riccati and transport equations at `t`, and the
  first-order Fermi Taylor bounds of the chart at `y`,
  `‖P_τ b(x)‖ ≤ (M₂ τ² |s|³ + M₁ τ |s| + M₀) e^{−(c₀/2) τ s²}`, with `c₀ ≤ Im H(t)`.
* `norm_ctaCarlemanOp_quarter_tubeBeam_le`: the same for `τ^{1/4} b`, in exactly the shape of the
  hypothesis of `fermi_gaussian_beam_L2_residual`.

All chart data enter only through the values of `chartInvMetric11/12/22` and `chartLap1/2` at the
point, so rung 3b-3 can supply them from the tube chart of rung 3b-2c.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D

open Real
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3 e2)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D

/-! ## Partial derivatives in tube coordinates -/

/-- `∂_t f(p)` is the derivative of `r ↦ f(r, p₂)`. -/
lemma pd1_eq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {d : ℂ} (hf : DifferentiableAt ℝ f p)
    (hd : HasDerivAt (fun r : ℝ => f (r, p.2)) d p.1) : pd1 f p = d := by
  have hl : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hf' : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2) := hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt p.1 hl).unique hd

/-- `∂_s f(p)` is the derivative of `r ↦ f(p₁, r)`. -/
lemma pd2_eq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} {d : ℂ} (hf : DifferentiableAt ℝ f p)
    (hd : HasDerivAt (fun r : ℝ => f (p.1, r)) d p.2) : pd2 f p = d := by
  have hl : HasDerivAt (fun r : ℝ => (p.1, r)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have hf' : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2) := hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt p.2 hl).unique hd

private lemma hasDerivAt_ofReal' (r : ℝ) : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) 1 r := by
  simpa using (hasDerivAt_id' r).ofReal_comp

private lemma contDiff_deriv_one {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf)).2.2

/-- The Gaussian-beam phase in tube coordinates, `ψ(t, s) = t + H(t) s² / 2`. -/
noncomputable def tubeF (H : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := tubePhase H p.1 p.2

lemma contDiff_tubeF {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) : ContDiff ℝ 2 (tubeF H) := by
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact h1.add (((hH.comp contDiff_fst).mul (h2.pow 2)).div_const 2)

/-- `ψ_t = 1 + H'(t) s² / 2`. -/
lemma pd1_tubeF {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) :
    pd1 (tubeF H) = fun p => 1 + deriv H p.1 * ((p.2 : ℝ) : ℂ) ^ 2 / 2 := by
  funext p
  refine pd1_eq ((contDiff_tubeF hH).differentiable (by norm_num) p) ?_
  have hHd : HasDerivAt H (deriv H p.1) p.1 :=
    (hH.differentiable (by norm_num) p.1).hasDerivAt
  exact (hasDerivAt_ofReal' p.1).add ((hHd.mul_const (((p.2 : ℝ) : ℂ) ^ 2)).div_const 2)

/-- `ψ_s = H(t) s`. -/
lemma pd2_tubeF {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) :
    pd2 (tubeF H) = fun p => H p.1 * ((p.2 : ℝ) : ℂ) := by
  funext p
  refine pd2_eq ((contDiff_tubeF hH).differentiable (by norm_num) p) ?_
  have h : HasDerivAt (fun r : ℝ => ((r : ℝ) : ℂ) ^ 2) (2 * ((p.2 : ℝ) : ℂ)) p.2 := by
    simpa using (hasDerivAt_ofReal' p.2).fun_pow 2
  have h2 := ((h.const_mul (H p.1)).div_const 2).const_add (((p.1 : ℝ) : ℂ))
  exact h2.congr_deriv (by ring)

private lemma contDiff_pd1_tubeF_fun {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => 1 + deriv H p.1 * ((p.2 : ℝ) : ℂ) ^ 2 / 2) :=
  contDiff_const.add ((((contDiff_deriv_one hH).comp contDiff_fst).mul
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2)).div_const 2)

private lemma contDiff_pd2_tubeF_fun {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => H p.1 * ((p.2 : ℝ) : ℂ)) :=
  ((hH.of_le (by norm_num)).comp contDiff_fst).mul
    (Complex.ofRealCLM.contDiff.comp contDiff_snd)

/-- `ψ_tt = H''(t) s² / 2`. -/
lemma pd1_pd1_tubeF {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) (p : ℝ × ℝ) :
    pd1 (pd1 (tubeF H)) p = deriv (deriv H) p.1 * ((p.2 : ℝ) : ℂ) ^ 2 / 2 := by
  rw [pd1_tubeF hH]
  refine pd1_eq ((contDiff_pd1_tubeF_fun hH).differentiable one_ne_zero p) ?_
  have hd : HasDerivAt (deriv H) (deriv (deriv H) p.1) p.1 :=
    ((contDiff_deriv_one hH).differentiable one_ne_zero p.1).hasDerivAt
  exact ((hd.mul_const (((p.2 : ℝ) : ℂ) ^ 2)).div_const 2).const_add 1 |>.congr_deriv rfl

/-- `ψ_ts = H'(t) s`. -/
lemma pd2_pd1_tubeF {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) (p : ℝ × ℝ) :
    pd2 (pd1 (tubeF H)) p = deriv H p.1 * ((p.2 : ℝ) : ℂ) := by
  rw [pd1_tubeF hH]
  refine pd2_eq ((contDiff_pd1_tubeF_fun hH).differentiable one_ne_zero p) ?_
  have h : HasDerivAt (fun r : ℝ => ((r : ℝ) : ℂ) ^ 2) (2 * ((p.2 : ℝ) : ℂ)) p.2 := by
    simpa using (hasDerivAt_ofReal' p.2).fun_pow 2
  exact (((h.const_mul (deriv H p.1)).div_const 2).const_add 1).congr_deriv (by ring)

/-- `ψ_st = H'(t) s`. -/
lemma pd1_pd2_tubeF {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) (p : ℝ × ℝ) :
    pd1 (pd2 (tubeF H)) p = deriv H p.1 * ((p.2 : ℝ) : ℂ) := by
  rw [pd2_tubeF hH]
  refine pd1_eq ((contDiff_pd2_tubeF_fun hH).differentiable one_ne_zero p) ?_
  dsimp only
  exact ((hH.differentiable (by norm_num) p.1).hasDerivAt).mul_const _

/-- `ψ_ss = H(t)`. -/
lemma pd2_pd2_tubeF {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) (p : ℝ × ℝ) :
    pd2 (pd2 (tubeF H)) p = H p.1 := by
  rw [pd2_tubeF hH]
  refine pd2_eq ((contDiff_pd2_tubeF_fun hH).differentiable one_ne_zero p) ?_
  exact ((hasDerivAt_ofReal' p.2).const_mul (H p.1)).congr_deriv (by ring)

/-- The transverse amplitude in tube coordinates, depending on `t` only: `G(t, s) = α(t)`. -/
noncomputable def tubeAmpG (α : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := α p.1

lemma contDiff_tubeAmpG {α : ℝ → ℂ} (hα : ContDiff ℝ 2 α) : ContDiff ℝ 2 (tubeAmpG α) :=
  hα.comp contDiff_fst

lemma pd1_tubeAmpG {α : ℝ → ℂ} (hα : ContDiff ℝ 2 α) :
    pd1 (tubeAmpG α) = fun p => deriv α p.1 := by
  funext p
  exact pd1_eq ((contDiff_tubeAmpG hα).differentiable (by norm_num) p)
    (hα.differentiable (by norm_num) p.1).hasDerivAt

lemma pd2_tubeAmpG {α : ℝ → ℂ} (hα : ContDiff ℝ 2 α) : pd2 (tubeAmpG α) = fun _ => 0 := by
  funext p
  refine pd2_eq ((contDiff_tubeAmpG hα).differentiable (by norm_num) p) ?_
  dsimp only [tubeAmpG]
  exact hasDerivAt_const _ _

lemma pd1_pd1_tubeAmpG {α : ℝ → ℂ} (hα : ContDiff ℝ 2 α) (p : ℝ × ℝ) :
    pd1 (pd1 (tubeAmpG α)) p = deriv (deriv α) p.1 := by
  rw [pd1_tubeAmpG hα]
  exact pd1_eq (((contDiff_deriv_one hα).comp contDiff_fst).differentiable one_ne_zero p)
    ((contDiff_deriv_one hα).differentiable one_ne_zero p.1).hasDerivAt

lemma pd2_pd1_tubeAmpG {α : ℝ → ℂ} (hα : ContDiff ℝ 2 α) (p : ℝ × ℝ) :
    pd2 (pd1 (tubeAmpG α)) p = 0 := by
  rw [pd1_tubeAmpG hα]
  refine pd2_eq (((contDiff_deriv_one hα).comp contDiff_fst).differentiable one_ne_zero p) ?_
  dsimp only
  exact hasDerivAt_const _ _

lemma pd_pd2_tubeAmpG {α : ℝ → ℂ} (hα : ContDiff ℝ 2 α) (p : ℝ × ℝ) :
    pd1 (pd2 (tubeAmpG α)) p = 0 ∧ pd2 (pd2 (tubeAmpG α)) p = 0 := by
  rw [pd2_tubeAmpG hα]
  exact ⟨pd1_eq (differentiableAt_const _) (hasDerivAt_const _ _),
    pd2_eq (differentiableAt_const _) (hasDerivAt_const _ _)⟩

/-! ## The longitudinal phase `e^{iλx₀}` -/

/-- The longitudinal phase `e^{iλx₀}`. -/
noncomputable def xPhase (lam : ℝ) (x : R3) : ℂ :=
  Complex.exp (Complex.I * (lam : ℂ) * ((x 0 : ℝ) : ℂ))

private lemma hasFDerivAt_coord0 (x : R3) :
    HasFDerivAt (fun y : R3 => ((y 0 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ)) x :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ)).hasFDerivAt

private lemma dirDeriv_coord0 (j : Fin 3) (x : R3) :
    dirDeriv b3 j (fun y : R3 => ((y 0 : ℝ) : ℂ)) x = if j = 0 then 1 else 0 := by
  unfold dirDeriv
  rw [(hasFDerivAt_coord0 x).fderiv]
  fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]

lemma contDiff_xPhase (lam : ℝ) : ContDiff ℝ 2 (xPhase lam) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)).cexp

lemma differentiable_xPhase (lam : ℝ) : Differentiable ℝ (xPhase lam) :=
  (contDiff_xPhase lam).differentiable (by norm_num)

/-- `∂_j e^{iλx₀} = (iλ if j = 0, else 0) · e^{iλx₀}`. -/
lemma dirDeriv_xPhase (lam : ℝ) (j : Fin 3) (x : R3) :
    dirDeriv b3 j (xPhase lam) x =
      (if j = 0 then Complex.I * (lam : ℂ) else 0) * xPhase lam x := by
  have hc : DifferentiableAt ℝ (fun y : R3 => ((y 0 : ℝ) : ℂ)) x :=
    (hasFDerivAt_coord0 x).differentiableAt
  have h := dirDeriv_cexp (f := fun y : R3 => Complex.I * (lam : ℂ) * ((y 0 : ℝ) : ℂ))
    ((differentiableAt_const _).mul hc) j
  rw [dirDeriv_const_mul' _ hc, dirDeriv_coord0] at h
  change dirDeriv b3 j (fun y => Complex.exp (Complex.I * (lam : ℂ) * ((y 0 : ℝ) : ℂ))) x = _
  rw [h]
  unfold xPhase
  split_ifs <;> ring

lemma norm_xPhase (lam : ℝ) (x : R3) : ‖xPhase lam x‖ = 1 := by
  unfold xPhase
  rw [Complex.norm_exp]
  simp

/-! ## Products `e^{iλx₀} · f(yz2 x)` -/

private lemma differentiable_comp_yz2 {f : R2 → ℂ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun y => f (yz2 y)) :=
  hf.comp (contDiff_yz2.differentiable (by simp))

private lemma contDiff_comp_yz2 {f : R2 → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun y => f (yz2 y)) :=
  hf.comp (contDiff_yz2.of_le le_top)

lemma dirDeriv_xPhase_mul_zero (lam : ℝ) {f : R2 → ℂ} (hf : Differentiable ℝ f) (x : R3) :
    dirDeriv b3 0 (fun y => xPhase lam y * f (yz2 y)) x =
      Complex.I * (lam : ℂ) * (xPhase lam x * f (yz2 x)) := by
  rw [dirDeriv_mul b3 0 (differentiable_xPhase lam x) (differentiable_comp_yz2 hf x),
    dirDeriv_xPhase, dirDeriv_zero_comp_yz2 hf]
  simp only [↓reduceIte]
  ring

lemma dirDeriv_xPhase_mul_succ (lam : ℝ) {f : R2 → ℂ} (hf : Differentiable ℝ f) (k : Fin 2)
    (x : R3) :
    dirDeriv b3 k.succ (fun y => xPhase lam y * f (yz2 y)) x =
      xPhase lam x * dirDeriv b3 k.succ (fun y => f (yz2 y)) x := by
  rw [dirDeriv_mul b3 k.succ (differentiable_xPhase lam x) (differentiable_comp_yz2 hf x),
    dirDeriv_xPhase]
  simp [Fin.succ_ne_zero]

/-- `Δ_g (e^{iλx₀} A) = e^{iλx₀} ((iλ)² A + Δ_g A)` for `A = f ∘ yz2`. -/
lemma ctaLaplacian_xPhase_mul (μ : R2 → ℝ) (lam : ℝ) {f : R2 → ℂ} (hf : ContDiff ℝ 2 f)
    (x : R3) :
    ctaLaplacian μ (fun y => xPhase lam y * f (yz2 y)) x =
      xPhase lam x * ((Complex.I * (lam : ℂ)) ^ 2 * f (yz2 x) +
        ctaLaplacian μ (fun y => f (yz2 y)) x) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hA2 : ContDiff ℝ 2 (fun y => f (yz2 y)) := contDiff_comp_yz2 hf
  have ha : Differentiable ℝ (fun y => xPhase lam y * f (yz2 y)) :=
    (differentiable_xPhase lam).mul (differentiable_comp_yz2 hfd)
  have h0 : dirDeriv b3 0 (fun y => xPhase lam y * f (yz2 y)) =
      fun y => Complex.I * (lam : ℂ) * (xPhase lam y * f (yz2 y)) :=
    funext fun y => dirDeriv_xPhase_mul_zero lam hfd y
  have h00 : dirDeriv b3 0 (dirDeriv b3 0 (fun y => xPhase lam y * f (yz2 y))) x =
      (Complex.I * (lam : ℂ)) ^ 2 * (xPhase lam x * f (yz2 x)) := by
    rw [h0, dirDeriv_const_mul' _ (ha x), dirDeriv_xPhase_mul_zero lam hfd]
    ring
  have hA00 : dirDeriv b3 0 (dirDeriv b3 0 (fun y => f (yz2 y))) x = 0 := by
    have hz : dirDeriv b3 0 (fun y => f (yz2 y)) = fun _ => 0 :=
      funext fun z => dirDeriv_zero_comp_yz2 hfd z
    rw [hz]; unfold dirDeriv; simp
  have hk : ∀ k : Fin 2,
      dirDeriv b3 k.succ (dirDeriv b3 k.succ (fun y => xPhase lam y * f (yz2 y))) x =
        xPhase lam x * dirDeriv b3 k.succ (dirDeriv b3 k.succ (fun y => f (yz2 y))) x := by
    intro k
    have hfun : dirDeriv b3 k.succ (fun y => xPhase lam y * f (yz2 y)) =
        fun y => xPhase lam y * dirDeriv b3 k.succ (fun y => f (yz2 y)) y :=
      funext fun y => dirDeriv_xPhase_mul_succ lam hfd k y
    rw [hfun, dirDeriv_mul b3 k.succ (differentiable_xPhase lam x)
      ((contDiff_dirDeriv b3 k.succ hA2).differentiable one_ne_zero x), dirDeriv_xPhase]
    simp [Fin.succ_ne_zero]
  have h11 := hk 0
  have h22 := hk 1
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h11 h22
  unfold ctaLaplacian
  rw [h00, h11, h22, hA00]
  ring

/-- `⟨∇Ψ, ∇(e^{iλx₀} A)⟩_g = e^{iλx₀} ⟨∇Ψ, ∇A⟩_g` when `Ψ = g ∘ yz2` and `A = f ∘ yz2`. -/
lemma ctaGradPair_xPhase_mul (μ : R2 → ℝ) (lam : ℝ) {g f : R2 → ℂ} (hg : Differentiable ℝ g)
    (hf : Differentiable ℝ f) (x : R3) :
    ctaGradPair μ (fun y => g (yz2 y)) (fun y => xPhase lam y * f (yz2 y)) x =
      xPhase lam x * ctaGradPair μ (fun y => g (yz2 y)) (fun y => f (yz2 y)) x := by
  have h1 := dirDeriv_xPhase_mul_succ lam hf 0 x
  have h2 := dirDeriv_xPhase_mul_succ lam hf 1 x
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1 h2
  unfold ctaGradPair
  rw [dirDeriv_zero_comp_yz2 hg, dirDeriv_zero_comp_yz2 hf, h1, h2]
  ring

/-! ## The exact beam residual identity -/

/-- The beam phase `Ψ(x) = ψ(θ(yz2 x))`. -/
noncomputable def tubePsi (H : ℝ → ℂ) (θ : R2 → ℝ × ℝ) (x : R3) : ℂ := tubeF H (θ (yz2 x))

lemma contDiff_tubePsi {H : ℝ → ℂ} {θ : R2 → ℝ × ℝ} (hH : ContDiff ℝ 2 H)
    (hθ : ContDiff ℝ 2 θ) : ContDiff ℝ 2 (tubePsi H θ) :=
  (contDiff_tubeF hH).comp (hθ.comp (contDiff_yz2.of_le le_top))

/-- **Laplacian of the beam phase in tube coordinates:**
`Δ_g Ψ = g¹¹ H'' s²/2 + 2 g¹² H' s + g²² H + L¹ (1 + H' s²/2) + L² H s` at `θ(yz2 x) = (t, s)`. -/
theorem ctaLaplacian_tubePsi (μ : R2 → ℝ) {H : ℝ → ℂ} {θ : R2 → ℝ × ℝ} (hH : ContDiff ℝ 2 H)
    (hθ : ContDiff ℝ 2 θ) (x : R3) :
    ctaLaplacian μ (tubePsi H θ) x =
      (chartInvMetric11 μ θ (yz2 x) : ℂ) *
          (deriv (deriv H) (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) ^ 2 / 2) +
        (chartInvMetric12 μ θ (yz2 x) : ℂ) *
          (2 * (deriv H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ))) +
        (chartInvMetric22 μ θ (yz2 x) : ℂ) * H (θ (yz2 x)).1 +
        (chartLap1 μ θ (yz2 x) : ℂ) *
          (1 + deriv H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) ^ 2 / 2) +
        (chartLap2 μ θ (yz2 x) : ℂ) * (H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ)) := by
  have h := ctaLaplacian_comp_chart μ (contDiff_tubeF hH) hθ x
  change ctaLaplacian μ (fun z => tubeF H (θ (yz2 z))) x = _
  rw [h, pd1_pd1_tubeF hH, pd2_pd1_tubeF hH, pd1_pd2_tubeF hH, pd2_pd2_tubeF hH,
    pd1_tubeF hH, pd2_tubeF hH]
  ring

/-- **Exact residual of the curved CTA Gaussian beam** `b = e^{iτΨ} e^{iλx₀} α(t)`, with
`(t, s) = θ(yz2 x)`:
`P_τ b = e^{iτΨ} e^{iλx₀} (τ² (1 − tubeEikonal) α + τ (2iλα + i (2 (g¹¹ψ_t + g¹²ψ_s) α' + Δ_gΨ α))
  + (iλ)² α + g¹¹ α'' + L¹ α')`. -/
theorem ctaCarlemanOp_tubeBeam (μ : R2 → ℝ) {H α : ℝ → ℂ} {θ : R2 → ℝ × ℝ}
    (hH : ContDiff ℝ 2 H) (hα : ContDiff ℝ 2 α) (hθ : ContDiff ℝ 2 θ) (lam τ : ℝ) (x : R3) :
    ctaCarlemanOp μ τ
        (fun y => beamExp τ (tubePsi H θ) y * (xPhase lam y * tubeAmpG α (θ (yz2 y)))) x =
      beamExp τ (tubePsi H θ) x * xPhase lam x *
        ((τ : ℂ) ^ 2 * (1 - tubeEikonal (chartInvMetric11 μ θ (yz2 x))
            (chartInvMetric12 μ θ (yz2 x)) (chartInvMetric22 μ θ (yz2 x)) (θ (yz2 x)).2
            (H (θ (yz2 x)).1) (deriv H (θ (yz2 x)).1)) * α (θ (yz2 x)).1 +
          (τ : ℂ) * (2 * Complex.I * (lam : ℂ) * α (θ (yz2 x)).1 +
            Complex.I * (2 * ((chartInvMetric11 μ θ (yz2 x) : ℂ) *
                (1 + deriv H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) ^ 2 / 2) +
              (chartInvMetric12 μ θ (yz2 x) : ℂ) *
                (H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ))) * deriv α (θ (yz2 x)).1 +
              ctaLaplacian μ (tubePsi H θ) x * α (θ (yz2 x)).1)) +
          ((Complex.I * (lam : ℂ)) ^ 2 * α (θ (yz2 x)).1 +
            (chartInvMetric11 μ θ (yz2 x) : ℂ) * deriv (deriv α) (θ (yz2 x)).1 +
            (chartLap1 μ θ (yz2 x) : ℂ) * deriv α (θ (yz2 x)).1)) := by
  have hF := contDiff_tubeF hH
  have hG := contDiff_tubeAmpG hα
  have hFd : Differentiable ℝ (tubeF H) := hF.differentiable (by norm_num)
  have hGd : Differentiable ℝ (tubeAmpG α) := hG.differentiable (by norm_num)
  have hθd : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  have hFθ : Differentiable ℝ (fun y => tubeF H (θ y)) := fun y => (hFd _).comp y (hθd y)
  have hGθ : Differentiable ℝ (fun y => tubeAmpG α (θ y)) := fun y => (hGd _).comp y (hθd y)
  have hGθ2 : ContDiff ℝ 2 (fun y => tubeAmpG α (θ y)) := hG.comp hθ
  have ha : ContDiff ℝ 2 (fun y => xPhase lam y * tubeAmpG α (θ (yz2 y))) :=
    (contDiff_xPhase lam).mul (contDiff_comp_yz2 hGθ2)
  rw [ctaCarlemanOp_beam μ (contDiff_tubePsi hH hθ) ha x]
  have hΨ0 : dirDeriv b3 0 (tubePsi H θ) x = 0 := dirDeriv_zero_comp_yz2 hFθ x
  have hpair : ctaGradPair μ (tubePsi H θ) (tubePsi H θ) x =
      tubeEikonal (chartInvMetric11 μ θ (yz2 x)) (chartInvMetric12 μ θ (yz2 x))
        (chartInvMetric22 μ θ (yz2 x)) (θ (yz2 x)).2 (H (θ (yz2 x)).1)
        (deriv H (θ (yz2 x)).1) := by
    change ctaGradPair μ (fun z => tubeF H (θ (yz2 z))) (fun z => tubeF H (θ (yz2 z))) x = _
    rw [ctaGradPair_comp_chart μ hFd hFd hθd x, pd1_tubeF hH, pd2_tubeF hH]
    unfold tubeEikonal
    ring
  have hpairA : ctaGradPair μ (tubePsi H θ)
      (fun y => xPhase lam y * tubeAmpG α (θ (yz2 y))) x =
      xPhase lam x * ((chartInvMetric11 μ θ (yz2 x) : ℂ) *
          (1 + deriv H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ) ^ 2 / 2) +
        (chartInvMetric12 μ θ (yz2 x) : ℂ) *
          (H (θ (yz2 x)).1 * (((θ (yz2 x)).2 : ℝ) : ℂ))) * deriv α (θ (yz2 x)).1 := by
    change ctaGradPair μ (fun z => tubeF H (θ (yz2 z)))
      (fun y => xPhase lam y * tubeAmpG α (θ (yz2 y))) x = _
    rw [ctaGradPair_xPhase_mul μ lam hFθ hGθ x, ctaGradPair_comp_chart μ hFd hGd hθd x,
      pd1_tubeF hH, pd2_tubeF hH, pd1_tubeAmpG hα, pd2_tubeAmpG hα]
    ring
  have hlapA : ctaLaplacian μ (fun y => xPhase lam y * tubeAmpG α (θ (yz2 y))) x =
      xPhase lam x * ((Complex.I * (lam : ℂ)) ^ 2 * α (θ (yz2 x)).1 +
        ((chartInvMetric11 μ θ (yz2 x) : ℂ) * deriv (deriv α) (θ (yz2 x)).1 +
          (chartLap1 μ θ (yz2 x) : ℂ) * deriv α (θ (yz2 x)).1)) := by
    rw [ctaLaplacian_xPhase_mul μ lam hGθ2 x, ctaLaplacian_comp_chart μ hG hθ x,
      pd1_pd1_tubeAmpG hα, pd2_pd1_tubeAmpG hα, (pd_pd2_tubeAmpG hα _).1,
      (pd_pd2_tubeAmpG hα _).2, pd1_tubeAmpG hα, pd2_tubeAmpG hα]
    unfold tubeAmpG
    ring
  rw [hΨ0, hpair, hpairA, hlapA, dirDeriv_xPhase_mul_zero lam hGθ x]
  unfold tubeAmpG
  ring

/-! ## The pointwise bound -/

/-- Uniform bound on `|g¹¹|` on the strip, from its Taylor bound. -/
noncomputable def g11Const (C δ Mβ : ℝ) : ℝ := 1 + Mβ * δ ^ 2 + C * δ ^ 3

/-- The constant `C_L` in `|Δ_g Ψ − H| ≤ C_L |s|`. -/
noncomputable def lapConst (C C₂ δ MH Mβ MH2 : ℝ) : ℝ :=
  g11Const C δ Mβ * MH2 * δ / 2 + 2 * C * δ ^ 2 * (MH ^ 2 + Mβ) + C * MH +
    C * (1 + (MH ^ 2 + Mβ) / 2 * δ ^ 2) + C₂ * MH

private lemma abs_g11_le {g₁₁ s β C δ Mβ : ℝ} (hs : |s| ≤ δ) (hβ : |β| ≤ Mβ)
    (h₁₁ : |g₁₁ - 1 - β * s ^ 2| ≤ C * |s| ^ 3) (hC : 0 ≤ C) :
    |g₁₁| ≤ g11Const C δ Mβ := by
  have has : 0 ≤ |s| := abs_nonneg s
  have h2 : s ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ has hs 2
  have h3 : |s| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ has hs 3
  have hb : |β * s ^ 2| ≤ Mβ * δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul hβ h2 (sq_nonneg s) ((abs_nonneg β).trans hβ)
  have htri : |g₁₁| ≤ |g₁₁ - 1 - β * s ^ 2| + 1 + |β * s ^ 2| := by
    have e : g₁₁ = (g₁₁ - 1 - β * s ^ 2) + 1 + β * s ^ 2 := by ring
    calc |g₁₁| = |(g₁₁ - 1 - β * s ^ 2) + 1 + β * s ^ 2| := by rw [← e]
      _ ≤ |(g₁₁ - 1 - β * s ^ 2) + 1| + |β * s ^ 2| := abs_add_le _ _
      _ ≤ |g₁₁ - 1 - β * s ^ 2| + |(1 : ℝ)| + |β * s ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_one]
  unfold g11Const
  nlinarith [mul_le_mul_of_nonneg_left h3 hC]

/-- **Transport input `|Δ_g Ψ − H| ≤ C_L |s|`**, as a statement about the tube-coordinate
expression of `ctaLaplacian_tubePsi`. -/
theorem norm_tubeLap_sub_le {g₁₁ g₁₂ g₂₂ L₁ L₂ s β C C₂ δ MH Mβ MH2 : ℝ} {H H' H'' : ℂ}
    (hC : 0 ≤ C) (hs : |s| ≤ δ) (hric : H' = -(H ^ 2 + β))
    (hH : ‖H‖ ≤ MH) (hβ : |β| ≤ Mβ) (hH2 : ‖H''‖ ≤ MH2)
    (h₁₁ : |g₁₁ - 1 - β * s ^ 2| ≤ C * |s| ^ 3) (h₁₂ : |g₁₂| ≤ C * s ^ 2)
    (h₂₂ : |g₂₂ - 1| ≤ C * |s|) (hL₁ : |L₁| ≤ C * |s|) (hL₂ : |L₂| ≤ C₂) :
    ‖((g₁₁ : ℂ) * (H'' * (s : ℂ) ^ 2 / 2) + (g₁₂ : ℂ) * (2 * (H' * s)) + (g₂₂ : ℂ) * H +
        (L₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) + (L₂ : ℂ) * (H * s)) - H‖ ≤
      lapConst C C₂ δ MH Mβ MH2 * |s| := by
  have has : 0 ≤ |s| := abs_nonneg s
  have hδ : 0 ≤ δ := has.trans hs
  have hMH : 0 ≤ MH := (norm_nonneg H).trans hH
  have hMβ : 0 ≤ Mβ := (abs_nonneg β).trans hβ
  have hMH2 : 0 ≤ MH2 := (norm_nonneg _).trans hH2
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans hL₂
  have hsn : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hsq : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have hs2 : |s| ^ 2 ≤ δ * |s| := by rw [sq]; gcongr
  have hH' : ‖H'‖ ≤ MH ^ 2 + Mβ := by
    rw [hric, norm_neg]
    calc ‖H ^ 2 + (β : ℂ)‖ ≤ ‖H ^ 2‖ + ‖(β : ℂ)‖ := norm_add_le _ _
      _ = ‖H‖ ^ 2 + |β| := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ MH ^ 2 + Mβ := by gcongr
  have hg11 := abs_g11_le hs hβ h₁₁ hC
  have hG : 0 ≤ g11Const C δ Mβ := (abs_nonneg _).trans hg11
  have hid : ((g₁₁ : ℂ) * (H'' * (s : ℂ) ^ 2 / 2) + (g₁₂ : ℂ) * (2 * (H' * s)) + (g₂₂ : ℂ) * H +
        (L₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) + (L₂ : ℂ) * (H * s)) - H =
      (g₁₁ : ℂ) * (H'' * (s : ℂ) ^ 2 / 2) + (g₁₂ : ℂ) * (2 * (H' * s)) +
        (((g₂₂ - 1 : ℝ)) : ℂ) * H + (L₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) +
        (L₂ : ℂ) * (H * s) := by push_cast; ring
  rw [hid]
  have t1 : ‖(g₁₁ : ℂ) * (H'' * (s : ℂ) ^ 2 / 2)‖ ≤
      g11Const C δ Mβ * MH2 * δ / 2 * |s| := by
    rw [norm_mul, norm_div, norm_mul, norm_pow, hsn, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_two]
    calc |g₁₁| * (‖H''‖ * |s| ^ 2 / 2) ≤ g11Const C δ Mβ * (MH2 * (δ * |s|) / 2) := by
          gcongr
      _ = _ := by ring
  have t2 : ‖(g₁₂ : ℂ) * (2 * (H' * s))‖ ≤ 2 * C * δ ^ 2 * (MH ^ 2 + Mβ) * |s| := by
    rw [norm_mul, norm_mul, norm_mul, hsn, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_two]
    have hs2' : s ^ 2 ≤ δ ^ 2 := by rw [hsq]; exact pow_le_pow_left₀ has hs 2
    calc |g₁₂| * (2 * (‖H'‖ * |s|)) ≤ (C * δ ^ 2) * (2 * ((MH ^ 2 + Mβ) * |s|)) := by
          gcongr; exact h₁₂.trans (by gcongr)
      _ = _ := by ring
  have t3 : ‖(((g₂₂ - 1 : ℝ)) : ℂ) * H‖ ≤ C * MH * |s| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |g₂₂ - 1| * ‖H‖ ≤ (C * |s|) * MH := by gcongr
      _ = _ := by ring
  have t4 : ‖(L₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2)‖ ≤
      C * (1 + (MH ^ 2 + Mβ) / 2 * δ ^ 2) * |s| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hA : ‖1 + H' * (s : ℂ) ^ 2 / 2‖ ≤ 1 + (MH ^ 2 + Mβ) / 2 * δ ^ 2 := by
      calc ‖1 + H' * (s : ℂ) ^ 2 / 2‖ ≤ ‖(1 : ℂ)‖ + ‖H' * (s : ℂ) ^ 2 / 2‖ := norm_add_le _ _
        _ = 1 + ‖H'‖ * |s| ^ 2 / 2 := by
            rw [norm_one, norm_div, norm_mul, norm_pow, hsn, Complex.norm_two]
        _ ≤ 1 + (MH ^ 2 + Mβ) * δ ^ 2 / 2 := by
            have : |s| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ has hs 2
            gcongr
        _ = _ := by ring
    calc |L₁| * ‖1 + H' * (s : ℂ) ^ 2 / 2‖ ≤ (C * |s|) * (1 + (MH ^ 2 + Mβ) / 2 * δ ^ 2) := by
          gcongr
      _ = _ := by ring
  have t5 : ‖(L₂ : ℂ) * (H * s)‖ ≤ C₂ * MH * |s| := by
    rw [norm_mul, norm_mul, hsn, Complex.norm_real, Real.norm_eq_abs]
    calc |L₂| * (‖H‖ * |s|) ≤ C₂ * (MH * |s|) := by gcongr
      _ = _ := by ring
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3))
    t4)) t5)).trans (le_of_eq ?_)
  unfold lapConst
  ring

/-- The constant `M₀` bounding the `τ⁰` part `(iλ)² α + g¹¹ α'' + L¹ α'` of the residual. -/
noncomputable def resConst0 (C δ Mβ lam Mα Mα' Mα'' : ℝ) : ℝ :=
  lam ^ 2 * Mα + g11Const C δ Mβ * Mα'' + C * δ * Mα'

/-- **Pointwise residual bound of the curved CTA Gaussian beam.** At `x` with
`θ(yz2 x) = (t, s)`, `|s| ≤ δ`, assume the Riccati equation `H' = −(H² + β)` and the transport
equation `2α' + (H + 2λ)α = 0` at `t`, the bounds `‖H(t)‖ ≤ M_H`, `|β| ≤ M_β`, `‖H''(t)‖ ≤ M_{H''}`,
`c₀ ≤ Im H(t)`, `‖α^{(k)}(t)‖ ≤ M_{α^{(k)}}`, and the first-order Fermi Taylor bounds of the chart
at `yz2 x`. Then for `τ ≥ 0`,
`‖P_τ b(x)‖ ≤ (M₂ τ² |s|³ + M₁ τ |s| + M₀) e^{−(c₀/2) τ s²}`. -/
theorem norm_ctaCarlemanOp_tubeBeam_le (μ : R2 → ℝ) {H α : ℝ → ℂ} {θ : R2 → ℝ × ℝ}
    (hH : ContDiff ℝ 2 H) (hα : ContDiff ℝ 2 α) (hθ : ContDiff ℝ 2 θ) {lam τ : ℝ} (hτ : 0 ≤ τ)
    {x : R3} {β C C₂ δ MH Mβ MH2 c₀ Mα Mα' Mα'' : ℝ} (hC : 0 ≤ C)
    (hs : |(θ (yz2 x)).2| ≤ δ)
    (hric : deriv H (θ (yz2 x)).1 = -(H (θ (yz2 x)).1 ^ 2 + β))
    (htr : 2 * deriv α (θ (yz2 x)).1 + (H (θ (yz2 x)).1 + 2 * (lam : ℂ)) * α (θ (yz2 x)).1 = 0)
    (hHb : ‖H (θ (yz2 x)).1‖ ≤ MH) (hβ : |β| ≤ Mβ)
    (hH2 : ‖deriv (deriv H) (θ (yz2 x)).1‖ ≤ MH2) (hIm : c₀ ≤ (H (θ (yz2 x)).1).im)
    (hαb : ‖α (θ (yz2 x)).1‖ ≤ Mα) (hα1 : ‖deriv α (θ (yz2 x)).1‖ ≤ Mα')
    (hα2 : ‖deriv (deriv α) (θ (yz2 x)).1‖ ≤ Mα'')
    (h₁₁ : |chartInvMetric11 μ θ (yz2 x) - 1 - β * (θ (yz2 x)).2 ^ 2| ≤
      C * |(θ (yz2 x)).2| ^ 3)
    (h₁₂ : |chartInvMetric12 μ θ (yz2 x)| ≤ C * (θ (yz2 x)).2 ^ 2)
    (h₂₂ : |chartInvMetric22 μ θ (yz2 x) - 1| ≤ C * |(θ (yz2 x)).2|)
    (hL₁ : |chartLap1 μ θ (yz2 x)| ≤ C * |(θ (yz2 x)).2|)
    (hL₂ : |chartLap2 μ θ (yz2 x)| ≤ C₂) :
    ‖ctaCarlemanOp μ τ
        (fun y => beamExp τ (tubePsi H θ) y * (xPhase lam y * tubeAmpG α (θ (yz2 y)))) x‖ ≤
      (eikConst C δ MH Mβ * Mα * τ ^ 2 * |(θ (yz2 x)).2| ^ 3 +
          (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * τ *
            |(θ (yz2 x)).2| +
          resConst0 C δ Mβ lam Mα Mα' Mα'') *
        Real.exp (-(c₀ / 2) * τ * (θ (yz2 x)).2 ^ 2) := by
  set t := (θ (yz2 x)).1 with ht
  set s := (θ (yz2 x)).2 with hs_def
  set g₁₁ := chartInvMetric11 μ θ (yz2 x)
  set g₁₂ := chartInvMetric12 μ θ (yz2 x)
  set g₂₂ := chartInvMetric22 μ θ (yz2 x)
  set L₁ := chartLap1 μ θ (yz2 x)
  set L₂ := chartLap2 μ θ (yz2 x)
  rw [ctaCarlemanOp_tubeBeam μ hH hα hθ lam τ x]
  have has : 0 ≤ |s| := abs_nonneg s
  have hδ : 0 ≤ δ := has.trans hs
  have hMα : 0 ≤ Mα := (norm_nonneg _).trans hαb
  have hMα' : 0 ≤ Mα' := (norm_nonneg _).trans hα1
  have hMα'' : 0 ≤ Mα'' := (norm_nonneg _).trans hα2
  -- the phase factors
  have hE : ‖beamExp τ (tubePsi H θ) x‖ = Real.exp (-(τ * (H t).im * s ^ 2 / 2)) := by
    unfold beamExp
    exact norm_cexp_tubePhase τ H t s
  have hexp : Real.exp (-(τ * (H t).im * s ^ 2 / 2)) ≤ Real.exp (-(c₀ / 2) * τ * s ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ τ * s ^ 2 := mul_nonneg hτ (sq_nonneg s)
    nlinarith
  -- the three coefficients
  have heik := tubeEikonal_sub_one_le hC hs hric hHb hβ h₁₁ h₁₂ h₂₂
  have hlap : ‖ctaLaplacian μ (tubePsi H θ) x - H t‖ ≤ lapConst C C₂ δ MH Mβ MH2 * |s| := by
    rw [ctaLaplacian_tubePsi μ hH hθ x]
    exact norm_tubeLap_sub_le hC hs hric hHb hβ hH2 h₁₁ h₁₂ h₂₂ hL₁ hL₂
  have htrans := tubeTransport_le hC hs hric hHb hβ h₁₁ h₁₂ htr hlap hαb hα1
  have hg11 := abs_g11_le hs hβ h₁₁ hC
  have hzero : ‖(Complex.I * (lam : ℂ)) ^ 2 * α t + (g₁₁ : ℂ) * deriv (deriv α) t +
      (L₁ : ℂ) * deriv α t‖ ≤ resConst0 C δ Mβ lam Mα Mα' Mα'' := by
    have hL₁' : |L₁| ≤ C * δ := hL₁.trans (by gcongr)
    have hG0 : 0 ≤ g11Const C δ Mβ := (abs_nonneg _).trans hg11
    calc ‖(Complex.I * (lam : ℂ)) ^ 2 * α t + (g₁₁ : ℂ) * deriv (deriv α) t +
          (L₁ : ℂ) * deriv α t‖
        ≤ lam ^ 2 * ‖α t‖ + |g₁₁| * ‖deriv (deriv α) t‖ + |L₁| * ‖deriv α t‖ := by
          refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
            (le_of_eq ?_)
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ lam ^ 2 * Mα + g11Const C δ Mβ * Mα'' + (C * δ) * Mα' := by gcongr
      _ = _ := by unfold resConst0; ring
  have heik' : ‖(1 : ℂ) - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)‖ ≤
      eikConst C δ MH Mβ * |s| ^ 3 := by rw [norm_sub_rev]; exact heik
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]
  have hbody : ‖(τ : ℂ) ^ 2 * (1 - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)) * α t +
        (τ : ℂ) * (2 * Complex.I * (lam : ℂ) * α t +
          Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
            (g₁₂ : ℂ) * (H t * s)) * deriv α t + ctaLaplacian μ (tubePsi H θ) x * α t)) +
        ((Complex.I * (lam : ℂ)) ^ 2 * α t + (g₁₁ : ℂ) * deriv (deriv α) t +
          (L₁ : ℂ) * deriv α t)‖ ≤
      eikConst C δ MH Mβ * Mα * τ ^ 2 * |s| ^ 3 +
        (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * τ * |s| +
        resConst0 C δ Mβ lam Mα Mα' Mα'' := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      hzero)
    · have he0 : 0 ≤ eikConst C δ MH Mβ * |s| ^ 3 := (norm_nonneg _).trans heik'
      rw [norm_mul, norm_mul, norm_pow, hτn]
      calc τ ^ 2 * ‖(1 : ℂ) - tubeEikonal g₁₁ g₁₂ g₂₂ s (H t) (deriv H t)‖ * ‖α t‖
          ≤ τ ^ 2 * (eikConst C δ MH Mβ * |s| ^ 3) * Mα := by gcongr
        _ = _ := by ring
    · rw [norm_mul, hτn]
      calc τ * ‖2 * Complex.I * (lam : ℂ) * α t +
            Complex.I * (2 * ((g₁₁ : ℂ) * (1 + deriv H t * (s : ℂ) ^ 2 / 2) +
              (g₁₂ : ℂ) * (H t * s)) * deriv α t + ctaLaplacian μ (tubePsi H θ) x * α t)‖
          ≤ τ * ((2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * |s|) := by
            gcongr
        _ = _ := by ring
  rw [norm_mul, norm_mul, hE, norm_xPhase, mul_one, mul_comm]
  have hR : 0 ≤ eikConst C δ MH Mβ * Mα * τ ^ 2 * |s| ^ 3 +
      (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * τ * |s| +
      resConst0 C δ Mβ lam Mα Mα' Mα'' := (norm_nonneg _).trans hbody
  exact mul_le_mul hbody hexp (Real.exp_pos _).le hR

/-! ## The `τ^{1/4}`-normalised beam -/

/-- `P_τ` commutes with complex scalars. -/
theorem ctaCarlemanOp_const_mul (μ : R2 → ℝ) (τ : ℝ) (c : ℂ) {w : R3 → ℂ}
    (hw : ContDiff ℝ 2 w) (x : R3) :
    ctaCarlemanOp μ τ (fun y => c * w y) x = c * ctaCarlemanOp μ τ w x := by
  have hwd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have h1 : ∀ j : Fin 3, dirDeriv b3 j (fun y => c * w y) = fun y => c * dirDeriv b3 j w y :=
    fun j => funext fun y => dirDeriv_const_mul' c (hwd y) j
  have h2 : ∀ j : Fin 3, dirDeriv b3 j (fun y => c * dirDeriv b3 j w y) x =
      c * dirDeriv b3 j (dirDeriv b3 j w) x := fun j =>
    dirDeriv_const_mul' c ((contDiff_dirDeriv b3 j hw).differentiable one_ne_zero x) j
  unfold ctaCarlemanOp ctaLaplacian
  rw [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2]
  ring

/-- **The residual bound in the shape `fermi_gaussian_beam_L2_residual` consumes:** for the
normalised beam `τ^{1/4} b`,
`‖P_τ (τ^{1/4} b)(x)‖ ≤ τ^{1/4} (M₂ τ² |s|³ + M₁ τ |s| + M₀) e^{−c τ s²}` with `c = c₀ / 2`. -/
theorem norm_ctaCarlemanOp_quarter_tubeBeam_le (μ : R2 → ℝ) {H α : ℝ → ℂ} {θ : R2 → ℝ × ℝ}
    (hH : ContDiff ℝ 2 H) (hα : ContDiff ℝ 2 α) (hθ : ContDiff ℝ 2 θ) {lam τ : ℝ} (hτ : 0 ≤ τ)
    {x : R3} {β C C₂ δ MH Mβ MH2 c₀ Mα Mα' Mα'' : ℝ} (hC : 0 ≤ C)
    (hs : |(θ (yz2 x)).2| ≤ δ)
    (hric : deriv H (θ (yz2 x)).1 = -(H (θ (yz2 x)).1 ^ 2 + β))
    (htr : 2 * deriv α (θ (yz2 x)).1 + (H (θ (yz2 x)).1 + 2 * (lam : ℂ)) * α (θ (yz2 x)).1 = 0)
    (hHb : ‖H (θ (yz2 x)).1‖ ≤ MH) (hβ : |β| ≤ Mβ)
    (hH2 : ‖deriv (deriv H) (θ (yz2 x)).1‖ ≤ MH2) (hIm : c₀ ≤ (H (θ (yz2 x)).1).im)
    (hαb : ‖α (θ (yz2 x)).1‖ ≤ Mα) (hα1 : ‖deriv α (θ (yz2 x)).1‖ ≤ Mα')
    (hα2 : ‖deriv (deriv α) (θ (yz2 x)).1‖ ≤ Mα'')
    (h₁₁ : |chartInvMetric11 μ θ (yz2 x) - 1 - β * (θ (yz2 x)).2 ^ 2| ≤
      C * |(θ (yz2 x)).2| ^ 3)
    (h₁₂ : |chartInvMetric12 μ θ (yz2 x)| ≤ C * (θ (yz2 x)).2 ^ 2)
    (h₂₂ : |chartInvMetric22 μ θ (yz2 x) - 1| ≤ C * |(θ (yz2 x)).2|)
    (hL₁ : |chartLap1 μ θ (yz2 x)| ≤ C * |(θ (yz2 x)).2|)
    (hL₂ : |chartLap2 μ θ (yz2 x)| ≤ C₂) :
    ‖ctaCarlemanOp μ τ (fun y => ((τ ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (beamExp τ (tubePsi H θ) y * (xPhase lam y * tubeAmpG α (θ (yz2 y))))) x‖ ≤
      τ ^ (1 / 4 : ℝ) *
        (eikConst C δ MH Mβ * Mα * τ ^ 2 * |(θ (yz2 x)).2| ^ 3 +
          (2 * gradConst C δ MH Mβ * Mα' + lapConst C C₂ δ MH Mβ MH2 * Mα) * τ *
            |(θ (yz2 x)).2| +
          resConst0 C δ Mβ lam Mα Mα' Mα'') *
        Real.exp (-(c₀ / 2) * τ * (θ (yz2 x)).2 ^ 2) := by
  have hb : ContDiff ℝ 2
      (fun y => beamExp τ (tubePsi H θ) y * (xPhase lam y * tubeAmpG α (θ (yz2 y)))) :=
    ((contDiff_const.mul (contDiff_tubePsi hH hθ)).cexp).mul
      ((contDiff_xPhase lam).mul (contDiff_comp_yz2 ((contDiff_tubeAmpG hα).comp hθ)))
  rw [ctaCarlemanOp_const_mul μ τ _ hb x, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hτ _), mul_assoc (τ ^ (1 / 4 : ℝ))]
  exact mul_le_mul_of_nonneg_left
    (norm_ctaCarlemanOp_tubeBeam_le μ hH hα hθ hτ hC hs hric htr hHb hβ hH2 hIm hαb hα1 hα2
      h₁₁ h₁₂ h₂₂ hL₁ hL₂) (Real.rpow_nonneg hτ _)

end MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D
