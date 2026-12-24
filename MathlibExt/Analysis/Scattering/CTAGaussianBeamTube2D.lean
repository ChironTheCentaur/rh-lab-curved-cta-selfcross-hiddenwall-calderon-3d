/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

/-!
# Tube coordinates along a curved isothermal geodesic (DKSU rung 3b-2c)

Let `g = e^{2μ} I₂` on `ℝ²` and let `(γ, θ)` be a unit-speed isothermal geodesic
(`IsIsothermalGeodesic μ γ θ`), so `γ' = e^{-μ(γ)} e(θ)` with `e(θ) = (cos θ, sin θ)` and
`θ' = e^{-μ(γ)} ⟨∇μ(γ), n(θ)⟩` with `n(θ) = (-sin θ, cos θ)`. The *tube chart* is

`Φ(t, s) = γ(t) + s ν(t) + s² w(t) / 2`, `ν = e^{-μ(γ)} n`,
`w = e^{-2μ(γ)} (∇μ(γ) − 2 ⟨∇μ(γ), n⟩ n)`,

so `w = −Γ(ν, ν)` for the Christoffel symbols of `g` and `s ↦ Φ(t, s)` is a geodesic to second
order. With columns `Φ_t, Φ_s` (given explicitly, `hasDerivAt_tubeChart_fst/snd`) the pulled-back
metric is `h_ij = e^{2μ(Φ)} ⟨Φ_i, Φ_j⟩` and the inverse metric is `g^{ij} = adj(h) / det h`.

* `tubeH11_zero`, …: **first-order Fermi conditions** `h(t, 0) = I` and
  `∂_s h(t, 0) = 0` (`dS_tubeH11_zero`, …), by direct calculus from the geodesic equations.
* `tube_fermi_strip_bounds`: on every `[a, b]` there are `δ > 0`, `C ≥ 0` and a `C¹` real
  `β` (`β = ½ ∂_s² g^{tt}(t, 0)`) with, for `t ∈ [a, b]`, `|s| ≤ δ`,
  `|g^{tt} − 1 − β s²| ≤ C|s|³`, `|g^{ts}| ≤ C s²`, `|g^{ss} − 1| ≤ C|s|`, and the chart form of the
  Laplace–Beltrami operator on the coordinate `t`,
  `L^t = (det h)^{-1/2} (∂_t((det h)^{1/2} g^{tt}) + ∂_s((det h)^{1/2} g^{ts}))`,
  satisfies `|L^t| ≤ C|s|` (it vanishes on `s = 0`, `tubeLt_zero`). These are exactly the
  hypotheses of `CTAGaussianBeamEikonal2D.tubeEikonal_sub_one_le` and `tubeTransport_le`.
* `tubeInvMetric_of_leftInverse`: if a `2 × 2` matrix `B` satisfies `B · DΦ(t, s) = 1` (as the
  Jacobian of a chart inverse `Θ` at `Φ(t, s)` does), then `e^{-2μ(Φ)} B Bᵀ = g^{-1}(t, s)`:
  the bridge to `e^{-2μ} ∇Θ_k · ∇Θ_l`.
* `geodesicFlow2D_tubeGeodesic`: trajectories of `geodesicFlow2D` qualify when the geodesic
  vector field has bounded derivatives up to order `5` and `μ` is `C⁵`.

Injectivity of `Φ` and its inverse are left for rung 3b-3.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D

open Real Set Metric
open scoped NNReal
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (e2)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

/-! ## Partial derivatives on `ℝ × ℝ` and strip Taylor bounds -/

/-- Partial derivative in the second (normal, `s`) variable. -/
noncomputable def dS (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

/-- Partial derivative in the first (arclength, `t`) variable. -/
noncomputable def dT (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)

lemma hasDerivAt_dS {F : ℝ × ℝ → ℝ} {t s : ℝ} (hF : DifferentiableAt ℝ F (t, s)) :
    HasDerivAt (fun u => F (t, u)) (dS F (t, s)) s := by
  have hl : HasDerivAt (fun u : ℝ => ((t, u) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact hF.hasFDerivAt.comp_hasDerivAt s hl

lemma hasDerivAt_dT {F : ℝ × ℝ → ℝ} {t s : ℝ} (hF : DifferentiableAt ℝ F (t, s)) :
    HasDerivAt (fun u => F (u, s)) (dT F (t, s)) t := by
  have hl : HasDerivAt (fun u : ℝ => ((u, s) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  exact hF.hasFDerivAt.comp_hasDerivAt t hl

lemma contDiffOn_dS {n : ℕ} {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (n + 1 : ℕ) F U) : ContDiffOn ℝ n (dS F) U := by
  have h := hF.fderiv_of_isOpen hU (m := n) (by push_cast; exact le_rfl)
  exact h.clm_apply contDiffOn_const

lemma contDiffOn_dT {n : ℕ} {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (n + 1 : ℕ) F U) : ContDiffOn ℝ n (dT F) U := by
  have h := hF.fderiv_of_isOpen hU (m := n) (by push_cast; exact le_rfl)
  exact h.clm_apply contDiffOn_const

/-- One-variable step: `g 0 = 0` and `|g'(u)| ≤ K |u|^k` on `[-δ, δ]` give `|g s| ≤ K |s|^{k+1}`. -/
lemma abs_le_mul_pow_succ_of_deriv {g g' : ℝ → ℝ} {δ K : ℝ} {k : ℕ} (hK : 0 ≤ K)
    (hd : ∀ u ∈ Icc (-δ) δ, HasDerivAt g (g' u) u) (h0 : g 0 = 0)
    (hb : ∀ u ∈ Icc (-δ) δ, |g' u| ≤ K * |u| ^ k) {s : ℝ} (hs : s ∈ Icc (-δ) δ) :
    |g s| ≤ K * |s| ^ (k + 1) := by
  have hsub : uIcc 0 s ⊆ Icc (-δ) δ := by
    have h0m : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    exact (ordConnected_Icc).uIcc_subset h0m hs
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := uIcc 0 s) (C := K * |s| ^ k) (x := 0) (y := s)
    (fun u hu => (hd u (hsub hu)).hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs]
      refine (hb u (hsub hu)).trans ?_
      have hu' : |u| ≤ |s| := by
        rcases le_total 0 s with h | h
        · rw [uIcc_of_le h] at hu
          rw [abs_of_nonneg hu.1, abs_of_nonneg h]; exact hu.2
        · rw [uIcc_of_ge h] at hu
          rw [abs_of_nonpos hu.2, abs_of_nonpos h]; linarith [hu.1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu' k) hK)
    (convex_uIcc 0 s) left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  calc |g s| ≤ K * |s| ^ k * |s| := hmv
    _ = K * |s| ^ (k + 1) := by ring

private lemma strip_mem {a b δ t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc (-δ) δ) :
    ((t, s) : ℝ × ℝ) ∈ Icc a b ×ˢ Icc (-δ) δ := ⟨ht, hs⟩

private lemma exists_strip_bound {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hG : ContinuousOn G U)
    {a b δ : ℝ} (hK : Icc a b ×ˢ Icc (-δ) δ ⊆ U) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ, |G (t, s)| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hG.mono hK)
  refine ⟨max C 0, le_max_right _ _, fun t ht s hs => ?_⟩
  have := hC _ (strip_mem ht hs)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

private lemma diffAt_of_mem {n : ℕ} (hn : 1 ≤ n) {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ n F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    DifferentiableAt ℝ F p :=
  (hF.differentiableOn (by norm_cast; omega)).differentiableAt (hU.mem_nhds hp)

/-- **First-order strip bound:** `|F(t,s) − F(t,0)| ≤ M |s|` on `[a,b] × [−δ,δ] ⊆ U`. -/
theorem strip_bound_one {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (1 : ℕ) F U) {a b δ : ℝ} (hK : Icc a b ×ˢ Icc (-δ) δ ⊆ U) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ, |F (t, s) - F (t, 0)| ≤ M * |s| := by
  obtain ⟨M, hM, hb⟩ :=
    exists_strip_bound (contDiffOn_dS (n := 0) hU hF).continuousOn hK
  refine ⟨M, hM, fun t ht s hs => ?_⟩
  have h := abs_le_mul_pow_succ_of_deriv (g := fun u => F (t, u) - F (t, 0))
    (g' := fun u => dS F (t, u)) (k := 0) hM
    (fun u hu => (hasDerivAt_dS (diffAt_of_mem le_rfl hU hF (hK (strip_mem ht hu)))).sub_const _)
    (by simp) (fun u hu => by simpa using hb t ht u hu) hs
  simpa using h

/-- **Second-order strip bound:** `|F(t,s) − F(t,0) − s ∂_sF(t,0)| ≤ M s²`. -/
theorem strip_bound_two {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (2 : ℕ) F U) {a b δ : ℝ} (hK : Icc a b ×ˢ Icc (-δ) δ ⊆ U) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ,
      |F (t, s) - F (t, 0) - s * dS F (t, 0)| ≤ M * s ^ 2 := by
  have hF1 : ContDiffOn ℝ (1 : ℕ) (dS F) U := contDiffOn_dS hU hF
  obtain ⟨M, hM, hb⟩ := strip_bound_one hU hF1 hK
  refine ⟨M, hM, fun t ht s hs => ?_⟩
  have h := abs_le_mul_pow_succ_of_deriv (g := fun u => F (t, u) - F (t, 0) - u * dS F (t, 0))
    (g' := fun u => dS F (t, u) - dS F (t, 0)) (k := 1) hM
    (fun u hu => by
      have h1 := hasDerivAt_dS (diffAt_of_mem (by norm_num) hU hF (hK (strip_mem ht hu)))
      simpa using (h1.sub_const (F (t, 0))).fun_sub ((hasDerivAt_id u).mul_const (dS F (t, 0))))
    (by simp) (fun u hu => by simpa using hb t ht u hu) hs
  simpa [sq_abs] using h

/-- **Third-order strip bound:** `|F(t,s) − F(t,0) − s ∂_sF(t,0) − s²/2 ∂_s²F(t,0)| ≤ M |s|³`. -/
theorem strip_bound_three {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (3 : ℕ) F U) {a b δ : ℝ} (hK : Icc a b ×ˢ Icc (-δ) δ ⊆ U) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ,
      |F (t, s) - F (t, 0) - s * dS F (t, 0) - s ^ 2 / 2 * dS (dS F) (t, 0)| ≤ M * |s| ^ 3 := by
  have hF2 : ContDiffOn ℝ (2 : ℕ) (dS F) U := contDiffOn_dS hU hF
  obtain ⟨M, hM, hb⟩ := strip_bound_two hU hF2 hK
  refine ⟨M, hM, fun t ht s hs => ?_⟩
  have h := abs_le_mul_pow_succ_of_deriv
    (g := fun u => F (t, u) - F (t, 0) - u * dS F (t, 0) - u ^ 2 / 2 * dS (dS F) (t, 0))
    (g' := fun u => dS F (t, u) - dS F (t, 0) - u * dS (dS F) (t, 0)) (k := 2) hM
    (fun u hu => by
      have h1 := hasDerivAt_dS (diffAt_of_mem (by norm_num) hU hF (hK (strip_mem ht hu)))
      have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2 * dS (dS F) (t, 0))
          (u * dS (dS F) (t, 0)) u := by
        have := ((hasDerivAt_pow 2 u).div_const 2).mul_const (dS (dS F) (t, 0))
        convert this using 1; ring
      convert ((h1.sub_const (F (t, 0))).fun_sub
        ((hasDerivAt_id u).mul_const (dS F (t, 0)))).fun_sub h2 using 1 <;> simp)
    (by simp) (fun u hu => by simpa [sq_abs] using hb t ht u hu) hs
  simpa using h


/-! ## `mk2` calculus -/

lemma mk2_eq_lin' (x y : ℝ) : mk2 x y = x • e2 0 + y • e2 1 := by
  ext j; fin_cases j <;> simp [mk2, e2]

lemma eta_mk2 (q : R2) : mk2 (q 0) (q 1) = q := by
  ext j; fin_cases j <;> simp [mk2]

lemma hasDerivAt_mk2 {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun u => mk2 (f u) (g u)) (mk2 f' g') x := by
  have h := (hf.smul_const (e2 0)).fun_add (hg.smul_const (e2 1))
  simp only [← mk2_eq_lin'] at h
  exact h

lemma fderiv_mk2 {μ : R2 → ℝ} (q : R2) (x y : ℝ) :
    fderiv ℝ μ q (mk2 x y) = x * d2 0 μ q + y * d2 1 μ q := by
  rw [mk2_eq_lin', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl

lemma hasDerivAt_comp_mk2 {μ : R2 → ℝ} {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hμ : DifferentiableAt ℝ μ (mk2 (f x) (g x))) :
    HasDerivAt (fun u => μ (mk2 (f u) (g u)))
      (f' * d2 0 μ (mk2 (f x) (g x)) + g' * d2 1 μ (mk2 (f x) (g x))) x := by
  have h := hμ.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_mk2 hf hg)
  rw [fderiv_mk2] at h
  exact h

lemma contDiff_mk2 {n : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun u => mk2 (f u) (g u)) := by
  simp only [mk2_eq_lin']
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

lemma contDiff_d2 {n : ℕ} {f : R2 → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (k : Fin 2) :
    ContDiff ℝ n (d2 k f) := by
  have hd := hf.fderiv_right (m := n) (by push_cast; exact le_rfl)
  exact (ContinuousLinearMap.apply ℝ ℝ (e2 k)).contDiff.comp hd

lemma contDiff_deriv_succ {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (deriv f) := by
  have h : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
  exact h.deriv'

/-! ## The tube chart -/

section Chart

variable (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ)

/-- `⟨∇μ(γ(t)), n(θ(t))⟩` with `n(θ) = (−sin θ, cos θ)`. -/
noncomputable def tubeMn (t : ℝ) : ℝ := -d2 0 μ (γ t) * sin (θ t) + d2 1 μ (γ t) * cos (θ t)

/-- First component of the unit normal `ν = e^{−μ(γ)} n(θ)`. -/
noncomputable def tubeNu0 (t : ℝ) : ℝ := exp (-μ (γ t)) * -sin (θ t)
/-- Second component of the unit normal `ν = e^{−μ(γ)} n(θ)`. -/
noncomputable def tubeNu1 (t : ℝ) : ℝ := exp (-μ (γ t)) * cos (θ t)

/-- First component of `w = −Γ(ν, ν) = e^{−2μ(γ)} (∇μ(γ) − 2 ⟨∇μ(γ), n⟩ n)`. -/
noncomputable def tubeW0 (t : ℝ) : ℝ :=
  exp (-(2 * μ (γ t))) * (d2 0 μ (γ t) + 2 * tubeMn μ γ θ t * sin (θ t))
/-- Second component of `w = −Γ(ν, ν) = e^{−2μ(γ)} (∇μ(γ) − 2 ⟨∇μ(γ), n⟩ n)`. -/
noncomputable def tubeW1 (t : ℝ) : ℝ :=
  exp (-(2 * μ (γ t))) * (d2 1 μ (γ t) - 2 * tubeMn μ γ θ t * cos (θ t))

/-- First component of the tube chart `Φ(t, s) = γ(t) + s ν(t) + s² w(t) / 2`. -/
noncomputable def tubeX0 (p : ℝ × ℝ) : ℝ :=
  γ p.1 0 + p.2 * tubeNu0 μ γ θ p.1 + p.2 ^ 2 / 2 * tubeW0 μ γ θ p.1
/-- Second component of the tube chart `Φ(t, s) = γ(t) + s ν(t) + s² w(t) / 2`. -/
noncomputable def tubeX1 (p : ℝ × ℝ) : ℝ :=
  γ p.1 1 + p.2 * tubeNu1 μ γ θ p.1 + p.2 ^ 2 / 2 * tubeW1 μ γ θ p.1

/-- **The tube chart** `Φ(t, s) = γ(t) + s ν(t) + s² w(t) / 2`. -/
noncomputable def tubeChart (p : ℝ × ℝ) : R2 := mk2 (tubeX0 μ γ θ p) (tubeX1 μ γ θ p)

/-- `∂_t Φ`, first component. -/
noncomputable def tubeDt0 (p : ℝ × ℝ) : ℝ :=
  deriv (fun t => γ t 0) p.1 + p.2 * deriv (tubeNu0 μ γ θ) p.1 +
    p.2 ^ 2 / 2 * deriv (tubeW0 μ γ θ) p.1
/-- `∂_t Φ`, second component. -/
noncomputable def tubeDt1 (p : ℝ × ℝ) : ℝ :=
  deriv (fun t => γ t 1) p.1 + p.2 * deriv (tubeNu1 μ γ θ) p.1 +
    p.2 ^ 2 / 2 * deriv (tubeW1 μ γ θ) p.1
/-- `∂_s Φ`, first component. -/
noncomputable def tubeDs0 (p : ℝ × ℝ) : ℝ := tubeNu0 μ γ θ p.1 + p.2 * tubeW0 μ γ θ p.1
/-- `∂_s Φ`, second component. -/
noncomputable def tubeDs1 (p : ℝ × ℝ) : ℝ := tubeNu1 μ γ θ p.1 + p.2 * tubeW1 μ γ θ p.1

/-- The conformal factor `e^{2μ(Φ)}` along the chart. -/
noncomputable def tubeConf (p : ℝ × ℝ) : ℝ := exp (2 * μ (tubeChart μ γ θ p))

/-- Pulled-back metric `h_tt = e^{2μ(Φ)} |Φ_t|²`. -/
noncomputable def tubeH11 (p : ℝ × ℝ) : ℝ :=
  tubeConf μ γ θ p * (tubeDt0 μ γ θ p ^ 2 + tubeDt1 μ γ θ p ^ 2)
/-- Pulled-back metric `h_ts = e^{2μ(Φ)} ⟨Φ_t, Φ_s⟩`. -/
noncomputable def tubeH12 (p : ℝ × ℝ) : ℝ :=
  tubeConf μ γ θ p * (tubeDt0 μ γ θ p * tubeDs0 μ γ θ p + tubeDt1 μ γ θ p * tubeDs1 μ γ θ p)
/-- Pulled-back metric `h_ss = e^{2μ(Φ)} |Φ_s|²`. -/
noncomputable def tubeH22 (p : ℝ × ℝ) : ℝ :=
  tubeConf μ γ θ p * (tubeDs0 μ γ θ p ^ 2 + tubeDs1 μ γ θ p ^ 2)

/-- `det h`. -/
noncomputable def tubeDet (p : ℝ × ℝ) : ℝ :=
  tubeH11 μ γ θ p * tubeH22 μ γ θ p - tubeH12 μ γ θ p ^ 2

/-- Inverse metric `g^{tt} = h_ss / det h`. -/
noncomputable def tubeG11 (p : ℝ × ℝ) : ℝ := tubeH22 μ γ θ p / tubeDet μ γ θ p
/-- Inverse metric `g^{ts} = −h_ts / det h`. -/
noncomputable def tubeG12 (p : ℝ × ℝ) : ℝ := -tubeH12 μ γ θ p / tubeDet μ γ θ p
/-- Inverse metric `g^{ss} = h_tt / det h`. -/
noncomputable def tubeG22 (p : ℝ × ℝ) : ℝ := tubeH11 μ γ θ p / tubeDet μ γ θ p

/-- `(det h)^{1/2} g^{tt}`. -/
noncomputable def tubeF1 (p : ℝ × ℝ) : ℝ := sqrt (tubeDet μ γ θ p) * tubeG11 μ γ θ p
/-- `(det h)^{1/2} g^{ts}`. -/
noncomputable def tubeF2 (p : ℝ × ℝ) : ℝ := sqrt (tubeDet μ γ θ p) * tubeG12 μ γ θ p

/-- **Laplace–Beltrami of the coordinate `t` in chart form:**
`L^t = (det h)^{-1/2} (∂_t((det h)^{1/2} g^{tt}) + ∂_s((det h)^{1/2} g^{ts}))`. -/
noncomputable def tubeLt (p : ℝ × ℝ) : ℝ :=
  (dT (tubeF1 μ γ θ) p + dS (tubeF2 μ γ θ) p) / sqrt (tubeDet μ γ θ p)

/-- `(det h)^{1/2} g^{ss}`. -/
noncomputable def tubeF3 (p : ℝ × ℝ) : ℝ := sqrt (tubeDet μ γ θ p) * tubeG22 μ γ θ p

/-- **Laplace–Beltrami of the coordinate `s` in chart form:**
`L^s = (det h)^{-1/2} (∂_t((det h)^{1/2} g^{ts}) + ∂_s((det h)^{1/2} g^{ss}))`. -/
noncomputable def tubeLs (p : ℝ × ℝ) : ℝ :=
  (dT (tubeF2 μ γ θ) p + dS (tubeF3 μ γ θ) p) / sqrt (tubeDet μ γ θ p)

/-- Hypotheses on the base geodesic: `μ, γ, θ` are `C⁵` and `(γ, θ)` solves the unit-speed
isothermal geodesic equations of `e^{2μ} I₂` on every interval. -/
structure IsTubeGeodesic : Prop where
  contDiff_mu : ContDiff ℝ (5 : ℕ) μ
  contDiff_gamma : ContDiff ℝ (5 : ℕ) γ
  contDiff_theta : ContDiff ℝ (5 : ℕ) θ
  geo : ∀ a b, IsIsothermalGeodesic μ γ θ a b

end Chart


/-! ## First-order Fermi conditions on `s = 0` -/

section Fermi

variable {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}

lemma exp_two_mul_mul_exp_neg_sq (x : ℝ) : exp (2 * x) * exp (-x) ^ 2 = 1 := by
  rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero

lemma exp_neg_two_mul (x : ℝ) : exp (-(2 * x)) = exp (-x) ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

lemma hasDerivAt_quad (A B C s : ℝ) :
    HasDerivAt (fun u : ℝ => A + u * B + u ^ 2 / 2 * C) (B + s * C) s := by
  have h := (((hasDerivAt_id s).mul_const B).const_add A).fun_add
    (((hasDerivAt_pow 2 s).div_const 2).mul_const C)
  convert h using 1
  · simp
  · ring

lemma hasDerivAt_lin (A B s : ℝ) : HasDerivAt (fun u : ℝ => A + u * B) B s := by
  simpa using ((hasDerivAt_id s).mul_const B).const_add A

namespace IsTubeGeodesic

variable (h : IsTubeGeodesic μ γ θ)
include h

lemma ode (t : ℝ) :
    deriv (fun s => γ s 0) t = exp (-μ (γ t)) * cos (θ t) ∧
      deriv (fun s => γ s 1) t = exp (-μ (γ t)) * sin (θ t) ∧
      deriv θ t = exp (-μ (γ t)) * tubeMn μ γ θ t := by
  obtain ⟨_, _, hode⟩ := h.geo t t
  obtain ⟨h0, h1, h2⟩ := hode t ⟨le_rfl, le_rfl⟩
  exact ⟨h0, h1, h2⟩

lemma differentiable_mu : Differentiable ℝ μ :=
  h.contDiff_mu.differentiable (by norm_num)

lemma contDiff_coord (k : Fin 2) : ContDiff ℝ (5 : ℕ) (fun t => γ t k) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k : R2 →L[ℝ] ℝ).contDiff).comp h.contDiff_gamma

lemma hasDerivAt_coord0 (t : ℝ) :
    HasDerivAt (fun s => γ s 0) (exp (-μ (γ t)) * cos (θ t)) t := by
  rw [← (h.ode t).1]
  exact ((h.contDiff_coord 0).differentiable (by norm_num) t).hasDerivAt

lemma hasDerivAt_coord1 (t : ℝ) :
    HasDerivAt (fun s => γ s 1) (exp (-μ (γ t)) * sin (θ t)) t := by
  rw [← (h.ode t).2.1]
  exact ((h.contDiff_coord 1).differentiable (by norm_num) t).hasDerivAt

lemma hasDerivAt_theta (t : ℝ) :
    HasDerivAt θ (exp (-μ (γ t)) * tubeMn μ γ θ t) t := by
  rw [← (h.ode t).2.2]
  exact (h.contDiff_theta.differentiable (by norm_num) t).hasDerivAt

lemma hasDerivAt_mu_gamma (t : ℝ) :
    HasDerivAt (fun s => μ (γ s))
      (exp (-μ (γ t)) * (d2 0 μ (γ t) * cos (θ t) + d2 1 μ (γ t) * sin (θ t))) t := by
  have hc := hasDerivAt_comp_mk2 (h.hasDerivAt_coord0 t) (h.hasDerivAt_coord1 t)
    (h.differentiable_mu _)
  simp only [eta_mk2] at hc
  convert hc using 1; ring

lemma deriv_tubeNu0 (t : ℝ) :
    deriv (tubeNu0 μ γ θ) t = exp (-μ (γ t)) ^ 2 *
      ((d2 0 μ (γ t) * cos (θ t) + d2 1 μ (γ t) * sin (θ t)) * sin (θ t) -
        cos (θ t) * tubeMn μ γ θ t) := by
  have hd := ((h.hasDerivAt_mu_gamma t).fun_neg.exp).fun_mul (h.hasDerivAt_theta t).sin.fun_neg
  have hfun : tubeNu0 μ γ θ = fun s => exp (-μ (γ s)) * -sin (θ s) := rfl
  rw [hfun, hd.deriv]; ring

lemma deriv_tubeNu1 (t : ℝ) :
    deriv (tubeNu1 μ γ θ) t = -(exp (-μ (γ t)) ^ 2 *
      ((d2 0 μ (γ t) * cos (θ t) + d2 1 μ (γ t) * sin (θ t)) * cos (θ t) +
        sin (θ t) * tubeMn μ γ θ t)) := by
  have hd := ((h.hasDerivAt_mu_gamma t).fun_neg.exp).fun_mul (h.hasDerivAt_theta t).cos
  have hfun : tubeNu1 μ γ θ = fun s => exp (-μ (γ s)) * cos (θ s) := rfl
  rw [hfun, hd.deriv]; ring

end IsTubeGeodesic

@[simp] lemma tubeChart_zero (t : ℝ) : tubeChart μ γ θ (t, 0) = γ t := by
  simp [tubeChart, tubeX0, tubeX1, eta_mk2]

lemma tubeConf_zero (t : ℝ) : tubeConf μ γ θ (t, 0) = exp (2 * μ (γ t)) := by
  simp [tubeConf]

lemma tubeDs0_zero (t : ℝ) : tubeDs0 μ γ θ (t, 0) = exp (-μ (γ t)) * -sin (θ t) := by
  simp [tubeDs0, tubeNu0]

lemma tubeDs1_zero (t : ℝ) : tubeDs1 μ γ θ (t, 0) = exp (-μ (γ t)) * cos (θ t) := by
  simp [tubeDs1, tubeNu1]

namespace IsTubeGeodesic

variable (h : IsTubeGeodesic μ γ θ)
include h

lemma tubeDt0_zero (t : ℝ) : tubeDt0 μ γ θ (t, 0) = exp (-μ (γ t)) * cos (θ t) := by
  simp [tubeDt0, (h.ode t).1]

lemma tubeDt1_zero (t : ℝ) : tubeDt1 μ γ θ (t, 0) = exp (-μ (γ t)) * sin (θ t) := by
  simp [tubeDt1, (h.ode t).2.1]

/-- **Fermi condition** `h_tt(t, 0) = 1`. -/
theorem tubeH11_zero (t : ℝ) : tubeH11 μ γ θ (t, 0) = 1 := by
  rw [tubeH11, tubeConf_zero, h.tubeDt0_zero, h.tubeDt1_zero]
  have hE := exp_two_mul_mul_exp_neg_sq (μ (γ t))
  have hsc := sin_sq_add_cos_sq (θ t)
  linear_combination hE + exp (2 * μ (γ t)) * exp (-μ (γ t)) ^ 2 * hsc

/-- **Fermi condition** `h_ts(t, 0) = 0`. -/
theorem tubeH12_zero (t : ℝ) : tubeH12 μ γ θ (t, 0) = 0 := by
  rw [tubeH12, tubeConf_zero, h.tubeDt0_zero, h.tubeDt1_zero, tubeDs0_zero, tubeDs1_zero]
  ring

omit h in
/-- **Fermi condition** `h_ss(t, 0) = 1`. -/
theorem tubeH22_zero (t : ℝ) : tubeH22 μ γ θ (t, 0) = 1 := by
  rw [tubeH22, tubeConf_zero, tubeDs0_zero, tubeDs1_zero]
  have hE := exp_two_mul_mul_exp_neg_sq (μ (γ t))
  have hsc := sin_sq_add_cos_sq (θ t)
  linear_combination hE + exp (2 * μ (γ t)) * exp (-μ (γ t)) ^ 2 * hsc

theorem tubeDet_zero (t : ℝ) : tubeDet μ γ θ (t, 0) = 1 := by
  simp [tubeDet, h.tubeH11_zero, h.tubeH12_zero, tubeH22_zero]

theorem tubeG11_zero (t : ℝ) : tubeG11 μ γ θ (t, 0) = 1 := by
  simp [tubeG11, tubeH22_zero, h.tubeDet_zero]

theorem tubeG12_zero (t : ℝ) : tubeG12 μ γ θ (t, 0) = 0 := by
  simp [tubeG12, h.tubeH12_zero]

theorem tubeG22_zero (t : ℝ) : tubeG22 μ γ θ (t, 0) = 1 := by
  simp [tubeG22, h.tubeH11_zero, h.tubeDet_zero]

/-- `s ↦ e^{2μ(Φ(t, s))}` has derivative `2 e^{2μ(γ)} ⟨∇μ(γ), ν⟩` at `s = 0`. -/
lemma hasDerivAt_tubeConf_zero (t : ℝ) :
    HasDerivAt (fun s => tubeConf μ γ θ (t, s))
      (exp (2 * μ (γ t)) * (2 * (exp (-μ (γ t)) * -sin (θ t) * d2 0 μ (γ t) +
        exp (-μ (γ t)) * cos (θ t) * d2 1 μ (γ t)))) 0 := by
  have h0 := hasDerivAt_quad (γ t 0) (tubeNu0 μ γ θ t) (tubeW0 μ γ θ t) 0
  have h1 := hasDerivAt_quad (γ t 1) (tubeNu1 μ γ θ t) (tubeW1 μ γ θ t) 0
  have hc := hasDerivAt_comp_mk2 h0 h1 (h.differentiable_mu _)
  have he := (hc.const_mul 2).exp
  have hpt : mk2 (γ t 0 + 0 * tubeNu0 μ γ θ t + 0 ^ 2 / 2 * tubeW0 μ γ θ t)
      (γ t 1 + 0 * tubeNu1 μ γ θ t + 0 ^ 2 / 2 * tubeW1 μ γ θ t) = γ t := by
    simp [eta_mk2]
  rw [hpt] at he
  exact he.congr_deriv (by simp [tubeNu0, tubeNu1])

/-- **Fermi condition** `∂_s h_tt(t, 0) = 0` (as a derivative of `s ↦ h_tt(t, s)`). -/
theorem hasDerivAt_tubeH11_zero (t : ℝ) :
    HasDerivAt (fun s => tubeH11 μ γ θ (t, s)) 0 0 := by
  have hd0 := hasDerivAt_quad (deriv (fun t => γ t 0) t) (deriv (tubeNu0 μ γ θ) t)
    (deriv (tubeW0 μ γ θ) t) 0
  have hd1 := hasDerivAt_quad (deriv (fun t => γ t 1) t) (deriv (tubeNu1 μ γ θ) t)
    (deriv (tubeW1 μ γ θ) t) 0
  have hm := (h.hasDerivAt_tubeConf_zero t).fun_mul ((hd0.fun_pow 2).fun_add (hd1.fun_pow 2))
  have hfun : (fun s => tubeH11 μ γ θ (t, s)) = fun s => tubeConf μ γ θ (t, s) *
      ((deriv (fun t => γ t 0) t + s * deriv (tubeNu0 μ γ θ) t +
          s ^ 2 / 2 * deriv (tubeW0 μ γ θ) t) ^ 2 +
        (deriv (fun t => γ t 1) t + s * deriv (tubeNu1 μ γ θ) t +
          s ^ 2 / 2 * deriv (tubeW1 μ γ θ) t) ^ 2) := rfl
  rw [hfun]
  convert hm using 1
  rw [tubeConf_zero, h.deriv_tubeNu0, h.deriv_tubeNu1, (h.ode t).1, (h.ode t).2.1]
  simp only [tubeMn]
  have hsc := sin_sq_add_cos_sq (θ t)
  ring

/-- **Fermi condition** `∂_s h_ts(t, 0) = 0`. -/
theorem hasDerivAt_tubeH12_zero (t : ℝ) :
    HasDerivAt (fun s => tubeH12 μ γ θ (t, s)) 0 0 := by
  have hd0 := hasDerivAt_quad (deriv (fun t => γ t 0) t) (deriv (tubeNu0 μ γ θ) t)
    (deriv (tubeW0 μ γ θ) t) 0
  have hd1 := hasDerivAt_quad (deriv (fun t => γ t 1) t) (deriv (tubeNu1 μ γ θ) t)
    (deriv (tubeW1 μ γ θ) t) 0
  have hs0 := hasDerivAt_lin (tubeNu0 μ γ θ t) (tubeW0 μ γ θ t) 0
  have hs1 := hasDerivAt_lin (tubeNu1 μ γ θ t) (tubeW1 μ γ θ t) 0
  have hm := (h.hasDerivAt_tubeConf_zero t).fun_mul ((hd0.fun_mul hs0).fun_add (hd1.fun_mul hs1))
  have hfun : (fun s => tubeH12 μ γ θ (t, s)) = fun s => tubeConf μ γ θ (t, s) *
      ((deriv (fun t => γ t 0) t + s * deriv (tubeNu0 μ γ θ) t +
          s ^ 2 / 2 * deriv (tubeW0 μ γ θ) t) * (tubeNu0 μ γ θ t + s * tubeW0 μ γ θ t) +
        (deriv (fun t => γ t 1) t + s * deriv (tubeNu1 μ γ θ) t +
          s ^ 2 / 2 * deriv (tubeW1 μ γ θ) t) * (tubeNu1 μ γ θ t + s * tubeW1 μ γ θ t)) := rfl
  rw [hfun]
  convert hm using 1
  rw [tubeConf_zero, h.deriv_tubeNu0, h.deriv_tubeNu1, (h.ode t).1, (h.ode t).2.1]
  simp only [tubeMn, tubeNu0, tubeNu1, tubeW0, tubeW1, exp_neg_two_mul]
  have hsc := sin_sq_add_cos_sq (θ t)
  linear_combination (exp (2 * μ (γ t)) * exp (-μ (γ t)) ^ 3 *
    (d2 0 μ (γ t) * cos (θ t) + d2 1 μ (γ t) * sin (θ t))) * hsc

/-- **Fermi condition** `∂_s h_ss(t, 0) = 0`. -/
theorem hasDerivAt_tubeH22_zero (t : ℝ) :
    HasDerivAt (fun s => tubeH22 μ γ θ (t, s)) 0 0 := by
  have hs0 := hasDerivAt_lin (tubeNu0 μ γ θ t) (tubeW0 μ γ θ t) 0
  have hs1 := hasDerivAt_lin (tubeNu1 μ γ θ t) (tubeW1 μ γ θ t) 0
  have hm := (h.hasDerivAt_tubeConf_zero t).fun_mul ((hs0.fun_pow 2).fun_add (hs1.fun_pow 2))
  have hfun : (fun s => tubeH22 μ γ θ (t, s)) = fun s => tubeConf μ γ θ (t, s) *
      ((tubeNu0 μ γ θ t + s * tubeW0 μ γ θ t) ^ 2 +
        (tubeNu1 μ γ θ t + s * tubeW1 μ γ θ t) ^ 2) := rfl
  rw [hfun]
  convert hm using 1
  rw [tubeConf_zero]
  simp only [tubeMn, tubeNu0, tubeNu1, tubeW0, tubeW1, exp_neg_two_mul]
  have hsc := sin_sq_add_cos_sq (θ t)
  linear_combination (2 * exp (2 * μ (γ t)) * exp (-μ (γ t)) ^ 3 *
    (-d2 0 μ (γ t) * sin (θ t) + d2 1 μ (γ t) * cos (θ t))) * hsc

end IsTubeGeodesic

end Fermi


/-! ## Bridge: the Jacobian of a chart inverse gives the inverse metric -/

/-- **Inverse metric from a left inverse of `DΦ`:** if the rows `(b₀₀, b₀₁)`, `(b₁₀, b₁₁)` of a
`2 × 2` matrix `B` satisfy `B · DΦ(p) = 1` (as `∇Θ_t, ∇Θ_s` at `Φ(p)` do for a chart inverse `Θ`),
then `e^{−2μ(Φ(p))} B Bᵀ` is the inverse metric `(g^{tt}, g^{ts}, g^{ss})(p)`. -/
theorem tubeInvMetric_of_leftInverse (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ) (p : ℝ × ℝ)
    {b₀₀ b₀₁ b₁₀ b₁₁ : ℝ}
    (h₀₀ : b₀₀ * tubeDt0 μ γ θ p + b₀₁ * tubeDt1 μ γ θ p = 1)
    (h₀₁ : b₀₀ * tubeDs0 μ γ θ p + b₀₁ * tubeDs1 μ γ θ p = 0)
    (h₁₀ : b₁₀ * tubeDt0 μ γ θ p + b₁₁ * tubeDt1 μ γ θ p = 0)
    (h₁₁ : b₁₀ * tubeDs0 μ γ θ p + b₁₁ * tubeDs1 μ γ θ p = 1) :
    exp (-(2 * μ (tubeChart μ γ θ p))) * (b₀₀ ^ 2 + b₀₁ ^ 2) = tubeG11 μ γ θ p ∧
      exp (-(2 * μ (tubeChart μ γ θ p))) * (b₀₀ * b₁₀ + b₀₁ * b₁₁) = tubeG12 μ γ θ p ∧
      exp (-(2 * μ (tubeChart μ γ θ p))) * (b₁₀ ^ 2 + b₁₁ ^ 2) = tubeG22 μ γ θ p := by
  set a₀ := tubeDt0 μ γ θ p
  set a₁ := tubeDt1 μ γ θ p
  set c₀ := tubeDs0 μ γ θ p
  set c₁ := tubeDs1 μ γ θ p
  set d := a₀ * c₁ - a₁ * c₀ with hd_def
  have e00 : b₀₀ * d = c₁ := by linear_combination c₁ * h₀₀ - a₁ * h₀₁
  have e01 : b₀₁ * d = -c₀ := by linear_combination a₀ * h₀₁ - c₀ * h₀₀
  have e10 : b₁₀ * d = -a₁ := by linear_combination c₁ * h₁₀ - a₁ * h₁₁
  have e11 : b₁₁ * d = a₀ := by linear_combination a₀ * h₁₁ - c₀ * h₁₀
  have hd : d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e00 e01
    have hc0 : c₀ = 0 := by linarith
    rw [← e00, hc0] at h₁₁
    simp at h₁₁
  have hE : 0 < exp (2 * μ (tubeChart μ γ θ p)) := exp_pos _
  have hEn : exp (-(2 * μ (tubeChart μ γ θ p))) = (exp (2 * μ (tubeChart μ γ θ p)))⁻¹ :=
    Real.exp_neg _
  have hb00 : b₀₀ = c₁ / d := by rw [eq_div_iff hd]; exact e00
  have hb01 : b₀₁ = -c₀ / d := by rw [eq_div_iff hd]; exact e01
  have hb10 : b₁₀ = -a₁ / d := by rw [eq_div_iff hd]; exact e10
  have hb11 : b₁₁ = a₀ / d := by rw [eq_div_iff hd]; exact e11
  have hdet : tubeDet μ γ θ p = exp (2 * μ (tubeChart μ γ θ p)) ^ 2 * d ^ 2 := by
    simp only [tubeDet, tubeH11, tubeH12, tubeH22, tubeConf]
    rw [hd_def]; ring
  have hdet0 : tubeDet μ γ θ p ≠ 0 := by rw [hdet]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [tubeG11, hdet, hEn, hb00, hb01]
    simp only [tubeH22, tubeConf]
    field_simp
    ring
  · rw [tubeG12, hdet, hEn, hb00, hb01, hb10, hb11]
    simp only [tubeH12, tubeConf]
    field_simp
    ring
  · rw [tubeG22, hdet, hEn, hb10, hb11]
    simp only [tubeH11, tubeConf]
    field_simp
    ring

/-! ## Regularity -/

section Regularity

variable {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}

private lemma cdle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {m n : ℕ} (hmn : m ≤ n) (hf : ContDiff ℝ n f) :
    ContDiff ℝ m f := hf.of_le (by exact_mod_cast hmn)

namespace IsTubeGeodesic

variable (h : IsTubeGeodesic μ γ θ)
include h

lemma contDiff_m (k : Fin 2) : ContDiff ℝ (4 : ℕ) (fun t => d2 k μ (γ t)) :=
  (contDiff_d2 (n := 4) h.contDiff_mu k).comp (cdle (by norm_num) h.contDiff_gamma)

lemma contDiff_muγ : ContDiff ℝ (5 : ℕ) (fun t => μ (γ t)) :=
  h.contDiff_mu.comp h.contDiff_gamma

lemma contDiff_tubeMn : ContDiff ℝ (4 : ℕ) (tubeMn μ γ θ) := by
  have hθ4 : ContDiff ℝ (4 : ℕ) θ := cdle (by norm_num) h.contDiff_theta
  exact ((h.contDiff_m 0).neg.mul hθ4.sin).add ((h.contDiff_m 1).mul hθ4.cos)

lemma contDiff_tubeNu0 : ContDiff ℝ (5 : ℕ) (tubeNu0 μ γ θ) :=
  h.contDiff_muγ.neg.exp.mul h.contDiff_theta.sin.neg

lemma contDiff_tubeNu1 : ContDiff ℝ (5 : ℕ) (tubeNu1 μ γ θ) :=
  h.contDiff_muγ.neg.exp.mul h.contDiff_theta.cos

lemma contDiff_tubeW0 : ContDiff ℝ (4 : ℕ) (tubeW0 μ γ θ) := by
  have hθ4 : ContDiff ℝ (4 : ℕ) θ := cdle (by norm_num) h.contDiff_theta
  have hμ4 : ContDiff ℝ (4 : ℕ) (fun t => μ (γ t)) := cdle (by norm_num) h.contDiff_muγ
  exact (contDiff_const.mul hμ4).neg.exp.mul
    ((h.contDiff_m 0).add ((contDiff_const.mul h.contDiff_tubeMn).mul hθ4.sin))

lemma contDiff_tubeW1 : ContDiff ℝ (4 : ℕ) (tubeW1 μ γ θ) := by
  have hθ4 : ContDiff ℝ (4 : ℕ) θ := cdle (by norm_num) h.contDiff_theta
  have hμ4 : ContDiff ℝ (4 : ℕ) (fun t => μ (γ t)) := cdle (by norm_num) h.contDiff_muγ
  exact (contDiff_const.mul hμ4).neg.exp.mul
    ((h.contDiff_m 1).sub ((contDiff_const.mul h.contDiff_tubeMn).mul hθ4.cos))

omit h in
private lemma c3 {f : ℝ → ℝ} {n : ℕ} (hn : 3 ≤ n) (hf : ContDiff ℝ n f) :
    ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ => f p.1) :=
  (cdle hn hf).comp contDiff_fst

lemma contDiff_tubeDt0 : ContDiff ℝ (3 : ℕ) (tubeDt0 μ γ θ) := by
  have a := c3 le_rfl (contDiff_deriv_succ (n := 3) (cdle (by norm_num) (h.contDiff_coord 0)))
  have b := c3 le_rfl (contDiff_deriv_succ (n := 3) (cdle (by norm_num) h.contDiff_tubeNu0))
  have c := c3 le_rfl (contDiff_deriv_succ (n := 3) h.contDiff_tubeW0)
  exact (a.add (contDiff_snd.mul b)).add (((contDiff_snd.pow 2).div_const 2).mul c)

lemma contDiff_tubeDt1 : ContDiff ℝ (3 : ℕ) (tubeDt1 μ γ θ) := by
  have a := c3 le_rfl (contDiff_deriv_succ (n := 3) (cdle (by norm_num) (h.contDiff_coord 1)))
  have b := c3 le_rfl (contDiff_deriv_succ (n := 3) (cdle (by norm_num) h.contDiff_tubeNu1))
  have c := c3 le_rfl (contDiff_deriv_succ (n := 3) h.contDiff_tubeW1)
  exact (a.add (contDiff_snd.mul b)).add (((contDiff_snd.pow 2).div_const 2).mul c)

lemma contDiff_tubeDs0 : ContDiff ℝ (3 : ℕ) (tubeDs0 μ γ θ) :=
  (c3 (by norm_num) h.contDiff_tubeNu0).add (contDiff_snd.mul (c3 (by norm_num) h.contDiff_tubeW0))

lemma contDiff_tubeDs1 : ContDiff ℝ (3 : ℕ) (tubeDs1 μ γ θ) :=
  (c3 (by norm_num) h.contDiff_tubeNu1).add (contDiff_snd.mul (c3 (by norm_num) h.contDiff_tubeW1))

lemma contDiff_tubeChart : ContDiff ℝ (3 : ℕ) (tubeChart μ γ θ) := by
  have x0 : ContDiff ℝ (3 : ℕ) (tubeX0 μ γ θ) :=
    ((c3 (by norm_num) (h.contDiff_coord 0)).add
      (contDiff_snd.mul (c3 (by norm_num) h.contDiff_tubeNu0))).add
      (((contDiff_snd.pow 2).div_const 2).mul (c3 (by norm_num) h.contDiff_tubeW0))
  have x1 : ContDiff ℝ (3 : ℕ) (tubeX1 μ γ θ) :=
    ((c3 (by norm_num) (h.contDiff_coord 1)).add
      (contDiff_snd.mul (c3 (by norm_num) h.contDiff_tubeNu1))).add
      (((contDiff_snd.pow 2).div_const 2).mul (c3 (by norm_num) h.contDiff_tubeW1))
  exact contDiff_mk2 x0 x1

lemma contDiff_tubeConf : ContDiff ℝ (3 : ℕ) (tubeConf μ γ θ) :=
  (contDiff_const.mul ((cdle (by norm_num) h.contDiff_mu).comp h.contDiff_tubeChart)).exp

lemma contDiff_tubeH11 : ContDiff ℝ (3 : ℕ) (tubeH11 μ γ θ) :=
  h.contDiff_tubeConf.mul ((h.contDiff_tubeDt0.pow 2).add (h.contDiff_tubeDt1.pow 2))

lemma contDiff_tubeH12 : ContDiff ℝ (3 : ℕ) (tubeH12 μ γ θ) :=
  h.contDiff_tubeConf.mul ((h.contDiff_tubeDt0.mul h.contDiff_tubeDs0).add
    (h.contDiff_tubeDt1.mul h.contDiff_tubeDs1))

lemma contDiff_tubeH22 : ContDiff ℝ (3 : ℕ) (tubeH22 μ γ θ) :=
  h.contDiff_tubeConf.mul ((h.contDiff_tubeDs0.pow 2).add (h.contDiff_tubeDs1.pow 2))

lemma contDiff_tubeDet : ContDiff ℝ (3 : ℕ) (tubeDet μ γ θ) :=
  (h.contDiff_tubeH11.mul h.contDiff_tubeH22).sub (h.contDiff_tubeH12.pow 2)

end IsTubeGeodesic

/-- The open set `{det h > 1/2}` on which the inverse metric is smooth. -/
def tubeGood (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 1 / 2 < tubeDet μ γ θ p}

namespace IsTubeGeodesic

variable (h : IsTubeGeodesic μ γ θ)
include h

lemma isOpen_tubeGood : IsOpen (tubeGood μ γ θ) :=
  isOpen_lt continuous_const (h.contDiff_tubeDet.continuous)

lemma zero_mem_tubeGood (t : ℝ) : ((t, 0) : ℝ × ℝ) ∈ tubeGood μ γ θ := by
  change 1 / 2 < tubeDet μ γ θ (t, 0)
  rw [h.tubeDet_zero]; norm_num

omit h in
private lemma det_ne {p : ℝ × ℝ} (hp : p ∈ tubeGood μ γ θ) : tubeDet μ γ θ p ≠ 0 := by
  have : 1 / 2 < tubeDet μ γ θ p := hp
  exact ne_of_gt (by linarith)

lemma contDiffOn_tubeG11 : ContDiffOn ℝ (3 : ℕ) (tubeG11 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiff_tubeH22.contDiffOn.div h.contDiff_tubeDet.contDiffOn fun _ hp => det_ne hp

lemma contDiffOn_tubeG12 : ContDiffOn ℝ (3 : ℕ) (tubeG12 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiff_tubeH12.neg.contDiffOn.div h.contDiff_tubeDet.contDiffOn fun _ hp => det_ne hp

lemma contDiffOn_tubeG22 : ContDiffOn ℝ (3 : ℕ) (tubeG22 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiff_tubeH11.contDiffOn.div h.contDiff_tubeDet.contDiffOn fun _ hp => det_ne hp

lemma contDiffOn_sqrtDet :
    ContDiffOn ℝ (3 : ℕ) (fun p => sqrt (tubeDet μ γ θ p)) (tubeGood μ γ θ) :=
  h.contDiff_tubeDet.contDiffOn.sqrt fun _ hp => det_ne hp

lemma contDiffOn_tubeF1 : ContDiffOn ℝ (3 : ℕ) (tubeF1 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiffOn_sqrtDet.mul h.contDiffOn_tubeG11

lemma contDiffOn_tubeF2 : ContDiffOn ℝ (3 : ℕ) (tubeF2 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiffOn_sqrtDet.mul h.contDiffOn_tubeG12

lemma contDiffOn_tubeF3 : ContDiffOn ℝ (3 : ℕ) (tubeF3 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiffOn_sqrtDet.mul h.contDiffOn_tubeG22

lemma continuousOn_tubeLs : ContinuousOn (tubeLs μ γ θ) (tubeGood μ γ θ) := by
  have h1 := (contDiffOn_dT (n := 2) h.isOpen_tubeGood h.contDiffOn_tubeF2).continuousOn
  have h2 := (contDiffOn_dS (n := 2) h.isOpen_tubeGood h.contDiffOn_tubeF3).continuousOn
  refine (h1.add h2).div h.contDiffOn_sqrtDet.continuousOn fun p hp => ?_
  have : 1 / 2 < tubeDet μ γ θ p := hp
  exact (Real.sqrt_pos.mpr (by linarith)).ne'

lemma contDiffOn_tubeLt : ContDiffOn ℝ (1 : ℕ) (tubeLt μ γ θ) (tubeGood μ γ θ) := by
  have h1 : ContDiffOn ℝ (1 : ℕ) (dT (tubeF1 μ γ θ)) (tubeGood μ γ θ) :=
    (contDiffOn_dT (n := 2) h.isOpen_tubeGood h.contDiffOn_tubeF1).of_le (by norm_num)
  have h2 : ContDiffOn ℝ (1 : ℕ) (dS (tubeF2 μ γ θ)) (tubeGood μ γ θ) :=
    (contDiffOn_dS (n := 2) h.isOpen_tubeGood h.contDiffOn_tubeF2).of_le (by norm_num)
  have h3 : ContDiffOn ℝ (1 : ℕ) (fun p => sqrt (tubeDet μ γ θ p)) (tubeGood μ γ θ) :=
    h.contDiffOn_sqrtDet.of_le (by norm_num)
  refine (h1.add h2).div h3 fun p hp => ?_
  have : 1 / 2 < tubeDet μ γ θ p := hp
  exact (Real.sqrt_pos.mpr (by linarith)).ne'

end IsTubeGeodesic

end Regularity


/-! ## Fermi data of the inverse metric and the strip bounds -/

section Strip

variable {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}

namespace IsTubeGeodesic

variable (h : IsTubeGeodesic μ γ θ)
include h

lemma hasDerivAt_tubeDet_zero (t : ℝ) :
    HasDerivAt (fun s => tubeDet μ γ θ (t, s)) 0 0 := by
  have hm := ((h.hasDerivAt_tubeH11_zero t).fun_mul (h.hasDerivAt_tubeH22_zero t)).fun_sub
    ((h.hasDerivAt_tubeH12_zero t).fun_pow 2)
  exact hm.congr_deriv (by simp)

lemma hasDerivAt_tubeG11_zero (t : ℝ) :
    HasDerivAt (fun s => tubeG11 μ γ θ (t, s)) 0 0 := by
  have hm := (h.hasDerivAt_tubeH22_zero t).fun_div (h.hasDerivAt_tubeDet_zero t)
    (by rw [h.tubeDet_zero]; norm_num)
  exact hm.congr_deriv (by simp)

lemma hasDerivAt_tubeG12_zero (t : ℝ) :
    HasDerivAt (fun s => tubeG12 μ γ θ (t, s)) 0 0 := by
  have hm := (h.hasDerivAt_tubeH12_zero t).fun_neg.fun_div (h.hasDerivAt_tubeDet_zero t)
    (by rw [h.tubeDet_zero]; norm_num)
  exact hm.congr_deriv (by simp)

omit h in
private lemma dS_eq_of_hasDerivAt {F : ℝ × ℝ → ℝ} {t c : ℝ}
    (hF : DifferentiableAt ℝ F (t, 0)) (hd : HasDerivAt (fun s => F (t, s)) c 0) :
    dS F (t, 0) = c :=
  (hasDerivAt_dS hF).unique hd

private lemma diffAt_good {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ (1 : ℕ) F (tubeGood μ γ θ))
    {p : ℝ × ℝ} (hp : p ∈ tubeGood μ γ θ) : DifferentiableAt ℝ F p :=
  (hF.differentiableOn (by norm_num)).differentiableAt (h.isOpen_tubeGood.mem_nhds hp)

/-- **Fermi condition for the inverse metric:** `∂_s g^{tt}(t, 0) = 0`. -/
theorem dS_tubeG11_zero (t : ℝ) : dS (tubeG11 μ γ θ) (t, 0) = 0 :=
  dS_eq_of_hasDerivAt (h.diffAt_good (h.contDiffOn_tubeG11.of_le (by norm_num))
    (h.zero_mem_tubeGood t)) (h.hasDerivAt_tubeG11_zero t)

/-- **Fermi condition for the inverse metric:** `∂_s g^{ts}(t, 0) = 0`. -/
theorem dS_tubeG12_zero (t : ℝ) : dS (tubeG12 μ γ θ) (t, 0) = 0 :=
  dS_eq_of_hasDerivAt (h.diffAt_good (h.contDiffOn_tubeG12.of_le (by norm_num))
    (h.zero_mem_tubeGood t)) (h.hasDerivAt_tubeG12_zero t)

/-- **`L^t` vanishes on the base geodesic:** `L^t(t, 0) = 0`. -/
theorem tubeLt_zero (t : ℝ) : tubeLt μ γ θ (t, 0) = 0 := by
  have hgood := h.zero_mem_tubeGood t
  -- `∂_t((det h)^{1/2} g^{tt})(t, 0) = 0`, since this function is `1` on `s = 0`.
  have hF1 : dT (tubeF1 μ γ θ) (t, 0) = 0 := by
    have hd := hasDerivAt_dT (s := 0)
      (h.diffAt_good (h.contDiffOn_tubeF1.of_le (by norm_num)) hgood)
    have hconst : (fun u => tubeF1 μ γ θ (u, 0)) = fun _ => (1 : ℝ) := by
      funext u; simp [tubeF1, h.tubeDet_zero, h.tubeG11_zero]
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const t 1)
  -- `∂_s((det h)^{1/2} g^{ts})(t, 0) = 0` by the product rule.
  have hF2 : dS (tubeF2 μ γ θ) (t, 0) = 0 := by
    have hsq := (h.hasDerivAt_tubeDet_zero t).sqrt (by rw [h.tubeDet_zero]; norm_num)
    have hm := hsq.fun_mul (h.hasDerivAt_tubeG12_zero t)
    refine dS_eq_of_hasDerivAt (h.diffAt_good (h.contDiffOn_tubeF2.of_le (by norm_num)) hgood) ?_
    exact hm.congr_deriv (by simp [h.tubeG12_zero, h.tubeDet_zero])
  rw [tubeLt, hF1, hF2]; simp

end IsTubeGeodesic

private lemma strip_subset_of_cthickening {U : Set (ℝ × ℝ)} {a b δ : ℝ}
    (hU : cthickening δ (Icc a b ×ˢ ({0} : Set ℝ)) ⊆ U) : Icc a b ×ˢ Icc (-δ) δ ⊆ U := by
  rintro ⟨t, s⟩ ⟨ht, hs⟩
  apply hU
  refine Metric.mem_cthickening_of_dist_le (t, s) (t, 0) _ _ ⟨ht, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
  exact max_le (by linarith [hs.1, hs.2]) (abs_le.mpr hs)

/-- **Strip bounds for the tube chart (DKSU rung 3b-2c):** on every `[a, b]` there are `δ > 0`,
`C ≥ 0` and a `C¹` real `β` such that for `t ∈ [a, b]`, `|s| ≤ δ`:
`det h > 1/2`, `|g^{tt} − 1 − β s²| ≤ C|s|³`, `|g^{ts}| ≤ C s²`, `|g^{ss} − 1| ≤ C|s|`,
`|L^t| ≤ C|s|` and `|L^s| ≤ C`. Here `β(t) = ½ ∂_s² g^{tt}(t, 0)`. -/
theorem tube_fermi_strip_bounds (h : IsTubeGeodesic μ γ θ) (a b : ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∃ β : ℝ → ℝ, ContDiff ℝ 1 β ∧
      ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ,
        1 / 2 < tubeDet μ γ θ (t, s) ∧
        |tubeG11 μ γ θ (t, s) - 1 - β t * s ^ 2| ≤ C * |s| ^ 3 ∧
        |tubeG12 μ γ θ (t, s)| ≤ C * s ^ 2 ∧
        |tubeG22 μ γ θ (t, s) - 1| ≤ C * |s| ∧
        |tubeLt μ γ θ (t, s)| ≤ C * |s| ∧
        |tubeLs μ γ θ (t, s)| ≤ C := by
  have hU := h.isOpen_tubeGood
  have hK0 : Icc a b ×ˢ ({0} : Set ℝ) ⊆ tubeGood μ γ θ := by
    rintro ⟨t, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := hs
    subst hs0; exact h.zero_mem_tubeGood t
  obtain ⟨δ, hδ, hth⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hU hK0
  have hK := strip_subset_of_cthickening hth
  obtain ⟨M1, hM1, b1⟩ := strip_bound_three hU h.contDiffOn_tubeG11 hK
  obtain ⟨M2, hM2, b2⟩ := strip_bound_two hU (h.contDiffOn_tubeG12.of_le (by norm_num)) hK
  obtain ⟨M3, hM3, b3⟩ := strip_bound_one hU (h.contDiffOn_tubeG22.of_le (by norm_num)) hK
  obtain ⟨M4, hM4, b4⟩ := strip_bound_one hU h.contDiffOn_tubeLt hK
  obtain ⟨M5, hM5, b5⟩ := exists_strip_bound h.continuousOn_tubeLs hK
  set C := max (max (max M1 M2) (max M3 M4)) M5 with hC
  have hC1 : M1 ≤ C := by simp [hC]
  have hC2 : M2 ≤ C := by simp [hC]
  have hC3 : M3 ≤ C := by simp [hC]
  have hC4 : M4 ≤ C := by simp [hC]
  have hC5 : M5 ≤ C := by simp [hC]
  have hq : ContDiffOn ℝ 1 (dS (dS (tubeG11 μ γ θ))) (tubeGood μ γ θ) :=
    contDiffOn_dS (n := 1) hU (contDiffOn_dS (n := 2) hU h.contDiffOn_tubeG11)
  refine ⟨δ, hδ, C, le_trans hM5 hC5, fun t => dS (dS (tubeG11 μ γ θ)) (t, 0) / 2, ?_,
    fun t ht s hs => ⟨hK ⟨ht, hs⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (hq.comp_contDiff (contDiff_id.prodMk contDiff_const)
      fun t => h.zero_mem_tubeGood t).div_const 2
  · have := b1 t ht s hs
    rw [h.tubeG11_zero, h.dS_tubeG11_zero] at this
    calc |tubeG11 μ γ θ (t, s) - 1 - dS (dS (tubeG11 μ γ θ)) (t, 0) / 2 * s ^ 2|
        = |tubeG11 μ γ θ (t, s) - 1 - s * 0 - s ^ 2 / 2 * dS (dS (tubeG11 μ γ θ)) (t, 0)| := by
          congr 1; ring
      _ ≤ M1 * |s| ^ 3 := this
      _ ≤ C * |s| ^ 3 := mul_le_mul_of_nonneg_right hC1 (by positivity)
  · have := b2 t ht s hs
    rw [h.tubeG12_zero, h.dS_tubeG12_zero] at this
    simp only [sub_zero, mul_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hC2 (by positivity))
  · have := b3 t ht s hs
    rw [h.tubeG22_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hC3 (abs_nonneg s))
  · have := b4 t ht s hs
    rw [h.tubeLt_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hC4 (abs_nonneg s))
  · exact (b5 t ht s hs).trans hC5

end Strip


/-! ## Trajectories of the geodesic flow -/

/-- **Flow trajectories qualify:** if the geodesic vector field of `μ` has bounded derivatives up
to order `5` and `μ` is `C⁵`, every trajectory of `geodesicFlow2D` is an `IsTubeGeodesic`. -/
theorem geodesicFlow2D_isTubeGeodesic {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW : IsBoundedContDiff 5 (geodesicVecField μ)) (hμ : ContDiff ℝ (5 : ℕ) μ) (p : R3) :
    IsTubeGeodesic μ (fun t => xy2 (geodesicFlow2D hM hK t p))
      (fun t => (geodesicFlow2D hM hK t p) 2) := by
  have hflow : ContDiff ℝ (5 : ℕ) (fun t => geodesicFlow2D hM hK t p) :=
    (odeGlobalFlow_contDiff 5 (by norm_num) hW hM hK).comp (contDiff_const.prodMk contDiff_id)
  exact ⟨hμ, (contDiff_xy2.of_le le_top).comp hflow,
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp hflow),
    geodesicFlow2D_isIsothermalGeodesic hM hK p⟩

end MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
