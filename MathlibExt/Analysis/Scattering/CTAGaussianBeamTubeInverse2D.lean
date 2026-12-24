/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
public import MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D

/-!
# Inverting the tube chart along a curved geodesic (DKSU rung 3b-3a)

Let `Φ = tubeChart μ γ θ`, `Φ(t, s) = γ(t) + s ν(t) + s² w(t) / 2`, be the tube chart of
`CTAGaussianBeamTube2D` along a unit-speed isothermal geodesic `(γ, θ)` of `e^{2μ} I₂`. This file
inverts `Φ` on a thin strip and expresses, at `y = Φ(t, s)`, the five chart quantities of
`CTAGaussianBeamChain3D` for the inverse chart `Θ` through explicit functions of `(t, s)`.

* `exists_injOn_thickening`: a continuous map that is injective on a compact set `K` and locally
  injective at every point of `K` is injective on a thickening of `K`.
* `fderiv_tubeChart_apply`: `DΦ(t, s)(u, v) = u Φ_t + v Φ_s`, with the explicit columns.
* `exists_tubeInverseChart` (**main result**): if `γ` is injective on `[a, b]`, there are `δ > 0`,
  an open `U ⊇ [a, b] × [-δ, δ]`, the open set `V = Φ '' U` and `Θ : R2 → ℝ × ℝ`, `C³` on `V`, with
  `Θ ∘ Φ = id` on `U` and `Φ ∘ Θ = id` on `V`, and constants `C, C₂ ≥ 0` and a `C¹` `β` such
  that at `y = Φ(t, s)`, `t ∈ [a, b]`, `|s| ≤ δ`:
  `|g¹¹ − 1 − β(t) s²| ≤ C|s|³`, `|g¹²| ≤ C s²`, `|g²² − 1| ≤ C|s|`, `|L¹| ≤ C|s|`, `|L²| ≤ C₂`,
  where `gⁱˡ = chartInvMetric μ Θ y` and `Lⁱ = chartLap μ Θ y`.

The route for the first-order coefficients avoids second derivatives of `Θ`: on `V`,
`∇Θ(z) = DΦ(Θ z)⁻¹` is an explicit function of `Θ z` (`tubeInv00`, …), so `∂ₖ∂ₖΘ` is a first
derivative of an explicit function composed with `Θ` (`tubeLap1`, `tubeLap2`). The vanishing
`tubeLap1 (t, 0) = 0` is the tangential part of `Φ_tt + Φ_ss = γ'' + w` being zero.
-/

set_option autoImplicit false

@[expose] public section

open Real Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (e2)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D
  (chartInvMetric11 chartInvMetric12 chartInvMetric22 chartLap1 chartLap2 dTT)

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D


/-! ## Injectivity on a thickening of a compact set -/

/-- A continuous map, injective on a compact `K` and locally injective at every point of `K`, is
injective on some thickening of `K`. -/
theorem exists_injOn_thickening {X Y : Type*} [MetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) {K : Set X}
    (hK : IsCompact K) (hinj : InjOn f K) (hloc : ∀ x ∈ K, ∃ O ∈ 𝓝 x, InjOn f O) :
    ∃ δ > 0, InjOn f (thickening δ K) := by
  choose! O hO hOi using hloc
  set W : Set (X × X) := ⋃ x ∈ K, interior (O x) ×ˢ interior (O x) with hWdef
  have hW : IsOpen W := isOpen_biUnion fun x _ => isOpen_interior.prod isOpen_interior
  set M := cthickening 1 K
  have hM : IsCompact M := hK.cthickening
  set F : Set (X × X) := (M ×ˢ M ∩ {q | f q.1 = f q.2}) \ W
  have hFc : IsCompact F :=
    ((hM.prod hM).inter_right (isClosed_eq (hf.comp continuous_fst)
      (hf.comp continuous_snd))).diff hW
  have hKK : K ×ˢ K ⊆ Fᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨⟨_, hxy⟩, hnW⟩
    have hxy' : x = y := hinj hx hy hxy
    subst hxy'
    exact hnW (mem_iUnion₂.2 ⟨x, hx, mem_interior_iff_mem_nhds.2 (hO x hx),
      mem_interior_iff_mem_nhds.2 (hO x hx)⟩)
  obtain ⟨δ, hδ, hsub⟩ :=
    (hK.prod hK).exists_thickening_subset_open hFc.isClosed.isOpen_compl hKK
  refine ⟨min δ 1, lt_min hδ one_pos, fun x hx y hy hxy => ?_⟩
  obtain ⟨z1, hz1, hd1⟩ := mem_thickening_iff.1 hx
  obtain ⟨z2, hz2, hd2⟩ := mem_thickening_iff.1 hy
  have hq : (x, y) ∈ thickening δ (K ×ˢ K) := mem_thickening_iff.2 ⟨(z1, z2), ⟨hz1, hz2⟩, by
    rw [Prod.dist_eq]
    exact max_lt (hd1.trans_le (min_le_left _ _)) (hd2.trans_le (min_le_left _ _))⟩
  have hxM : x ∈ M := thickening_subset_cthickening_of_le (min_le_right _ _) _ hx
  have hyM : y ∈ M := thickening_subset_cthickening_of_le (min_le_right _ _) _ hy
  have hqW : (x, y) ∈ W := by
    by_contra hnW
    exact hsub hq ⟨⟨⟨hxM, hyM⟩, hxy⟩, hnW⟩
  obtain ⟨x0, hx0, hq0⟩ := mem_iUnion₂.1 hqW
  exact hOi x0 hx0 (interior_subset hq0.1) (interior_subset hq0.2) hxy

/-! ## The derivative of the tube chart -/

section Deriv

variable (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ)

/-- The column `Φ_t = (∂_t Φ₀, ∂_t Φ₁)` of `DΦ`. -/
noncomputable def tubeJt (p : ℝ × ℝ) : R2 := mk2 (tubeDt0 μ γ θ p) (tubeDt1 μ γ θ p)

/-- The column `Φ_s = (∂_s Φ₀, ∂_s Φ₁)` of `DΦ`. -/
noncomputable def tubeJs (p : ℝ × ℝ) : R2 := mk2 (tubeDs0 μ γ θ p) (tubeDs1 μ γ θ p)

/-- The Jacobian determinant `det DΦ = Φ_t ∧ Φ_s`. -/
noncomputable def tubeJac (p : ℝ × ℝ) : ℝ :=
  tubeDt0 μ γ θ p * tubeDs1 μ γ θ p - tubeDt1 μ γ θ p * tubeDs0 μ γ θ p

/-- Entry `(DΦ⁻¹)₀₀ = ∂₀Θ_t`. -/
noncomputable def tubeInv00 (p : ℝ × ℝ) : ℝ := tubeDs1 μ γ θ p / tubeJac μ γ θ p
/-- Entry `(DΦ⁻¹)₀₁ = ∂₁Θ_t`. -/
noncomputable def tubeInv01 (p : ℝ × ℝ) : ℝ := -tubeDs0 μ γ θ p / tubeJac μ γ θ p
/-- Entry `(DΦ⁻¹)₁₀ = ∂₀Θ_s`. -/
noncomputable def tubeInv10 (p : ℝ × ℝ) : ℝ := -tubeDt1 μ γ θ p / tubeJac μ γ θ p
/-- Entry `(DΦ⁻¹)₁₁ = ∂₁Θ_s`. -/
noncomputable def tubeInv11 (p : ℝ × ℝ) : ℝ := tubeDt0 μ γ θ p / tubeJac μ γ θ p

/-- `e^{-2μ} ΔΘ_t` at `Φ(p)`, written through first derivatives of `DΦ⁻¹`:
`Σₖ ∂ₖ(∂ₖΘ_t) = Σₖ (∂ₖΘ_t ∂_t + ∂ₖΘ_s ∂_s)(DΦ⁻¹)₀ₖ`. -/
noncomputable def tubeLap1 (p : ℝ × ℝ) : ℝ :=
  Real.exp (-2 * μ (tubeChart μ γ θ p)) *
    ((tubeInv00 μ γ θ p * dT (tubeInv00 μ γ θ) p + tubeInv10 μ γ θ p * dS (tubeInv00 μ γ θ) p) +
      (tubeInv01 μ γ θ p * dT (tubeInv01 μ γ θ) p +
        tubeInv11 μ γ θ p * dS (tubeInv01 μ γ θ) p))

/-- `e^{-2μ} ΔΘ_s` at `Φ(p)`, written through first derivatives of `DΦ⁻¹`. -/
noncomputable def tubeLap2 (p : ℝ × ℝ) : ℝ :=
  Real.exp (-2 * μ (tubeChart μ γ θ p)) *
    ((tubeInv00 μ γ θ p * dT (tubeInv10 μ γ θ) p + tubeInv10 μ γ θ p * dS (tubeInv10 μ γ θ) p) +
      (tubeInv01 μ γ θ p * dT (tubeInv11 μ γ θ) p +
        tubeInv11 μ γ θ p * dS (tubeInv11 μ γ θ) p))

end Deriv

/-- `DF(p)(u, v) = u ∂_t F(p) + v ∂_s F(p)` for real `F` on `ℝ × ℝ`. -/
lemma fderiv_apply_eq_dT_dS (F : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ F p v = v.1 * dT F p + v.2 * dS F p := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

lemma tubeDet_eq_sq (μ : R2 → ℝ) (γ : ℝ → R2) (θ : ℝ → ℝ) (p : ℝ × ℝ) :
    tubeDet μ γ θ p = tubeConf μ γ θ p ^ 2 * tubeJac μ γ θ p ^ 2 := by
  simp only [tubeDet, tubeH11, tubeH12, tubeH22, tubeJac]
  ring

lemma tubeJac_ne_of_mem {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ tubeGood μ γ θ) : tubeJac μ γ θ p ≠ 0 := by
  intro h0
  have h1 : 1 / 2 < tubeDet μ γ θ p := hp
  rw [tubeDet_eq_sq, h0] at h1
  norm_num at h1

lemma mk2_apply_zero (x y : ℝ) : mk2 x y 0 = x := by simp [mk2]
lemma mk2_apply_one (x y : ℝ) : mk2 x y 1 = y := by simp [mk2]

end MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic

open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D

section Geo

variable {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}

variable (h : IsTubeGeodesic μ γ θ)
include h

lemma hasDerivAt_tubeChart_fst (t s : ℝ) :
    HasDerivAt (fun u => tubeChart μ γ θ (u, s)) (tubeJt μ γ θ (t, s)) t := by
  have hγ0 : HasDerivAt (fun u => γ u 0) (deriv (fun u => γ u 0) t) t :=
    ((h.contDiff_coord 0).differentiable (by norm_num) t).hasDerivAt
  have hγ1 : HasDerivAt (fun u => γ u 1) (deriv (fun u => γ u 1) t) t :=
    ((h.contDiff_coord 1).differentiable (by norm_num) t).hasDerivAt
  have hν0 : HasDerivAt (tubeNu0 μ γ θ) (deriv (tubeNu0 μ γ θ) t) t :=
    (h.contDiff_tubeNu0.differentiable (by norm_num) t).hasDerivAt
  have hν1 : HasDerivAt (tubeNu1 μ γ θ) (deriv (tubeNu1 μ γ θ) t) t :=
    (h.contDiff_tubeNu1.differentiable (by norm_num) t).hasDerivAt
  have hw0 : HasDerivAt (tubeW0 μ γ θ) (deriv (tubeW0 μ γ θ) t) t :=
    (h.contDiff_tubeW0.differentiable (by norm_num) t).hasDerivAt
  have hw1 : HasDerivAt (tubeW1 μ γ θ) (deriv (tubeW1 μ γ θ) t) t :=
    (h.contDiff_tubeW1.differentiable (by norm_num) t).hasDerivAt
  have h0 := (hγ0.fun_add (hν0.const_mul s)).fun_add (hw0.const_mul (s ^ 2 / 2))
  have h1 := (hγ1.fun_add (hν1.const_mul s)).fun_add (hw1.const_mul (s ^ 2 / 2))
  exact hasDerivAt_mk2 h0 h1

omit h in
lemma hasDerivAt_tubeChart_snd (t s : ℝ) :
    HasDerivAt (fun v => tubeChart μ γ θ (t, v)) (tubeJs μ γ θ (t, s)) s :=
  hasDerivAt_mk2 (hasDerivAt_quad (γ t 0) (tubeNu0 μ γ θ t) (tubeW0 μ γ θ t) s)
    (hasDerivAt_quad (γ t 1) (tubeNu1 μ γ θ t) (tubeW1 μ γ θ t) s)

lemma differentiable_tubeChart : Differentiable ℝ (tubeChart μ γ θ) :=
  h.contDiff_tubeChart.differentiable (by norm_num)

/-- **Derivative of the tube chart:** `DΦ(p)(u, v) = u Φ_t(p) + v Φ_s(p)`. -/
theorem fderiv_tubeChart_apply (p v : ℝ × ℝ) :
    fderiv ℝ (tubeChart μ γ θ) p v = v.1 • tubeJt μ γ θ p + v.2 • tubeJs μ γ θ p := by
  obtain ⟨t, s⟩ := p
  have hd : HasFDerivAt (tubeChart μ γ θ) (fderiv ℝ (tubeChart μ γ θ) (t, s)) (t, s) :=
    (h.differentiable_tubeChart _).hasFDerivAt
  have e1 : fderiv ℝ (tubeChart μ γ θ) (t, s) ((1 : ℝ), (0 : ℝ)) = tubeJt μ γ θ (t, s) := by
    have hl : HasDerivAt (fun u : ℝ => ((u, s) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
    have h1 : HasDerivAt (tubeChart μ γ θ ∘ fun u : ℝ => ((u, s) : ℝ × ℝ))
        (fderiv ℝ (tubeChart μ γ θ) (t, s) ((1 : ℝ), (0 : ℝ))) t := hd.comp_hasDerivAt t hl
    exact h1.unique (h.hasDerivAt_tubeChart_fst t s)
  have e2 : fderiv ℝ (tubeChart μ γ θ) (t, s) ((0 : ℝ), (1 : ℝ)) = tubeJs μ γ θ (t, s) := by
    have hl : HasDerivAt (fun u : ℝ => ((t, u) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    have h1 : HasDerivAt (tubeChart μ γ θ ∘ fun u : ℝ => ((t, u) : ℝ × ℝ))
        (fderiv ℝ (tubeChart μ γ θ) (t, s) ((0 : ℝ), (1 : ℝ))) s := hd.comp_hasDerivAt s hl
    exact h1.unique (hasDerivAt_tubeChart_snd t s)
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, e1, e2]

/-- At a point with `det DΦ ≠ 0`, `DΦ` is a continuous linear equivalence. -/
theorem exists_fderiv_equiv {p : ℝ × ℝ} (hp : tubeJac μ γ θ p ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] R2, HasFDerivAt (tubeChart μ γ θ) (e : ℝ × ℝ →L[ℝ] R2) p := by
  set L := fderiv ℝ (tubeChart μ γ θ) p
  have hinj : Function.Injective (L : ℝ × ℝ →ₗ[ℝ] R2) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : L v = 0 := hv
    rw [h.fderiv_tubeChart_apply] at hv'
    have h0 := congrArg (fun z : R2 => z 0) hv'
    have h1 := congrArg (fun z : R2 => z 1) hv'
    simp only [tubeJt, tubeJs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk2_apply_zero,
      mk2_apply_one, PiLp.zero_apply] at h0 h1
    have a1 : v.1 * tubeJac μ γ θ p = 0 := by
      unfold tubeJac
      linear_combination tubeDs1 μ γ θ p * h0 - tubeDs0 μ γ θ p * h1
    have a2 : v.2 * tubeJac μ γ θ p = 0 := by
      unfold tubeJac
      linear_combination tubeDt0 μ γ θ p * h1 - tubeDt1 μ γ θ p * h0
    exact Prod.ext ((mul_eq_zero.1 a1).resolve_right hp) ((mul_eq_zero.1 a2).resolve_right hp)
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ R2 := by simp
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  have hL : ((LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv :
      ℝ × ℝ →L[ℝ] R2) = L := ContinuousLinearMap.ext fun v => rfl
  rw [hL]
  exact (h.differentiable_tubeChart p).hasFDerivAt


/-! ### Regularity of the explicit inverse Jacobian -/

lemma contDiff_tubeJac : ContDiff ℝ (3 : ℕ) (tubeJac μ γ θ) :=
  (h.contDiff_tubeDt0.mul h.contDiff_tubeDs1).sub (h.contDiff_tubeDt1.mul h.contDiff_tubeDs0)

lemma contDiffOn_tubeInv00 : ContDiffOn ℝ (3 : ℕ) (tubeInv00 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiff_tubeDs1.contDiffOn.div h.contDiff_tubeJac.contDiffOn fun _ hp => tubeJac_ne_of_mem hp

lemma contDiffOn_tubeInv01 : ContDiffOn ℝ (3 : ℕ) (tubeInv01 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiff_tubeDs0.neg.contDiffOn.div h.contDiff_tubeJac.contDiffOn
    fun _ hp => tubeJac_ne_of_mem hp

lemma contDiffOn_tubeInv10 : ContDiffOn ℝ (3 : ℕ) (tubeInv10 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiff_tubeDt1.neg.contDiffOn.div h.contDiff_tubeJac.contDiffOn
    fun _ hp => tubeJac_ne_of_mem hp

lemma contDiffOn_tubeInv11 : ContDiffOn ℝ (3 : ℕ) (tubeInv11 μ γ θ) (tubeGood μ γ θ) :=
  h.contDiff_tubeDt0.contDiffOn.div h.contDiff_tubeJac.contDiffOn fun _ hp => tubeJac_ne_of_mem hp

lemma contDiff_expConf : ContDiff ℝ (3 : ℕ) (fun p => Real.exp (-2 * μ (tubeChart μ γ θ p))) :=
  (contDiff_const.mul ((h.contDiff_mu.of_le (by norm_num)).comp h.contDiff_tubeChart)).exp

omit h in
private lemma c1_term {F G : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ (3 : ℕ) F (tubeGood μ γ θ))
    (hG : ContDiffOn ℝ (3 : ℕ) G (tubeGood μ γ θ)) (hU : IsOpen (tubeGood μ γ θ)) :
    ContDiffOn ℝ (1 : ℕ) (fun p => F p * dT G p) (tubeGood μ γ θ) ∧
      ContDiffOn ℝ (1 : ℕ) (fun p => F p * dS G p) (tubeGood μ γ θ) := by
  have hT : ContDiffOn ℝ (1 : ℕ) (dT G) (tubeGood μ γ θ) :=
    (contDiffOn_dT (n := 2) hU hG).of_le (by norm_num)
  have hS : ContDiffOn ℝ (1 : ℕ) (dS G) (tubeGood μ γ θ) :=
    (contDiffOn_dS (n := 2) hU hG).of_le (by norm_num)
  exact ⟨(hF.of_le (by norm_num)).mul hT, (hF.of_le (by norm_num)).mul hS⟩

lemma contDiffOn_tubeLap1 : ContDiffOn ℝ (1 : ℕ) (tubeLap1 μ γ θ) (tubeGood μ γ θ) := by
  have hU := h.isOpen_tubeGood
  have a := c1_term h.contDiffOn_tubeInv00 h.contDiffOn_tubeInv00 hU
  have b := c1_term h.contDiffOn_tubeInv10 h.contDiffOn_tubeInv00 hU
  have c := c1_term h.contDiffOn_tubeInv01 h.contDiffOn_tubeInv01 hU
  have d := c1_term h.contDiffOn_tubeInv11 h.contDiffOn_tubeInv01 hU
  exact (h.contDiff_expConf.of_le (by norm_num)).contDiffOn.mul
    ((a.1.add b.2).add (c.1.add d.2))

lemma contDiffOn_tubeLap2 : ContDiffOn ℝ (1 : ℕ) (tubeLap2 μ γ θ) (tubeGood μ γ θ) := by
  have hU := h.isOpen_tubeGood
  have a := c1_term h.contDiffOn_tubeInv00 h.contDiffOn_tubeInv10 hU
  have b := c1_term h.contDiffOn_tubeInv10 h.contDiffOn_tubeInv10 hU
  have c := c1_term h.contDiffOn_tubeInv01 h.contDiffOn_tubeInv11 hU
  have d := c1_term h.contDiffOn_tubeInv11 h.contDiffOn_tubeInv11 hU
  exact (h.contDiff_expConf.of_le (by norm_num)).contDiffOn.mul
    ((a.1.add b.2).add (c.1.add d.2))

/-! ### Values on the base geodesic -/

lemma tubeJac_zero (t : ℝ) : tubeJac μ γ θ (t, 0) = exp (-μ (γ t)) ^ 2 := by
  rw [tubeJac, h.tubeDt0_zero, h.tubeDt1_zero, tubeDs0_zero, tubeDs1_zero]
  linear_combination exp (-μ (γ t)) ^ 2 * sin_sq_add_cos_sq (θ t)

lemma tubeInv00_zero (u : ℝ) : tubeInv00 μ γ θ (u, 0) = cos (θ u) / exp (-μ (γ u)) := by
  rw [tubeInv00, tubeDs1_zero, h.tubeJac_zero]
  have := (exp_pos (-μ (γ u))).ne'
  field_simp

lemma tubeInv01_zero (u : ℝ) : tubeInv01 μ γ θ (u, 0) = sin (θ u) / exp (-μ (γ u)) := by
  rw [tubeInv01, tubeDs0_zero, h.tubeJac_zero]
  have := (exp_pos (-μ (γ u))).ne'
  field_simp

lemma tubeInv10_zero (u : ℝ) : tubeInv10 μ γ θ (u, 0) = -sin (θ u) / exp (-μ (γ u)) := by
  rw [tubeInv10, h.tubeDt1_zero, h.tubeJac_zero]
  have := (exp_pos (-μ (γ u))).ne'
  field_simp

lemma tubeInv11_zero (u : ℝ) : tubeInv11 μ γ θ (u, 0) = cos (θ u) / exp (-μ (γ u)) := by
  rw [tubeInv11, h.tubeDt0_zero, h.tubeJac_zero]
  have := (exp_pos (-μ (γ u))).ne'
  field_simp

private lemma diffAt_good' {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ (3 : ℕ) F (tubeGood μ γ θ))
    {p : ℝ × ℝ} (hp : p ∈ tubeGood μ γ θ) : DifferentiableAt ℝ F p :=
  (hF.differentiableOn (by norm_num)).differentiableAt (h.isOpen_tubeGood.mem_nhds hp)

lemma dT_tubeInv00_zero (t : ℝ) : dT (tubeInv00 μ γ θ) (t, 0) =
    cos (θ t) * (d2 0 μ (γ t) * cos (θ t) + d2 1 μ (γ t) * sin (θ t)) -
      sin (θ t) * tubeMn μ γ θ t := by
  have hdT := hasDerivAt_dT (h.diffAt_good' h.contDiffOn_tubeInv00 (h.zero_mem_tubeGood t))
  have hfun : (fun u => tubeInv00 μ γ θ (u, 0)) = fun u => cos (θ u) / exp (-μ (γ u)) :=
    funext h.tubeInv00_zero
  rw [hfun] at hdT
  have hd := (h.hasDerivAt_theta t).cos.div (h.hasDerivAt_mu_gamma t).fun_neg.exp
    (exp_pos _).ne'
  rw [hdT.unique hd]
  have := (exp_pos (-μ (γ t))).ne'
  field_simp
  ring

lemma dT_tubeInv01_zero (t : ℝ) : dT (tubeInv01 μ γ θ) (t, 0) =
    cos (θ t) * tubeMn μ γ θ t +
      sin (θ t) * (d2 0 μ (γ t) * cos (θ t) + d2 1 μ (γ t) * sin (θ t)) := by
  have hdT := hasDerivAt_dT (h.diffAt_good' h.contDiffOn_tubeInv01 (h.zero_mem_tubeGood t))
  have hfun : (fun u => tubeInv01 μ γ θ (u, 0)) = fun u => sin (θ u) / exp (-μ (γ u)) :=
    funext h.tubeInv01_zero
  rw [hfun] at hdT
  have hd := (h.hasDerivAt_theta t).sin.div (h.hasDerivAt_mu_gamma t).fun_neg.exp
    (exp_pos _).ne'
  rw [hdT.unique hd]
  have := (exp_pos (-μ (γ t))).ne'
  field_simp
  ring

omit h in
private lemma hasDerivAt_Dt0_snd (t : ℝ) : HasDerivAt (fun u => tubeDt0 μ γ θ (t, u))
    (deriv (tubeNu0 μ γ θ) t + 0 * deriv (tubeW0 μ γ θ) t) 0 :=
  hasDerivAt_quad (deriv (fun t => γ t 0) t) (deriv (tubeNu0 μ γ θ) t) (deriv (tubeW0 μ γ θ) t) 0

omit h in
private lemma hasDerivAt_Dt1_snd (t : ℝ) : HasDerivAt (fun u => tubeDt1 μ γ θ (t, u))
    (deriv (tubeNu1 μ γ θ) t + 0 * deriv (tubeW1 μ γ θ) t) 0 :=
  hasDerivAt_quad (deriv (fun t => γ t 1) t) (deriv (tubeNu1 μ γ θ) t) (deriv (tubeW1 μ γ θ) t) 0

omit h in
private lemma hasDerivAt_Ds0_snd (t : ℝ) :
    HasDerivAt (fun u => tubeDs0 μ γ θ (t, u)) (tubeW0 μ γ θ t) 0 :=
  hasDerivAt_lin (tubeNu0 μ γ θ t) (tubeW0 μ γ θ t) 0

omit h in
private lemma hasDerivAt_Ds1_snd (t : ℝ) :
    HasDerivAt (fun u => tubeDs1 μ γ θ (t, u)) (tubeW1 μ γ θ t) 0 :=
  hasDerivAt_lin (tubeNu1 μ γ θ t) (tubeW1 μ γ θ t) 0

omit h in
/-- `s ↦ det DΦ(t, s)` at `s = 0`. -/
private lemma hasDerivAt_tubeJac_snd (t : ℝ) : HasDerivAt (fun u => tubeJac μ γ θ (t, u))
    ((deriv (tubeNu0 μ γ θ) t + 0 * deriv (tubeW0 μ γ θ) t) * tubeDs1 μ γ θ (t, 0) +
        tubeDt0 μ γ θ (t, 0) * tubeW1 μ γ θ t -
      ((deriv (tubeNu1 μ γ θ) t + 0 * deriv (tubeW1 μ γ θ) t) * tubeDs0 μ γ θ (t, 0) +
        tubeDt1 μ γ θ (t, 0) * tubeW0 μ γ θ t)) 0 :=
  ((hasDerivAt_Dt0_snd t).fun_mul (hasDerivAt_Ds1_snd t)).fun_sub
    ((hasDerivAt_Dt1_snd t).fun_mul (hasDerivAt_Ds0_snd t))

lemma tubeLap1_zero (t : ℝ) : tubeLap1 μ γ θ (t, 0) = 0 := by
  have hg := h.zero_mem_tubeGood t
  have hJ0 : tubeJac μ γ θ (t, 0) ≠ 0 := tubeJac_ne_of_mem hg
  have hS00 := (hasDerivAt_dS (h.diffAt_good' h.contDiffOn_tubeInv00 hg)).unique
    ((hasDerivAt_Ds1_snd t).div (hasDerivAt_tubeJac_snd t) hJ0)
  have hS01 := (hasDerivAt_dS (h.diffAt_good' h.contDiffOn_tubeInv01 hg)).unique
    ((hasDerivAt_Ds0_snd t).fun_neg.div (hasDerivAt_tubeJac_snd t) hJ0)
  rw [tubeLap1, hS00, hS01, h.dT_tubeInv00_zero, h.dT_tubeInv01_zero, h.tubeInv00_zero,
    h.tubeInv01_zero, h.tubeInv10_zero, h.tubeInv11_zero, h.tubeJac_zero, h.tubeDt0_zero,
    h.tubeDt1_zero, tubeDs0_zero, tubeDs1_zero, h.deriv_tubeNu0, h.deriv_tubeNu1]
  refine mul_eq_zero_of_right _ ?_
  simp only [tubeW0, tubeW1, tubeMn, exp_neg_two_mul, zero_mul, add_zero]
  have hE := (exp_pos (-μ (γ t))).ne'
  have hsc := sin_sq_add_cos_sq (θ t)
  field_simp
  linear_combination (cos (θ t) * d2 0 μ (γ t) + d2 1 μ (γ t) * sin (θ t)) * hsc

end Geo

end MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D


/-! ## The inverse chart -/

section Inverse

variable {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ}

private lemma exists_strip_bound' {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hG : ContinuousOn G U)
    {a b δ : ℝ} (hK : Icc a b ×ˢ Icc (-δ) δ ⊆ U) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ, |G (t, s)| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hG.mono hK)
  refine ⟨max C 0, le_max_right _ _, fun t ht s hs => ?_⟩
  have := hC (t, s) ⟨ht, hs⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- **Inverse tube chart (DKSU rung 3b-3a).** If the base geodesic `γ` is injective on `[a, b]`,
the tube chart `Φ = tubeChart μ γ θ` has an inverse `Θ` near the strip `[a, b] × [-δ, δ]`: there
are an open `U ⊇ [a, b] × [-δ, δ]` and `Θ : R2 → ℝ × ℝ`, `C³` on the open set `V = Φ '' U`, with
`Θ ∘ Φ = id` on `U` and `Φ ∘ Θ = id` on `V`. At `y = Φ(t, s)`, the inverse metric
`gⁱˡ = e^{-2μ} ∇Θᵢ · ∇Θₗ` and the coefficients `Lⁱ = e^{-2μ} ΔΘᵢ` of `Θ` satisfy
`|g¹¹ − 1 − β(t) s²| ≤ C|s|³`, `|g¹²| ≤ C s²`, `|g²² − 1| ≤ C|s|`, `|L¹| ≤ C|s|` and `|L²| ≤ C₂`,
with `β` of class `C¹`. These are the chart hypotheses of
`CTAGaussianBeamResidual3D.norm_ctaCarlemanOp_quarter_tubeBeam_le`. -/
theorem exists_tubeInverseChart_of_fermi (h : IsTubeGeodesic μ γ θ) (a b : ℝ)
    (hinj : InjOn γ (Icc a b)) {δ0 C0 : ℝ} {β : ℝ → ℝ} (hδ0 : 0 < δ0) (hC0 : 0 ≤ C0)
    (hβ : ContDiff ℝ 1 β)
    (hb : ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ0) δ0,
        1 / 2 < tubeDet μ γ θ (t, s) ∧
        |tubeG11 μ γ θ (t, s) - 1 - β t * s ^ 2| ≤ C0 * |s| ^ 3 ∧
        |tubeG12 μ γ θ (t, s)| ≤ C0 * s ^ 2 ∧
        |tubeG22 μ γ θ (t, s) - 1| ≤ C0 * |s| ∧
        |tubeLt μ γ θ (t, s)| ≤ C0 * |s| ∧
        |tubeLs μ γ θ (t, s)| ≤ C0) :
    ∃ δ > 0, ∃ C ≥ 0, ∃ C₂ ≥ 0, ContDiff ℝ 1 β ∧
      ∃ Θ : R2 → ℝ × ℝ, ∃ U : Set (ℝ × ℝ), ∃ V : Set R2,
        IsOpen U ∧ Icc a b ×ˢ Icc (-δ) δ ⊆ U ∧ IsOpen V ∧ V = tubeChart μ γ θ '' U ∧
        ContDiffOn ℝ (3 : ℕ) Θ V ∧
        (∀ p ∈ U, Θ (tubeChart μ γ θ p) = p) ∧ (∀ y ∈ V, tubeChart μ γ θ (Θ y) = y) ∧
        ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ,
          |chartInvMetric11 μ Θ (tubeChart μ γ θ (t, s)) - 1 - β t * s ^ 2| ≤ C * |s| ^ 3 ∧
          |chartInvMetric12 μ Θ (tubeChart μ γ θ (t, s))| ≤ C * s ^ 2 ∧
          |chartInvMetric22 μ Θ (tubeChart μ γ θ (t, s)) - 1| ≤ C * |s| ∧
          |chartLap1 μ Θ (tubeChart μ γ θ (t, s))| ≤ C * |s| ∧
          |chartLap2 μ Θ (tubeChart μ γ θ (t, s))| ≤ C₂ := by
  set Φ := tubeChart μ γ θ with hΦdef
  have hG := h.isOpen_tubeGood
  have hΦd : Differentiable ℝ Φ := h.differentiable_tubeChart
  have hcd : ∀ p, ContDiffAt ℝ (3 : ℕ) Φ p := fun p => h.contDiff_tubeChart.contDiffAt
  have hloc : ∀ p ∈ tubeGood μ γ θ,
      ∃ e : (ℝ × ℝ) ≃L[ℝ] R2, HasFDerivAt Φ (e : ℝ × ℝ →L[ℝ] R2) p :=
    fun p hp => h.exists_fderiv_equiv (tubeJac_ne_of_mem hp)
  -- injectivity near the base segment
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ ({0} : Set ℝ) with hKdef
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKG : K ⊆ tubeGood μ γ θ := by
    rintro ⟨t, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := hs
    subst hs0; exact h.zero_mem_tubeGood t
  have hKinj : InjOn Φ K := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩ ⟨t', s'⟩ ⟨ht', hs'⟩ he
    have hs0 : s = 0 := hs
    have hs0' : s' = 0 := hs'
    subst hs0 hs0'
    have he' : γ t = γ t' := by simpa [hΦdef] using he
    have htt : t = t' := hinj ht ht' he'
    rw [htt]
  have hlocinj : ∀ x ∈ K, ∃ O ∈ 𝓝 x, InjOn Φ O := by
    intro x hx
    obtain ⟨e, he⟩ := hloc x (hKG hx)
    have hs := (hcd x).hasStrictFDerivAt he (by norm_num)
    refine ⟨(hs.toOpenPartialHomeomorph Φ).source,
      (hs.toOpenPartialHomeomorph Φ).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
      ?_⟩
    simpa using (hs.toOpenPartialHomeomorph Φ).injOn
  obtain ⟨δ1, hδ1, hinj1⟩ := exists_injOn_thickening h.contDiff_tubeChart.continuous hKc hKinj
    hlocinj
  set U : Set (ℝ × ℝ) := thickening δ1 K ∩ tubeGood μ γ θ with hUdef
  have hUo : IsOpen U := isOpen_thickening.inter hG
  have hUG : U ⊆ tubeGood μ γ θ := inter_subset_right
  have hUinj : InjOn Φ U := hinj1.mono inter_subset_left
  set δ := min δ0 (δ1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ0 (by linarith)
  have hδ0' : δ ≤ δ0 := min_le_left _ _
  have hs0 : ∀ s ∈ Icc (-δ) δ, s ∈ Icc (-δ0) δ0 := fun s hs =>
    ⟨le_trans (neg_le_neg hδ0') hs.1, hs.2.trans hδ0'⟩
  have hSU : Icc a b ×ˢ Icc (-δ) δ ⊆ U := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    refine ⟨mem_thickening_iff.2 ⟨(t, 0), ⟨ht, rfl⟩, ?_⟩, (hb t ht s (hs0 s hs)).1⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    have : |s| ≤ δ := abs_le.2 hs
    exact max_lt hδ1 (by linarith [min_le_right δ0 (δ1 / 2)])
  -- the image and the inverse
  set V : Set R2 := Φ '' U with hVdef
  have hVo : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, he⟩ := hloc p (hUG hp)
    have hs := (hcd p).hasStrictFDerivAt he (by norm_num)
    rw [← hs.map_nhds_eq_of_equiv]
    exact image_mem_map (hUo.mem_nhds hp)
  set Θ : R2 → ℝ × ℝ := Function.invFunOn Φ U with hΘdef
  have hleft : ∀ p ∈ U, Θ (Φ p) = p := fun p hp => hUinj.leftInvOn_invFunOn hp
  have hright : ∀ y ∈ V, Φ (Θ y) = y := fun y hy => Function.invFunOn_eq hy
  have hmaps : ∀ y ∈ V, Θ y ∈ U := fun y hy => Function.invFunOn_mem hy
  have hsmooth : ∀ y ∈ V, ContDiffAt ℝ (3 : ℕ) Θ y := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, he⟩ := hloc p (hUG hp)
    have hs := (hcd p).hasStrictFDerivAt he (by norm_num)
    have hg := (hcd p).to_localInverse he (by norm_num)
    refine hg.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ z in 𝓝 (Φ p), Φ ((hcd p).localInverse he (by norm_num) z) = z :=
      hs.eventually_right_inverse
    have h2 : ∀ᶠ z in 𝓝 (Φ p), (hcd p).localInverse he (by norm_num) z ∈ U :=
      hs.localInverse_tendsto (hUo.mem_nhds hp)
    have h3 : ∀ᶠ z in 𝓝 (Φ p), z ∈ V := hVo.mem_nhds ⟨p, hp, rfl⟩
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    exact hUinj (hmaps z hz3) hz2 (by rw [hright z hz3, hz1])
  -- `DΘ(Φ p) ∘ DΦ(p) = id`
  have hDΘ : ∀ p ∈ U, ∀ v, fderiv ℝ Θ (Φ p) (fderiv ℝ Φ p v) = v := by
    intro p hp v
    have hΘd : DifferentiableAt ℝ Θ (Φ p) :=
      (hsmooth _ ⟨p, hp, rfl⟩).differentiableAt (by norm_num)
    have hcomp := hΘd.hasFDerivAt.comp p (hΦd p).hasFDerivAt
    have heq : (Θ ∘ Φ) =ᶠ[𝓝 p] id := by
      filter_upwards [hUo.mem_nhds hp] with q hq using hleft q hq
    have hid : HasFDerivAt (Θ ∘ Φ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq heq
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) (hcomp.unique hid)
  -- the four linear equations for `B = DΘ(Φ p)`
  have hB : ∀ p ∈ U,
      (CTAGaussianBeamChain3D.dT 0 Θ (Φ p)).1 * tubeDt0 μ γ θ p +
          (CTAGaussianBeamChain3D.dT 1 Θ (Φ p)).1 * tubeDt1 μ γ θ p = 1 ∧
        (CTAGaussianBeamChain3D.dT 0 Θ (Φ p)).1 * tubeDs0 μ γ θ p +
          (CTAGaussianBeamChain3D.dT 1 Θ (Φ p)).1 * tubeDs1 μ γ θ p = 0 ∧
        (CTAGaussianBeamChain3D.dT 0 Θ (Φ p)).2 * tubeDt0 μ γ θ p +
          (CTAGaussianBeamChain3D.dT 1 Θ (Φ p)).2 * tubeDt1 μ γ θ p = 0 ∧
        (CTAGaussianBeamChain3D.dT 0 Θ (Φ p)).2 * tubeDs0 μ γ θ p +
          (CTAGaussianBeamChain3D.dT 1 Θ (Φ p)).2 * tubeDs1 μ γ θ p = 1 := by
    intro p hp
    have e1 := hDΘ p hp ((1 : ℝ), (0 : ℝ))
    have e2 := hDΘ p hp ((0 : ℝ), (1 : ℝ))
    rw [h.fderiv_tubeChart_apply] at e1 e2
    simp only [tubeJt, tubeJs, mk2_eq_lin', one_smul, zero_smul, add_zero, zero_add,
      map_add, map_smul] at e1 e2
    have f1 := congrArg Prod.fst e1
    have f2 := congrArg Prod.snd e1
    have f3 := congrArg Prod.fst e2
    have f4 := congrArg Prod.snd e2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at f1 f2 f3 f4
    unfold CTAGaussianBeamChain3D.dT
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- explicit columns of `DΘ`
  have hcol : ∀ p ∈ U,
      CTAGaussianBeamChain3D.dT 0 Θ (Φ p) = (tubeInv00 μ γ θ p, tubeInv10 μ γ θ p) ∧
        CTAGaussianBeamChain3D.dT 1 Θ (Φ p) = (tubeInv01 μ γ θ p, tubeInv11 μ γ θ p) := by
    intro p hp
    obtain ⟨e1, e2, e3, e4⟩ := hB p hp
    have hJ := tubeJac_ne_of_mem (hUG hp)
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · rw [tubeInv00, eq_div_iff hJ, tubeJac]
      linear_combination tubeDs1 μ γ θ p * e1 - tubeDt1 μ γ θ p * e2
    · rw [tubeInv10, eq_div_iff hJ, tubeJac]
      linear_combination tubeDs1 μ γ θ p * e3 - tubeDt1 μ γ θ p * e4
    · rw [tubeInv01, eq_div_iff hJ, tubeJac]
      linear_combination tubeDt0 μ γ θ p * e2 - tubeDs0 μ γ θ p * e1
    · rw [tubeInv11, eq_div_iff hJ, tubeJac]
      linear_combination tubeDt0 μ γ θ p * e4 - tubeDs0 μ γ θ p * e3
  -- the inverse metric of `Θ` is the tube inverse metric
  have hmet : ∀ p ∈ U, chartInvMetric11 μ Θ (Φ p) = tubeG11 μ γ θ p ∧
      chartInvMetric12 μ Θ (Φ p) = tubeG12 μ γ θ p ∧
      chartInvMetric22 μ Θ (Φ p) = tubeG22 μ γ θ p := by
    intro p hp
    obtain ⟨e1, e2, e3, e4⟩ := hB p hp
    obtain ⟨g1, g2, g3⟩ := tubeInvMetric_of_leftInverse μ γ θ p e1 e2 e3 e4
    refine ⟨?_, ?_, ?_⟩
    · rw [← g1, chartInvMetric11, neg_mul, sq, sq]
    · rw [← g2, chartInvMetric12, neg_mul]
    · rw [← g3, chartInvMetric22, neg_mul, sq, sq]
  -- second derivatives of `Θ` through the explicit columns
  have hcompF : ∀ p ∈ U, ∀ (F : ℝ × ℝ → ℝ), ContDiffOn ℝ (3 : ℕ) F (tubeGood μ γ θ) →
      ∀ v : R2, fderiv ℝ (fun z => F (Θ z)) (Φ p) v =
        (fderiv ℝ Θ (Φ p) v).1 * dT F p + (fderiv ℝ Θ (Φ p) v).2 * dS F p := by
    intro p hp F hF v
    have hΘd : DifferentiableAt ℝ Θ (Φ p) :=
      (hsmooth _ ⟨p, hp, rfl⟩).differentiableAt (by norm_num)
    have hFd : DifferentiableAt ℝ F (Θ (Φ p)) := by
      rw [hleft p hp]
      exact (hF.differentiableOn (by norm_num)).differentiableAt (hG.mem_nhds (hUG hp))
    rw [show (fun z => F (Θ z)) = F ∘ Θ from rfl, fderiv_comp _ hFd hΘd,
      ContinuousLinearMap.comp_apply, fderiv_apply_eq_dT_dS, hleft p hp]
  have hdTT : ∀ p ∈ U, ∀ k : Fin 2, ∀ (F G : ℝ × ℝ → ℝ),
      ContDiffOn ℝ (3 : ℕ) F (tubeGood μ γ θ) → ContDiffOn ℝ (3 : ℕ) G (tubeGood μ γ θ) →
      (∀ q ∈ U, CTAGaussianBeamChain3D.dT k Θ (Φ q) = (F q, G q)) →
      dTT k Θ (Φ p) =
        ((CTAGaussianBeamChain3D.dT k Θ (Φ p)).1 * dT F p +
            (CTAGaussianBeamChain3D.dT k Θ (Φ p)).2 * dS F p,
          (CTAGaussianBeamChain3D.dT k Θ (Φ p)).1 * dT G p +
            (CTAGaussianBeamChain3D.dT k Θ (Φ p)).2 * dS G p) := by
    intro p hp k F G hF hG' hFG
    have heq : CTAGaussianBeamChain3D.dT k Θ =ᶠ[𝓝 (Φ p)] fun z => (F (Θ z), G (Θ z)) := by
      filter_upwards [hVo.mem_nhds ⟨p, hp, rfl⟩] with z hz
      have := hFG (Θ z) (hmaps z hz)
      rwa [hright z hz] at this
    have hΘd : DifferentiableAt ℝ Θ (Φ p) :=
      (hsmooth _ ⟨p, hp, rfl⟩).differentiableAt (by norm_num)
    have hdF : DifferentiableAt ℝ (fun z => F (Θ z)) (Φ p) := by
      refine DifferentiableAt.comp (Φ p) ?_ hΘd
      rw [hleft p hp]
      exact (hF.differentiableOn (by norm_num)).differentiableAt (hG.mem_nhds (hUG hp))
    have hdG : DifferentiableAt ℝ (fun z => G (Θ z)) (Φ p) := by
      refine DifferentiableAt.comp (Φ p) ?_ hΘd
      rw [hleft p hp]
      exact (hG'.differentiableOn (by norm_num)).differentiableAt (hG.mem_nhds (hUG hp))
    change fderiv ℝ (CTAGaussianBeamChain3D.dT k Θ) (Φ p) (e2 k) = _
    rw [heq.fderiv_eq, (hdF.hasFDerivAt.prodMk hdG.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.prod_apply]
    rw [hcompF p hp F hF, hcompF p hp G hG']
    rfl
  have hlap : ∀ p ∈ U, chartLap1 μ Θ (Φ p) = tubeLap1 μ γ θ p ∧
      chartLap2 μ Θ (Φ p) = tubeLap2 μ γ θ p := by
    intro p hp
    have c0 : ∀ q ∈ U, CTAGaussianBeamChain3D.dT 0 Θ (Φ q) =
        (tubeInv00 μ γ θ q, tubeInv10 μ γ θ q) := fun q hq => (hcol q hq).1
    have c1 : ∀ q ∈ U, CTAGaussianBeamChain3D.dT 1 Θ (Φ q) =
        (tubeInv01 μ γ θ q, tubeInv11 μ γ θ q) := fun q hq => (hcol q hq).2
    have d0 := hdTT p hp 0 _ _ h.contDiffOn_tubeInv00 h.contDiffOn_tubeInv10 c0
    have d1 := hdTT p hp 1 _ _ h.contDiffOn_tubeInv01 h.contDiffOn_tubeInv11 c1
    rw [c0 p hp] at d0
    rw [c1 p hp] at d1
    refine ⟨?_, ?_⟩
    · rw [chartLap1, tubeLap1, d0, d1]
    · rw [chartLap2, tubeLap2, d0, d1]
  -- strip bounds for the two Laplacian coefficients
  have hSG : Icc a b ×ˢ Icc (-δ) δ ⊆ tubeGood μ γ θ := hSU.trans hUG
  obtain ⟨M1, hM1, b1⟩ := strip_bound_one hG h.contDiffOn_tubeLap1 hSG
  obtain ⟨M2, hM2, b2⟩ := exists_strip_bound' h.contDiffOn_tubeLap2.continuousOn hSG
  refine ⟨δ, hδ, max C0 M1, le_max_of_le_left hC0, M2, hM2, hβ, Θ, U, V, hUo, hSU, hVo, rfl,
    fun y hy => (hsmooth y hy).contDiffWithinAt, hleft, hright, fun t ht s hs => ?_⟩
  have hp : ((t, s) : ℝ × ℝ) ∈ U := hSU ⟨ht, hs⟩
  obtain ⟨m1, m2, m3⟩ := hmet _ hp
  obtain ⟨l1, l2⟩ := hlap _ hp
  obtain ⟨_, q1, q2, q3, _, _⟩ := hb t ht s (hs0 s hs)
  have hC : C0 ≤ max C0 M1 := le_max_left _ _
  have hM : M1 ≤ max C0 M1 := le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [m1]; exact q1.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · rw [m2]; exact q2.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · rw [m3]; exact q3.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · rw [l1]
    have := b1 t ht s hs
    rw [h.tubeLap1_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hM (abs_nonneg s))
  · rw [l2]; exact b2 t ht s hs

/-- **Inverse tube chart (DKSU rung 3b-3a).** If the base geodesic `γ` is injective on `[a, b]`,
the tube chart `Φ = tubeChart μ γ θ` has an inverse `Θ` near the strip `[a, b] × [-δ, δ]`; see
`exists_tubeInverseChart_of_fermi`, which fixes the curvature coefficient `β` in advance. -/
theorem exists_tubeInverseChart (h : IsTubeGeodesic μ γ θ) (a b : ℝ)
    (hinj : InjOn γ (Icc a b)) :
    ∃ δ > 0, ∃ C ≥ 0, ∃ C₂ ≥ 0, ∃ β : ℝ → ℝ, ContDiff ℝ 1 β ∧
      ∃ Θ : R2 → ℝ × ℝ, ∃ U : Set (ℝ × ℝ), ∃ V : Set R2,
        IsOpen U ∧ Icc a b ×ˢ Icc (-δ) δ ⊆ U ∧ IsOpen V ∧ V = tubeChart μ γ θ '' U ∧
        ContDiffOn ℝ (3 : ℕ) Θ V ∧
        (∀ p ∈ U, Θ (tubeChart μ γ θ p) = p) ∧ (∀ y ∈ V, tubeChart μ γ θ (Θ y) = y) ∧
        ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ,
          |chartInvMetric11 μ Θ (tubeChart μ γ θ (t, s)) - 1 - β t * s ^ 2| ≤ C * |s| ^ 3 ∧
          |chartInvMetric12 μ Θ (tubeChart μ γ θ (t, s))| ≤ C * s ^ 2 ∧
          |chartInvMetric22 μ Θ (tubeChart μ γ θ (t, s)) - 1| ≤ C * |s| ∧
          |chartLap1 μ Θ (tubeChart μ γ θ (t, s))| ≤ C * |s| ∧
          |chartLap2 μ Θ (tubeChart μ γ θ (t, s))| ≤ C₂ := by
  obtain ⟨δ0, hδ0, C0, hC0, β, hβ, hb⟩ := tube_fermi_strip_bounds h a b
  obtain ⟨δ, hδ, C, hC, C₂, hC₂, -, h'⟩ := exists_tubeInverseChart_of_fermi h a b hinj hδ0 hC0 hβ hb
  exact ⟨δ, hδ, C, hC, C₂, hC₂, β, hβ, h'⟩

end Inverse

end MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D
