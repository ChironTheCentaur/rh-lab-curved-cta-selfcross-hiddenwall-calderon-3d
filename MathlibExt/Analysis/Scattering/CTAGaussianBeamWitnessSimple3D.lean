/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamSimplePairs3D

/-!
# A curved witness for simple-metric DKSU Calderón (DKSU rung 3b-6)

`CTAGaussianBeamSimplePairs3D.dksu_curved_calderon_3D_simple` proves curved 3D anisotropic
Calderón uniqueness under the named hypothesis `HasSimpleExitSegments`. This file shows that the
hypothesis holds for a genuinely curved metric: the conformal factor
`μ(q) = boundedHypConfFactor (1/100) q = -(1/100) / (1 + |q|²)` (Gaussian curvature `K < 0` on the
unit disc), with `L = 1` and escape time `T = 5`. So the capstone runs with **no X-ray hypothesis
and no geometric hypothesis at all** for this `μ`.

## The argument

Write `γ = (x, y)` for the projected trajectory, `θ` for its angle, `E = e^{-μ(γ)} ∈ [1, 51/50]`.
For `q ∈ ℝ²` let `F_q(t) = ½|γ(t) - q|²`. Then `F_q' = E (γ - q)·(cos θ, sin θ)` and
`F_q'' = E² (1 + α T_q)` with `α = 2ε / (1 + |γ|²)²` and
`T_q = (γ·u⊥)((γ - q)·u⊥) - (γ·u)((γ - q)·u)`, `u = (cos θ, sin θ)` (`traj_hasDerivAt`).
Cauchy–Schwarz gives `(α T_q)² ≤ ε² |γ - q|²` (`bracket_pos`).

* **Exit** (`q = 0`): `F_0'' ≥ 1/2`, so `F_0(t) ≥ F_0'(0) t + t²/4 > 1` for `9 ≤ |t| ≤ 10`; then
  `γ(t) ∉ [-1, 1]²`.
* **Injectivity** on `[-10, 10]`: if `γ(t₁) = γ(t₂)`, `t₁ < t₂`, take `q = γ(t₁)`. Then
  `|γ - q| ≤ (51/50) · 20` on `[-10, 10]`, so `F_q'' > 0` there. But `F_q(t₁) = F_q(t₂) = 0` and
  `F_q'(t₁) = 0`, so Rolle twice gives a zero of `F_q''`.

## Main results

* `boundedHypConfFactor_hasSimpleExitSegments`: `HasSimpleExitSegments 1 5` for
  `μ = boundedHypConfFactor (1/100)` (any `M`, `K`).
* `dksu_curved_witness_calderon_3D`: for this `μ`, positive `C⁵` conductivities equal to `1`
  outside `closedBall 0 R` (`2R < 1`) with equal weak `H¹(Q₁)` DtN maps agree on `Q₁`. No
  hypothesis on geodesics or X-ray transforms.
* `dksu_curved_witness_nonvacuous`: a non-constant admissible conductivity for this `μ`.

Known mathematics (DKSU 2009); formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D

open MeasureTheory Real Set Filter Topology Metric
open scoped NNReal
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

/-! ## The second derivative of `½|γ - q|²` -/

/-- The bracket of `F_q'' = E² · trajBracket`: with `u = (cos θ, sin θ)`, `u⊥ = (-sin θ, cos θ)`,
it is `1 + α ((z·u⊥)((z - q)·u⊥) - (z·u)((z - q)·u))`, `α = 2ε / (1 + |z|²)²`. -/
noncomputable def trajBracket (ε : ℝ) (z : R3) (q0 q1 : ℝ) : ℝ :=
  1 + 2 * ε / (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 *
    ((-z 0 * Real.sin (z 2) + z 1 * Real.cos (z 2)) *
        (-(z 0 - q0) * Real.sin (z 2) + (z 1 - q1) * Real.cos (z 2)) -
      (z 0 * Real.cos (z 2) + z 1 * Real.sin (z 2)) *
        ((z 0 - q0) * Real.cos (z 2) + (z 1 - q1) * Real.sin (z 2)))

/-- Derivatives along a trajectory of `boundedHypConfFactor ε`: `x' = E cos θ`, `y' = E sin θ`,
and `(E (γ - q)·u)' = E² · trajBracket`. -/
theorem traj_hasDerivAt {ε : ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (boundedHypConfFactor ε) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (boundedHypConfFactor ε))) (p : R3) (q0 q1 s : ℝ) :
    HasDerivAt (fun τ => (geodesicFlow2D hM hK τ p) 0)
        (Real.exp (-boundedHypConfFactor ε (xy2 (geodesicFlow2D hM hK s p))) *
          Real.cos ((geodesicFlow2D hM hK s p) 2)) s ∧
    HasDerivAt (fun τ => (geodesicFlow2D hM hK τ p) 1)
        (Real.exp (-boundedHypConfFactor ε (xy2 (geodesicFlow2D hM hK s p))) *
          Real.sin ((geodesicFlow2D hM hK s p) 2)) s ∧
    HasDerivAt (fun τ => Real.exp (-boundedHypConfFactor ε (xy2 (geodesicFlow2D hM hK τ p))) *
          (((geodesicFlow2D hM hK τ p) 0 - q0) * Real.cos ((geodesicFlow2D hM hK τ p) 2) +
            ((geodesicFlow2D hM hK τ p) 1 - q1) * Real.sin ((geodesicFlow2D hM hK τ p) 2)))
        (Real.exp (-boundedHypConfFactor ε (xy2 (geodesicFlow2D hM hK s p))) *
          Real.exp (-boundedHypConfFactor ε (xy2 (geodesicFlow2D hM hK s p))) *
          trajBracket ε (geodesicFlow2D hM hK s p) q0 q1) s := by
  let γ : ℝ → R3 := fun s => geodesicFlow2D hM hK s p
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  have hxd : ∀ s, HasDerivAt x
      (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, x, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y
      (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, y, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
      (-d2 0 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hμd : ∀ s, HasDerivAt (fun τ => boundedHypConfFactor ε (xy2 (γ τ)))
      (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
        (d2 0 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y, e2]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      ((boundedHypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  refine ⟨hxd s, hyd s, ?_⟩
  have h1 := ((hμd s).neg.exp).mul
    ((((hxd s).sub_const q0).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))).add
      (((hyd s).sub_const q1).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))))
  refine h1.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  rw [d2_boundedHypConfFactor_0, d2_boundedHypConfFactor_1]
  simp only [xy2_apply_0, xy2_apply_1, trajBracket]
  dsimp only [x, y, θ, γ]
  set E := Real.exp (-boundedHypConfFactor ε (xy2 (geodesicFlow2D hM hK s p)))
  set w := 1 + (geodesicFlow2D hM hK s p) 0 ^ 2 + (geodesicFlow2D hM hK s p) 1 ^ 2
  have hw : w ≠ 0 := by
    have : 0 < w := by positivity
    exact this.ne'
  field_simp
  linear_combination (E ^ 2 * w ^ 2) *
    Real.cos_sq_add_sin_sq ((geodesicFlow2D hM hK s p) 2)

/-- Core estimate: `(2ε T / w²)² < 1` from `T² ≤ r² D`, `4 r² ≤ w⁴`, `ε² D < 1`. -/
lemma bracket_core (ε w T r2 D2 : ℝ) (hw : 0 < w) (hT2 : T ^ 2 ≤ r2 * D2) (h4 : 4 * r2 ≤ w ^ 4)
    (hD0 : 0 ≤ D2) (hD : ε ^ 2 * D2 < 1) : 0 < 1 + 2 * ε / w ^ 2 * T := by
  have hw2 : 0 < w ^ 2 := by positivity
  have hw4 : 0 < w ^ 4 := by positivity
  have huw : 2 * ε / w ^ 2 * T * w ^ 2 = 2 * ε * T := by field_simp
  have h1 : (2 * ε * T) ^ 2 ≤ ε ^ 2 * (w ^ 4 * D2) := by
    have : (2 * ε * T) ^ 2 = ε ^ 2 * (4 * T ^ 2) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    nlinarith
  have h2 : ε ^ 2 * (w ^ 4 * D2) < w ^ 4 := by nlinarith
  have hkey : (2 * ε / w ^ 2 * T) ^ 2 * w ^ 4 < 1 * w ^ 4 := by
    have : (2 * ε / w ^ 2 * T) ^ 2 * w ^ 4 = (2 * ε / w ^ 2 * T * w ^ 2) ^ 2 := by ring
    rw [this, huw]; linarith
  have hu2 : (2 * ε / w ^ 2 * T) ^ 2 < 1 := lt_of_mul_lt_mul_right hkey hw4.le
  nlinarith [sq_nonneg (2 * ε / w ^ 2 * T + 1)]

/-- The bracket in plain variables (`a, b` position, `c, s` direction, `(q0, q1)` base point). -/
lemma bracket_alg_pos (ε a b c s q0 q1 : ℝ) (hsc : c ^ 2 + s ^ 2 = 1)
    (hD : ε ^ 2 * ((a - q0) ^ 2 + (b - q1) ^ 2) < 1) :
    0 < 1 + 2 * ε / (1 + a ^ 2 + b ^ 2) ^ 2 *
      ((-a * s + b * c) * (-(a - q0) * s + (b - q1) * c) -
        (a * c + b * s) * ((a - q0) * c + (b - q1) * s)) := by
  apply bracket_core ε (1 + a ^ 2 + b ^ 2) _ (a ^ 2 + b ^ 2) ((a - q0) ^ 2 + (b - q1) ^ 2)
    (by positivity) _ _ (by positivity) hD
  · have hid : (a ^ 2 + b ^ 2) * ((a - q0) ^ 2 + (b - q1) ^ 2) -
        ((-a * s + b * c) * (-(a - q0) * s + (b - q1) * c) -
          (a * c + b * s) * ((a - q0) * c + (b - q1) * s)) ^ 2 =
        ((a * c + b * s) * (-(a - q0) * s + (b - q1) * c) +
          (-a * s + b * c) * ((a - q0) * c + (b - q1) * s)) ^ 2 +
        ((a ^ 2 + b ^ 2) * ((a - q0) ^ 2 + (b - q1) ^ 2)) * (1 - (c ^ 2 + s ^ 2) ^ 2) := by
      ring
    rw [hsc] at hid
    nlinarith [sq_nonneg ((a * c + b * s) * (-(a - q0) * s + (b - q1) * c) +
          (-a * s + b * c) * ((a - q0) * c + (b - q1) * s))]
  · nlinarith [sq_nonneg (1 - (a ^ 2 + b ^ 2)), sq_nonneg a, sq_nonneg b,
      mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- The bracket is positive once `ε² |z - q|² < 1`. -/
lemma bracket_pos {ε : ℝ} (z : R3) (q0 q1 : ℝ)
    (hD : ε ^ 2 * ((z 0 - q0) ^ 2 + (z 1 - q1) ^ 2) < 1) : 0 < trajBracket ε z q0 q1 :=
  bracket_alg_pos ε (z 0) (z 1) _ _ q0 q1 (Real.cos_sq_add_sin_sq _) hD

/-- With `q = 0`, plain variables: the bracket is at least `1/2` for `0 ≤ ε ≤ 1`. -/
lemma bracket_alg_zero_ge (ε a b c s : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hsc : c ^ 2 + s ^ 2 = 1) :
    1 / 2 ≤ 1 + 2 * ε / (1 + a ^ 2 + b ^ 2) ^ 2 *
      ((-a * s + b * c) * (-(a - 0) * s + (b - 0) * c) -
        (a * c + b * s) * ((a - 0) * c + (b - 0) * s)) := by
  have hw2 : 0 < (1 + a ^ 2 + b ^ 2) ^ 2 := by positivity
  have hAC : (a * c + b * s) ^ 2 + (-a * s + b * c) ^ 2 = a ^ 2 + b ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * hsc
  have hT : -(a ^ 2 + b ^ 2) ≤ (-a * s + b * c) * (-(a - 0) * s + (b - 0) * c) -
      (a * c + b * s) * ((a - 0) * c + (b - 0) * s) := by
    simp only [sub_zero]; nlinarith [sq_nonneg (-a * s + b * c)]
  have h2 : 4 * (a ^ 2 + b ^ 2) ≤ (1 + a ^ 2 + b ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (1 - (a ^ 2 + b ^ 2))]
  set T := (-a * s + b * c) * (-(a - 0) * s + (b - 0) * c) -
      (a * c + b * s) * ((a - 0) * c + (b - 0) * s)
  have huw : 2 * ε / (1 + a ^ 2 + b ^ 2) ^ 2 * T * (1 + a ^ 2 + b ^ 2) ^ 2 = 2 * ε * T := by
    field_simp
  have hlo : -(1 / 2) * (1 + a ^ 2 + b ^ 2) ^ 2 ≤
      2 * ε / (1 + a ^ 2 + b ^ 2) ^ 2 * T * (1 + a ^ 2 + b ^ 2) ^ 2 := by
    rw [huw]
    have : -(2 * ε * (a ^ 2 + b ^ 2)) ≤ 2 * ε * T := by nlinarith
    nlinarith
  have : -(1 / 2) ≤ 2 * ε / (1 + a ^ 2 + b ^ 2) ^ 2 * T := le_of_mul_le_mul_right hlo hw2
  linarith

/-- With `q = 0` and `0 ≤ ε ≤ 1`, the bracket is at least `1/2`. -/
lemma bracket_zero_ge {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (z : R3) :
    1 / 2 ≤ trajBracket ε z 0 0 :=
  bracket_alg_zero_ge ε (z 0) (z 1) _ _ hε hε1 (Real.cos_sq_add_sin_sq _)

/-! ## Elementary bounds along a trajectory -/

lemma abs_sub_le_of_deriv {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hC : ∀ s, |f' s| ≤ C) (a b : ℝ) : |f b - f a| ≤ C * |b - a| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivWithinAt) (fun s _ => by rw [Real.norm_eq_abs]; exact hC s)
    (mem_univ a) (mem_univ b)
  simpa [Real.norm_eq_abs] using h

lemma exp_hundredth_le : Real.exp (1 / 100) ≤ 51 / 50 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 100) (by norm_num) (by norm_num)
  have : (1 : ℝ) / (1 - 1 / 100) ≤ 51 / 50 := by norm_num
  linarith

/-- `E = e^{-μ} ∈ [1, 51/50]` for `μ = boundedHypConfFactor (1/100)`. -/
lemma expFactor_bounds (q : R2) :
    1 ≤ Real.exp (-boundedHypConfFactor (1 / 100) q) ∧
      Real.exp (-boundedHypConfFactor (1 / 100) q) ≤ 51 / 50 := by
  obtain ⟨h1, h2⟩ := boundedHypConfFactor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 100) q
  refine ⟨Real.one_le_exp_iff.mpr (by linarith), ?_⟩
  exact (Real.exp_le_exp.mpr (by linarith)).trans exp_hundredth_le

/-! ## `HasSimpleExitSegments` for the witness -/

/-- **The curved witness is simple.** For `μ = boundedHypConfFactor (1/100)` every trajectory
from `[-1, 1]²` is injective on `[-10, 10]` and lies outside `[-1, 1]²` for `9 ≤ |t| ≤ 10`. -/
theorem boundedHypConfFactor_hasSimpleExitSegments {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField (boundedHypConfFactor (1 / 100)) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (boundedHypConfFactor (1 / 100)))) :
    HasSimpleExitSegments 1 5 hM hK := by
  intro p hp0 hp1
  set γ : ℝ → R3 := fun s => geodesicFlow2D hM hK s p with hγ
  have hE : ∀ s, 1 ≤ Real.exp (-boundedHypConfFactor (1 / 100) (xy2 (γ s))) ∧
      Real.exp (-boundedHypConfFactor (1 / 100) (xy2 (γ s))) ≤ 51 / 50 :=
    fun s => expFactor_bounds _
  have hD := fun q0 q1 s => traj_hasDerivAt hM hK p q0 q1 s
  -- speed bounds and Lipschitz bounds on the coordinates
  have hx_lip : ∀ a b, |(γ b) 0 - (γ a) 0| ≤ 51 / 50 * |b - a| := fun a b =>
    abs_sub_le_of_deriv (fun s => (hD 0 0 s).1) (fun s => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [(hE s).2, Real.abs_cos_le_one ((γ s) 2), abs_nonneg (Real.cos ((γ s) 2)),
        Real.exp_pos (-boundedHypConfFactor (1 / 100) (xy2 (γ s)))]) a b
  have hy_lip : ∀ a b, |(γ b) 1 - (γ a) 1| ≤ 51 / 50 * |b - a| := fun a b =>
    abs_sub_le_of_deriv (fun s => (hD 0 0 s).2.1) (fun s => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [(hE s).2, Real.abs_sin_le_one ((γ s) 2), abs_nonneg (Real.sin ((γ s) 2)),
        Real.exp_pos (-boundedHypConfFactor (1 / 100) (xy2 (γ s)))]) a b
  -- `F_q = ½|γ - q|²` has derivative `G_q`
  have hF : ∀ q0 q1 s, HasDerivAt (fun τ => (1 / 2 : ℝ) * (((γ τ) 0 - q0) ^ 2 + ((γ τ) 1 - q1) ^ 2))
      (Real.exp (-boundedHypConfFactor (1 / 100) (xy2 (γ s))) *
        (((γ s) 0 - q0) * Real.cos ((γ s) 2) + ((γ s) 1 - q1) * Real.sin ((γ s) 2))) s :=
    fun q0 q1 s => by
      have h := ((((hD q0 q1 s).1.sub_const q0).pow 2).add
        (((hD q0 q1 s).2.1.sub_const q1).pow 2)).const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      simp only [γ]; ring
  have h0x : (γ 0) 0 = p 0 := by simp [γ, geodesicFlow2D, odeGlobalFlow_zero]
  have h0y : (γ 0) 1 = p 1 := by simp [γ, geodesicFlow2D, odeGlobalFlow_zero]
  refine ⟨-10, -9, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · -- injectivity
    have key : ∀ t₁ ∈ Icc (-10 : ℝ) 10, ∀ t₂ ∈ Icc (-10 : ℝ) 10, t₁ < t₂ →
        xy2 (γ t₁) = xy2 (γ t₂) → False := by
      intro t₁ ht₁ t₂ ht₂ hlt heq
      have hx12 : (γ t₂) 0 = (γ t₁) 0 := by
        have := congrArg (fun v : R2 => v 0) heq; simpa using this.symm
      have hy12 : (γ t₂) 1 = (γ t₁) 1 := by
        have := congrArg (fun v : R2 => v 1) heq; simpa using this.symm
      set q0 := (γ t₁) 0
      set q1 := (γ t₁) 1
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt
        (fun s _ => (hF q0 q1 s).continuousAt.continuousWithinAt)
        (by simp only [q0, q1, hx12, hy12, sub_self]) (fun s _ => hF q0 q1 s)
      have hG1 : Real.exp (-boundedHypConfFactor (1 / 100) (xy2 (γ t₁))) *
          (((γ t₁) 0 - q0) * Real.cos ((γ t₁) 2) + ((γ t₁) 1 - q1) * Real.sin ((γ t₁) 2)) = 0 := by
        simp [q0, q1]
      obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hc.1
        (fun s _ => (hD q0 q1 s).2.2.continuousAt.continuousWithinAt)
        (hG1.trans hc0.symm) (fun s _ => (hD q0 q1 s).2.2)
      have hξI : ξ ∈ Icc (-10 : ℝ) 10 :=
        ⟨by linarith [hξ.1, ht₁.1], by linarith [hξ.2, hc.2, ht₂.2]⟩
      have hbx := hx_lip t₁ ξ
      have hby := hy_lip t₁ ξ
      have hdist : |ξ - t₁| ≤ 20 := by
        rw [abs_le]; constructor <;> linarith [hξI.1, hξI.2, ht₁.1, ht₁.2]
      have hX : ((γ ξ) 0 - q0) ^ 2 ≤ (51 / 50 * 20) ^ 2 := by
        rw [← sq_abs]; apply pow_le_pow_left₀ (abs_nonneg _)
        exact hbx.trans (by nlinarith)
      have hY : ((γ ξ) 1 - q1) ^ 2 ≤ (51 / 50 * 20) ^ 2 := by
        rw [← sq_abs]; apply pow_le_pow_left₀ (abs_nonneg _)
        exact hby.trans (by nlinarith)
      have hpos := bracket_pos (ε := 1 / 100) (γ ξ) q0 q1 (by nlinarith)
      have hE1 := (hE ξ).1
      have : 0 < Real.exp (-boundedHypConfFactor (1 / 100) (xy2 (γ ξ))) *
          Real.exp (-boundedHypConfFactor (1 / 100) (xy2 (γ ξ))) *
          trajBracket (1 / 100) (γ ξ) q0 q1 := by positivity
      exact this.ne' hξ0
    intro t₁ ht₁ t₂ ht₂ heq
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · exact (key t₁ ht₁ t₂ ht₂ h heq).elim
    · exact h
    · exact (key t₂ ht₂ t₁ ht₁ h heq.symm).elim
  · -- exit
    intro t ht ⟨hx, hy⟩
    set R : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * (((γ τ) 0 - 0) ^ 2 + ((γ τ) 1 - 0) ^ 2)
    set G : ℝ → ℝ := fun s => Real.exp (-boundedHypConfFactor (1 / 100) (xy2 (γ s))) *
        (((γ s) 0 - 0) * Real.cos ((γ s) 2) + ((γ s) 1 - 0) * Real.sin ((γ s) 2))
    have hRd : ∀ s, HasDerivAt R (G s) s := hF 0 0
    have hGd : ∀ s, ∃ d, 1 / 2 ≤ d ∧ HasDerivAt G d s := fun s => by
      refine ⟨_, ?_, (hD 0 0 s).2.2⟩
      have h1 := (hE s).1
      have h2 := bracket_zero_ge (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num) (γ s)
      nlinarith
    -- h(s) = R s - R 0 - G 0 * s - s²/4 is ≥ 0
    set h : ℝ → ℝ := fun s => R s - R 0 - G 0 * s - s ^ 2 / 4
    set h' : ℝ → ℝ := fun s => G s - G 0 - s / 2
    have hhd : ∀ s, HasDerivAt h (h' s) s := fun s => by
      have := (((hRd s).sub_const (R 0)).sub ((hasDerivAt_id s).const_mul (G 0))).sub
        ((hasDerivAt_pow 2 s).div_const 4)
      refine this.congr_deriv ?_
      simp only [h']; ring
    have hh'_mono : Monotone h' := by
      refine monotone_of_deriv_nonneg (fun s => ?_) (fun s => ?_)
      · obtain ⟨_, _, hd⟩ := hGd s
        exact ((hd.sub_const (G 0)).sub ((hasDerivAt_id s).div_const 2)).differentiableAt
      · obtain ⟨d, hd_ge, hd⟩ := hGd s
        have : HasDerivAt h' (d - 1 / 2) s :=
          ((hd.sub_const (G 0)).sub ((hasDerivAt_id s).div_const 2)).congr_deriv (by simp)
        rw [this.deriv]; linarith
    have hh'0 : h' 0 = 0 := by simp [h']
    have hh0 : h 0 = 0 := by simp [h]
    have hcont : Continuous h := continuous_iff_continuousAt.mpr fun s => (hhd s).continuousAt
    have hht : 0 ≤ h t := by
      rcases lt_trichotomy 0 t with h0t | rfl | ht0
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope h h' h0t hcont.continuousOn
          (fun s _ => hhd s)
        have := hh'_mono hc.1.le
        rw [hh'0, hmv, hh0] at this
        have := (div_nonneg_iff.mp this)
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
      · exact hh0.ge
      · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope h h' ht0 hcont.continuousOn
          (fun s _ => hhd s)
        have := hh'_mono hc.2.le
        rw [hh'0, hmv, hh0] at this
        have h3 : 0 < 0 - t := by linarith
        have h4 : (0 - h t) ≤ 0 := by
          have := mul_le_mul_of_nonneg_right this h3.le
          rwa [div_mul_cancel₀ _ h3.ne', zero_mul] at this
        linarith
    -- bounds at time 0 and at time t
    have hR0 : 0 ≤ R 0 := by simp only [R]; positivity
    have hG0 : |G 0| ≤ 51 / 50 * 2 := by
      simp only [G, sub_zero]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hb : |(γ 0) 0 * Real.cos ((γ 0) 2) + (γ 0) 1 * Real.sin ((γ 0) 2)| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, h0x, h0y]
        nlinarith [Real.abs_cos_le_one ((γ 0) 2), Real.abs_sin_le_one ((γ 0) 2),
          abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (Real.cos ((γ 0) 2)),
          abs_nonneg (Real.sin ((γ 0) 2))]
      have := (hE 0).2
      nlinarith [abs_nonneg ((γ 0) 0 * Real.cos ((γ 0) 2) + (γ 0) 1 * Real.sin ((γ 0) 2)),
        Real.exp_pos (-boundedHypConfFactor (1 / 100) (xy2 (γ 0)))]
    have hRt : R t ≤ 1 := by
      have hx2 : ((γ t) 0) ^ 2 ≤ 1 := by
        have : |(γ t) 0| ≤ 1 := by simpa [xy2, mk2, γ] using hx
        nlinarith [abs_nonneg ((γ t) 0), sq_abs ((γ t) 0)]
      have hy2 : ((γ t) 1) ^ 2 ≤ 1 := by
        have : |(γ t) 1| ≤ 1 := by simpa [xy2, mk2, γ] using hy
        nlinarith [abs_nonneg ((γ t) 1), sq_abs ((γ t) 1)]
      simp only [R, sub_zero]; linarith
    have hGt := abs_le.mp hG0
    simp only [h] at hht
    rcases ht with ht | ht
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]

/-! ## The witness capstone -/

/-- **Curved 3D anisotropic Calderón for the witness metric, no X-ray hypothesis.** For
`μ = boundedHypConfFactor (1/100)` (Gaussian curvature `K < 0` on the unit disc), positive `C⁵`
conductivities equal to `1` outside `closedBall 0 R` (`2R < 1`) with equal weak `H¹(Q₁)` DtN maps
agree on `Q₁`. Every geometric hypothesis of `dksu_curved_calderon_3D_simple` is discharged:
curvature, bounds, convexity and escape by `boundedHypConfFactor_satisfies_flow_hypotheses`, order-5
bounds by `boundedHypConfFactor_vecField_boundedContDiff`, simplicity by
`boundedHypConfFactor_hasSimpleExitSegments`. -/
theorem dksu_curved_witness_calderon_3D {R c_min C_max : ℝ} (hRL : 2 * R < 1) (hc_min : 0 < c_min)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 5 c₁) (hc₂ : ContDiff ℝ 5 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hsupp₁ : tsupport (fun x => c₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => c₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (boundedHypConfFactor (1 / 100)) c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (boundedHypConfFactor (1 / 100)) c₂))
    (hdtn : HasEqualWeakH1AnisoDtN zero_lt_one hc_min
      (fun i k => (contDiff_ctaAnisoMatR (n := 0)
        (contDiff_zero.mpr (boundedHypConfFactor_contDiff (1 / 100)).continuous)
        (contDiff_zero.mpr hc₁.continuous) i k).continuous)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0)
        (contDiff_zero.mpr (boundedHypConfFactor_contDiff (1 / 100)).continuous)
        (contDiff_zero.mpr hc₂.continuous) i k).continuous)
      hE₁ hE₂) :
    ∀ x ∈ boxSetND b3 1, c₁ x = c₂ x := by
  obtain ⟨M, K, hM, hK, _, hKneg, hconv, hesc⟩ :=
    boundedHypConfFactor_satisfies_flow_hypotheses (ε := 1 / 100) (L := 1)
      (by norm_num) (by norm_num) zero_lt_one (by norm_num)
  have hesc5 : HasUniformEscapeTime 1 5 hM hK := by
    rw [show (4 : ℝ) * 1 + 1 = 5 by norm_num] at hesc
    exact hesc
  exact dksu_curved_calderon_3D_simple zero_lt_one hRL hc_min
    ((boundedHypConfFactor_contDiff (1 / 100)).of_le le_top)
    (fun x hx y hy => (hKneg x hx y hy).le) hM hK
    (boundedHypConfFactor_vecField_boundedContDiff (by norm_num) 5) hconv hesc5
    (boundedHypConfFactor_hasSimpleExitSegments hM hK) hc₁ hc₂ hc₁pos hc₂pos hsupp₁ hsupp₂
    hE₁ hE₂ hdtn

/-- **The witness capstone is not vacuous.** There is a non-constant positive `C⁵` conductivity
`c = 1 + ½ b` (`b` a bump of radius `1/4`), equal to `1` outside `closedBall 0 (1/4)`, with
`ctaAnisoMatR μ c` uniformly elliptic for `μ = boundedHypConfFactor (1/100)`. -/
theorem dksu_curved_witness_nonvacuous :
    ∃ c : R3 → ℝ, ContDiff ℝ 5 c ∧ (∀ x, 0 < c x) ∧
      tsupport (fun x => c x - 1) ⊆ Metric.closedBall (0 : R3) (1 / 4) ∧
      IsAnisoElliptic (1 / 4) 2 (ctaAnisoMatR (boundedHypConfFactor (1 / 100)) c) ∧
      c 0 ≠ 1 := by
  let b : ContDiffBump (0 : R3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let c : R3 → ℝ := fun x => 1 + (1 / 2) * b x
  have hc_bd : ∀ x, 1 ≤ c x ∧ c x ≤ 3 / 2 := fun x => by
    have h0 := b.nonneg (x := x)
    have h1 := b.le_one (x := x)
    dsimp only [c]; constructor <;> linarith
  have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h1 := Real.add_one_le_exp (-(1 / 2) : ℝ)
    linarith
  refine ⟨c, contDiff_const.add (contDiff_const.mul (b.contDiff)), fun x => by
    linarith [(hc_bd x).1], ?_, ?_, ?_⟩
  · have heq : (fun x => c x - 1) = fun x => (1 / 2 : ℝ) * b x := by
      funext x; simp only [c]; ring
    rw [heq]
    refine (tsupport_mul_subset_right (f := fun _ => (1 / 2 : ℝ)) (g := fun x => b x)).trans ?_
    rw [b.tsupport_eq]
  · intro x
    refine ⟨?_, fun v => ?_⟩
    · ext i k
      by_cases hik : i = k
      · subst hik; simp [Matrix.transpose_apply, ctaAnisoMatR_apply_eq]
      · simp [Matrix.transpose_apply, ctaAnisoMatR_apply_eq, hik, Ne.symm hik]
    · have hdot : dotProduct v ((ctaAnisoMatR (boundedHypConfFactor (1 / 100)) c x).mulVec v) =
          c x * Real.exp (2 * boundedHypConfFactor (1 / 100) (yz2 x)) * v 0 ^ 2 +
            c x * v 1 ^ 2 + c x * v 2 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ctaAnisoMatR]; ring
      have hsum : ∑ i : Fin 3, v i ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Fin.sum_univ_three _
      rw [hdot, hsum]
      obtain ⟨hμ_lo, hμ_hi⟩ :=
        boundedHypConfFactor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 100) (yz2 x)
      have he_lo : (1 / 2 : ℝ) ≤ Real.exp (2 * boundedHypConfFactor (1 / 100) (yz2 x)) :=
        hexp_lo.trans (Real.exp_le_exp.mpr (by linarith))
      have he_hi : Real.exp (2 * boundedHypConfFactor (1 / 100) (yz2 x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      obtain ⟨hc_lo, hc_hi⟩ := hc_bd x
      have hce_lo : (1 / 4 : ℝ) ≤ c x * Real.exp (2 * boundedHypConfFactor (1 / 100) (yz2 x)) := by
        nlinarith
      have hce_hi : c x * Real.exp (2 * boundedHypConfFactor (1 / 100) (yz2 x)) ≤ 2 := by
        nlinarith
      constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · have : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp only [c, this]; norm_num

end MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D
