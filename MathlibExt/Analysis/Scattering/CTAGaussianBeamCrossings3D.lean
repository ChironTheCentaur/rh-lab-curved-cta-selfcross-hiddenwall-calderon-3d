/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D

/-!
# Self-crossings of a geodesic segment are finite and transversal (DKLS gluing, piece G3)

Let `γ(t) = xy2 (φ_t p)` be a trajectory of the conformal geodesic flow `geodesicFlow2D` on the
unit-sphere bundle coordinates `(x, y, θ)`. Its velocity is `e^{-μ(γ)} (cos θ, sin θ)`.

A *crossing* on `[a, b]` is a pair `t₁ < t₂` in `[a, b]` with `γ t₁ = γ t₂`. We prove:

* there are only finitely many crossings (`crossingSet_finite`);
* the crossing parameters are uniformly separated: `t₂ - t₁ > ε` for one `ε > 0`
  (`exists_crossing_gap`);
* every crossing is transversal: the two velocities are linearly independent, equivalently
  `sin (θ t₂ - θ t₁) ≠ 0` (`crossing_transversal`, `crossing_sin_ne_zero`).

The only hypothesis is `NoShortPeriod γ a b`: `γ` has no period in `(0, b - a]`. A crossing with
equal directions would make `γ` periodic (translation symmetry `θ ↦ θ + 2πn` of the flow); a
crossing with opposite directions is impossible outright (reversal symmetry `θ ↦ θ + π` of the flow
sends `φ_t` to `φ_{-t}`, which forces `θ = θ + π (mod 2π)` at the midpoint parameter). Transversal
crossings are isolated (the map `(t₁, t₂) ↦ γ t₁ - γ t₂` has injective derivative there), and the
separated crossings form a compact set, so they are finite.

`noShortPeriod_of_nonTrapping`: a trajectory that starts in a set `S` and stays outside `S` for all
`t ≥ b'` has no period at all; this is the form used by the DKLS wiring (G5).

Known mathematics (Dos Santos Ferreira-Kurylev-Lassas-Salo 2016, Sec. 3); formalization only.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D

open Real Set Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEscape3D

/-! ## Reversal symmetry of a global ODE flow -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If `W (x + v) = -W x` for all `x`, then `φ t (x + v) = φ (-t) x + v`. -/
theorem odeGlobalFlow_add_const_of_neg {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) {v : E}
    (hrev : ∀ x, W (x + v) = -W x) (t : ℝ) (x : E) :
    odeGlobalFlow hM hK t (x + v) = odeGlobalFlow hM hK (-t) x + v := by
  let γ : ℝ → E := fun u => odeGlobalFlow hM hK (-u) x + v
  have h0 : γ 0 = x + v := by simp [γ, odeGlobalFlow_zero]
  have hd : ∀ u : ℝ, HasDerivAt γ (W (γ u)) u := fun u => by
    have h1 := ((odeGlobalFlow_hasDerivAt hM hK x (-u)).scomp u (hasDerivAt_neg u)).add_const v
    have h2 : W (γ u) = (-1 : ℝ) • W (odeGlobalFlow hM hK (-u) x) := by
      simp only [γ, hrev, neg_one_smul]
    rw [h2]
    exact h1
  exact (odeGlobalFlow_unique hM hK h0 hd t).symm

end Flow

/-! ## Angle symmetries of the geodesic vector field -/

lemma xy2_add_angle (q : R3) (θ : ℝ) : xy2 (q + mk3 0 0 θ) = xy2 q := by
  ext j; fin_cases j <;> simp [xy2, mk2, mk3]

lemma add_angle_apply_two (q : R3) (θ : ℝ) : (q + mk3 0 0 θ) 2 = q 2 + θ := by simp [mk3]

lemma geodesicVecField_add_two_pi_mul (μ : R2 → ℝ) (n : ℤ) (q : R3) :
    geodesicVecField μ (q + mk3 0 0 (n * (2 * π))) = geodesicVecField μ q := by
  unfold geodesicVecField
  rw [xy2_add_angle, add_angle_apply_two, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

lemma geodesicVecField_add_pi_add_two_pi_mul (μ : R2 → ℝ) (n : ℤ) (q : R3) :
    geodesicVecField μ (q + mk3 0 0 (π + n * (2 * π))) = -geodesicVecField μ q := by
  unfold geodesicVecField
  rw [xy2_add_angle, add_angle_apply_two, ← add_assoc, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
  ext j; fin_cases j <;> simp [mk3]; ring

/-! ## Trajectories -/

section Trajectory

variable {μ : R2 → ℝ} {M K : ℝ≥0}

/-- Crossing parameters of a curve on `[a, b]`: pairs `t₁ < t₂` with `γ t₁ = γ t₂`. -/
def crossingSet (γ : ℝ → R2) (a b : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b ∧ q.1 < q.2 ∧ γ q.1 = γ q.2}

/-- `γ` has no period in `(0, b - a]`. -/
def NoShortPeriod (γ : ℝ → R2) (a b : ℝ) : Prop :=
  ∀ P : ℝ, 0 < P → P ≤ b - a → ∃ t, γ (t + P) ≠ γ t

/-- **Non-trapping excludes periods.** If `γ 0 ∈ S` and `γ t ∉ S` for all `t ≥ b'`, then `γ` has
no positive period; in particular `NoShortPeriod γ a b` for all `a, b`. -/
theorem noShortPeriod_of_nonTrapping {γ : ℝ → R2} {S : Set R2} {b' : ℝ} (h0 : γ 0 ∈ S)
    (hout : ∀ t, b' ≤ t → γ t ∉ S) (a b : ℝ) : NoShortPeriod γ a b := by
  intro P hP _
  by_contra hcon
  push Not at hcon
  have hn : ∀ n : ℕ, γ (n * P) = γ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hcon, ih]
  obtain ⟨n, hn'⟩ := exists_nat_ge (b' / P)
  have hle : b' ≤ n * P := by
    rw [div_le_iff₀ hP] at hn'
    exact hn'
  exact hout _ hle (by rw [hn n]; exact h0)

variable (hM : ∀ q, ‖geodesicVecField μ q‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))

/-- Velocity of a trajectory: `γ'(t) = e^{-μ(γ t)} (cos θ, sin θ)`. -/
theorem hasDerivAt_traj (p : R3) (t : ℝ) :
    HasDerivAt (fun s => xy2 (geodesicFlow2D hM hK s p))
      (mk2 (Real.exp (-μ (xy2 (geodesicFlow2D hM hK t p))) *
          Real.cos ((geodesicFlow2D hM hK t p) 2))
        (Real.exp (-μ (xy2 (geodesicFlow2D hM hK t p))) *
          Real.sin ((geodesicFlow2D hM hK t p) 2))) t := by
  have hd := odeGlobalFlow_hasDerivAt hM hK p t
  have hxy : HasFDerivAt xy2 (fderiv ℝ xy2 (geodesicFlow2D hM hK t p))
      (geodesicFlow2D hM hK t p) :=
    ((contDiff_xy2.differentiable (by simp)) _).hasFDerivAt
  have h := hxy.comp_hasDerivAt t hd
  -- `xy2` is linear, so its derivative is itself
  have hlin : ∀ q v : R3, fderiv ℝ xy2 q v = xy2 v := by
    intro q v
    have hL : xy2 = fun w : R3 => mk2 (w 0) (w 1) := rfl
    have hcl : HasFDerivAt (fun w : R3 => mk2 (w 0) (w 1))
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 2 =>
            (EuclideanSpace.proj (𝕜 := ℝ) (![0, 1] i : Fin 3) : R3 →L[ℝ] ℝ))) q := by
      have : (fun w : R3 => mk2 (w 0) (w 1)) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i : Fin 2 =>
              (EuclideanSpace.proj (𝕜 := ℝ) (![0, 1] i : Fin 3) : R3 →L[ℝ] ℝ)) := by
        funext w; ext j; fin_cases j <;> rfl
      rw [this]
      exact ContinuousLinearMap.hasFDerivAt _
    rw [hL, hcl.fderiv]
    ext j; fin_cases j <;> rfl
  rw [hlin] at h
  refine h.congr_deriv ?_
  ext j; fin_cases j <;> simp [xy2, mk2, geodesicVecField, mk3, geodesicFlow2D]

theorem deriv_traj (p : R3) (t : ℝ) :
    deriv (fun s => xy2 (geodesicFlow2D hM hK s p)) t =
      mk2 (Real.exp (-μ (xy2 (geodesicFlow2D hM hK t p))) *
          Real.cos ((geodesicFlow2D hM hK t p) 2))
        (Real.exp (-μ (xy2 (geodesicFlow2D hM hK t p))) *
          Real.sin ((geodesicFlow2D hM hK t p) 2)) :=
  (hasDerivAt_traj hM hK p t).deriv

theorem contDiff_traj (p : R3) : ContDiff ℝ 1 (fun s => xy2 (geodesicFlow2D hM hK s p)) :=
  (contDiff_xy2.of_le le_top).comp (odeGlobalFlow_contDiff_one_time hM hK p)

theorem deriv_traj_ne_zero (p : R3) (t : ℝ) :
    deriv (fun s => xy2 (geodesicFlow2D hM hK s p)) t ≠ 0 := by
  rw [deriv_traj]
  intro h
  have h0 := congrArg (fun v : R2 => v 0) h
  have h1 := congrArg (fun v : R2 => v 1) h
  simp only [mk2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.zero_apply] at h0 h1
  have hpos := Real.exp_pos (-μ (xy2 (geodesicFlow2D hM hK t p)))
  have hc := (mul_eq_zero.mp h0).resolve_left hpos.ne'
  have hs := (mul_eq_zero.mp h1).resolve_left hpos.ne'
  have := Real.sin_sq_add_cos_sq ((geodesicFlow2D hM hK t p) 2)
  rw [hc, hs] at this
  norm_num at this

/-- **Uniform gap.** There is `ε > 0` with `t₂ - t₁ > ε` for every crossing `(t₁, t₂)` on
`[a, b]`. No hypothesis beyond the flow is needed. -/
theorem exists_crossing_gap (p : R3) (a b : ℝ) :
    ∃ ε > 0, ∀ q ∈ crossingSet (fun t => xy2 (geodesicFlow2D hM hK t p)) a b, ε < q.2 - q.1 := by
  obtain ⟨ε, hε, hinj⟩ := exists_injOn_short (contDiff_traj hM hK p)
    (deriv_traj_ne_zero hM hK p) a b
  refine ⟨ε, hε, fun q hq => ?_⟩
  obtain ⟨h1, h2, hlt, heq⟩ := hq
  by_contra hle
  push Not at hle
  have := hinj q.1 q.2 h1.1 h2.2 hle ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ heq
  exact hlt.ne this

/-- At a crossing the phase-space points differ by a multiple of `π` in the angle when the
directions are parallel. -/
lemma flow_eq_add_angle {p : R3} {t₁ t₂ : ℝ}
    (hγ : xy2 (geodesicFlow2D hM hK t₁ p) = xy2 (geodesicFlow2D hM hK t₂ p)) (θ : ℝ)
    (hθ : (geodesicFlow2D hM hK t₂ p) 2 = (geodesicFlow2D hM hK t₁ p) 2 + θ) :
    geodesicFlow2D hM hK t₂ p = geodesicFlow2D hM hK t₁ p + mk3 0 0 θ := by
  have h0 := congrArg (fun v : R2 => v 0) hγ
  have h1 := congrArg (fun v : R2 => v 1) hγ
  simp only [xy2_apply_0, xy2_apply_1] at h0 h1
  ext j; fin_cases j
  · simp [mk3, h0]
  · simp [mk3, h1]
  · simp [mk3, hθ]

/-- **Crossings are transversal (angle form).** Under `NoShortPeriod`, every crossing has
`sin (θ t₂ - θ t₁) ≠ 0`. -/
theorem crossing_sin_ne_zero {p : R3} {a b : ℝ}
    (hnp : NoShortPeriod (fun t => xy2 (geodesicFlow2D hM hK t p)) a b) :
    ∀ q ∈ crossingSet (fun t => xy2 (geodesicFlow2D hM hK t p)) a b,
      Real.sin ((geodesicFlow2D hM hK q.2 p) 2 - (geodesicFlow2D hM hK q.1 p) 2) ≠ 0 := by
  rintro ⟨t₁, t₂⟩ ⟨h1, h2, hlt, hγ⟩ hsin
  simp only at h1 h2 hlt hγ hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  set P := t₂ - t₁ with hP
  have hPpos : 0 < P := by rw [hP]; linarith
  rcases Int.even_or_odd' k with ⟨n, hn | hn⟩
  · -- equal directions: `γ` would have period `P`
    have hc : geodesicFlow2D hM hK t₂ p =
        geodesicFlow2D hM hK t₁ p + mk3 0 0 ((n : ℝ) * (2 * π)) := by
      refine flow_eq_add_angle hM hK hγ _ ?_
      have : ((n : ℝ) * (2 * π)) = (k : ℝ) * π := by rw [hn]; push_cast; ring
      rw [this, hk]; ring
    obtain ⟨t, ht⟩ := hnp P hPpos (by linarith [h1.1, h2.2])
    apply ht
    have hshift : ∀ s, geodesicFlow2D hM hK (s + t₂) p =
        geodesicFlow2D hM hK (s + t₁) p + mk3 0 0 ((n : ℝ) * (2 * π)) := by
      intro s
      unfold geodesicFlow2D at hc ⊢
      rw [odeGlobalFlow_add, hc,
        odeGlobalFlow_add_const hM hK (geodesicVecField_add_two_pi_mul μ n), odeGlobalFlow_add]
    have := hshift (t - t₁)
    simp only at this ⊢
    rw [show t + P = t - t₁ + t₂ by rw [hP]; ring, this, xy2_add_angle,
      show t - t₁ + t₁ = t by ring]
  · -- opposite directions: impossible by reversal symmetry
    have hc : geodesicFlow2D hM hK t₂ p =
        geodesicFlow2D hM hK t₁ p + mk3 0 0 (π + (n : ℝ) * (2 * π)) := by
      refine flow_eq_add_angle hM hK hγ _ ?_
      have : (π + (n : ℝ) * (2 * π)) = (k : ℝ) * π := by rw [hn]; push_cast; ring
      rw [this, hk]; ring
    have hmid : geodesicFlow2D hM hK (-(P / 2) + t₂) p =
        geodesicFlow2D hM hK (P / 2 + t₁) p + mk3 0 0 (π + (n : ℝ) * (2 * π)) := by
      unfold geodesicFlow2D at hc ⊢
      rw [odeGlobalFlow_add, hc,
        odeGlobalFlow_add_const_of_neg hM hK (geodesicVecField_add_pi_add_two_pi_mul μ n), neg_neg,
        ← odeGlobalFlow_add]
    rw [show -(P / 2) + t₂ = P / 2 + t₁ by rw [hP]; ring] at hmid
    have h2c := congrArg (fun v : R3 => v 2) hmid
    simp only [add_angle_apply_two] at h2c
    have hzero : π + (n : ℝ) * (2 * π) = 0 := by linarith
    have : (2 * (n : ℝ) + 1) * π = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h
      omega
    · exact Real.pi_ne_zero h

/-- Two unit-direction vectors with `sin (θ₂ - θ₁) ≠ 0` are linearly independent. -/
lemma linearIndependent_of_sin_ne_zero {e₁ e₂ θ₁ θ₂ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hs : Real.sin (θ₂ - θ₁) ≠ 0) :
    LinearIndependent ℝ ![mk2 (e₁ * Real.cos θ₁) (e₁ * Real.sin θ₁),
      mk2 (e₂ * Real.cos θ₂) (e₂ * Real.sin θ₂)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg (fun v : R2 => v 0) hst
  have h1 := congrArg (fun v : R2 => v 1) hst
  simp only [mk2, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, PiLp.zero_apply, smul_eq_mul] at h0 h1
  rw [Real.sin_sub] at hs
  have hA : s * e₁ * (Real.sin θ₂ * Real.cos θ₁ - Real.cos θ₂ * Real.sin θ₁) = 0 := by
    linear_combination Real.sin θ₂ * h0 - Real.cos θ₂ * h1
  have hB : t * e₂ * (Real.sin θ₂ * Real.cos θ₁ - Real.cos θ₂ * Real.sin θ₁) = 0 := by
    linear_combination Real.cos θ₁ * h1 - Real.sin θ₁ * h0
  have hs' : s * e₁ = 0 := (mul_eq_zero.mp hA).resolve_right hs
  have ht' : t * e₂ = 0 := (mul_eq_zero.mp hB).resolve_right hs
  exact ⟨(mul_eq_zero.mp hs').resolve_right he₁.ne', (mul_eq_zero.mp ht').resolve_right he₂.ne'⟩

/-- **Crossings are transversal.** Under `NoShortPeriod`, the two velocities at every crossing are
linearly independent. -/
theorem crossing_transversal {p : R3} {a b : ℝ}
    (hnp : NoShortPeriod (fun t => xy2 (geodesicFlow2D hM hK t p)) a b) :
    ∀ q ∈ crossingSet (fun t => xy2 (geodesicFlow2D hM hK t p)) a b,
      LinearIndependent ℝ ![deriv (fun t => xy2 (geodesicFlow2D hM hK t p)) q.1,
        deriv (fun t => xy2 (geodesicFlow2D hM hK t p)) q.2] := by
  intro q hq
  rw [deriv_traj, deriv_traj]
  exact linearIndependent_of_sin_ne_zero (Real.exp_pos _) (Real.exp_pos _)
    (crossing_sin_ne_zero hM hK hnp q hq)

/-- **Crossings are finite.** Under `NoShortPeriod`, a trajectory crosses itself only finitely
many times on `[a, b]`. -/
theorem crossingSet_finite {p : R3} {a b : ℝ}
    (hnp : NoShortPeriod (fun t => xy2 (geodesicFlow2D hM hK t p)) a b) :
    (crossingSet (fun t => xy2 (geodesicFlow2D hM hK t p)) a b).Finite := by
  set γ : ℝ → R2 := fun t => xy2 (geodesicFlow2D hM hK t p) with hγdef
  set C := crossingSet γ a b with hCdef
  obtain ⟨ε, hε, hgap⟩ := exists_crossing_gap hM hK p a b
  have hγc : Continuous γ := (contDiff_traj hM hK p).continuous
  -- `C` is compact: it is the closed set of `ε`-separated crossings
  have hCeq : C = {q : ℝ × ℝ | q ∈ Icc a b ×ˢ Icc a b ∧ ε ≤ q.2 - q.1 ∧ γ q.1 = γ q.2} := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨hq.1, hq.2.1⟩, (hgap q hq).le, hq.2.2.2⟩
    · rintro ⟨⟨h1, h2⟩, hle, heq⟩
      exact ⟨h1, h2, by linarith, heq⟩
  have hcomp : IsCompact C := by
    rw [hCeq]
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ fun q hq => hq.1
    exact (isClosed_Icc.prod isClosed_Icc).inter
      ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
        (isClosed_eq (hγc.comp continuous_fst) (hγc.comp continuous_snd)))
  -- each crossing is isolated
  refine hcomp.finite (isDiscrete_iff_nhdsNE.mpr fun q hq => ?_)
  rw [Filter.inf_principal_eq_bot]
  set v₁ := deriv γ q.1
  set v₂ := deriv γ q.2
  have hli : LinearIndependent ℝ ![v₁, v₂] := crossing_transversal hM hK hnp q hq
  let f' : ℝ × ℝ →L[ℝ] R2 :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight v₁).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
      ((1 : ℝ →L[ℝ] ℝ).smulRight v₂).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hf'apply : ∀ z : ℝ × ℝ, f' z = z.1 • v₁ + (-z.2) • v₂ := by
    intro z; simp [f', sub_eq_add_neg]
  have hF : HasFDerivAt (fun z : ℝ × ℝ => γ z.1 - γ z.2) f' q := by
    have hd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
      ((contDiff_traj hM hK p).differentiable one_ne_zero t).hasDerivAt
    exact ((hd q.1).hasFDerivAt.comp q hasFDerivAt_fst).sub
      ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd)
  have hinj : Function.Injective f' := by
    intro z w hzw
    have hz : f' (z - w) = 0 := by rw [map_sub, hzw, sub_self]
    rw [hf'apply] at hz
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp hli _ _ hz
    simp only [Prod.fst_sub, Prod.snd_sub, neg_sub] at h1 h2
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2).symm
  obtain ⟨Kf, -, hKf⟩ := (f' : ℝ × ℝ →ₗ[ℝ] R2).injective_iff_antilipschitz.mp hinj
  have hev := hF.eventually_ne (c := (0 : R2)) ⟨Kf, hKf⟩
  filter_upwards [hev] with z hz hzC
  exact hz (sub_eq_zero.mpr hzC.2.2.2)

end Trajectory

end MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossings3D
