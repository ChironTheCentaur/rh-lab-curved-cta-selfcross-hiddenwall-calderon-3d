/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

/-!
# A product metric with non-constant Gauss curvature is not conformally flat (`AH103`, part 4)

Let `g₀ = dx₀² + E(x₁, x₂) (dx₁² + dx₂²)` on an open box `U ⊆ ℝ³`, `E > 0`. If there is a `C³` map
`G : ℝ³ → ℝ³` with `DGᵀ DG = s g₀` on `U`, `s > 0` (that is, `g₀` is conformal on `U` to the
pull-back of the flat metric), then the Gauss curvature
`K = -(ΔE / E² - |∇E|² / E³) / 2` of `E (dx₁² + dx₂²)` is constant on `U`
(`curvature_const_of_conformal_chart`).

This replaces the Cotton tensor (whose components for `g₀` are `± ∂ₐK / 2`) by a direct argument.
With `ρ = s^{-1/2}`, each of the four functions `v = ρ, ρG₁, ρG₂, ρG₃` satisfies
`∂₀∂_b v = 0` (`b = 1, 2`) and `∂₀²v - K v = (∂₁² + ∂₂²)v / (2E)`. If `K` takes two values, both
equations force `∂₀v = 0`, so `∂₀G = 0`, which contradicts `|∂₀G|² = s > 0`.

`no_conformal_chart_bowl` applies this to `E = e^{2μ}`, `μ = -ε / (1 + x₁² + x₂²)`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D

open Set Filter Topology

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate vector `eᵢ`. -/
noncomputable abbrev ce (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The partial derivative `∂ᵢ f`. -/
noncomputable def pd (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (ce i)

/-! ## Calculus of partial derivatives on an open set -/

section Calculus

variable {U : Set E3} {f g : E3 → ℝ} {x : E3}

lemma pd_congr (hU : IsOpen U) (h : EqOn f g U) (i : Fin 3) : EqOn (pd i f) (pd i g) U :=
  fun x hx => by
    have : f =ᶠ[𝓝 x] g := eventually_of_mem (hU.mem_nhds hx) h
    unfold pd; rw [this.fderiv_eq]

lemma pd_mul (i : Fin 3) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  unfold pd
  rw [show (fun y => f y * g y) = f * g from rfl, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma pd_add (i : Fin 3) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  unfold pd
  rw [show (fun y => f y + g y) = f + g from rfl, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; simp

lemma pd_const_mul (i : Fin 3) (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => c * f y) x = c * pd i f x := by
  unfold pd; rw [(hf.hasFDerivAt.const_mul c).fderiv]; simp

lemma pd_const (i : Fin 3) (c : ℝ) : pd i (fun _ => c) x = 0 := by simp [pd]

lemma pd_sum (i : Fin 3) {F : Fin 3 → E3 → ℝ} (hF : ∀ a, DifferentiableAt ℝ (F a) x) :
    pd i (fun y => ∑ a, F a y) x = ∑ a, pd i (F a) x := by
  unfold pd
  rw [(HasFDerivAt.fun_sum fun a _ => (hF a).hasFDerivAt).fderiv]; simp

lemma contDiffAt_pd {n : ℕ} (i : Fin 3) (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) :
    ContDiffAt ℝ n (pd i f) x := by
  have h : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  exact h.clm_apply contDiffAt_const

lemma pd_comm (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) : pd i (pd j f) x = pd j (pd i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have key : ∀ k l : Fin 3, pd k (pd l f) x = fderiv ℝ (fderiv ℝ f) x (ce k) (ce l) := by
    intro k l
    unfold pd
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (ce l) x)).fderiv
    rw [this]; simp
  rw [key, key]; exact hsym _ _

end Calculus

/-! ## Expansion in an orthogonal frame -/

/-- Three pairwise orthogonal vectors `e₀, e₁, e₂` of `ℝ³` with squared lengths `h m ≠ 0` resolve
the identity: `∑ₘ (e_m)ₐ (e_m)_b / h m = δ_ab`. -/
lemma frame_resolution {e : Fin 3 → Fin 3 → ℝ} {h : Fin 3 → ℝ} (hh : ∀ m, h m ≠ 0)
    (ho : ∀ m n, ∑ a, e m a * e n a = if m = n then h m else 0) (a b : Fin 3) :
    ∑ m, e m a * e m b / h m = if a = b then 1 else 0 := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of e
  have h1 : (Matrix.diagonal fun m => (h m)⁻¹) * M * M.transpose = 1 := by
    ext m n
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, ho, Matrix.one_apply]
    split_ifs
    · exact inv_mul_cancel₀ (hh m)
    · simp
  have h2 := mul_eq_one_comm.mp h1
  have h3 := congrFun (congrFun h2 b) a
  rw [Matrix.mul_apply] at h3
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, M, Matrix.of_apply,
    Matrix.one_apply] at h3
  rw [show (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 by simp [eq_comm], ← h3]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma frame_expand {e : Fin 3 → Fin 3 → ℝ} {h : Fin 3 → ℝ} (hh : ∀ m, h m ≠ 0)
    (ho : ∀ m n, ∑ a, e m a * e n a = if m = n then h m else 0) (w : Fin 3 → ℝ) (b : Fin 3) :
    w b = ∑ m, (∑ a, w a * e m a) / h m * e m b := by
  have h1 : ∑ a, w a * (∑ m, e m a * e m b / h m) = w b := by
    simp [frame_resolution hh ho]
  rw [← h1]
  simp only [Fin.sum_univ_three]; ring

lemma frame_dot {e : Fin 3 → Fin 3 → ℝ} {h : Fin 3 → ℝ} (hh : ∀ m, h m ≠ 0)
    (ho : ∀ m n, ∑ a, e m a * e n a = if m = n then h m else 0) (w z : Fin 3 → ℝ) :
    ∑ a, w a * z a = ∑ m, (∑ a, w a * e m a) * (∑ a, z a * e m a) / h m := by
  have h1 : ∀ a, w a * z a = w a * ∑ m, (∑ a, z a * e m a) / h m * e m a := fun a => by
    rw [← frame_expand hh ho z a]
  simp_rw [h1]
  simp only [Fin.sum_univ_three]; ring

/-! ## The jets of a conformal chart -/

section Chart

variable {U : Set E3} {G : Fin 3 → E3 → ℝ} {s E : E3 → ℝ} {x : E3}

/-- `DGᵀ DG = s · diag(1, E, E)` on `U`, with `s, E > 0`, `E` independent of `x₀`: `G` is a
conformal chart into flat `ℝ³` for the product metric `dx₀² + E (dx₁² + dx₂²)`. -/
structure IsConformalChart (U : Set E3) (G : Fin 3 → E3 → ℝ) (s E : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ∀ a, ContDiff ℝ 3 (G a)
  smooth_s : ∀ x ∈ U, ContDiffAt ℝ 2 s x
  smooth_E : ∀ x ∈ U, ContDiffAt ℝ 2 E x
  s_pos : ∀ x ∈ U, 0 < s x
  E_pos : ∀ x ∈ U, 0 < E x
  E_zero : ∀ x ∈ U, pd 0 E x = 0
  conf : ∀ x ∈ U, ∀ i j, ∑ a, pd i (G a) x * pd j (G a) x =
    if i = j then (if i = 0 then s x else s x * E x) else 0

/-- `q i j m = ∂ᵢ∂ⱼG · ∂ₘG`, the Christoffel symbols of the first kind of `DGᵀ DG`. -/
noncomputable def q (G : Fin 3 → E3 → ℝ) (i j m : Fin 3) (x : E3) : ℝ :=
  ∑ a, pd i (pd j (G a)) x * pd m (G a) x

variable (h : IsConformalChart U G s E)

include h

lemma c2 (a i : Fin 3) (x : E3) : ContDiffAt ℝ 2 (pd i (G a)) x :=
  contDiffAt_pd (n := 2) i (by exact_mod_cast (h.smooth a).contDiffAt)

lemma c1 (a i j : Fin 3) (x : E3) : ContDiffAt ℝ 1 (pd i (pd j (G a))) x :=
  contDiffAt_pd (n := 1) i (by exact_mod_cast c2 h a j x)

lemma q_symm (i j m : Fin 3) (x : E3) : q G i j m x = q G j i m x := by
  unfold q
  exact Finset.sum_congr rfl fun a _ => by
    rw [pd_comm ((h.smooth a).contDiffAt.of_le (by norm_num)) i j]

lemma d1 (hx : x ∈ U) (k i j : Fin 3) : q G k i j x + q G k j i x =
    pd k (fun x => if i = j then (if i = 0 then s x else s x * E x) else 0) x := by
  rw [← pd_congr h.isOpen (fun y hy => h.conf y hy i j) k hx]
  rw [pd_sum k (F := fun a y => pd i (G a) y * pd j (G a) y) fun a =>
    ((c2 h a i x).differentiableAt (by norm_num)).mul ((c2 h a j x).differentiableAt (by norm_num))]
  unfold q
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_mul k ((c2 h a i x).differentiableAt (by norm_num))
    ((c2 h a j x).differentiableAt (by norm_num))]
  ring

/-- The Christoffel symbols in terms of the first derivatives of `s` and `E`. -/
lemma q_values (hx : x ∈ U) :
    q G 0 0 0 x = pd 0 s x / 2 ∧ q G 0 0 1 x = -pd 1 s x / 2 ∧ q G 0 0 2 x = -pd 2 s x / 2 ∧
    q G 0 1 0 x = pd 1 s x / 2 ∧ q G 0 1 1 x = pd 0 s x * E x / 2 ∧ q G 0 1 2 x = 0 ∧
    q G 0 2 0 x = pd 2 s x / 2 ∧ q G 0 2 1 x = 0 ∧ q G 0 2 2 x = pd 0 s x * E x / 2 ∧
    q G 1 1 0 x = -(pd 0 s x * E x) / 2 ∧
    q G 1 1 1 x = (pd 1 s x * E x + s x * pd 1 E x) / 2 ∧
    q G 1 1 2 x = -(pd 2 s x * E x + s x * pd 2 E x) / 2 ∧
    q G 1 2 0 x = 0 ∧ q G 1 2 1 x = (pd 2 s x * E x + s x * pd 2 E x) / 2 ∧
    q G 1 2 2 x = (pd 1 s x * E x + s x * pd 1 E x) / 2 ∧
    q G 2 2 0 x = -(pd 0 s x * E x) / 2 ∧
    q G 2 2 1 x = -(pd 1 s x * E x + s x * pd 1 E x) / 2 ∧
    q G 2 2 2 x = (pd 2 s x * E x + s x * pd 2 E x) / 2 := by
  have hs := (h.smooth_s x hx).differentiableAt (by norm_num)
  have hE := (h.smooth_E x hx).differentiableAt (by norm_num)
  have hsE : ∀ k, pd k (fun x => s x * E x) x = pd k s x * E x + s x * pd k E x :=
    fun k => pd_mul k hs hE
  have hE0 := h.E_zero x hx
  have H : ∀ k i j : Fin 3, _ := fun k i j => d1 h hx k i j
  have S : ∀ i j m : Fin 3, _ := fun i j m => q_symm h i j m x
  have a00 : ∀ k, q G k 0 0 x = pd k s x / 2 := fun k => by
    have := H k 0 0; simp only [ite_true] at this
    change _ = pd k s x at this; linarith
  have a11 : ∀ k, q G k 1 1 x = (pd k s x * E x + s x * pd k E x) / 2 := fun k => by
    have := H k 1 1; simp only [reduceIte, Fin.isValue, one_ne_zero] at this
    rw [hsE] at this; linarith
  have a22 : ∀ k, q G k 2 2 x = (pd k s x * E x + s x * pd k E x) / 2 := fun k => by
    have := H k 2 2; simp only [reduceIte, Fin.isValue, Fin.reduceEq] at this
    rw [hsE] at this; linarith
  have a01 : ∀ k, q G k 0 1 x + q G k 1 0 x = 0 := fun k => by
    have := H k 0 1; simpa [pd_const] using this
  have a02 : ∀ k, q G k 0 2 x + q G k 2 0 x = 0 := fun k => by
    have := H k 0 2; simpa [pd_const] using this
  have a12 : ∀ k, q G k 1 2 x + q G k 2 1 x = 0 := fun k => by
    have := H k 1 2; simpa [pd_const] using this
  have b0 := a00 0; have b1 := a00 1; have b2 := a00 2
  have c0 := a11 0; have c1 := a11 1; have c2 := a11 2
  have d0 := a22 0; have d1 := a22 1; have d2 := a22 2
  have e0 := a01 0; have e1 := a01 1; have e2 := a01 2
  have f0 := a02 0; have f1 := a02 1; have f2 := a02 2
  have g0 := a12 0; have g1 := a12 1; have g2 := a12 2
  rw [hE0] at c0 d0
  have s1 := S 0 1; have s2 := S 0 2; have s3 := S 1 2
  have s10 := s1 0; have s11 := s1 1; have s12 := s1 2
  have s20 := s2 0; have s21 := s2 1; have s22 := s2 2
  have s30 := s3 0; have s31 := s3 1; have s32 := s3 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The Gauss equation: third derivatives of `G` cancel. -/
lemma gauss (x : E3) (i j l m : Fin 3) :
    pd l (q G i j m) x - pd j (q G i l m) x =
      ∑ a, pd i (pd j (G a)) x * pd l (pd m (G a)) x -
        ∑ a, pd i (pd l (G a)) x * pd j (pd m (G a)) x := by
  have hd : ∀ i j l m : Fin 3, pd l (q G i j m) x = ∑ a, (pd l (pd i (pd j (G a))) x *
      pd m (G a) x + pd i (pd j (G a)) x * pd l (pd m (G a)) x) := fun i j l m => by
    unfold q
    rw [pd_sum l (F := fun a y => pd i (pd j (G a)) y * pd m (G a) y) fun a =>
      ((c1 h a i j x).differentiableAt (by norm_num)).mul
        ((c2 h a m x).differentiableAt (by norm_num))]
    exact Finset.sum_congr rfl fun a _ => pd_mul l ((c1 h a i j x).differentiableAt (by norm_num))
      ((c2 h a m x).differentiableAt (by norm_num))
  have h3 : ∀ a, pd l (pd i (pd j (G a))) x = pd j (pd i (pd l (G a))) x := fun a => by
    have e1 : ∀ i j, pd i (pd j (G a)) = pd j (pd i (G a)) := fun i j =>
      funext fun y => pd_comm ((h.smooth a).contDiffAt.of_le (by norm_num)) i j
    rw [e1 i j, pd_comm (c2 h a i x) l j, e1 l i]
  rw [hd i j l m, hd i l j m, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [h3 a]; ring

lemma frame (hx : x ∈ U) : ∀ m n : Fin 3, ∑ a, pd m (G a) x * pd n (G a) x =
    if m = n then (![s x, s x * E x, s x * E x] m) else 0 := fun m n => by
  rw [h.conf x hx]; fin_cases m <;> fin_cases n <;> simp

lemma frame_ne (hx : x ∈ U) : ∀ m : Fin 3, ![s x, s x * E x, s x * E x] m ≠ 0 := fun m => by
  have h1 := (h.s_pos x hx).ne'; have h2 := (mul_pos (h.s_pos x hx) (h.E_pos x hx)).ne'
  fin_cases m
  · exact h1
  · exact h2
  · exact h2

/-- The Gauss equation in terms of the Christoffel symbols. -/
lemma gauss' (hx : x ∈ U) (i j l m : Fin 3) :
    pd l (q G i j m) x - pd j (q G i l m) x =
      (q G i j 0 x * q G l m 0 x - q G i l 0 x * q G j m 0 x) / s x +
      (q G i j 1 x * q G l m 1 x - q G i l 1 x * q G j m 1 x) / (s x * E x) +
      (q G i j 2 x * q G l m 2 x - q G i l 2 x * q G j m 2 x) / (s x * E x) := by
  rw [gauss h x, frame_dot (e := fun m a => pd m (G a) x) (frame_ne h hx) (frame h hx),
    frame_dot (e := fun m a => pd m (G a) x) (frame_ne h hx) (frame h hx)]
  simp only [Fin.sum_univ_three (f := fun m => _ / ![s x, s x * E x, s x * E x] m)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [q]
  ring

omit h in
lemma pd_half_mul {u v : E3 → ℝ} (i : Fin 3) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (c : ℝ) :
    pd i (fun y => c * (u y * v y)) x = c * (pd i u x * v x + u x * pd i v x) := by
  rw [pd_const_mul i c (f := fun y => u y * v y) (hu.mul hv), pd_mul i hu hv]

/-- The curvature equations: mixed derivatives of `s`. -/
lemma mixed (hx : x ∈ U) :
    pd 1 (pd 0 s) x = 3 / 2 * pd 0 s x * pd 1 s x / s x ∧
      pd 2 (pd 0 s) x = 3 / 2 * pd 0 s x * pd 2 s x / s x := by
  have hs1 := fun k => (contDiffAt_pd (n := 1) k
    (by exact_mod_cast h.smooth_s x hx)).differentiableAt (by norm_num)
  have hEd := (h.smooth_E x hx).differentiableAt (by norm_num)
  have hsp := (h.s_pos x hx).ne'
  have hEp := (h.E_pos x hx).ne'
  obtain ⟨-, -, -, q010, q011, q012, q020, q021, q022, q110, q111, q112, q120, q121, q122, q220,
    q221, q222⟩ := q_values h hx
  have hzero : ∀ {i j m : Fin 3}, (∀ y ∈ U, q G i j m y = 0) → ∀ k, pd k (q G i j m) x = 0 :=
    fun hz k => by rw [pd_congr h.isOpen (g := fun _ => 0) hz k hx, pd_const]
  have hhalf : ∀ {i j m : Fin 3}, (∀ y ∈ U, q G i j m y = pd 0 s y * E y / 2) → ∀ k,
      pd k (q G i j m) x = 1 / 2 * (pd k (pd 0 s) x * E x + pd 0 s x * pd k E x) := fun hz k => by
    rw [pd_congr h.isOpen (g := fun y => 1 / 2 * (pd 0 s y * E y))
      (fun y hy => by rw [hz y hy]; ring) k hx, pd_half_mul k (hs1 0) hEd]
  have r1 := gauss' h hx 0 2 1 2
  have r2 := gauss' h hx 0 1 2 1
  rw [hhalf (fun y hy => (q_values h hy).2.2.2.2.2.2.2.2.1),
    hzero (fun y hy => (q_values h hy).2.2.2.2.2.1)] at r1
  rw [hhalf (fun y hy => (q_values h hy).2.2.2.2.1),
    hzero (fun y hy => (q_values h hy).2.2.2.2.2.2.2.1)] at r2
  rw [q010, q011, q012, q020, q021, q022, q120, q121, q122, q220, q221, q222] at r1
  rw [q_symm h 2 1 0, q_symm h 2 1 1, q_symm h 2 1 2,
    q010, q011, q012, q020, q021, q022, q120, q121, q122, q110, q111, q112] at r2
  constructor
  · linear_combination (norm := (field_simp; ring)) (2 / E x) * r1
  · linear_combination (norm := (field_simp; ring)) (2 / E x) * r2

/-- The curvature equations: the trace part. -/
lemma trace_eq (hx : x ∈ U) :
    pd 0 (pd 0 s) x - 3 / 2 * pd 0 s x ^ 2 / s x -
        s x * ((pd 1 (pd 1 E) x + pd 2 (pd 2 E) x) / E x ^ 2 -
          (pd 1 E x ^ 2 + pd 2 E x ^ 2) / E x ^ 3) =
      1 / 2 * (pd 1 (pd 1 s) x + pd 2 (pd 2 s) x -
        3 / 2 * (pd 1 s x ^ 2 + pd 2 s x ^ 2) / s x) / E x := by
  have hsd := (h.smooth_s x hx).differentiableAt (by norm_num)
  have hs1 := fun k => (contDiffAt_pd (n := 1) k
    (by exact_mod_cast h.smooth_s x hx)).differentiableAt (by norm_num)
  have hEd := (h.smooth_E x hx).differentiableAt (by norm_num)
  have hE1 := fun k => (contDiffAt_pd (n := 1) k
    (by exact_mod_cast h.smooth_E x hx)).differentiableAt (by norm_num)
  have hE0 := h.E_zero x hx
  have hsp := (h.s_pos x hx).ne'
  have hEp := (h.E_pos x hx).ne'
  obtain ⟨q000, q001, q002, q010, q011, q012, q020, q021, q022, q110, q111, q112, q120, q121,
    q122, q220, q221, q222⟩ := q_values h hx
  have hhalf : ∀ {i j m : Fin 3}, (∀ y ∈ U, q G i j m y = pd 0 s y * E y / 2) → ∀ k,
      pd k (q G i j m) x = 1 / 2 * (pd k (pd 0 s) x * E x + pd 0 s x * pd k E x) := fun hz k => by
    rw [pd_congr h.isOpen (g := fun y => 1 / 2 * (pd 0 s y * E y))
      (fun y hy => by rw [hz y hy]; ring) k hx, pd_half_mul k (hs1 0) hEd]
  have hneg : ∀ {i j m k : Fin 3}, (∀ y ∈ U, q G i j m y = -pd k s y / 2) →
      pd k (q G i j m) x = -(1 / 2) * pd k (pd k s) x := fun {i j m k} hz => by
    rw [pd_congr h.isOpen (g := fun y => -(1 / 2) * pd k s y)
      (fun y hy => by rw [hz y hy]; ring) k hx, pd_const_mul k _ (hs1 k)]
  have hfull : ∀ {i j m k : Fin 3} (c : ℝ),
      (∀ y ∈ U, q G i j m y = c * (pd k s y * E y) + c * (s y * pd k E y)) →
      pd k (q G i j m) x = c * (pd k (pd k s) x * E x + pd k s x * pd k E x) +
        c * (pd k s x * pd k E x + s x * pd k (pd k E) x) := fun {i j m k} c hz => by
    rw [pd_congr h.isOpen (g := fun y => c * (pd k s y * E y) + c * (s y * pd k E y)) hz k hx,
      pd_add k (f := fun y => c * (pd k s y * E y)) (g := fun y => c * (s y * pd k E y))
        (((hs1 k).mul hEd).const_mul c) ((hsd.mul (hE1 k)).const_mul c),
      pd_half_mul k (hs1 k) hEd, pd_half_mul k hsd (hE1 k)]
  have r1 := gauss' h hx 0 0 1 1
  have r2 := gauss' h hx 0 0 2 2
  have r3 := gauss' h hx 1 1 2 2
  rw [hneg (fun y hy => (q_values h hy).2.1), hhalf (fun y hy => (q_values h hy).2.2.2.2.1),
    hE0, q000, q001, q002, q010, q011, q012, q110, q111, q112] at r1
  rw [hneg (fun y hy => (q_values h hy).2.2.1),
    hhalf (fun y hy => (q_values h hy).2.2.2.2.2.2.2.2.1),
    hE0, q000, q001, q002, q020, q021, q022, q220, q221, q222] at r2
  rw [hfull (k := 2) (-(1 / 2)) (fun y hy => by
      rw [(q_values h hy).2.2.2.2.2.2.2.2.2.2.2.1]; ring),
    hfull (k := 1) (1 / 2) (fun y hy => by
      rw [(q_values h hy).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring),
    q110, q111, q112, q120, q121, q122, q220, q221, q222] at r3
  linear_combination (norm := (field_simp; ring)) (-1 / E x) * r1 + (-1 / E x) * r2 +
    (2 / E x ^ 2) * r3

end Chart

/-! ## The four functions `ρ, ρG₁, ρG₂, ρG₃` -/

section Rho

variable {U : Set E3} {G : Fin 3 → E3 → ℝ} {s E : E3 → ℝ} {x : E3}

/-- The Gauss curvature of `E (dx₁² + dx₂²)`: `K = -(ΔE / E² - |∇E|² / E³) / 2`. -/
noncomputable def curv (E : E3 → ℝ) (x : E3) : ℝ :=
  -(1 / 2) * ((pd 1 (pd 1 E) x + pd 2 (pd 2 E) x) / E x ^ 2 -
    (pd 1 E x ^ 2 + pd 2 E x ^ 2) / E x ^ 3)

/-- `ρ = s^{-1/2}`. -/
noncomputable def rho (s : E3 → ℝ) (x : E3) : ℝ := (√(s x))⁻¹

variable (h : IsConformalChart U G s E)

include h

lemma rho_pos (hx : x ∈ U) : 0 < rho s x := inv_pos.mpr (Real.sqrt_pos.mpr (h.s_pos x hx))

lemma contDiffAt_rho (hx : x ∈ U) : ContDiffAt ℝ 2 (rho s) x :=
  (ContDiffAt.sqrt (h.smooth_s x hx) (h.s_pos x hx).ne').inv (Real.sqrt_pos.mpr (h.s_pos x hx)).ne'

lemma rho_sq (hx : x ∈ U) : rho s x * rho s x * s x = 1 := by
  have h1 := Real.mul_self_sqrt (h.s_pos x hx).le
  have h2 := (Real.sqrt_pos.mpr (h.s_pos x hx)).ne'
  unfold rho
  nth_rewrite 3 [← h1]
  field_simp

lemma pd_rho (hx : x ∈ U) (i : Fin 3) : 2 * s x * pd i (rho s) x + rho s x * pd i s x = 0 := by
  have hr := (contDiffAt_rho h hx).differentiableAt (by norm_num)
  have hs := (h.smooth_s x hx).differentiableAt (by norm_num)
  have h1 := pd_congr h.isOpen (f := fun y => rho s y * rho s y * s y) (g := fun _ => 1)
    (fun y hy => rho_sq h hy) i hx
  rw [pd_const, pd_mul i (f := fun y => rho s y * rho s y) (hr.mul hr) hs, pd_mul i hr hr] at h1
  have h2 := (rho_pos h hx).ne'
  refine mul_left_cancel₀ h2 ?_
  linear_combination h1

lemma pd_pd_rho (hx : x ∈ U) (i j : Fin 3) : 2 * pd j s x * pd i (rho s) x +
    2 * s x * pd j (pd i (rho s)) x + pd j (rho s) x * pd i s x +
      rho s x * pd j (pd i s) x = 0 := by
  have hr := (contDiffAt_rho h hx).differentiableAt (by norm_num)
  have hs := (h.smooth_s x hx).differentiableAt (by norm_num)
  have hr1 := (contDiffAt_pd (n := 1) i
    (by exact_mod_cast contDiffAt_rho h hx)).differentiableAt (by norm_num)
  have hs1 := (contDiffAt_pd (n := 1) i
    (by exact_mod_cast h.smooth_s x hx)).differentiableAt (by norm_num)
  have h1 := pd_congr h.isOpen (f := fun y => 2 * (s y * pd i (rho s) y) + rho s y * pd i s y)
    (g := fun _ => 0) (fun y hy => by simp only; linarith [pd_rho h hy i]) j hx
  rw [pd_const, pd_add j (f := fun y => 2 * (s y * pd i (rho s) y))
    (g := fun y => rho s y * pd i s y) ((hs.mul hr1).const_mul 2) (hr.mul hs1),
    pd_half_mul j hs hr1, pd_mul j hr hs1] at h1
  linarith

/-- Second derivatives of the chart components in terms of `s, E`. -/
lemma chart_hessian (hx : x ∈ U) (a : Fin 3) :
    pd 1 (pd 0 (G a)) x = (pd 1 s x * pd 0 (G a) x + pd 0 s x * pd 1 (G a) x) / (2 * s x) ∧
    pd 2 (pd 0 (G a)) x = (pd 2 s x * pd 0 (G a) x + pd 0 s x * pd 2 (G a) x) / (2 * s x) ∧
    pd 0 (pd 0 (G a)) x = pd 0 s x / (2 * s x) * pd 0 (G a) x -
      (pd 1 s x * pd 1 (G a) x + pd 2 s x * pd 2 (G a) x) / (2 * s x * E x) ∧
    pd 1 (pd 1 (G a)) x + pd 2 (pd 2 (G a)) x = -(E x * pd 0 s x) / s x * pd 0 (G a) x := by
  have hsp := (h.s_pos x hx).ne'
  have hEp := (h.E_pos x hx).ne'
  have hexp : ∀ i j, pd i (pd j (G a)) x = q G i j 0 x / s x * pd 0 (G a) x +
      q G i j 1 x / (s x * E x) * pd 1 (G a) x + q G i j 2 x / (s x * E x) * pd 2 (G a) x := by
    intro i j
    have := frame_expand (e := fun m a => pd m (G a) x) (frame_ne h hx) (frame h hx)
      (fun a => pd i (pd j (G a)) x) a
    rw [this, Fin.sum_univ_three (f := fun m => _ / ![s x, s x * E x, s x * E x] m * _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [q]
  obtain ⟨q000, q001, q002, q010, q011, q012, q020, q021, q022, q110, q111, q112, q120, q121,
    q122, q220, q221, q222⟩ := q_values h hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hexp, q_symm h 1 0 0, q_symm h 1 0 1, q_symm h 1 0 2, q010, q011, q012]
    field_simp; ring
  · rw [hexp, q_symm h 2 0 0, q_symm h 2 0 1, q_symm h 2 0 2, q020, q021, q022]
    field_simp; ring
  · rw [hexp, q000, q001, q002]; field_simp; ring
  · rw [hexp, hexp, q110, q111, q112, q220, q221, q222]; field_simp; ring

/-- The equations satisfied by `ρ w`, for `w = 1` and `w = Gₐ`. -/
lemma rho_mul_eqs {w : E3 → ℝ} (hw : ContDiff ℝ 3 w) (hx : x ∈ U)
    (h10 : pd 1 (pd 0 w) x = (pd 1 s x * pd 0 w x + pd 0 s x * pd 1 w x) / (2 * s x))
    (h20 : pd 2 (pd 0 w) x = (pd 2 s x * pd 0 w x + pd 0 s x * pd 2 w x) / (2 * s x))
    (h00 : pd 0 (pd 0 w) x = pd 0 s x / (2 * s x) * pd 0 w x -
      (pd 1 s x * pd 1 w x + pd 2 s x * pd 2 w x) / (2 * s x * E x))
    (h12 : pd 1 (pd 1 w) x + pd 2 (pd 2 w) x = -(E x * pd 0 s x) / s x * pd 0 w x) :
    pd 1 (pd 0 fun y => rho s y * w y) x = 0 ∧ pd 2 (pd 0 fun y => rho s y * w y) x = 0 ∧
    pd 0 (pd 0 fun y => rho s y * w y) x - curv E x * (rho s x * w x) =
      1 / 2 * (pd 1 (pd 1 fun y => rho s y * w y) x +
        pd 2 (pd 2 fun y => rho s y * w y) x) / E x := by
  have hsp := (h.s_pos x hx).ne'
  have hEp := (h.E_pos x hx).ne'
  have hw0 : ∀ y, DifferentiableAt ℝ w y := fun y => hw.differentiable (by norm_num) y
  have hw1 : ∀ i y, DifferentiableAt ℝ (pd i w) y := fun i y =>
    (contDiffAt_pd (n := 1) i
      (by exact_mod_cast hw.contDiffAt.of_le (by norm_num))).differentiableAt
      (by norm_num)
  have hr1 := fun i => (contDiffAt_pd (n := 1) i
    (by exact_mod_cast contDiffAt_rho h hx)).differentiableAt (by norm_num)
  have hr := (contDiffAt_rho h hx).differentiableAt (by norm_num)
  have hH : ∀ i j, pd j (pd i fun y => rho s y * w y) x = pd j (pd i (rho s)) x * w x +
      pd i (rho s) x * pd j w x + (pd j (rho s) x * pd i w x + rho s x * pd j (pd i w) x) := by
    intro i j
    rw [pd_congr h.isOpen (g := fun y => pd i (rho s) y * w y + rho s y * pd i w y)
      (fun y hy => pd_mul i ((contDiffAt_rho h hy).differentiableAt (by norm_num)) (hw0 y)) j hx,
      pd_add j (f := fun y => pd i (rho s) y * w y) (g := fun y => rho s y * pd i w y)
        ((hr1 i).mul (hw0 x)) (hr.mul (hw1 i x)),
      pd_mul j (hr1 i) (hw0 x), pd_mul j hr (hw1 i x)]
  have e1 : ∀ i, pd i (rho s) x = -(rho s x * pd i s x) / (2 * s x) := fun i => by
    have := pd_rho h hx i; field_simp; linarith
  have e2 : ∀ i j, pd j (pd i (rho s)) x = rho s x *
      (3 / 4 * pd i s x * pd j s x / s x ^ 2 - pd j (pd i s) x / (2 * s x)) := fun i j => by
    have := pd_pd_rho h hx i j
    rw [e1 i, e1 j] at this
    linear_combination (norm := (field_simp; ring)) (1 / (2 * s x)) * this
  obtain ⟨m1, m2⟩ := mixed h hx
  have ht := trace_eq h hx
  have h22 : pd 2 (pd 2 w) x = -(E x * pd 0 s x) / s x * pd 0 w x - pd 1 (pd 1 w) x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hH, e2, e1, e1, m1, h10]; field_simp; ring
  · rw [hH, e2, e1, e1, m2, h20]; field_simp; ring
  · rw [hH, hH, hH, e2, e2, e2, e1, e1, e1, h00, h22]
    unfold curv
    linear_combination (norm := (field_simp; ring)) (-(rho s x * w x) / (2 * s x)) * ht

end Rho

/-! ## The equations force `∂₀v = 0` where the curvature is not constant -/

section Rigidity

/-- The open cube of centre `c` and half-side `r`. -/
def cube (c : E3) (r : ℝ) : Set E3 := {x | ∀ i, |x i - c i| < r}

lemma isOpen_cube (c : E3) (r : ℝ) : IsOpen (cube c r) := by
  have : cube c r = ⋂ i, {x : E3 | |x i - c i| < r} := by ext; simp [cube]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (by fun_prop) continuous_const

lemma convex_cube (c : E3) (r : ℝ) : Convex ℝ (cube c r) := by
  intro x hx y hy a b ha hb hab i
  have h1 := abs_lt.mp (hx i); have h2 := abs_lt.mp (hy i)
  have he : (a • x + b • y) i - c i = a * (x i - c i) + b * (y i - c i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (c i) * hab
  rw [he]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have m1 := hx i; have m2 := hy i
  rcases ha.eq_or_lt with h0 | h0
  · have hb1 : b = 1 := by linarith
    rw [← h0, hb1]; linarith
  · nlinarith [mul_lt_mul_of_pos_left m1 h0, mul_le_mul_of_nonneg_left m2.le hb]

variable {c : E3} {r : ℝ} {f : E3 → ℝ}

lemma hasDerivAt_line {x : E3} (i : Fin 3) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • ce i)) (pd i f x) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • ce i) (ce i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ce i)).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • ce i) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hl

lemma eventually_line {U : Set E3} (hU : IsOpen U) {x : E3} (hx : x ∈ U) (i : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • ce i ∈ U := by
  have hc : Continuous fun t : ℝ => x + t • ce i := by fun_prop
  exact hc.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hx))

/-- A function whose partial derivatives in the directions of `S` vanish on the cube takes equal
values at points that differ only in those coordinates. -/
lemma eq_of_pd_eq_zero (hf : ∀ x ∈ cube c r, DifferentiableAt ℝ f x) {S : Finset (Fin 3)}
    (h0 : ∀ x ∈ cube c r, ∀ i ∈ S, pd i f x = 0) {x y : E3} (hx : x ∈ cube c r)
    (hy : y ∈ cube c r) (hxy : ∀ i ∉ S, x i = y i) : f x = f y := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ cube c r := fun t ht =>
    (convex_cube c r).add_smul_sub_mem hx hy ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f (x + t • (y - x))) 0 t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have h1 := (hf _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hl
    have h2 : fderiv ℝ f (x + t • (y - x)) (y - x) = 0 := by
      have he : y - x = ∑ i, (y i - x i) • ce i := by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three]
      rw [he, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, ← he]
      by_cases hi : i ∈ S
      · have := h0 _ (hmem t ht) i hi; unfold pd at this; rw [this, smul_zero]
      · rw [hxy i hi, sub_self, zero_smul]
    rwa [h2] at h1
  have := constant_of_has_deriv_right_zero (f := fun t : ℝ => f (x + t • (y - x))) (a := 0) (b := 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (by simp)
  simpa using this.symm

/-- If `f` agrees at points of the cube that differ only in the coordinates of `S`, then so does
`∂ᵢ f`. -/
lemma pd_eq_of_eq (hf : ∀ x ∈ cube c r, DifferentiableAt ℝ f x) {S : Finset (Fin 3)}
    (h : ∀ x ∈ cube c r, ∀ y ∈ cube c r, (∀ i ∉ S, x i = y i) → f x = f y) (j : Fin 3)
    {x y : E3} (hx : x ∈ cube c r) (hy : y ∈ cube c r) (hxy : ∀ i ∉ S, x i = y i) :
    pd j f x = pd j f y := by
  have h1 := hasDerivAt_line j (hf x hx)
  have h2 := hasDerivAt_line j (hf y hy)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_line (isOpen_cube c r) hx j, eventually_line (isOpen_cube c r) hy j]
    with t ht1 ht2
  exact h _ ht1 _ ht2 fun i hi => by simp [hxy i hi]

/-- **Rigidity.** On a cube let `v` satisfy `∂₁∂₀v = ∂₂∂₀v = 0` and
`∂₀²v - K v = (∂₁² + ∂₂²)v / (2E)` with `K, E` independent of `x₀`. If `K` differs at two points
`p, p'` with the same `x₀`, then `∂₀v(p) = 0`. -/
lemma pd_zero_eq_zero {v K E : E3 → ℝ} (hv : ∀ x ∈ cube c r, ContDiffAt ℝ 2 v x)
    (h1 : ∀ x ∈ cube c r, pd 1 (pd 0 v) x = 0) (h2 : ∀ x ∈ cube c r, pd 2 (pd 0 v) x = 0)
    (heq : ∀ x ∈ cube c r, pd 0 (pd 0 v) x - K x * v x =
      1 / 2 * (pd 1 (pd 1 v) x + pd 2 (pd 2 v) x) / E x)
    (hK : ∀ x ∈ cube c r, ∀ y ∈ cube c r, x 1 = y 1 → x 2 = y 2 → K x = K y)
    (hE : ∀ x ∈ cube c r, ∀ y ∈ cube c r, x 1 = y 1 → x 2 = y 2 → E x = E y)
    {p p' : E3} (hp : p ∈ cube c r) (hp' : p' ∈ cube c r) (h0 : p 0 = p' 0)
    (hne : K p ≠ K p') : pd 0 v p = 0 := by
  have hv0 : ∀ x ∈ cube c r, DifferentiableAt ℝ v x := fun x hx =>
    (hv x hx).differentiableAt (by norm_num)
  have hv1 : ∀ i, ∀ x ∈ cube c r, DifferentiableAt ℝ (pd i v) x := fun i x hx =>
    (contDiffAt_pd (n := 1) i (by exact_mod_cast hv x hx)).differentiableAt (by norm_num)
  -- `∂₀v` depends on `x₀` only
  have a1 : ∀ x ∈ cube c r, ∀ y ∈ cube c r, (∀ i ∉ ({1, 2} : Finset (Fin 3)), x i = y i) →
      pd 0 v x = pd 0 v y := fun x hx y hy hxy =>
    eq_of_pd_eq_zero (hv1 0) (S := {1, 2}) (fun z hz i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact h1 z hz
      · exact h2 z hz) hx hy hxy
  have a2 := fun {x y : E3} hx hy hxy => pd_eq_of_eq (hv1 0) a1 0 (x := x) (y := y) hx hy hxy
  -- `∂₁v, ∂₂v` do not depend on `x₀`
  have b1 : ∀ k : Fin 3, k = 1 ∨ k = 2 → ∀ x ∈ cube c r, ∀ y ∈ cube c r,
      (∀ i ∉ ({0} : Finset (Fin 3)), x i = y i) → pd k v x = pd k v y := fun k hk x hx y hy hxy =>
    eq_of_pd_eq_zero (hv1 k) (S := {0}) (fun z hz i hi => by
      rw [Finset.mem_singleton] at hi; subst hi
      rw [pd_comm (hv z hz)]
      rcases hk with rfl | rfl
      · exact h1 z hz
      · exact h2 z hz) hx hy hxy
  have b2 := fun {x y : E3} hx hy hxy =>
    pd_eq_of_eq (hv1 1) (b1 1 (Or.inl rfl)) 1 (x := x) (y := y) hx hy hxy
  have b3 := fun {x y : E3} hx hy hxy =>
    pd_eq_of_eq (hv1 2) (b1 2 (Or.inr rfl)) 2 (x := x) (y := y) hx hy hxy
  have hs1 : ∀ (x : E3) (t : ℝ), ∀ i ∉ ({0} : Finset (Fin 3)), (x + t • ce 0) i = x i :=
    fun x t i hi => by
      rw [Finset.mem_singleton] at hi; simp [hi]
  -- along `x₀`, `∂₀²v - K v` is constant
  have key : ∀ x ∈ cube c r, ∀ t : ℝ, x + t • ce 0 ∈ cube c r →
      pd 0 (pd 0 v) (x + t • ce 0) - K x * v (x + t • ce 0) =
        pd 0 (pd 0 v) x - K x * v x := fun x hx t ht => by
    have e1 := heq _ ht
    have k1 := hs1 x t 1 (by simp); have k2 := hs1 x t 2 (by simp)
    rw [hK _ ht x hx k1 k2, hE _ ht x hx k1 k2, b2 ht hx (hs1 x t), b3 ht hx (hs1 x t),
      ← heq x hx] at e1
    exact e1
  have hpp : ∀ t : ℝ, ∀ i ∉ ({1, 2} : Finset (Fin 3)), (p + t • ce 0) i = (p' + t • ce 0) i :=
    fun t i hi => by
      have : i = 0 := by revert hi; fin_cases i <;> simp
      subst this; simp [h0]
  have hconst : ∀ᶠ t : ℝ in 𝓝 0, K p' * v (p' + t • ce 0) - K p * v (p + t • ce 0) =
      K p' * v p' - K p * v p := by
    filter_upwards [eventually_line (isOpen_cube c r) hp 0,
      eventually_line (isOpen_cube c r) hp' 0] with t ht ht'
    have e1 := key p hp t ht
    have e2 := key p' hp' t ht'
    have e3 := a2 ht ht' (hpp t)
    have e4 := a2 hp hp' (by simpa using hpp 0)
    linarith
  have d1 := ((hasDerivAt_line 0 (hv0 p' hp')).const_mul (K p')).sub
    ((hasDerivAt_line 0 (hv0 p hp)).const_mul (K p))
  have d2 := d1.unique ((hasDerivAt_const (0 : ℝ) (K p' * v p' - K p * v p)).congr_of_eventuallyEq
    hconst)
  rw [← a1 p hp p' hp' (by simpa using hpp 0)] at d2
  have : (K p' - K p) * pd 0 v p = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

end Rigidity

/-! ## Main theorem -/

/-- **No conformal chart where the curvature varies.** If the product metric
`dx₀² + E (dx₁² + dx₂²)` has, on an open cube, a `C³` conformal chart into flat `ℝ³`, then the
Gauss curvature `curv E` of `E (dx₁² + dx₂²)` is constant on the cube. -/
theorem curvature_const_of_conformal_chart {c : E3} {r : ℝ} {G : Fin 3 → E3 → ℝ} {s E : E3 → ℝ}
    (h : IsConformalChart (cube c r) G s E)
    (hE : ∀ x ∈ cube c r, ∀ y ∈ cube c r, x 1 = y 1 → x 2 = y 2 → E x = E y)
    (hK : ∀ x ∈ cube c r, ∀ y ∈ cube c r, x 1 = y 1 → x 2 = y 2 → curv E x = curv E y)
    {p p' : E3} (hp : p ∈ cube c r) (hp' : p' ∈ cube c r) : curv E p = curv E p' := by
  by_contra hne
  -- move `p'` to the slice of `p`
  set z : E3 := p' + (p 0 - p' 0) • ce 0 with hz
  have z0 : z 0 = p 0 := by simp [hz]
  have z1 : z 1 = p' 1 := by simp [hz]
  have z2 : z 2 = p' 2 := by simp [hz]
  have hzc : z ∈ cube c r := fun i => by
    fin_cases i
    · change |z 0 - c 0| < r; rw [z0]; exact hp 0
    · change |z 1 - c 1| < r; rw [z1]; exact hp' 1
    · change |z 2 - c 2| < r; rw [z2]; exact hp' 2
  have hne' : curv E p ≠ curv E z := by rwa [hK z hzc p' hp' z1 z2]
  have main : ∀ {w : E3 → ℝ}, ContDiff ℝ 3 w → (∀ x ∈ cube c r,
      pd 1 (pd 0 w) x = (pd 1 s x * pd 0 w x + pd 0 s x * pd 1 w x) / (2 * s x) ∧
      pd 2 (pd 0 w) x = (pd 2 s x * pd 0 w x + pd 0 s x * pd 2 w x) / (2 * s x) ∧
      pd 0 (pd 0 w) x = pd 0 s x / (2 * s x) * pd 0 w x -
        (pd 1 s x * pd 1 w x + pd 2 s x * pd 2 w x) / (2 * s x * E x) ∧
      pd 1 (pd 1 w) x + pd 2 (pd 2 w) x = -(E x * pd 0 s x) / s x * pd 0 w x) →
      pd 0 (fun y => rho s y * w y) p = 0 := fun {w} hw hH => by
    have hall := fun x hx => rho_mul_eqs h hw (x := x) hx (hH x hx).1 (hH x hx).2.1
      (hH x hx).2.2.1 (hH x hx).2.2.2
    exact pd_zero_eq_zero (K := curv E) (E := E)
      (fun x hx => (contDiffAt_rho h hx).mul (hw.contDiffAt.of_le (by norm_num)))
      (fun x hx => (hall x hx).1) (fun x hx => (hall x hx).2.1) (fun x hx => (hall x hx).2.2)
      hK hE hp hzc z0.symm hne'
  have hr := (contDiffAt_rho h hp).differentiableAt (by norm_num)
  have r1 : pd 0 (rho s) p = 0 := by
    have := main (w := fun _ => 1) contDiff_const (fun x hx => by
      have hz : ∀ i, pd i (fun _ : E3 => (1 : ℝ)) = fun _ => 0 := fun i => funext fun y =>
        pd_const i 1
      simp [hz, pd_const])
    simpa using this
  have r2 : ∀ a, pd 0 (G a) p = 0 := fun a => by
    have h1 := main (h.smooth a) fun x hx => chart_hessian h hx a
    rw [pd_mul 0 hr ((h.smooth a).differentiable (by norm_num) p), r1, zero_mul, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left (rho_pos h hp).ne'
  have := h.conf p hp 0 0
  simp only [r2, mul_zero, Finset.sum_const_zero, ite_true] at this
  exact (h.s_pos p hp).ne this

/-! ## An explicit product metric with no conformal chart on any cube -/

section Example

lemma pd_inv {w : E3 → ℝ} {x : E3} (i : Fin 3) (hw : DifferentiableAt ℝ w x) (h0 : w x ≠ 0) :
    pd i (fun y => (w y)⁻¹) x = -pd i w x * (w x)⁻¹ ^ 2 := by
  unfold pd
  have h1 := (hasDerivAt_inv h0).comp_hasFDerivAt x hw.hasFDerivAt
  rw [show (fun y => (w y)⁻¹) = (fun z => z⁻¹) ∘ w from rfl, h1.fderiv]
  simp only [smul_apply, smul_eq_mul]
  field_simp

lemma pd_exp {m : E3 → ℝ} {x : E3} (i : Fin 3) (hm : DifferentiableAt ℝ m x) :
    pd i (fun y => Real.exp (m y)) x = Real.exp (m x) * pd i m x := by
  unfold pd
  rw [hm.hasFDerivAt.exp.fderiv]; simp

lemma pd_coord (i j : Fin 3) (x : E3) : pd i (fun y => y j) x = if i = j then 1 else 0 := by
  unfold pd
  rw [show (fun y : E3 => y j) = (EuclideanSpace.proj (𝕜 := ℝ) j : E3 →L[ℝ] ℝ) from rfl,
    ContinuousLinearMap.fderiv]
  simp [eq_comm]

/-- For `E = e^{2m}`, `curv E = -Δ'm / E` with `Δ' = ∂₁² + ∂₂²`. -/
lemma curv_exp {m : E3 → ℝ} (hm : ContDiff ℝ 2 m) (x : E3) :
    curv (fun y => Real.exp (2 * m y)) x =
      -(pd 1 (pd 1 m) x + pd 2 (pd 2 m) x) * Real.exp (-(2 * m x)) := by
  have hm0 : ∀ y, DifferentiableAt ℝ m y := fun y => hm.differentiable (by norm_num) y
  have hm1 : ∀ i y, DifferentiableAt ℝ (pd i m) y := fun i y =>
    (contDiffAt_pd (n := 1) i (by exact_mod_cast hm.contDiffAt)).differentiableAt (by norm_num)
  have hE : Differentiable ℝ (fun y => Real.exp (2 * m y)) := fun y => ((hm0 y).const_mul 2).exp
  have h1 : ∀ i, pd i (fun y => Real.exp (2 * m y)) =
      fun y => 2 * (Real.exp (2 * m y) * pd i m y) := fun i => funext fun y => by
    rw [pd_exp i ((hm0 y).const_mul 2), pd_const_mul i 2 (hm0 y)]; ring
  have h2 : ∀ i, pd i (pd i (fun y => Real.exp (2 * m y))) x =
      2 * (2 * (Real.exp (2 * m x) * pd i m x) * pd i m x +
        Real.exp (2 * m x) * pd i (pd i m) x) := fun i => by
    rw [h1 i, pd_half_mul i (u := fun y => Real.exp (2 * m y)) (hE x) (hm1 i x)]
    rw [congrFun (h1 i) x]
  unfold curv
  rw [h2, h2, h1, h1, Real.exp_neg]
  have := (Real.exp_pos (2 * m x)).ne'
  field_simp
  ring

/-- `m(x) = -ε / (1 + x₁² + x₂²)`; this is `boundedHypConfFactor ε` read on `ℝ³`. -/
noncomputable def bowlExp (ε : ℝ) (x : E3) : ℝ := -ε / (1 + x 1 ^ 2 + x 2 ^ 2)

lemma one_add_pos (x : E3) : 0 < 1 + x 1 ^ 2 + x 2 ^ 2 := by positivity

lemma contDiff_coord (j : Fin 3) {n : WithTop ℕ∞} : ContDiff ℝ n (fun y : E3 => y j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j : E3 →L[ℝ] ℝ).contDiff

lemma contDiff_bowlExp (ε : ℝ) {n : ℕ} : ContDiff ℝ n (bowlExp ε) := by
  unfold bowlExp
  exact contDiff_const.div ((contDiff_const.add ((contDiff_coord 1).pow 2)).add
    ((contDiff_coord 2).pow 2)) fun x => (one_add_pos x).ne'

lemma bowl_laplacian (ε : ℝ) (x : E3) :
    pd 1 (pd 1 (bowlExp ε)) x + pd 2 (pd 2 (bowlExp ε)) x =
      4 * ε * (1 - (x 1 ^ 2 + x 2 ^ 2)) / (1 + (x 1 ^ 2 + x 2 ^ 2)) ^ 3 := by
  set w : E3 → ℝ := fun y => 1 + y 1 ^ 2 + y 2 ^ 2 with hw
  have hw0 : ∀ y, w y ≠ 0 := fun y => (one_add_pos y).ne'
  have hwd : ∀ y, DifferentiableAt ℝ w y := fun y => by
    have : Differentiable ℝ w := ((contDiff_const.add ((contDiff_coord 1).pow 2)).add
      ((contDiff_coord 2).pow 2)).differentiable (n := 1) (by norm_num)
    exact this y
  have hcd : ∀ j : Fin 3, ∀ y, DifferentiableAt ℝ (fun z : E3 => z j) y := fun j y => by
    have : Differentiable ℝ (fun z : E3 => z j) :=
      (contDiff_coord j).differentiable (n := 1) (by norm_num)
    exact this y
  have hsq : ∀ i j : Fin 3, ∀ y, pd i (fun z : E3 => z j ^ 2) y =
      2 * y j * (if i = j then 1 else 0) := fun i j y => by
    simp_rw [pow_two]
    rw [pd_mul i (hcd j y) (hcd j y), pd_coord]; ring
  have hsqd : ∀ j : Fin 3, ∀ y, DifferentiableAt ℝ (fun z : E3 => z j ^ 2) y := fun j y => by
    have : Differentiable ℝ (fun z : E3 => z j ^ 2) :=
      ((contDiff_coord j).pow 2).differentiable (n := 1) (by norm_num)
    exact this y
  have hpw : ∀ i : Fin 3, i = 1 ∨ i = 2 → ∀ y, pd i w y = 2 * y i := fun i hi y => by
    rw [hw, pd_add i (f := fun z : E3 => 1 + z 1 ^ 2) ((hsqd 1 y).const_add 1) (hsqd 2 y),
      pd_add i (f := fun _ : E3 => 1) (differentiableAt_const _) (hsqd 1 y), pd_const, hsq, hsq]
    rcases hi with rfl | rfl <;> simp
  have hb : bowlExp ε = fun y => -ε * (w y)⁻¹ := funext fun y => by
    simp [bowlExp, hw, div_eq_mul_inv]
  have hinv : ∀ y, DifferentiableAt ℝ (fun z => (w z)⁻¹) y := fun y => (hwd y).inv (hw0 y)
  have h1 : ∀ i : Fin 3, i = 1 ∨ i = 2 → pd i (bowlExp ε) =
      fun y => 2 * ε * (y i * ((w y)⁻¹ * (w y)⁻¹)) := fun i hi => funext fun y => by
    rw [hb, pd_const_mul i (-ε) (hinv y), pd_inv i (hwd y) (hw0 y), hpw i hi y]; ring
  have h2 : ∀ i : Fin 3, i = 1 ∨ i = 2 → pd i (pd i (bowlExp ε)) x =
      2 * ε * ((w x)⁻¹ ^ 2 - 4 * x i ^ 2 * (w x)⁻¹ ^ 3) := fun i hi => by
    rw [h1 i hi, pd_half_mul i (u := fun y : E3 => y i) (v := fun y => (w y)⁻¹ * (w y)⁻¹) (hcd i x)
      ((hinv x).mul (hinv x)), pd_mul i (hinv x) (hinv x), pd_inv i (hwd x) (hw0 x), hpw i hi x,
      pd_coord]
    simp only [ite_true]; ring
  rw [h2 1 (Or.inl rfl), h2 2 (Or.inr rfl)]
  have h3 : w x = 1 + (x 1 ^ 2 + x 2 ^ 2) := by simp only [hw]; ring
  have h4 : 1 + (x 1 ^ 2 + x 2 ^ 2) ≠ 0 := by rw [← h3]; exact hw0 x
  rw [h3]; field_simp; ring

/-- The profile of the curvature is strictly decreasing in `ρ = x₁² + x₂²` for `ρ < 1`. -/
lemma profile_lt {ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    4 * ε * (1 - b) / (1 + b) ^ 3 * Real.exp (2 * (ε / (1 + b))) <
      4 * ε * (1 - a) / (1 + a) ^ 3 * Real.exp (2 * (ε / (1 + a))) := by
  have h1 : 4 * ε * (1 - b) / (1 + b) ^ 3 < 4 * ε * (1 - a) / (1 + a) ^ 3 := by
    refine div_lt_div₀ ?_ ?_ ?_ (by positivity)
    · exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    · exact pow_le_pow_left₀ (by linarith) (by linarith) 3
    · exact mul_nonneg (by positivity) (by linarith)
  have h2 : Real.exp (2 * (ε / (1 + b))) ≤ Real.exp (2 * (ε / (1 + a))) := by
    refine Real.exp_le_exp.mpr ?_
    gcongr
  have h3 : 0 ≤ 4 * ε * (1 - b) / (1 + b) ^ 3 :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg (by linarith) 3)
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 h2 h3 (Real.exp_pos _)

lemma curv_bowl (ε : ℝ) (x : E3) : curv (fun y => Real.exp (2 * bowlExp ε y)) x =
    -(4 * ε * (1 - (x 1 ^ 2 + x 2 ^ 2)) / (1 + (x 1 ^ 2 + x 2 ^ 2)) ^ 3 *
      Real.exp (2 * (ε / (1 + (x 1 ^ 2 + x 2 ^ 2))))) := by
  rw [curv_exp (contDiff_bowlExp ε (n := 2)), bowl_laplacian]
  have : -(2 * bowlExp ε x) = 2 * (ε / (1 + (x 1 ^ 2 + x 2 ^ 2))) := by
    unfold bowlExp; rw [← add_assoc]; ring
  rw [this]; ring

lemma pd_zero_exp_bowl (ε : ℝ) (x : E3) :
    pd 0 (fun y => Real.exp (2 * bowlExp ε y)) x = 0 := by
  have hd : HasFDerivAt (fun y : E3 => Real.exp (2 * bowlExp ε y))
      (fderiv ℝ (fun y : E3 => Real.exp (2 * bowlExp ε y)) (x + (0 : ℝ) • ce 0))
      (x + (0 : ℝ) • ce 0) :=
    ((contDiff_const.mul (contDiff_bowlExp ε (n := 1))).exp.differentiable
      (by norm_num) _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • ce 0) (ce 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ce 0)).const_add x
  have h1 := hd.comp_hasDerivAt (0 : ℝ) hl
  have h2 : ((fun y : E3 => Real.exp (2 * bowlExp ε y)) ∘ fun t : ℝ => x + t • ce 0) =
      fun _ => Real.exp (2 * bowlExp ε x) := by
    funext t; simp [bowlExp]
  rw [h2] at h1
  simpa [pd] using h1.unique (hasDerivAt_const (0 : ℝ) _)

/-- **An explicit background that is not conformally flat.** For `ε > 0` and
`E = e^{2μ}`, `μ = -ε / (1 + x₁² + x₂²)`, the product metric `dx₀² + E (dx₁² + dx₂²)` has no `C³`
conformal chart into flat `ℝ³` on any open cube inside `{x₁² + x₂² < 1}`. -/
theorem no_conformal_chart_bowl {ε : ℝ} (hε : 0 < ε) {c : E3} {r : ℝ} (hr : 0 < r)
    (hc : ∀ x ∈ cube c r, x 1 ^ 2 + x 2 ^ 2 < 1) (G : Fin 3 → E3 → ℝ) (s : E3 → ℝ) :
    ¬ IsConformalChart (cube c r) G s (fun x => Real.exp (2 * bowlExp ε x)) := by
  intro h
  have hdep : ∀ x y : E3, x 1 = y 1 → x 2 = y 2 → bowlExp ε x = bowlExp ε y := fun x y h1 h2 => by
    unfold bowlExp; rw [h1, h2]
  -- move away from the axis in the `x₁` direction
  obtain ⟨d, hd, hd2⟩ : ∃ d : ℝ, |d| < r ∧ c 1 ^ 2 < (c 1 + d) ^ 2 := by
    rcases le_total 0 (c 1) with h0 | h0
    · exact ⟨r / 2, by rw [abs_of_pos (by linarith)]; linarith, by nlinarith⟩
    · exact ⟨-(r / 2), by rw [abs_neg, abs_of_pos (by linarith)]; linarith, by nlinarith⟩
  set p : E3 := c + d • ce 1 with hp
  have p1 : p 1 = c 1 + d := by simp [hp]
  have p2 : p 2 = c 2 := by simp [hp]
  have p0 : p 0 = c 0 := by simp [hp]
  have hcc : c ∈ cube c r := fun i => by simpa using hr
  have hpc : p ∈ cube c r := fun i => by
    fin_cases i
    · change |p 0 - c 0| < r; rw [p0]; simpa using hr
    · change |p 1 - c 1| < r; rw [p1]; simpa using hd
    · change |p 2 - c 2| < r; rw [p2]; simpa using hr
  have hK := curvature_const_of_conformal_chart h
    (fun x _ y _ h1 h2 => by simp only [hdep x y h1 h2])
    (fun x _ y _ h1 h2 => by rw [curv_bowl, curv_bowl, h1, h2]) hcc hpc
  rw [curv_bowl, curv_bowl] at hK
  have hlt := profile_lt hε (a := c 1 ^ 2 + c 2 ^ 2) (b := p 1 ^ 2 + p 2 ^ 2) (by positivity)
    (by rw [p1, p2]; linarith) (hc p hpc)
  linarith

end Example

end MathlibExt.Analysis.Scattering.ProductMetricNotConformallyFlat3D
