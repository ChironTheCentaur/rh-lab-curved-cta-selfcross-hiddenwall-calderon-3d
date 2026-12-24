/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeam3D

/-!
# Eikonal and transport defects of a Gaussian beam in tube coordinates (DKSU rung 3b-2a)

Work in tube coordinates `(t, s)` around a curve, with inverse metric entries
`g₁₁ = h^{tt}`, `g₁₂ = h^{ts}`, `g₂₂ = h^{ss}`. The Gaussian-beam phase is
`ψ(t, s) = t + H(t) s² / 2`, so `ψ_t = 1 + H'(t) s² / 2` and `ψ_s = H(t) s`.

Assume only the *first-order Fermi conditions* in Taylor form (with a real coefficient `β(t)`):
`g₁₁ = 1 + β s² + O(|s|³)`, `g₁₂ = O(s²)`, `g₂₂ = 1 + O(|s|)`. If `H` solves the Riccati equation
`H' + H² + β = 0`, then:

* `tubeEikonal_sub_one_eq`: the exact identity for the eikonal defect
  `g₁₁ ψ_t² + 2 g₁₂ ψ_t ψ_s + g₂₂ ψ_s² − 1`, in which the `s²` term cancels.
* `tubeEikonal_sub_one_le`: the eikonal defect is at most `eikConst · |s|³` for `|s| ≤ δ`.
* `tubeTransport_le`: if `2 α' + (H + 2λ) α = 0` and the Laplacian of the phase satisfies
  `|Δψ − H| ≤ C_L |s|`, the transport defect `2 i λ α + i (2 (g₁₁ ψ_t + g₁₂ ψ_s) α' + Δψ · α)` is
  at most `(2 gradConst · M_{α'} + C_L M_α) · |s|`.
* `norm_cexp_tubePhase`: `‖e^{iτψ}‖ = e^{−τ Im H(t) s² / 2}`, the Gaussian decay.
* `exists_jacobi_riccati_bounds`: for the complex Jacobi solution, `H = y'/y` has
  `Im H ≥ c₀ > 0` and `‖H‖ ≤ M_H` on every `[a, b]`.

The coefficient `β` never has to be the Gaussian curvature: the X-ray limit
(`gaussian_beam_cross_section_cancel`) holds for every real `K`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D

open Real
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D

/-! ## The eikonal defect -/

/-- The eikonal quadratic form `g₁₁ ψ_t² + 2 g₁₂ ψ_t ψ_s + g₂₂ ψ_s²` of the Gaussian-beam phase
`ψ = t + H s² / 2`, with `H'` the value of the derivative of `H`. -/
noncomputable def tubeEikonal (g₁₁ g₁₂ g₂₂ s : ℝ) (H H' : ℂ) : ℂ :=
  (g₁₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) ^ 2 +
    2 * (g₁₂ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) * (H * s) + (g₂₂ : ℂ) * (H * s) ^ 2

/-- **Exact eikonal defect identity:** under the Riccati relation `H' = −(H² + β)`, the `s²` term
of `tubeEikonal − 1` cancels and only Taylor remainders and `s⁴`, `s⁶` terms are left. -/
theorem tubeEikonal_sub_one_eq {g₁₁ g₁₂ g₂₂ s β : ℝ} {H H' : ℂ} (hric : H' = -(H ^ 2 + β)) :
    tubeEikonal g₁₁ g₁₂ g₂₂ s H H' - 1 =
      (((g₁₁ - 1 - β * s ^ 2 : ℝ)) : ℂ) * (1 + H' / 2 * (s : ℂ) ^ 2) ^ 2 +
        2 * (g₁₂ : ℂ) * (1 + H' / 2 * (s : ℂ) ^ 2) * H * s +
        (((g₂₂ - 1 : ℝ)) : ℂ) * H ^ 2 * (s : ℂ) ^ 2 +
        (2 * β * (H' / 2) + (H' / 2) ^ 2) * (s : ℂ) ^ 4 + β * (H' / 2) ^ 2 * (s : ℂ) ^ 6 := by
  unfold tubeEikonal
  subst hric
  push_cast
  ring

/-- The constant in the eikonal defect bound; `P = (M_H² + M_β) / 2` bounds `‖H'/2‖`. -/
noncomputable def eikConst (C δ MH Mβ : ℝ) : ℝ :=
  C * (1 + (MH ^ 2 + Mβ) / 2 * δ ^ 2) ^ 2 + 2 * C * (1 + (MH ^ 2 + Mβ) / 2 * δ ^ 2) * MH +
    C * MH ^ 2 + (2 * Mβ * ((MH ^ 2 + Mβ) / 2) + ((MH ^ 2 + Mβ) / 2) ^ 2) * δ +
    Mβ * ((MH ^ 2 + Mβ) / 2) ^ 2 * δ ^ 3

private lemma norm_half_deriv_le {H H' : ℂ} {β MH Mβ : ℝ} (hric : H' = -(H ^ 2 + β))
    (hH : ‖H‖ ≤ MH) (hβ : |β| ≤ Mβ) : ‖H' / 2‖ ≤ (MH ^ 2 + Mβ) / 2 := by
  subst hric
  rw [norm_div, Complex.norm_two, norm_neg]
  have h1 : ‖H ^ 2 + (β : ℂ)‖ ≤ ‖H‖ ^ 2 + |β| := by
    calc ‖H ^ 2 + (β : ℂ)‖ ≤ ‖H ^ 2‖ + ‖(β : ℂ)‖ := norm_add_le _ _
      _ = ‖H‖ ^ 2 + |β| := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖H‖ ^ 2 ≤ MH ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hH 2
  linarith

/-- **Eikonal defect is `O(|s|³)`:** under the first-order Fermi Taylor bounds and the Riccati
relation, `‖tubeEikonal − 1‖ ≤ eikConst C δ M_H M_β · |s|³` for `|s| ≤ δ`. -/
theorem tubeEikonal_sub_one_le {g₁₁ g₁₂ g₂₂ s β C δ MH Mβ : ℝ} {H H' : ℂ}
    (hC : 0 ≤ C) (hs : |s| ≤ δ) (hric : H' = -(H ^ 2 + β))
    (hH : ‖H‖ ≤ MH) (hβ : |β| ≤ Mβ)
    (h₁₁ : |g₁₁ - 1 - β * s ^ 2| ≤ C * |s| ^ 3) (h₁₂ : |g₁₂| ≤ C * s ^ 2)
    (h₂₂ : |g₂₂ - 1| ≤ C * |s|) :
    ‖tubeEikonal g₁₁ g₁₂ g₂₂ s H H' - 1‖ ≤ eikConst C δ MH Mβ * |s| ^ 3 := by
  rw [tubeEikonal_sub_one_eq hric]
  set P : ℝ := (MH ^ 2 + Mβ) / 2
  set p : ℂ := H' / 2
  have hp : ‖p‖ ≤ P := norm_half_deriv_le hric hH hβ
  have hδ : 0 ≤ δ := (abs_nonneg s).trans hs
  have hMH : 0 ≤ MH := (norm_nonneg H).trans hH
  have hMβ : 0 ≤ Mβ := (abs_nonneg β).trans hβ
  have hP : 0 ≤ P := (norm_nonneg p).trans hp
  have has : 0 ≤ |s| := abs_nonneg s
  have hs2 : ‖(s : ℂ) ^ 2‖ = |s| ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hsn : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hs2δ : |s| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ has hs 2
  -- `‖1 + p s²‖ ≤ 1 + P δ²`
  have hA : ‖1 + p * (s : ℂ) ^ 2‖ ≤ 1 + P * δ ^ 2 := by
    calc ‖1 + p * (s : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖p‖ * ‖(s : ℂ) ^ 2‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ 1 + P * δ ^ 2 := by
          rw [norm_one, hs2]; gcongr
  have hA0 : 0 ≤ 1 + P * δ ^ 2 := by positivity
  -- term bounds
  have t1 : ‖(((g₁₁ - 1 - β * s ^ 2 : ℝ)) : ℂ) * (1 + p * (s : ℂ) ^ 2) ^ 2‖ ≤
      C * (1 + P * δ ^ 2) ^ 2 * |s| ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |g₁₁ - 1 - β * s ^ 2| * ‖1 + p * (s : ℂ) ^ 2‖ ^ 2
        ≤ (C * |s| ^ 3) * (1 + P * δ ^ 2) ^ 2 := by
          gcongr
      _ = C * (1 + P * δ ^ 2) ^ 2 * |s| ^ 3 := by ring
  have t2 : ‖2 * (g₁₂ : ℂ) * (1 + p * (s : ℂ) ^ 2) * H * s‖ ≤
      2 * C * (1 + P * δ ^ 2) * MH * |s| ^ 3 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, hsn]
    have hsq : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    calc 2 * |g₁₂| * ‖1 + p * (s : ℂ) ^ 2‖ * ‖H‖ * |s|
        ≤ 2 * (C * s ^ 2) * (1 + P * δ ^ 2) * MH * |s| := by gcongr
      _ = 2 * C * (1 + P * δ ^ 2) * MH * |s| ^ 3 := by rw [hsq]; ring
  have t3 : ‖(((g₂₂ - 1 : ℝ)) : ℂ) * H ^ 2 * (s : ℂ) ^ 2‖ ≤ C * MH ^ 2 * |s| ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hs2]
    calc |g₂₂ - 1| * ‖H‖ ^ 2 * |s| ^ 2 ≤ (C * |s|) * MH ^ 2 * |s| ^ 2 := by gcongr
      _ = C * MH ^ 2 * |s| ^ 3 := by ring
  have hs4 : |s| ^ 4 ≤ δ * |s| ^ 3 := by
    rw [show |s| ^ 4 = |s| * |s| ^ 3 by ring]; gcongr
  have hs6 : |s| ^ 6 ≤ δ ^ 3 * |s| ^ 3 := by
    rw [show |s| ^ 6 = |s| ^ 3 * |s| ^ 3 by ring]
    gcongr
  have t4 : ‖(2 * (β : ℂ) * p + p ^ 2) * (s : ℂ) ^ 4‖ ≤ (2 * Mβ * P + P ^ 2) * δ * |s| ^ 3 := by
    rw [norm_mul, norm_pow, hsn]
    have hq : ‖2 * (β : ℂ) * p + p ^ 2‖ ≤ 2 * Mβ * P + P ^ 2 := by
      calc ‖2 * (β : ℂ) * p + p ^ 2‖ ≤ ‖2 * (β : ℂ) * p‖ + ‖p ^ 2‖ := norm_add_le _ _
        _ = 2 * |β| * ‖p‖ + ‖p‖ ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
              norm_pow]
        _ ≤ 2 * Mβ * P + P ^ 2 := by gcongr
    calc ‖2 * (β : ℂ) * p + p ^ 2‖ * |s| ^ 4 ≤ (2 * Mβ * P + P ^ 2) * (δ * |s| ^ 3) := by
          gcongr
      _ = (2 * Mβ * P + P ^ 2) * δ * |s| ^ 3 := by ring
  have t5 : ‖(β : ℂ) * p ^ 2 * (s : ℂ) ^ 6‖ ≤ Mβ * P ^ 2 * δ ^ 3 * |s| ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hsn, Complex.norm_real, Real.norm_eq_abs]
    calc |β| * ‖p‖ ^ 2 * |s| ^ 6 ≤ Mβ * P ^ 2 * (δ ^ 3 * |s| ^ 3) := by gcongr
      _ = Mβ * P ^ 2 * δ ^ 3 * |s| ^ 3 := by ring
  have hsum := (((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add t1 t2)) t3)) t4)) t5)))
  refine hsum.trans (le_of_eq ?_)
  simp only [eikConst, P]
  ring

/-! ## The transport defect -/

/-- The constant bounding `‖g₁₁ ψ_t + g₁₂ ψ_s − 1‖ / |s|`. -/
noncomputable def gradConst (C δ MH Mβ : ℝ) : ℝ :=
  (C * δ ^ 2 + Mβ * δ) * (1 + (MH ^ 2 + Mβ) / 2 * δ ^ 2) + (MH ^ 2 + Mβ) / 2 * δ +
    C * MH * δ ^ 2

/-- The `t`-component of `h⁻¹ ∇ψ` is `1 + O(|s|)`: `‖g₁₁ ψ_t + g₁₂ ψ_s − 1‖ ≤ gradConst · |s|`. -/
theorem tubeGrad_sub_one_le {g₁₁ g₁₂ s β C δ MH Mβ : ℝ} {H H' : ℂ}
    (hC : 0 ≤ C) (hs : |s| ≤ δ) (hric : H' = -(H ^ 2 + β))
    (hH : ‖H‖ ≤ MH) (hβ : |β| ≤ Mβ)
    (h₁₁ : |g₁₁ - 1 - β * s ^ 2| ≤ C * |s| ^ 3) (h₁₂ : |g₁₂| ≤ C * s ^ 2) :
    ‖(g₁₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) + (g₁₂ : ℂ) * (H * s) - 1‖ ≤
      gradConst C δ MH Mβ * |s| := by
  set P : ℝ := (MH ^ 2 + Mβ) / 2
  have hp : ‖H' / 2‖ ≤ P := norm_half_deriv_le hric hH hβ
  have hδ : 0 ≤ δ := (abs_nonneg s).trans hs
  have hMH : 0 ≤ MH := (norm_nonneg H).trans hH
  have hMβ : 0 ≤ Mβ := (abs_nonneg β).trans hβ
  have hP : 0 ≤ P := (norm_nonneg _).trans hp
  have has : 0 ≤ |s| := abs_nonneg s
  have hsn : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hsq : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have hid : (g₁₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) + (g₁₂ : ℂ) * (H * s) - 1 =
      (((g₁₁ - 1 : ℝ)) : ℂ) * (1 + H' / 2 * (s : ℂ) ^ 2) + H' / 2 * (s : ℂ) ^ 2 +
        (g₁₂ : ℂ) * H * s := by push_cast; ring
  rw [hid]
  have hg1 : |g₁₁ - 1| ≤ (C * δ ^ 2 + Mβ * δ) * |s| := by
    have h1 : |g₁₁ - 1| ≤ |g₁₁ - 1 - β * s ^ 2| + |β| * s ^ 2 := by
      have := abs_add_le (g₁₁ - 1 - β * s ^ 2) (β * s ^ 2)
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at this
      simpa using this
    have h3 : |s| ^ 3 ≤ δ ^ 2 * |s| := by
      rw [show |s| ^ 3 = |s| ^ 2 * |s| by ring]
      have : |s| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ has hs 2
      gcongr
    have h4 : s ^ 2 ≤ δ * |s| := by rw [hsq, sq]; gcongr
    calc |g₁₁ - 1| ≤ C * |s| ^ 3 + Mβ * s ^ 2 := by
          refine h1.trans (add_le_add h₁₁ ?_); gcongr
      _ ≤ C * (δ ^ 2 * |s|) + Mβ * (δ * |s|) := by gcongr
      _ = (C * δ ^ 2 + Mβ * δ) * |s| := by ring
  have hA : ‖1 + H' / 2 * (s : ℂ) ^ 2‖ ≤ 1 + P * δ ^ 2 := by
    calc ‖1 + H' / 2 * (s : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖H' / 2‖ * ‖(s : ℂ) ^ 2‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ 1 + P * δ ^ 2 := by
          rw [norm_one, norm_pow, hsn]; gcongr
  have t1 : ‖(((g₁₁ - 1 : ℝ)) : ℂ) * (1 + H' / 2 * (s : ℂ) ^ 2)‖ ≤
      (C * δ ^ 2 + Mβ * δ) * (1 + P * δ ^ 2) * |s| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |g₁₁ - 1| * ‖1 + H' / 2 * (s : ℂ) ^ 2‖
        ≤ ((C * δ ^ 2 + Mβ * δ) * |s|) * (1 + P * δ ^ 2) := by gcongr
      _ = (C * δ ^ 2 + Mβ * δ) * (1 + P * δ ^ 2) * |s| := by ring
  have t2 : ‖H' / 2 * (s : ℂ) ^ 2‖ ≤ P * δ * |s| := by
    rw [norm_mul, norm_pow, hsn]
    calc ‖H' / 2‖ * |s| ^ 2 ≤ P * (δ * |s|) := by
          rw [sq]; gcongr
      _ = P * δ * |s| := by ring
  have t3 : ‖(g₁₂ : ℂ) * H * s‖ ≤ C * MH * δ ^ 2 * |s| := by
    rw [norm_mul, norm_mul, hsn, Complex.norm_real, Real.norm_eq_abs]
    calc |g₁₂| * ‖H‖ * |s| ≤ (C * s ^ 2) * MH * |s| := by gcongr
      _ = C * MH * |s| ^ 2 * |s| := by rw [hsq]; ring
      _ ≤ C * MH * δ ^ 2 * |s| := by
          have : |s| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ has hs 2
          gcongr
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2))
    t3)).trans (le_of_eq ?_)
  simp only [gradConst, P]
  ring

/-- **Transport defect is `O(|s|)`:** if the amplitude `α(t)` solves the transport ODE
`2 α' + (H + 2λ) α = 0` and the Laplacian of the phase satisfies `|Δψ − H| ≤ C_L |s|`, then
the `τ`-coefficient `2 i λ α + i (2 (g₁₁ ψ_t + g₁₂ ψ_s) α' + Δψ · α)` of the beam residual is
at most `(2 gradConst · M_{α'} + C_L M_α) · |s|`. -/
theorem tubeTransport_le {g₁₁ g₁₂ s β C δ MH Mβ lam CL Mα Mα' : ℝ} {H H' α α' Lap : ℂ}
    (hC : 0 ≤ C) (hs : |s| ≤ δ) (hric : H' = -(H ^ 2 + β))
    (hH : ‖H‖ ≤ MH) (hβ : |β| ≤ Mβ)
    (h₁₁ : |g₁₁ - 1 - β * s ^ 2| ≤ C * |s| ^ 3) (h₁₂ : |g₁₂| ≤ C * s ^ 2)
    (htr : 2 * α' + (H + 2 * (lam : ℂ)) * α = 0)
    (hLap : ‖Lap - H‖ ≤ CL * |s|) (hα : ‖α‖ ≤ Mα) (hα' : ‖α'‖ ≤ Mα') :
    ‖2 * Complex.I * (lam : ℂ) * α +
        Complex.I * (2 * ((g₁₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) + (g₁₂ : ℂ) * (H * s)) * α' +
          Lap * α)‖ ≤
      (2 * gradConst C δ MH Mβ * Mα' + CL * Mα) * |s| := by
  set G : ℂ := (g₁₁ : ℂ) * (1 + H' * (s : ℂ) ^ 2 / 2) + (g₁₂ : ℂ) * (H * s)
  have hG := tubeGrad_sub_one_le (g₁₁ := g₁₁) (g₁₂ := g₁₂) hC hs hric hH hβ h₁₁ h₁₂
  have hid : 2 * Complex.I * (lam : ℂ) * α + Complex.I * (2 * G * α' + Lap * α) =
      Complex.I * (2 * α' + (H + 2 * (lam : ℂ)) * α) +
        Complex.I * (2 * (G - 1) * α' + (Lap - H) * α) := by ring
  rw [hid, htr, mul_zero, zero_add, norm_mul, Complex.norm_I, one_mul]
  have hMα' : 0 ≤ Mα' := (norm_nonneg _).trans hα'
  have hMα : 0 ≤ Mα := (norm_nonneg _).trans hα
  have hgc : 0 ≤ gradConst C δ MH Mβ * |s| := (norm_nonneg _).trans hG
  have hcl : 0 ≤ CL * |s| := (norm_nonneg _).trans hLap
  calc ‖2 * (G - 1) * α' + (Lap - H) * α‖
      ≤ 2 * ‖G - 1‖ * ‖α'‖ + ‖Lap - H‖ * ‖α‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_two]
    _ ≤ 2 * (gradConst C δ MH Mβ * |s|) * Mα' + (CL * |s|) * Mα := by gcongr
    _ = (2 * gradConst C δ MH Mβ * Mα' + CL * Mα) * |s| := by ring

/-! ## Gaussian decay and the Jacobi bounds -/

/-- The tube phase `ψ(t, s) = t + H(t) s² / 2`. -/
noncomputable def tubePhase (H : ℝ → ℂ) (t s : ℝ) : ℂ := (t : ℂ) + H t * (s : ℂ) ^ 2 / 2

/-- **Gaussian decay of the beam:** `‖e^{iτψ(t,s)}‖ = e^{−τ Im H(t) s² / 2}`. -/
theorem norm_cexp_tubePhase (τ : ℝ) (H : ℝ → ℂ) (t s : ℝ) :
    ‖Complex.exp (Complex.I * (τ : ℂ) * tubePhase H t s)‖ =
      Real.exp (-(τ * (H t).im * s ^ 2 / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  unfold tubePhase
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.add_re, Complex.div_ofNat_re,
    Complex.mul_re, sq]
  ring

/-- **Uniform Jacobi/Riccati bounds on `[a, b]`:** for the complex Jacobi solution
(`y'' + K y = 0`, `y(0) = 1`, `y'(0) = i`), `H = y'/y` satisfies `Im H ≥ c₀ > 0` and
`‖H‖ ≤ M_H` on `[a, b]`. These are the constants the beam bounds use. -/
theorem exists_jacobi_riccati_bounds {K : ℝ → ℝ} {y : ℝ → ℂ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t : ℝ, deriv (deriv y) t + ((K t : ℝ) : ℂ) * y t = 0)
    (hy0 : y 0 = 1) (hdy0 : deriv y 0 = Complex.I) (a b : ℝ) :
    ∃ c₀ MH : ℝ, 0 < c₀ ∧ ∀ t ∈ Set.Icc a b,
      c₀ ≤ (deriv y t / y t).im ∧ ‖deriv y t / y t‖ ≤ MH := by
  have hne : ∀ t, y t ≠ 0 := jacobi_ne_zero hy hode hy0 hdy0
  have hy' : ContDiff ℝ 1 (deriv y) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) y from hy)).2.2
  have hH : Continuous (fun t => deriv y t / y t) := hy'.continuous.div hy.continuous hne
  have hK : IsCompact (Set.Icc a b) := isCompact_Icc
  rcases (Set.Icc a b).eq_empty_or_nonempty with hemp | hnon
  · exact ⟨1, 0, one_pos, fun t ht => by simp [hemp] at ht⟩
  obtain ⟨t₁, _, ht₁⟩ := hK.exists_isMinOn hnon (Complex.continuous_im.comp hH).continuousOn
  obtain ⟨t₂, _, ht₂⟩ := hK.exists_isMaxOn hnon hH.norm.continuousOn
  refine ⟨(deriv y t₁ / y t₁).im, ‖deriv y t₂ / y t₂‖,
    (riccati_im_eq_inv_norm_sq hy hode hy0 hdy0 t₁).2, fun t ht => ⟨ht₁ ht, ht₂ ht⟩⟩

end MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
