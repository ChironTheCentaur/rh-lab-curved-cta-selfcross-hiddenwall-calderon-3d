/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Cross terms of two beam passes at a transversal crossing (DKLS gluing, piece G4)

A Gaussian beam along a geodesic that crosses itself is a sum over short pieces. In the product
`b₁ b₂` of two such beams, a pair of pieces from two *different* passes through a crossing point
`x* = γ(t₁) = γ(t₂)` contributes a cross term. This file proves that every such cross term is
`O(τ^{-1/2})`, uniformly for `τ > 0`, as soon as the two transverse Fermi coordinates
`s₁ = (Θ₁ y).2`, `s₂ = (Θ₂ y).2` are local coordinates on the overlap of the two tubes
(Dos Santos Ferreira–Kurylev–Lassas–Salo 2016, Sec. 4). It is a size bound: no oscillation is
used. The amplitudes are `≈ τ^{1/4}` each, and the two Gaussians `e^{-cτ s₁²/2}`,
`e^{-cτ s₂²/2}` decay in independent directions, so their overlap has area `O(1/τ)`.

* `IsTransversalPatch F F' κ U`: `F` is injective on the measurable set `U`, has derivative `F'`
  within `U`, and `κ ≤ |det F'|` there.
* `setIntegral_gauss_comp_le`: on a transversal patch, `∫_U e^{-b‖F y‖²} ≤ π / (b κ)`
  (change of variables + the planar Gaussian integral).
* `crossPair Θ₁ Θ₂ y = (s₁(y), s₂(y))`, `norm_crossPair_sq`.
* `norm_cutBeam_le_gauss`: `‖cutBeam‖ ≤ τ^{1/4} M e^{-(τ c / 2) s²}` when `Im H ≥ c` on the
  parameter interval.
* `cutBeam_cross_integral_le`: **the cross-term bound** (for `τ > 0`)
  `‖∫_{Q_L} f · b₁ · conj b₂‖ ≤ L M_f M₁ M₂ #P (2π / (c κ)) / √τ`
  when the overlap of the two tubes is covered by finitely many transversal patches for
  `crossPair Θ₁ Θ₂`.
* `tendsto_cutBeam_cross_integral`: the cross term tends to `0` as `τ → ∞`.

Transversality is a hypothesis here, in patch form. Producing the patches from a crossing with
`γ'(t₁)`, `γ'(t₂)` independent (inverse function theorem) is the job of a bridge lemma.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D

open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3 e2)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeam3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamEikonal2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamResidual3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamCutoff3D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeL2_3D

/-! ## The planar Gaussian integral -/

lemma integral_gauss_R2 {b : ℝ} (hb : 0 < b) :
    ∫ v : R2, Real.exp (-b * ‖v‖ ^ 2) = π / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp

lemma integrable_gauss_R2 {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : R2 => Real.exp (-b * ‖v‖ ^ 2)) :=
  Integrable.of_integral_ne_zero (by rw [integral_gauss_R2 hb]; positivity)

/-! ## Transversal patches -/

/-- `F` is a coordinate map on `U` with Jacobian at least `κ`: injective on the measurable set
`U`, derivative `F'` within `U`, and `κ ≤ |det F'|` on `U`. -/
structure IsTransversalPatch (F : R2 → R2) (F' : R2 → (R2 →L[ℝ] R2)) (κ : ℝ) (U : Set R2) :
    Prop where
  measurableSet : MeasurableSet U
  hasFDerivWithinAt : ∀ y ∈ U, HasFDerivWithinAt F (F' y) U y
  injOn : Set.InjOn F U
  det_ge : ∀ y ∈ U, κ ≤ |(F' y).det|

/-- **Gaussian integral over a transversal patch:** `∫_U e^{-b‖F y‖²} ≤ π / b / κ`. -/
theorem setIntegral_gauss_comp_le {F : R2 → R2} {F' : R2 → (R2 →L[ℝ] R2)} {κ : ℝ}
    {U : Set R2} (hP : IsTransversalPatch F F' κ U) (hκ : 0 < κ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y => Real.exp (-b * ‖F y‖ ^ 2)) U ∧
      ∫ y in U, Real.exp (-b * ‖F y‖ ^ 2) ≤ π / b / κ := by
  set g : R2 → ℝ := fun v => Real.exp (-b * ‖v‖ ^ 2) with hgdef
  have hg : Integrable g := integrable_gauss_R2 hb
  have hg0 : ∀ v, 0 ≤ g v := fun v => (Real.exp_pos _).le
  have hint : IntegrableOn (fun y => |(F' y).det| • g (F y)) U :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hP.measurableSet
      hP.hasFDerivWithinAt hP.injOn g).1 hg.integrableOn
  have hcont : ContinuousOn F U := fun y hy => (hP.hasFDerivWithinAt y hy).continuousWithinAt
  have hgc : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hmeas : AEStronglyMeasurable (fun y => g (F y)) (volume.restrict U) :=
    (hgc.comp_continuousOn hcont).aestronglyMeasurable hP.measurableSet
  have hle : ∀ y ∈ U, g (F y) ≤ κ⁻¹ * (|(F' y).det| • g (F y)) := by
    intro y hy
    rw [smul_eq_mul, ← mul_assoc]
    have h1 : 1 ≤ κ⁻¹ * |(F' y).det| := by
      rw [le_inv_mul_iff₀ hκ, mul_one]; exact hP.det_ge y hy
    nlinarith [hg0 (F y)]
  have hI : IntegrableOn (fun y => g (F y)) U := by
    refine Integrable.mono' (hint.const_mul κ⁻¹) hmeas ?_
    refine (ae_restrict_iff' hP.measurableSet).2 (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]
    exact hle y hy
  refine ⟨hI, ?_⟩
  calc ∫ y in U, g (F y) ≤ ∫ y in U, κ⁻¹ * (|(F' y).det| • g (F y)) :=
        setIntegral_mono_on hI (hint.const_mul κ⁻¹) hP.measurableSet hle
    _ = κ⁻¹ * ∫ x in F '' U, g x := by
        rw [integral_const_mul, integral_image_eq_integral_abs_det_fderiv_smul volume
          hP.measurableSet hP.hasFDerivWithinAt hP.injOn g]
    _ ≤ κ⁻¹ * ∫ x, g x :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hg (Eventually.of_forall hg0))
          (inv_nonneg.2 hκ.le)
    _ = π / b / κ := by rw [integral_gauss_R2 hb]; field_simp

/-! ## The pair of transverse coordinates -/

/-- The two transverse Fermi coordinates `(s₁(y), s₂(y))` of two tube charts. -/
noncomputable def crossPair (Θ₁ Θ₂ : R2 → ℝ × ℝ) (y : R2) : R2 := mk2 (Θ₁ y).2 (Θ₂ y).2

lemma norm_crossPair_sq (Θ₁ Θ₂ : R2 → ℝ × ℝ) (y : R2) :
    ‖crossPair Θ₁ Θ₂ y‖ ^ 2 = (Θ₁ y).2 ^ 2 + (Θ₂ y).2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [crossPair, Fin.sum_univ_two]

/-- The overlap profile: a sum over the patches of `1_{U i} e^{-b‖F‖²}`. -/
noncomputable def crossProfile {ι : Type*} (P : Finset ι) (U : ι → Set R2) (F : R2 → R2)
    (b : ℝ) (y : R2) : ℝ :=
  ∑ i ∈ P, (U i).indicator (fun y => Real.exp (-b * ‖F y‖ ^ 2)) y

lemma crossProfile_nonneg {ι : Type*} (P : Finset ι) (U : ι → Set R2) (F : R2 → R2) (b : ℝ)
    (y : R2) : 0 ≤ crossProfile P U F b y :=
  Finset.sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

lemma le_crossProfile {ι : Type*} {P : Finset ι} {U : ι → Set R2} (F : R2 → R2) (b : ℝ)
    {y : R2} (hy : y ∈ ⋃ i ∈ P, U i) :
    Real.exp (-b * ‖F y‖ ^ 2) ≤ crossProfile P U F b y := by
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 hy
  have h := Finset.single_le_sum (f := fun j => (U j).indicator
    (fun y => Real.exp (-b * ‖F y‖ ^ 2)) y)
    (fun j _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) hi
  simpa [crossProfile, Set.indicator_of_mem hyi] using h

theorem crossProfile_bounds {ι : Type*} {P : Finset ι} {U : ι → Set R2} {F : R2 → R2}
    {F' : R2 → (R2 →L[ℝ] R2)} {κ : ℝ} (hP : ∀ i ∈ P, IsTransversalPatch F F' κ (U i))
    (hκ : 0 < κ) {b : ℝ} (hb : 0 < b) :
    Integrable (crossProfile P U F b) ∧
      ∫ y, crossProfile P U F b y ≤ P.card * (π / b / κ) := by
  have hi : ∀ i ∈ P, Integrable ((U i).indicator (fun y => Real.exp (-b * ‖F y‖ ^ 2))) :=
    fun i hiP => (integrable_indicator_iff (hP i hiP).measurableSet).2
      (setIntegral_gauss_comp_le (hP i hiP) hκ hb).1
  have hint : Integrable (crossProfile P U F b) := by
    have := integrable_finsetSum P hi
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [crossProfile]
  refine ⟨hint, ?_⟩
  have heq : ∫ y, crossProfile P U F b y =
      ∑ i ∈ P, ∫ y in U i, Real.exp (-b * ‖F y‖ ^ 2) := by
    unfold crossProfile
    rw [integral_finsetSum P hi]
    refine Finset.sum_congr rfl fun i hiP => ?_
    rw [integral_indicator (hP i hiP).measurableSet]
  rw [heq]
  calc ∑ i ∈ P, ∫ y in U i, Real.exp (-b * ‖F y‖ ^ 2) ≤ ∑ _i ∈ P, π / b / κ :=
        Finset.sum_le_sum fun i hiP => (setIntegral_gauss_comp_le (hP i hiP) hκ hb).2
    _ = P.card * (π / b / κ) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Pointwise size of a cut beam -/

section Beams

variable {μ : R2 → ℝ} {Φ : ℝ × ℝ → R2} {a b δ C C₂ : ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ}
  {V : Set R2}

/-- `‖b_τ(x)‖ ≤ τ^{1/4} M e^{-(τ c / 2) s²}`, `s = (Θ (yz2 x)).2`, if `|χ| ≤ 1`, `‖A‖ ≤ M` and
`Im H ≥ c` on the parameter interval. Holds at every `x` (the beam vanishes off the tube). -/
theorem norm_cutBeam_le_gauss (hT : TubeInverseChart μ Φ a b δ C C₂ β Θ V) {τ lam c M : ℝ}
    (hτ : 0 ≤ τ) {H : ℝ → ℂ} {χ : ℝ → ℝ} {A : ℝ → ℂ}
    (hχs : ∀ s, s ∉ Set.Icc (-δ) δ → χ s = 0) (hAs : ∀ t, t ∉ Set.Icc a b → A t = 0)
    (hχ : ∀ s, |χ s| ≤ 1) (hA : ∀ t, ‖A t‖ ≤ M) (hH : ∀ t ∈ Set.Icc a b, c ≤ (H t).im)
    (x : R3) :
    ‖cutBeam τ lam H χ A Θ V x‖ ≤
      τ ^ (1 / 4 : ℝ) * (M * Real.exp (-(τ * c / 2) * (Θ (yz2 x)).2 ^ 2)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA 0)
  have hR : 0 ≤ τ ^ (1 / 4 : ℝ) * (M * Real.exp (-(τ * c / 2) * (Θ (yz2 x)).2 ^ 2)) :=
    mul_nonneg (Real.rpow_nonneg hτ _) (mul_nonneg hM (Real.exp_pos _).le)
  by_cases hx : yz2 x ∈ Φ '' (Set.Icc a b ×ˢ Set.Icc (-δ) δ)
  · rw [norm_cutBeam hT hτ hx]
    set p := Θ (yz2 x)
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ _)
    by_cases ht : p.1 ∈ Set.Icc a b
    · have hexp : Real.exp (-(τ * (H p.1).im * p.2 ^ 2 / 2)) ≤
          Real.exp (-(τ * c / 2) * p.2 ^ 2) := by
        apply Real.exp_le_exp.2
        have h1 : τ * c * p.2 ^ 2 ≤ τ * (H p.1).im * p.2 ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hH p.1 ht) hτ) (sq_nonneg _)
        linarith
      have h2 : |χ p.2| * ‖A p.1‖ ≤ 1 * M :=
        mul_le_mul (hχ _) (hA _) (norm_nonneg _) zero_le_one
      calc |χ p.2| * ‖A p.1‖ * Real.exp (-(τ * (H p.1).im * p.2 ^ 2 / 2))
          ≤ (1 * M) * Real.exp (-(τ * c / 2) * p.2 ^ 2) :=
            mul_le_mul h2 hexp (Real.exp_pos _).le (by linarith)
        _ = M * Real.exp (-(τ * c / 2) * p.2 ^ 2) := by ring
    · rw [hAs _ ht]
      simpa using mul_nonneg hM (Real.exp_pos _).le
  · rw [cutBeam_eq_zero hT hχs hAs hx, norm_zero]
    exact hR

end Beams

/-! ## The cross-term bound -/

section Cross

variable {μ₁ μ₂ : R2 → ℝ} {Φ₁ Φ₂ : ℝ × ℝ → R2} {a₁ b₁ δ₁ C₁ D₁ a₂ b₂ δ₂ C₂ D₂ : ℝ}
  {β₁ β₂ : ℝ → ℝ} {Θ₁ Θ₂ : R2 → ℝ × ℝ} {V₁ V₂ : Set R2}

/-- **Cross term of two beam pieces at transversal crossings (DKLS G4).** If the overlap of the
two tubes `Φ₁(S₁) ∩ Φ₂(S₂)` is covered by finitely many transversal patches of
`crossPair Θ₁ Θ₂` (Jacobian `≥ κ > 0`), then for every `τ > 0`
`‖∫_{Q_L} f · b₁ · conj b₂‖ ≤ L M_f M₁ M₂ #P (2π / (c κ)) / √τ`. -/
theorem cutBeam_cross_integral_le
    (hT₁ : TubeInverseChart μ₁ Φ₁ a₁ b₁ δ₁ C₁ D₁ β₁ Θ₁ V₁)
    (hT₂ : TubeInverseChart μ₂ Φ₂ a₂ b₂ δ₂ C₂ D₂ β₂ Θ₂ V₂)
    {H₁ H₂ : ℝ → ℂ} {χ₁ χ₂ : ℝ → ℝ} {A₁ A₂ : ℝ → ℂ} {c M₁ M₂ : ℝ} (hc : 0 < c)
    (hχs₁ : ∀ s, s ∉ Set.Icc (-δ₁) δ₁ → χ₁ s = 0) (hAs₁ : ∀ t, t ∉ Set.Icc a₁ b₁ → A₁ t = 0)
    (hχs₂ : ∀ s, s ∉ Set.Icc (-δ₂) δ₂ → χ₂ s = 0) (hAs₂ : ∀ t, t ∉ Set.Icc a₂ b₂ → A₂ t = 0)
    (hχ₁ : ∀ s, |χ₁ s| ≤ 1) (hχ₂ : ∀ s, |χ₂ s| ≤ 1)
    (hA₁ : ∀ t, ‖A₁ t‖ ≤ M₁) (hA₂ : ∀ t, ‖A₂ t‖ ≤ M₂)
    (hH₁ : ∀ t ∈ Set.Icc a₁ b₁, c ≤ (H₁ t).im) (hH₂ : ∀ t ∈ Set.Icc a₂ b₂, c ≤ (H₂ t).im)
    {ι : Type*} {P : Finset ι} {U : ι → Set R2} {F' : R2 → (R2 →L[ℝ] R2)} {κ : ℝ}
    (hκ : 0 < κ) (hpatch : ∀ i ∈ P, IsTransversalPatch (crossPair Θ₁ Θ₂) F' κ (U i))
    (hcover : Φ₁ '' (Set.Icc a₁ b₁ ×ˢ Set.Icc (-δ₁) δ₁) ∩
      Φ₂ '' (Set.Icc a₂ b₂ ×ˢ Set.Icc (-δ₂) δ₂) ⊆ ⋃ i ∈ P, U i)
    {L Mf : ℝ} (hL : 0 ≤ L) (hMf : 0 ≤ Mf) {f : R3 → ℂ} (hf : ∀ x ∈ boxSetND b3 L, ‖f x‖ ≤ Mf)
    {τ lam₁ lam₂ : ℝ} (hτ : 0 < τ) :
    ‖∫ x in boxSetND b3 L, f x * (cutBeam τ lam₁ H₁ χ₁ A₁ Θ₁ V₁ x *
        star (cutBeam τ lam₂ H₂ χ₂ A₂ Θ₂ V₂ x))‖ ≤
      L * Mf * M₁ * M₂ * P.card * (2 * π / (c * κ)) / Real.sqrt τ := by
  set bb : ℝ := τ * c / 2 with hbb
  have hb : 0 < bb := by positivity
  set k := crossProfile P U (crossPair Θ₁ Θ₂) bb with hk
  obtain ⟨hkI, hkle⟩ := crossProfile_bounds hpatch hκ hb
  have hk0 : ∀ y, 0 ≤ k y := crossProfile_nonneg P U _ bb
  obtain ⟨hQI, hQle⟩ := setIntegral_box_comp_yz2_le hL hkI hk0
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hA₁ 0)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hA₂ 0)
  have hsq : τ ^ (1 / 4 : ℝ) * τ ^ (1 / 4 : ℝ) = Real.sqrt τ := by
    rw [← Real.rpow_add hτ, Real.sqrt_eq_rpow]; norm_num
  set K : ℝ := Mf * (Real.sqrt τ * (M₁ * M₂)) with hK
  -- pointwise bound on `Q_L`
  have hpt : ∀ x ∈ boxSetND b3 L, ‖f x * (cutBeam τ lam₁ H₁ χ₁ A₁ Θ₁ V₁ x *
      star (cutBeam τ lam₂ H₂ χ₂ A₂ Θ₂ V₂ x))‖ ≤ K * k (yz2 x) := by
    intro x hx
    have hfx := hf x hx
    have hMf0 : 0 ≤ Mf := hMf
    rw [norm_mul, norm_mul, norm_star]
    by_cases hO : yz2 x ∈ Φ₁ '' (Set.Icc a₁ b₁ ×ˢ Set.Icc (-δ₁) δ₁) ∩
        Φ₂ '' (Set.Icc a₂ b₂ ×ˢ Set.Icc (-δ₂) δ₂)
    · have e₁ := norm_cutBeam_le_gauss hT₁ (lam := lam₁) hτ.le hχs₁ hAs₁ hχ₁ hA₁ hH₁ x
      have e₂ := norm_cutBeam_le_gauss hT₂ (lam := lam₂) hτ.le hχs₂ hAs₂ hχ₂ hA₂ hH₂ x
      have hprod : ‖cutBeam τ lam₁ H₁ χ₁ A₁ Θ₁ V₁ x‖ * ‖cutBeam τ lam₂ H₂ χ₂ A₂ Θ₂ V₂ x‖ ≤
          Real.sqrt τ * (M₁ * M₂) * Real.exp (-bb * ‖crossPair Θ₁ Θ₂ (yz2 x)‖ ^ 2) := by
        refine (mul_le_mul e₁ e₂ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hτ.le _)
          (mul_nonneg hM₁ (Real.exp_pos _).le))).trans (le_of_eq ?_)
        rw [norm_crossPair_sq, ← hsq]
        have : Real.exp (-bb * ((Θ₁ (yz2 x)).2 ^ 2 + (Θ₂ (yz2 x)).2 ^ 2)) =
            Real.exp (-(τ * c / 2) * (Θ₁ (yz2 x)).2 ^ 2) *
              Real.exp (-(τ * c / 2) * (Θ₂ (yz2 x)).2 ^ 2) := by
          rw [← Real.exp_add, hbb]; ring_nf
        rw [this]; ring
      have hle := le_crossProfile (crossPair Θ₁ Θ₂) bb (hcover hO)
      calc ‖f x‖ * (‖cutBeam τ lam₁ H₁ χ₁ A₁ Θ₁ V₁ x‖ * ‖cutBeam τ lam₂ H₂ χ₂ A₂ Θ₂ V₂ x‖)
          ≤ Mf * (Real.sqrt τ * (M₁ * M₂) *
              Real.exp (-bb * ‖crossPair Θ₁ Θ₂ (yz2 x)‖ ^ 2)) :=
            mul_le_mul hfx hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hMf0
        _ ≤ Mf * (Real.sqrt τ * (M₁ * M₂) * k (yz2 x)) := by
            refine mul_le_mul_of_nonneg_left ?_ hMf0
            exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ = K * k (yz2 x) := by rw [hK]; ring
    · have hz : cutBeam τ lam₁ H₁ χ₁ A₁ Θ₁ V₁ x = 0 ∨ cutBeam τ lam₂ H₂ χ₂ A₂ Θ₂ V₂ x = 0 := by
        by_cases h1 : yz2 x ∈ Φ₁ '' (Set.Icc a₁ b₁ ×ˢ Set.Icc (-δ₁) δ₁)
        · exact Or.inr (cutBeam_eq_zero hT₂ hχs₂ hAs₂ fun h2 => hO ⟨h1, h2⟩)
        · exact Or.inl (cutBeam_eq_zero hT₁ hχs₁ hAs₁ h1)
      have hK0 : 0 ≤ K := by rw [hK]; have := Real.sqrt_nonneg τ; positivity
      rcases hz with h | h <;> rw [h] <;> simpa using mul_nonneg hK0 (hk0 _)
  have hbound : ‖∫ x in boxSetND b3 L, f x * (cutBeam τ lam₁ H₁ χ₁ A₁ Θ₁ V₁ x *
        star (cutBeam τ lam₂ H₂ χ₂ A₂ Θ₂ V₂ x))‖ ≤ ∫ x in boxSetND b3 L, K * k (yz2 x) :=
    norm_integral_le_of_norm_le (hQI.const_mul K)
      ((ae_restrict_iff' (measurableSet_boxSetND b3 L)).2 (Eventually.of_forall hpt))
  have hK0 : 0 ≤ K := by rw [hK]; have := Real.sqrt_nonneg τ; positivity
  refine hbound.trans ?_
  rw [integral_const_mul]
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  calc K * ∫ x in boxSetND b3 L, k (yz2 x) ≤ K * (L * (P.card * (π / bb / κ))) :=
        mul_le_mul_of_nonneg_left (hQle.trans (mul_le_mul_of_nonneg_left hkle hL)) hK0
    _ = L * Mf * M₁ * M₂ * P.card * (2 * π / (c * κ)) / Real.sqrt τ := by
        rw [hK, hbb]
        have hτs : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
        have hc0 : c ≠ 0 := hc.ne'; have hk0 : κ ≠ 0 := hκ.ne'; have hs0 : Real.sqrt τ ≠ 0 := hs.ne'
        field_simp
        rw [hτs]
        ring

/-- **The cross term vanishes in the limit:** under the hypotheses of
`cutBeam_cross_integral_le`, `∫_{Q_L} f · b₁ · conj b₂ → 0` as `τ → ∞`. -/
theorem tendsto_cutBeam_cross_integral
    (hT₁ : TubeInverseChart μ₁ Φ₁ a₁ b₁ δ₁ C₁ D₁ β₁ Θ₁ V₁)
    (hT₂ : TubeInverseChart μ₂ Φ₂ a₂ b₂ δ₂ C₂ D₂ β₂ Θ₂ V₂)
    {H₁ H₂ : ℝ → ℂ} {χ₁ χ₂ : ℝ → ℝ} {A₁ A₂ : ℝ → ℂ} {c M₁ M₂ : ℝ} (hc : 0 < c)
    (hχs₁ : ∀ s, s ∉ Set.Icc (-δ₁) δ₁ → χ₁ s = 0) (hAs₁ : ∀ t, t ∉ Set.Icc a₁ b₁ → A₁ t = 0)
    (hχs₂ : ∀ s, s ∉ Set.Icc (-δ₂) δ₂ → χ₂ s = 0) (hAs₂ : ∀ t, t ∉ Set.Icc a₂ b₂ → A₂ t = 0)
    (hχ₁ : ∀ s, |χ₁ s| ≤ 1) (hχ₂ : ∀ s, |χ₂ s| ≤ 1)
    (hA₁ : ∀ t, ‖A₁ t‖ ≤ M₁) (hA₂ : ∀ t, ‖A₂ t‖ ≤ M₂)
    (hH₁ : ∀ t ∈ Set.Icc a₁ b₁, c ≤ (H₁ t).im) (hH₂ : ∀ t ∈ Set.Icc a₂ b₂, c ≤ (H₂ t).im)
    {ι : Type*} {P : Finset ι} {U : ι → Set R2} {F' : R2 → (R2 →L[ℝ] R2)} {κ : ℝ}
    (hκ : 0 < κ) (hpatch : ∀ i ∈ P, IsTransversalPatch (crossPair Θ₁ Θ₂) F' κ (U i))
    (hcover : Φ₁ '' (Set.Icc a₁ b₁ ×ˢ Set.Icc (-δ₁) δ₁) ∩
      Φ₂ '' (Set.Icc a₂ b₂ ×ˢ Set.Icc (-δ₂) δ₂) ⊆ ⋃ i ∈ P, U i)
    {L Mf : ℝ} (hL : 0 ≤ L) (hMf : 0 ≤ Mf) {f : R3 → ℂ} (hf : ∀ x ∈ boxSetND b3 L, ‖f x‖ ≤ Mf)
    (lam₁ lam₂ : ℝ) :
    Tendsto (fun τ : ℝ => ∫ x in boxSetND b3 L, f x * (cutBeam τ lam₁ H₁ χ₁ A₁ Θ₁ V₁ x *
        star (cutBeam τ lam₂ H₂ χ₂ A₂ Θ₂ V₂ x))) atTop (𝓝 0) := by
  set K : ℝ := L * Mf * M₁ * M₂ * P.card * (2 * π / (c * κ))
  have hlim : Tendsto (fun τ : ℝ => K / Real.sqrt τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  exact cutBeam_cross_integral_le hT₁ hT₂ hc hχs₁ hAs₁ hχs₂ hAs₂ hχ₁ hχ₂ hA₁ hA₂ hH₁ hH₂
    hκ hpatch hcover hL hMf hf hτ

end Cross

/-! ## From a transversal crossing to a patch (inverse function theorem) -/

section Bridge

lemma crossPair_eq_add (Θ₁ Θ₂ : R2 → ℝ × ℝ) :
    crossPair Θ₁ Θ₂ = fun y => (Θ₁ y).2 • e2 0 + (Θ₂ y).2 • e2 1 := by
  funext y; ext j
  fin_cases j <;> simp [crossPair, mk2, e2]

/-- **A transversal crossing gives a transversal patch.** Let `Θᵢ` be `C²` on open `Vᵢ`, inverting
`Φᵢ` near `pᵢ`, with `Φ₁ p₁ = Φ₂ p₂ = y`. If the two tangents `DΦ₁(p₁)(1,0)`, `DΦ₂(p₂)(1,0)` are
linearly independent, then `crossPair Θ₁ Θ₂` is a transversal patch (with `F' = fderiv`) on an
open neighbourhood of `y`. -/
theorem exists_transversalPatch_of_crossing {Θ₁ Θ₂ : R2 → ℝ × ℝ} {V₁ V₂ : Set R2}
    {Φ₁ Φ₂ : ℝ × ℝ → R2} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hΘ₁ : ContDiffOn ℝ 2 Θ₁ V₁) (hΘ₂ : ContDiffOn ℝ 2 Θ₂ V₂)
    {p₁ p₂ : ℝ × ℝ} {y : R2} (hy₁ : Φ₁ p₁ = y) (hy₂ : Φ₂ p₂ = y) (hyV₁ : y ∈ V₁)
    (hyV₂ : y ∈ V₂) (hinv₁ : ∀ᶠ p in 𝓝 p₁, Θ₁ (Φ₁ p) = p)
    (hinv₂ : ∀ᶠ p in 𝓝 p₂, Θ₂ (Φ₂ p) = p)
    {D₁ D₂ : ℝ × ℝ →L[ℝ] R2} (hD₁ : HasFDerivAt Φ₁ D₁ p₁) (hD₂ : HasFDerivAt Φ₂ D₂ p₂)
    (htr : LinearIndependent ℝ ![D₁ (1, 0), D₂ (1, 0)]) :
    ∃ U : Set R2, IsOpen U ∧ y ∈ U ∧ ∃ κ : ℝ, 0 < κ ∧
      IsTransversalPatch (crossPair Θ₁ Θ₂) (fderiv ℝ (crossPair Θ₁ Θ₂)) κ U := by
  set W := V₁ ∩ V₂ with hWdef
  have hW : IsOpen W := hV₁.inter hV₂
  have hyW : y ∈ W := ⟨hyV₁, hyV₂⟩
  have hc : ContDiffOn ℝ 2 (crossPair Θ₁ Θ₂) W := by
    rw [crossPair_eq_add]
    exact ((contDiff_snd.comp_contDiffOn (hΘ₁.mono Set.inter_subset_left)).smul
      contDiffOn_const).add
      ((contDiff_snd.comp_contDiffOn (hΘ₂.mono Set.inter_subset_right)).smul contDiffOn_const)
  have hcAt : ∀ z ∈ W, ContDiffAt ℝ 2 (crossPair Θ₁ Θ₂) z :=
    fun z hz => hc.contDiffAt (hW.mem_nhds hz)
  have hcF : ∀ z ∈ W, HasFDerivAt (crossPair Θ₁ Θ₂) (fderiv ℝ (crossPair Θ₁ Θ₂) z) z :=
    fun z hz => ((hcAt z hz).differentiableAt (by norm_num)).hasFDerivAt
  -- derivatives of the inverse charts at `y`
  have hE : ∀ (Θ : R2 → ℝ × ℝ) (V : Set R2) (Φ : ℝ × ℝ → R2) (p : ℝ × ℝ)
      (D : ℝ × ℝ →L[ℝ] R2), IsOpen V → ContDiffOn ℝ 2 Θ V → Φ p = y → y ∈ V →
      (∀ᶠ q in 𝓝 p, Θ (Φ q) = q) → HasFDerivAt Φ D p →
      HasFDerivAt Θ (fderiv ℝ Θ y) y ∧ (fderiv ℝ Θ y).comp D = ContinuousLinearMap.id ℝ _ := by
    intro Θ V Φ p D hV hΘ hy hyV hinv hD
    have hΘy : HasFDerivAt Θ (fderiv ℝ Θ y) y :=
      ((hΘ.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by norm_num)).hasFDerivAt
    refine ⟨hΘy, ?_⟩
    have h1 : HasFDerivAt (Θ ∘ Φ) ((fderiv ℝ Θ y).comp D) p := by
      have hΘp : HasFDerivAt Θ (fderiv ℝ Θ y) (Φ p) := by rw [hy]; exact hΘy
      exact hΘp.comp p hD
    have h2 : HasFDerivAt (Θ ∘ Φ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq (hinv.mono fun q hq => hq)
    exact h1.unique h2
  obtain ⟨hE₁, hED₁⟩ := hE Θ₁ V₁ Φ₁ p₁ D₁ hV₁ hΘ₁ hy₁ hyV₁ hinv₁ hD₁
  obtain ⟨hE₂, hED₂⟩ := hE Θ₂ V₂ Φ₂ p₂ D₂ hV₂ hΘ₂ hy₂ hyV₂ hinv₂ hD₂
  set E₁ := fderiv ℝ Θ₁ y
  set E₂ := fderiv ℝ Θ₂ y
  set G := fderiv ℝ (crossPair Θ₁ Θ₂) y with hGdef
  have hG : HasFDerivAt (crossPair Θ₁ Θ₂) G y := hcF y hyW
  -- coordinates of `G`
  have hcoord : ∀ v, G v 0 = (E₁ v).2 ∧ G v 1 = (E₂ v).2 := by
    intro v
    have k0 : HasFDerivAt (fun z => crossPair Θ₁ Θ₂ z 0)
        ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).comp G) y :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp y hG
    have k1 : HasFDerivAt (fun z => crossPair Θ₁ Θ₂ z 1)
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).comp G) y :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp y hG
    have j0 : HasFDerivAt (fun z => crossPair Θ₁ Θ₂ z 0)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp E₁) y := by
      have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp y hE₁
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [crossPair])
    have j1 : HasFDerivAt (fun z => crossPair Θ₁ Θ₂ z 1)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp E₂) y := by
      have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp y hE₂
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [crossPair])
    have u0 := k0.unique j0
    have u1 := k1.unique j1
    constructor
    · simpa using congrArg (fun T => T v) u0
    · simpa using congrArg (fun T => T v) u1
  -- `Dᵢ ∘ Eᵢ = id` (finite dimension)
  have hDE : ∀ (E : R2 →L[ℝ] ℝ × ℝ) (D : ℝ × ℝ →L[ℝ] R2),
      E.comp D = ContinuousLinearMap.id ℝ _ → ∀ v, D (E v) = v := by
    intro E D hED v
    have hsurj : Function.Surjective (E : R2 →ₗ[ℝ] ℝ × ℝ) := fun w =>
      ⟨D w, by simpa using congrArg (fun T => T w) hED⟩
    have hinj : Function.Injective (E : R2 →ₗ[ℝ] ℝ × ℝ) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Module.finrank_prod])).2 hsurj
    apply hinj
    simpa using congrArg (fun T => T (E v)) hED
  have hGinj : Function.Injective (G : R2 →ₗ[ℝ] R2) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : G v = 0 := hv
    have h0 : (E₁ v).2 = 0 := by rw [← (hcoord v).1, hv']; rfl
    have h1 : (E₂ v).2 = 0 := by rw [← (hcoord v).2, hv']; rfl
    have r₁ : v = (E₁ v).1 • D₁ (1, 0) := by
      conv_lhs => rw [← hDE E₁ D₁ hED₁ v]
      rw [← D₁.map_smul]; congr 1; ext <;> simp [h0]
    have r₂ : v = (E₂ v).1 • D₂ (1, 0) := by
      conv_lhs => rw [← hDE E₂ D₂ hED₂ v]
      rw [← D₂.map_smul]; congr 1; ext <;> simp [h1]
    have hlin := (LinearIndependent.pair_iff.1 htr) (E₁ v).1 (-(E₂ v).1)
      (by rw [neg_smul, ← r₁, ← r₂, ← sub_eq_add_neg, sub_self])
    rw [r₁, hlin.1, zero_smul]
  -- invertibility, strict derivative, local injectivity
  set Ge : R2 ≃L[ℝ] R2 :=
    (LinearEquiv.ofInjectiveEndo (G : R2 →ₗ[ℝ] R2) hGinj).toContinuousLinearEquiv
  have hGe : (Ge : R2 →L[ℝ] R2) = G := by ext v; rfl
  have hdet : G.det ≠ 0 := by
    have hu := LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (G : R2 →ₗ[ℝ] R2) hGinj)
    exact hu.ne_zero
  have hstrict : HasStrictFDerivAt (crossPair Θ₁ Θ₂) (Ge : R2 →L[ℝ] R2) y := by
    rw [hGe]; exact (hcAt y hyW).hasStrictFDerivAt hG (by norm_num)
  set h := hstrict.toOpenPartialHomeomorph (crossPair Θ₁ Θ₂)
  have hsrc : y ∈ h.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- Jacobian lower bound near `y`
  set κ : ℝ := |G.det| / 2 with hκdef
  have hκ : 0 < κ := by rw [hκdef]; exact half_pos (abs_pos.2 hdet)
  have hdc : ContinuousOn (fun z => |(fderiv ℝ (crossPair Θ₁ Θ₂) z).det|) W :=
    continuous_abs.comp_continuousOn (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hc.continuousOn_fderiv_of_isOpen hW (by norm_num)))
  have hW' : IsOpen (W ∩ (fun z => |(fderiv ℝ (crossPair Θ₁ Θ₂) z).det|) ⁻¹' Set.Ioi κ) :=
    hdc.isOpen_inter_preimage hW isOpen_Ioi
  refine ⟨h.source ∩ (W ∩ (fun z => |(fderiv ℝ (crossPair Θ₁ Θ₂) z).det|) ⁻¹' Set.Ioi κ),
    h.open_source.inter hW', ⟨hsrc, hyW, ?_⟩, κ, hκ, ?_⟩
  · change κ < |G.det|
    rw [hκdef]; linarith [abs_pos.2 hdet]
  refine ⟨(h.open_source.inter hW').measurableSet, fun z hz => (hcF z hz.2.1).hasFDerivWithinAt,
    ?_, fun z hz => le_of_lt hz.2.2⟩
  have := h.injOn
  exact this.mono Set.inter_subset_left

/-- **Tube form of the bridge.** Two inverse charts of one tube chart `Φ` (`C¹`), at parameters
`t₁ ∈ (a₁, b₁)`, `t₂ ∈ (a₂, b₂)` with `Φ(t₁, 0) = Φ(t₂, 0)` and independent tangents
`∂ₜΦ(t₁, 0)`, `∂ₜΦ(t₂, 0)`: `crossPair Θ₁ Θ₂` is a transversal patch on an open neighbourhood of
the crossing point. -/
theorem exists_transversalPatch_of_tubeCrossing {μ₁ μ₂ : R2 → ℝ} {Φ : ℝ × ℝ → R2}
    {a₁ b₁ δ₁ C₁ D₁ a₂ b₂ δ₂ C₂ D₂ : ℝ} {β₁ β₂ : ℝ → ℝ} {Θ₁ Θ₂ : R2 → ℝ × ℝ}
    {V₁ V₂ : Set R2} (hT₁ : TubeInverseChart μ₁ Φ a₁ b₁ δ₁ C₁ D₁ β₁ Θ₁ V₁)
    (hT₂ : TubeInverseChart μ₂ Φ a₂ b₂ δ₂ C₂ D₂ β₂ Θ₂ V₂) (hΦ : ContDiff ℝ 1 Φ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo a₁ b₁) (ht₂ : t₂ ∈ Set.Ioo a₂ b₂) (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) (hcross : Φ (t₁, 0) = Φ (t₂, 0))
    (htr : LinearIndependent ℝ ![fderiv ℝ Φ (t₁, 0) (1, 0), fderiv ℝ Φ (t₂, 0) (1, 0)]) :
    ∃ U : Set R2, IsOpen U ∧ Φ (t₁, 0) ∈ U ∧ ∃ κ : ℝ, 0 < κ ∧
      IsTransversalPatch (crossPair Θ₁ Θ₂) (fderiv ℝ (crossPair Θ₁ Θ₂)) κ U := by
  have hinv : ∀ {a b δ C D : ℝ} {μ : R2 → ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ} {V : Set R2} {t : ℝ},
      TubeInverseChart μ Φ a b δ C D β Θ V → t ∈ Set.Ioo a b → 0 < δ →
      ∀ᶠ p in 𝓝 (t, (0 : ℝ)), Θ (Φ p) = p := by
    intro a b δ C D μ β Θ V t hT ht hδ
    have hmem : Set.Ioo a b ×ˢ Set.Ioo (-δ) δ ∈ 𝓝 (t, (0 : ℝ)) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ht, by constructor <;> linarith⟩
    filter_upwards [hmem] with p hp
    exact hT.left_inv p ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
  have hmem : ∀ {a b δ C D : ℝ} {μ : R2 → ℝ} {β : ℝ → ℝ} {Θ : R2 → ℝ × ℝ} {V : Set R2} {t : ℝ},
      TubeInverseChart μ Φ a b δ C D β Θ V → t ∈ Set.Ioo a b → 0 < δ → Φ (t, 0) ∈ V := by
    intro a b δ C D μ β Θ V t hT ht hδ
    exact hT.image_subset ⟨(t, 0), ⟨Set.Ioo_subset_Icc_self ht, by constructor <;> linarith⟩,
      rfl⟩
  have hD : ∀ p, HasFDerivAt Φ (fderiv ℝ Φ p) p :=
    fun p => (hΦ.differentiable one_ne_zero p).hasFDerivAt
  exact exists_transversalPatch_of_crossing hT₁.isOpen hT₂.isOpen hT₁.contDiffOn hT₂.contDiffOn
    rfl hcross.symm (hmem hT₁ ht₁ hδ₁) (hcross ▸ hmem hT₂ ht₂ hδ₂) (hinv hT₁ ht₁ hδ₁)
    (hinv hT₂ ht₂ hδ₂) (hD _) (hD _) htr

end Bridge

end MathlibExt.Analysis.Scattering.CTAGaussianBeamCrossTerm3D
