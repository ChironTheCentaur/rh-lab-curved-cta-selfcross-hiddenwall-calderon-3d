/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Curved CTA 3D Calderón — Self-Crossing Geodesics, Hyperbolic Hidden Side Wall & Non-Conformally-Flat Linearized Injectivity
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace CurvedCTASelfCrossHiddenWallCalderon3DChallenge
open MeasureTheory Metric Set Matrix
open scoped BigOperators RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

abbrev R2 := EuclideanSpace ℝ (Fin 2)
def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
def yz2 (x : R3) : R2 := mk2 (x 1) (x 2)

noncomputable def ctaAnisoMatR (μ : R2 → ℝ) (c : R3 → ℝ) : AnisoMatR 3 :=
  fun x => Matrix.of fun i j =>
    c x * match i, j with
      | 0, 0 => Real.exp (2 * μ (yz2 x))
      | 1, 1 => 1
      | 2, 2 => 1
      | _, _ => 0

noncomputable def ctaUnit (μ : R2 → ℝ) : AnisoMatR 3 := ctaAnisoMatR μ (fun _ => 1)

def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ x : Rd d, (A x).IsSymm ∧
    ∀ ξ : Fin d → ℝ,
      c_min * (∑ i, ξ i ^ 2) ≤ dotProduct ξ ((A x).mulVec ξ) ∧
      dotProduct ξ ((A x).mulVec ξ) ≤ C_max * (∑ i, ξ i ^ 2)

def HasEqualWeakH1AnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

def HasEqualHiddenFaceDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    (∀ x : R3, x 1 = -L / 2 → g x = 0) → (∀ x : R3, x 1 = -L / 2 → h x = 0) →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

def KnownOffHiddenFace (R : ℝ) (c : R3 → ℝ) : Prop :=
  ∀ x : R3, (R < |x 0| ∨ R < |x 2| ∨ R < x 1) → c x = 1

noncomputable def d2 (j : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ :=
  fderiv ℝ f q (EuclideanSpace.single j 1)

noncomputable def geodesicVecField (μ : R2 → ℝ) (p : R3) : R3 :=
  mk3 (Real.exp (-μ (xy2 p)) * Real.cos (p 2))
    (Real.exp (-μ (xy2 p)) * Real.sin (p 2))
    (Real.exp (-μ (xy2 p)) * (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)))

noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)

noncomputable def odeFlow2D (μ : R2 → ℝ) (t : ℝ) (p : R3) : R3 :=
  Classical.epsilon (fun γ : ℝ → R3 => γ 0 = p ∧ ∀ s, HasDerivAt γ (geodesicVecField μ (γ s)) s) t

noncomputable def coneRho (v : ℝ) : ℝ :=
  Real.smoothTransition (4 * v - 5 / 2) * (1 - Real.smoothTransition (v - 16))
noncomputable def coneMu (s : ℝ) : ℝ := -(3 / 8) * ∫ v in (1 : ℝ)..s, coneRho v * v⁻¹
noncomputable def coneFactor (q : R2) : ℝ := coneMu (q 0 ^ 2 + q 1 ^ 2)

noncomputable def wallBump {L : ℝ} (hL : 0 < L) : ContDiffBump (0 : ℝ) :=
  ⟨27 * L / 4, 7 * L, by positivity, by linarith⟩
noncomputable def hypWallFactor {L : ℝ} (hL : 0 < L) (y : R2) : ℝ :=
  -Real.log (8 * L - y 0 * wallBump hL (y 0))

noncomputable def boundedHypConfFactor (ε : ℝ) (q : R2) : ℝ :=
  -ε / (1 + (q 0) ^ 2 + (q 1) ^ 2)

noncomputable def axialPert (μ : R2 → ℝ) (f h : R3 → ℝ) : AnisoMatR 3 := fun x =>
  f x • ctaUnit μ x + h x • Matrix.diagonal ![1, 0, 0]

noncomputable def weakAnisoDtNVal (L : ℝ) (A : AnisoMatR 3) (g h : R3 → ℝ) : ℝ :=
  Classical.epsilon fun v : ℝ =>
    ∃ (G H U : H1Ambient L), IsH1Jet L g G ∧ IsH1Jet L h H ∧
      IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L ∧ v = h1AnisoBilin L A U H

def HasZeroLinDtN (L : ℝ) (μ : R2 → ℝ) (H : AnisoMatR 3) : Prop :=
  ∀ (g k : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 k →
    HasDerivAt (fun t : ℝ => weakAnisoDtNVal L (fun x => ctaUnit μ x + t • H x) g k) 0 0

/-- **Curved 3D CTA Anisotropic Calderón Uniqueness With a Self-Crossing Geodesic (Cone-Lens Witness, DKLS 2016):**
(1) for the smooth cone-lens conformal factor `μ = coneFactor` on `Q_1`, positive `C⁵` conductivities
`c₁, c₂` equal to `1` outside `closedBall 0 R` (`2 R < 1`) with uniformly elliptic `ctaAnisoMatR coneFactor cᵢ`
and equal weak `H¹(Q_1)` DtN pairings satisfy `c₁ = c₂` on `Q_1`;
(2) `coneFactor` genuinely admits a transversal self-crossing geodesic starting in `[-1, 1]²`
(`t₁ < t₂`, equal base points `xy2 (φ_{t₁} p) = xy2 (φ_{t₂} p)` with angle change `3π/2`);
(3) there exists a non-constant `C⁵` conductivity (`c 0 ≠ 1`) satisfying all hypotheses. -/
theorem dksu_curved_selfcross_cone_lens_calderon_3D_H1 :
    (∀ {R c_min C_max : ℝ}, 2 * R < 1 → 0 < c_min →
      ∀ {c₁ c₂ : R3 → ℝ}, ContDiff ℝ 5 c₁ → ContDiff ℝ 5 c₂ →
        (∀ x, 0 < c₁ x) → (∀ x, 0 < c₂ x) →
        tsupport (fun x => c₁ x - 1) ⊆ closedBall (0 : R3) R →
        tsupport (fun x => c₂ x - 1) ⊆ closedBall (0 : R3) R →
        IsAnisoElliptic c_min C_max (ctaAnisoMatR coneFactor c₁) →
        IsAnisoElliptic c_min C_max (ctaAnisoMatR coneFactor c₂) →
        HasEqualWeakH1AnisoDtN 1 (ctaAnisoMatR coneFactor c₁) (ctaAnisoMatR coneFactor c₂) →
        ∀ x ∈ boxSetND b3 1, c₁ x = c₂ x) ∧
    (∃ p : R3, |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
      xy2 (odeFlow2D coneFactor t₁ p) = xy2 (odeFlow2D coneFactor t₂ p) ∧
      (odeFlow2D coneFactor t₂ p) 2 - (odeFlow2D coneFactor t₁ p) 2 = 3 * Real.pi / 2) ∧
    (∃ c : R3 → ℝ, ContDiff ℝ 5 c ∧ (∀ x, 0 < c x) ∧
      tsupport (fun x => c x - 1) ⊆ closedBall (0 : R3) (1 / 4) ∧
      IsAnisoElliptic (Real.exp (-(96 / 5))) 3 (ctaAnisoMatR coneFactor c) ∧ c 0 ≠ 1) := by
  sorry

/-- **Curved CTA 3D Calderón With an Unmeasured Side Wall Over a Hyperbolic Transversal Metric (Kenig–Salo 2013):**
for `L > 0`, `2 R < L`, and the curved transversal metric `e^{2 μ} (dy₀² + dy₁²)` with
`μ = hypWallFactor hL` (whose Gaussian curvature equals `-1` identically on `|y₀| < 27L/4`),
any positive `C²` conductivities `c₁, c₂` equal to `1` in a collar of the five accessible faces
(`KnownOffHiddenFace R cᵢ`, with NOTHING assumed near the hidden face `{x 1 = -L/2}`) whose
hidden-face weak `H¹(Q_L)` DtN pairings agree satisfy `c₁ = c₂` on the entire closed half-space
`{x | -L / 2 ≤ x 1}` including the hidden face. -/
theorem cta_hidden_wall_hyperbolic_calderon_3D_H1 {R L c_min C_max : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (hypWallFactor hL) c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (hypWallFactor hL) c₂))
    (hdtn : HasEqualHiddenFaceDtN L (ctaAnisoMatR (hypWallFactor hL) c₁)
      (ctaAnisoMatR (hypWallFactor hL) c₂)) :
    (∀ q : R2, |q 0| < 27 * L / 4 → gaussCurv2D (hypWallFactor hL) q = -1) ∧
    (∀ x : R3, -L / 2 ≤ x 1 → c₁ x = c₂ x) := by
  sorry

/-- **Flat-Transversal 3D Calderón With an Unmeasured Side Wall (`μ = 0`):**
for `L > 0`, `2 R < L`, positive `C²` conductivities `c₁, c₂` equal to `1` near the five accessible
faces (`KnownOffHiddenFace R cᵢ`, with nothing assumed near `{x 1 = -L/2}`) and equal hidden-face
weak `H¹(Q_L)` DtN pairings satisfy `c₁ = c₂` on `{x | -L / 2 ≤ x 1}`, hidden face included. -/
theorem cta_hidden_wall_flat_calderon_3D_H1 {R L c_min C_max : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hcol₁ : KnownOffHiddenFace R c₁) (hcol₂ : KnownOffHiddenFace R c₂)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (0 : R2 → ℝ) c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR (0 : R2 → ℝ) c₂))
    (hdtn : HasEqualHiddenFaceDtN L (ctaAnisoMatR (0 : R2 → ℝ) c₁)
      (ctaAnisoMatR (0 : R2 → ℝ) c₂)) :
    ∀ x : R3, -L / 2 ≤ x 1 → c₁ x = c₂ x := by
  sorry

/-- **Linearized Anisotropic Calderón Injectivity at a Non-Conformally-Flat Product Metric:**
for the curved product background `g₀ = dx₀² + e^{2μ}(dx₁² + dx₂²)` with `μ = boundedHypConfFactor (1/100)`
on `Q_1`: (1) if `f ∈ C⁵` and `h ∈ C³` are supported in `closedBall 0 R` (`2 R < 1`) and the
linearized weak `H¹(Q_1)` DtN derivative of `A₀ + t (f A₀ + h e₀ e₀ᵀ)` vanishes at `t = 0` for all
`C²` traces, then `f = 0` and `h = 0` everywhere; (2) on any open cube `{x | ∀ i, |x i - c i| < r}`
inside `{x 1 ^ 2 + x 2 ^ 2 < 1}` (`r > 0`), `g₀` admits NO `C³` conformal chart into flat `ℝ³`
(proving `A₀` is genuinely non-conformally-flat, not a diffeomorphic push-forward of any isotropic conductivity). -/
theorem linearized_cta_nonconformally_flat_axial_injective_3D_H1 :
    (∀ {R : ℝ}, 2 * R < 1 → ∀ {f h : R3 → ℝ},
      ContDiff ℝ 5 f → tsupport f ⊆ closedBall (0 : R3) R →
      ContDiff ℝ 3 h → tsupport h ⊆ closedBall (0 : R3) R →
      HasZeroLinDtN 1 (boundedHypConfFactor (1 / 100))
        (axialPert (boundedHypConfFactor (1 / 100)) f h) →
      ∀ x : R3, f x = 0 ∧ h x = 0) ∧
    (∀ {c : R3} {r : ℝ}, 0 < r → (∀ x : R3, (∀ i, |x i - c i| < r) → x 1 ^ 2 + x 2 ^ 2 < 1) →
      ∀ (G : Fin 3 → R3 → ℝ), (∀ a, ContDiff ℝ 3 (G a)) →
      ∀ (s : R3 → ℝ), (∀ x : R3, (∀ i, |x i - c i| < r) → 0 < s x) →
      ¬ ∀ x : R3, (∀ i, |x i - c i| < r) → ∀ i j : Fin 3,
        ∑ a : Fin 3, fderiv ℝ (G a) x (EuclideanSpace.single i 1) *
          fderiv ℝ (G a) x (EuclideanSpace.single j 1) =
          if i = j then (if i = 0 then s x
            else s x * Real.exp (2 * boundedHypConfFactor (1 / 100) (yz2 x))) else 0) := by
  sorry

end CurvedCTASelfCrossHiddenWallCalderon3DChallenge
end
