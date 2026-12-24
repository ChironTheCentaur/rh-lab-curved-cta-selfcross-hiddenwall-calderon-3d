/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import CurvedCTASelfCrossHiddenWallCalderon3D

/-!
# Solution: Curved CTA 3D Calderón — Self-Crossing Geodesics, Hyperbolic Hidden Side Wall & Non-Conformally-Flat Linearized Injectivity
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

section H1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq := congrArg closure hset
  have hmem : U ∈ H10Box3 L ↔
      U' ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    Iff.of_eq (congrArg (U' ∈ ·) hcl_eq)
  exact hmem.trans (mem_closure_ext_h10Pre_iff hL U')

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

end H1Bridge

private lemma odeFlow2D_eq {μ : R2 → ℝ} {M K : NNReal}
    (hM : ∀ p, ‖MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ p‖ ≤ M)
    (hK : LipschitzWith K (MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicVecField μ))
    (t : ℝ) (p : R3) :
    odeFlow2D μ t p =
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicFlow2D hM hK t p := by
  have hex : ∃ γ : ℝ → R3, γ 0 = p ∧ ∀ s, HasDerivAt γ (geodesicVecField μ (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesicFlow2D hM hK s p,
      MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_zero hM hK p,
      fun s => MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_hasDerivAt hM hK p s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_unique
    hM hK hspec.1 hspec.2 t

private lemma hasEqualWeakH1AnisoDtN_of_challenge {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous fun x => A₁ x i j)
    (hA₂ : ∀ i j : Fin 3, Continuous fun x => A₂ x i j)
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) :
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂ := by
  intro g h hg hh
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₁ hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₂ hE₂ G
  exact hdtn g h hg hh G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    ((isWeakH1AnisoHarmonic_iff hL _ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ G⟩)
    ((mem_H10Box3_iff hL (U₁.1 - G.1)).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ G⟩)
    ((isWeakH1AnisoHarmonic_iff hL _ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ G⟩)
    ((mem_H10Box3_iff hL (U₂.1 - G.1)).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ G⟩)

private lemma hasEqualHiddenFaceDtN_of_challenge {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous fun x => A₁ x i j)
    (hA₂ : ∀ i j : Fin 3, Continuous fun x => A₂ x i j)
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualHiddenFaceDtN L A₁ A₂) :
    MathlibExt.Analysis.Scattering.CTAHiddenFaceDtN3D.HasEqualHiddenFaceDtN hL hc_min hA₁ hA₂ hE₁ hE₂ := by
  intro g h hg hh hg0 hh0
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₁ hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hA₂ hE₂ G
  exact hdtn g h hg hh hg0 hh0 G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    ((isWeakH1AnisoHarmonic_iff hL _ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ G⟩)
    ((mem_H10Box3_iff hL (U₁.1 - G.1)).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ G⟩)
    ((isWeakH1AnisoHarmonic_iff hL _ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ G⟩)
    ((mem_H10Box3_iff hL (U₂.1 - G.1)).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ G⟩)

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
  refine ⟨?_, ?_, MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.dksu_curved_selfcross_witness_nonvacuous⟩
  · intro R c_min C_max hRL hc_min c₁ c₂ hc₁ hc₂ hc₁pos hc₂pos hsupp₁ hsupp₂ hE₁ hE₂ hdtn
    have hA₁ : ∀ i k, Continuous fun x => ctaAnisoMatR coneFactor c₁ x i k := fun i k =>
      (MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.contDiff_ctaAnisoMatR (n := 0)
        (contDiff_zero.mpr MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_contDiff.continuous)
        (contDiff_zero.mpr hc₁.continuous) i k).continuous
    have hA₂ : ∀ i k, Continuous fun x => ctaAnisoMatR coneFactor c₂ x i k := fun i k =>
      (MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.contDiff_ctaAnisoMatR (n := 0)
        (contDiff_zero.mpr MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_contDiff.continuous)
        (contDiff_zero.mpr hc₂.continuous) i k).continuous
    exact MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.dksu_curved_selfcross_witness_calderon_3D
      hRL hc_min hc₁ hc₂ hc₁pos hc₂pos hsupp₁ hsupp₂ hE₁ hE₂
      (hasEqualWeakH1AnisoDtN_of_challenge zero_lt_one hc_min hA₁ hA₂ hE₁ hE₂ hdtn)
  · obtain ⟨M, K, hM, hK, _, _, _, _, _, _, p, hp0, hp1, t₁, t₂, ht, hxy, hang⟩ :=
      MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_flow_hypotheses
    have hcf : coneFactor = MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor := rfl
    refine ⟨p, hp0, hp1, t₁, t₂, ht, ?_, ?_⟩
    · rw [hcf, odeFlow2D_eq hM hK t₁ p, odeFlow2D_eq hM hK t₂ p]; exact hxy
    · rw [hcf, odeFlow2D_eq hM hK t₁ p, odeFlow2D_eq hM hK t₂ p]; exact hang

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
  have hμc : Continuous (hypWallFactor hL) :=
    (MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.contDiff_hypWallFactor hL).continuous
  have hA₁ : ∀ i j : Fin 3, Continuous fun x => ctaAnisoMatR (hypWallFactor hL) c₁ x i j := fun i j =>
    (MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.contDiff_ctaAnisoMatR (n := 0)
      (contDiff_zero.mpr hμc) (contDiff_zero.mpr hc₁.continuous) i j).continuous
  have hA₂ : ∀ i j : Fin 3, Continuous fun x => ctaAnisoMatR (hypWallFactor hL) c₂ x i j := fun i j =>
    (MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.contDiff_ctaAnisoMatR (n := 0)
      (contDiff_zero.mpr hμc) (contDiff_zero.mpr hc₂.continuous) i j).continuous
  exact ⟨fun q hq => MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.gaussCurv2D_hypWallFactor hL hq,
    MathlibExt.Analysis.Scattering.CTAHiddenWallHyperbolic3D.hiddenWall_conductivity_eq_hyperbolic
      hL hRL hc_min hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂ hA₁ hA₂ hE₁ hE₂
      (hasEqualHiddenFaceDtN_of_challenge hL hc_min hA₁ hA₂ hE₁ hE₂ hdtn)⟩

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
  have hA₁ : ∀ i j : Fin 3, Continuous fun x => ctaAnisoMatR (0 : R2 → ℝ) c₁ x i j := fun i j =>
    (MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.contDiff_ctaAnisoMatR (n := 0)
      (contDiff_zero.mpr continuous_const) (contDiff_zero.mpr hc₁.continuous) i j).continuous
  have hA₂ : ∀ i j : Fin 3, Continuous fun x => ctaAnisoMatR (0 : R2 → ℝ) c₂ x i j := fun i j =>
    (MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.contDiff_ctaAnisoMatR (n := 0)
      (contDiff_zero.mpr continuous_const) (contDiff_zero.mpr hc₂.continuous) i j).continuous
  exact MathlibExt.Analysis.Scattering.CTAHiddenWallConductivity3D.hiddenWall_conductivity_eq_flat
    hL hRL hc_min hc₁ hc₂ hc₁pos hc₂pos hcol₁ hcol₂ hA₁ hA₂ hE₁ hE₂
    (hasEqualHiddenFaceDtN_of_challenge hL hc_min hA₁ hA₂ hE₁ hE₂ hdtn)

private lemma weakAnisoDtNVal_eq_dtnPairing {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A : AnisoMatR 3} (hE : MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.IsMeasurableAnisoElliptic L c C A)
    {g h : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    weakAnisoDtNVal L A g h =
      MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing L A
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num)))
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))) := by
  let G' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U' := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc hE G'
  have hex : ∃ v : ℝ, ∃ (G H U : H1Ambient L), IsH1Jet L g G ∧ IsH1Jet L h H ∧
      IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L ∧ v = h1AnisoBilin L A U H :=
    ⟨h1AnisoBilin L A U'.1 H'.1, G'.1, H'.1, U'.1,
      isH1Jet_embH1 hL (hg.of_le (by norm_num)), isH1Jet_embH1 hL (hh.of_le (by norm_num)),
      (isWeakH1AnisoHarmonic_iff hL _ U'.1).mpr ⟨U'.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL hc hE G'⟩,
      (mem_H10Box3_iff hL (U'.1 - G'.1)).mpr ⟨(U' - G').2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL hc hE G'⟩,
      rfl⟩
  obtain ⟨G, H, U, hG, hH, hUh, hUb, hv⟩ := Classical.epsilon_spec hex
  have hGeq := eq_embH1_of_isH1Jet hL (hg.of_le (by norm_num)) hG
  have hHeq := eq_embH1_of_isH1Jet hL (hh.of_le (by norm_num)) hH
  obtain ⟨hUm, hU0⟩ := (isWeakH1AnisoHarmonic_iff hL _ U).mp hUh
  obtain ⟨_, hUsub⟩ := (mem_H10Box3_iff hL (U - G)).mp hUb
  have hUeq : (⟨U, hUm⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) = U' :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique hL hc hE
      (by convert hUsub using 1; apply Subtype.ext; exact congrArg (U - ·) hGeq.symm) hU0
  have hUv : U = U'.1 := congrArg Subtype.val hUeq
  rw [MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing_eq hL hc hE G' H']
  change Classical.epsilon _ = _
  rw [hv, hHeq, hUv]
  rfl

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
  constructor
  · intro R hRL f h hf hfs hh hhs hdata
    refine MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.linearized_axial_injective_witness
      hRL hf hfs hh hhs ?_
    set μ := boundedHypConfFactor (1 / 100)
    set H := axialPert μ f h
    have hμc : Continuous μ := (MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D.boundedHypConfFactor_contDiff (1 / 100)).continuous
    have hHc : ∀ i j, Continuous fun x => H x i j :=
      MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.continuous_axialPert hμc hf.continuous hh.continuous
    have hHR : ∀ x : R3, R < ‖x‖ → H x = 0 := fun x hx => by
      have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        not_le.mpr hx (mem_closedBall_zero_iff.mp (hfs hm))
      have hh0 : h x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        not_le.mpr hx (mem_closedBall_zero_iff.mp (hhs hm))
      simp [H, axialPert, hf0, hh0]
    obtain ⟨N, hN0, hN⟩ := MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.exists_entry_bound hHc hHR
    have hE₀ := MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.boundedHypConfFactor_elliptic
    have hδ : (0 : ℝ) < (1 / 2) / (6 * (N + 1)) := by positivity
    intro g k hg hk
    refine (hdata g k hg hk).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hEt : IsAnisoElliptic (1 / 4) (5 / 4) (fun x => ctaUnit μ x + t • H x) := fun x => by
      refine ⟨(hE₀ x).1.add ((MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.isSymm_axialPert μ f h x).smul t), fun v => ?_⟩
      obtain ⟨hlo, hhi⟩ := (hE₀ x).2 v
      have hlo' : (1 / 2) * ∑ i : Fin 3, v i ^ 2 ≤ dotProduct v ((ctaUnit μ x).mulVec v) := hlo
      have hhi' : dotProduct v ((ctaUnit μ x).mulVec v) ≤ 1 * ∑ i : Fin 3, v i ^ 2 := hhi
      have hHv := MathlibExt.Analysis.Scattering.LinearizedCTATensor3D.abs_quad_le (hN x) v
      have hsum : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hdot : dotProduct v ((ctaUnit μ x + t • H x).mulVec v) =
          dotProduct v ((ctaUnit μ x).mulVec v) + t * dotProduct v ((H x).mulVec v) := by
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have htN : |t| * (3 * N) ≤ 1 / 4 := by
        have h1 : |t| * (6 * (N + 1)) < 1 / 2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (N + 1))).mp ht
        nlinarith [abs_nonneg t]
      have hterm : |t * dotProduct v ((H x).mulVec v)| ≤ (1 / 4) * ∑ i : Fin 3, v i ^ 2 := by
        rw [abs_mul]
        calc |t| * |dotProduct v ((H x).mulVec v)|
            ≤ |t| * (3 * N * ∑ i : Fin 3, v i ^ 2) := mul_le_mul_of_nonneg_left hHv (abs_nonneg t)
          _ = (|t| * (3 * N)) * ∑ i : Fin 3, v i ^ 2 := by ring
          _ ≤ (1 / 4) * ∑ i : Fin 3, v i ^ 2 := mul_le_mul_of_nonneg_right htN hsum
      rw [hdot]
      constructor <;> linarith [hlo', hhi', (abs_le.mp hterm).1, (abs_le.mp hterm).2]
    have hAc : ∀ i j, Continuous fun x => (ctaUnit μ x + t • H x) i j := fun i j =>
      ((MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D.contDiff_ctaAnisoMatR (n := 0)
        (contDiff_zero.mpr hμc) (contDiff_zero.mpr continuous_const) i j).continuous).add (continuous_const.mul (hHc i j))
    have hEm := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.isMeasurableAnisoElliptic_of_continuous
      (L := 1) hAc hEt
    exact (weakAnisoDtNVal_eq_dtnPairing zero_lt_one (by norm_num) hEm hg hk).symm
  · intro c r hr hc G hG s hs
    exact MathlibExt.Analysis.Scattering.LinearizedCTAConformal3D.boundedHypConfFactor_not_conformallyFlat
      (by norm_num) hr hc G hG s hs

end CurvedCTASelfCrossHiddenWallCalderon3DChallenge
end
