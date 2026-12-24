# Curved CTA 3D Calderón: Self-Crossing Geodesics, Hyperbolic Hidden Side Wall & Non-Conformally-Flat Linearized Injectivity (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of four curved 3D conformally transversally anisotropic (CTA) inverse conductivity theorems:

1. **`dksu_curved_selfcross_cone_lens_calderon_3D_H1`** — Curved 3D CTA Calderón uniqueness on `Q_1` for the smooth cone-lens metric `coneFactor`, together with a formal proof that its geodesic flow has a transversal self-crossing geodesic starting in `[-1, 1]²` and a non-constant `C⁵` conductivity witness (extending DKSU/DKLS beyond simple transversal metrics).
2. **`cta_hidden_wall_hyperbolic_calderon_3D_H1`** — Curved CTA 3D Calderón uniqueness on `Q_L` with an **unmeasured side wall** `{x 1 = -L/2}` (nothing assumed on the hidden wall, `cᵢ = 1` near the 5 accessible faces) over the curved hyperbolic transversal metric `hypWallFactor hL` (`K = -1` on `|q 0| < 27L/4`), with local ray-transform injectivity proved unconditionally.
3. **`cta_hidden_wall_flat_calderon_3D_H1`** — Flat-transversal (`μ = 0`) unmeasured side-wall 3D Calderón uniqueness up to and including `{x 1 = -L/2}`.
4. **`linearized_cta_nonconformally_flat_axial_injective_3D_H1`** — Linearized weak-DtN injectivity on conformal and axial directions `f A₀ + h e₀ e₀ᵀ` (`f ∈ C⁵`, `h ∈ C³`, supported in `closedBall 0 R`, `2R < 1`) at the curved product background `μ = boundedHypConfFactor (1/100)`, together with a proof that this background admits NO local `C³` conformal chart into flat `ℝ³`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
