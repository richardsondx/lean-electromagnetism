# Audit, Physics in Lean 2, lean-electromagnetism

- Version: audit-v01
- Date: 2026-11-28
- Run: handover-physics-in-lean-02-em-2026-11-28
- Method: raw file fetches with curl, line counts with wc -l, line numbers with grep -n, SHA256 with sha256sum. No browser-rendered line numbers were used.
- Mathlib commit: df174a8a32fb9b7661ec4faa48a6a6a6bb4cf0d5
- Physlib commit: 044fec03c76fa14d51aa542517618eeb2151d4e4
- Physlib repo: leanprover-community/physlib, default branch master, path prefix Physlib/ (renamed from PhysLean).

## Physlib electromagnetism, what exists

- Physlib/Electromagnetism/Basic.lean, 85 lines, sha256 95583b54834160fbf8ccfa010dacd821a3384d1e0a06c67df8b201d219987ccb.
- ElectricField abbrev, line 44. MagneticField abbrev, line 47. VectorPotential abbrev, line 52. EMSystem structure, line 55. ChargeDensity abbrev, line 68. CurrentDensity abbrev, line 71. Speed of light c, noncomputable def, line 78. Coulomb constant, line 81.
- What it is: field types, constants, and c defined as 1 / sqrt(mu0 * eps0).
- What it is not: no Maxwell equations as PDE theorems.
- Physlib/Electromagnetism/Kinematics/FieldStrength.lean, 441 lines, sha256 25018c3b7da8782dc2cc248e86ee328f7cd45038eb9455d3f293377e5ff46a32.
- toFieldStrength def, line 73. It defines F = dA - dA swapped, from the potential.
- What it is: the field strength tensor from a potential.
- What it is not: no Maxwell equations as PDE theorems.
- Physlib/Electromagnetism/Dynamics/IsExtrema.lean, 506 lines, sha256 7b2c22b2e9ff75af231465e2619b2d8cbfece9e16cc9409045151436e4bd9fb7.
- IsExtrema def, line 75. It is a predicate that a potential extremizes the Lagrangian.
- What it is: Maxwell equations encoded as an extremum condition.
- What it is not: no four differential equations stated and proved as PDE theorems on R3.
- Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean, 529 lines, sha256 49259a0d62f5349fe6e721b05ed9f214b41e434f5b4499285d41cf4d277d2dc2.
- IsPlaneWave def, line 75. electricFunction def, line 88. magneticFunction def, line 102.
- What it is: plane wave potentials and fields in vacuum.
- What it is not: no general Maxwell PDE system.

## Mathlib, what exists

- Mathlib/Analysis/Calculus/Gradient/Basic.lean, 341 lines, sha256 926f7638f0030e0b38e4e6af7f415cfaae77bf5611b37d492273b3b0bc57f8c4.
- gradientWithin def, line 67. gradient def, lines 74-75.
- What it is: the gradient of a scalar function on a normed space.
- What it is not: no Maxwell equations, no electromagnetic field.
- Mathlib/Analysis/InnerProductSpace/Spectrum.lean, 288 lines, sha256 1df687eb81f093229b76a4bd47f5847b5322c47a6b71de5b749564a7fd6c9adf. Cited from run 1 audit-v03, same commit. It covers finite-dimensional spectral theory, not electromagnetism.
- Scope limit: no Maxwell file was found in the checked Mathlib locations, and no full-tree grep for div or curl was run. The absence claim covers the checked locations only.

## Gap

- No Mathlib file states the four Maxwell equations as a PDE system on R3.
- No Physlib file states the four Maxwell equations as PDE theorems on R3.
- The missing floor is: div and curl operators on R3, Maxwell as four equations, charge continuity, potentials, gauge invariance, and the wave equation, all in Mathlib.
- This run builds the abstract Tier 1 floor only. The PDE version stays queued.
