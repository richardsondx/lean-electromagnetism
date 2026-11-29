# Gap file, Physics in Lean 2, lean-electromagnetism

- Version: GAP-v01
- Date: 2026-11-28
- Run: handover-physics-in-lean-02-em-2026-11-28
- Predicate: pred-em-v01

## Fixed

- F1, generator 1 truncation: Generator 1 errored, model response truncated, wrote no files. Fix: coordinator wrote audit-v01.md and kit/check.sh from verified raw fetches, then respawned a Lean-only generator with a two-chunk write. Owner: coordinator. Next step: none.
- F2, continuity form: Stage 1 draft said dt rho + eps0 * div J = 0. Generator proved the correct form dt rho + div J = 0, and check-log.md records the correction. Owner: generator. Next step: none.

## Queued

- G1, Maxwell PDE on R3: no div and curl PDE system, no existence, uniqueness, or regularity proof for Maxwell on R3 exists in this run. Owner: next EM run. Next step: build div/curl on R3 in Mathlib, then state Maxwell as four PDE theorems.
- G2, Mathlib integration: no Mathlib file exists for this floor and no local Mathlib #check ran, standalone Lean core only. Owner: next EM run. Next step: build a Mathlib version on EuclideanSpace, with its own approval.
- G3, wave equation derivation: this run proves the wave-speed relation c^2 * mu0 * eps0 = 1, it does not derive the wave equation for E and B from Maxwell. Owner: next EM run. Next step: add the vector identity curl curl = grad div - laplacian, then derive the wave equation.
- G4, Poynting theorem: this run proves energy density is non-negative, it does not prove energy conservation or the Poynting vector flux law. Owner: next EM run. Next step: state Poynting theorem from Maxwell and the energy density.
- G5, Lorentz force and charges: no Lorentz force law and no point-charge Coulomb field exist in this run. Owner: next EM run. Next step: add the Lorentz force as a definition, then prove the Coulomb field from Gauss.
- G6, gauge theory link: this run proves gauge invariance of B for the U(1) case, it does not build the principal-bundle gauge theory Yang-Mills needs. Owner: Yang-Mills run. Next step: reuse the U(1) case as the abelian example in the gauge theory floor.
- G7, units: no SI units or dimensional analysis exist in this run. Owner: lean-units run. Next step: add units, then re-state eps0, mu0, and c with units.
- G8, judge: the judge has not run yet. Spawns used are 3 of 3 in the Stage 2 manifest, so the judge is a 4th spawn and needs the parent's call. Owner: parent. Next step: parent approves one more spawn for the judge, or accepts the verifier PASS as the run result.

## Accepted

- Accepted: none. No gap was accepted by the user in this run.
