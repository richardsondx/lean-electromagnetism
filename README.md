# lean-electromagnetism

[![Lean](https://github.com/richardsondx/lean-electromagnetism/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-electromagnetism/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.23.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.23.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)


Electromagnetism in standalone Lean core, with no Mathlib import. It proves real theorems in an abstract finite-dimensional model. It builds abstract scalars and 3-vectors, dot and cross products, div and curl, charge density and current, scalar and vector potentials, and the E and B fields. Lean checks every theorem.

## Part of Physics in Lean

This project is part of [Physics in Lean](https://github.com/richardsondx/physics-in-lean). Physics in Lean builds the Lean libraries that physics needs. Lean checks every definition in the program.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: manifolds, analysis, and algebra. This project builds on that base. |
| **THIS PROJECT** |
| A Tier 1 pilot. It uses standalone Lean core, with no Mathlib import. It builds on no floor repo. |
| **ADJACENT** · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → |
| Physlib is the community physics library in Lean. CSLib is the community computer science library in Lean. This project is separate from both. |

## Status

Pilot done. Tier 1, 29 Nov 2026, judge verdict v01.

One deviation is accepted. The run used 4 spawns against a cap of 3. The extra spawn is the judge run itself. Richardson approved that judge run by tap on 29 Nov 2026. The approval covers that one spawn only. It does not raise the cap for later runs.

## What Lean has checked

Nine named theorems, all inside the axiom allowlist:

- `dot_cross_self_left` in [lean/Electromagnetism.lean](lean/Electromagnetism.lean): a vector crossed with itself is zero, left form. Axioms: propext.
- `dot_cross_self_right` in [lean/Electromagnetism.lean](lean/Electromagnetism.lean): a vector crossed with itself is zero, right form. Axioms: propext.
- `cross_antisymm` in [lean/Electromagnetism.lean](lean/Electromagnetism.lean): swapping the cross product flips its sign. Axioms: propext, Quot.sound.
- `charge_continuity` in [lean/Electromagnetism.lean](lean/Electromagnetism.lean): charge is conserved, dt rho + div J = 0. Axioms: none.
- `potentials_gaussB` in [lean/Electromagnetism.lean](lean/Electromagnetism.lean): the potentials give the Gauss law for B. Axioms: none.
- `potentials_faraday` in [lean/Electromagnetism.lean](lean/Electromagnetism.lean): the potentials give the Faraday law. Axioms: none.
- `gauge_invariance_B` in [lean/Electromagnetism.lean](lean/Electromagnetism.lean): the B field is unchanged by a U(1) gauge change. Axioms: none.
- `wave_speed` in [lean/Electromagnetism.lean](lean/Electromagnetism.lean): the wave speed relation, c^2 * mu0 * eps0 = 1. Axioms: none.
- `energy_nonneg` in [lean/Electromagnetism.lean](lean/Electromagnetism.lean): the energy density is non-negative. Axioms: propext, Quot.sound.

Ten helper theorems sit in the same file. All ten sit inside the axiom allowlist. Lean exits 0, no sorry, no admit. No named theorem uses Classical.choice.

## What this project covers

- Abstract scalars with negation, subtraction, inverses, and an order.
- 3-vectors as functions from Fin 3 to R, with dot and cross products.
- Div and curl operators, with time derivatives that commute with them.
- Charge density and current, with charge continuity.
- Scalar and vector potentials, with the Gauss and Faraday laws.
- U(1) gauge invariance of the B field.
- The wave speed relation.
- Non-negative energy density.

## What this project does not claim

- It does not prove the Maxwell PDE system on R3. Existence, uniqueness, and regularity of solutions stay open.
- It does not derive the wave equation for E and B from Maxwell. It proves the wave speed relation only.
- It does not prove the Poynting theorem. It proves energy density is non-negative only.
- It does not state the Lorentz force law. It has no point-charge Coulomb field.
- It does not build the principal-bundle gauge theory Yang-Mills needs. It proves U(1) gauge invariance of B only.
- It does not add SI units or dimensional analysis.
- It does not add a MaxwellEquations identifier to Mathlib. It builds the abstract layer a Mathlib layer would need to state it.
- It does not claim any open problem as proved.

Those items stay open. See [GAP-v01.md](GAP-v01.md).

## Next work

- Maxwell PDE on R3 first: build div and curl on R3 in Mathlib, then state Maxwell as four PDE theorems.
- Mathlib integration: build a Mathlib version on EuclideanSpace, with its own approval.
- Wave equation derivation: add the vector identity curl curl = grad div - laplacian, then derive the wave equation.
- Poynting theorem.
- Lorentz force and charges.
- SI units.

Each item needs its own approval and its own run.

## How to build and check it

Baseline: Lean 4.23.0, standalone Lean core, no Mathlib import.

```bash
cd lean
lean Electromagnetism.lean
```

Exit 0, no sorry. The check log is in the run report. The run report is [final-report.md](final-report.md). The audit is in [audit-v01.md](audit-v01.md). The judge verdict is [judge-verdict.md](judge-verdict.md).

Every file must pass with exit 0. Every file must have no sorry. Every file may use only three axioms: propext, Classical.choice, and Quot.sound.

## The rules

- Every item needs Lean exit 0, no sorry, and only three axioms: propext, Classical.choice, Quot.sound.
- A definition with no theorem is a definition. We label a theorem about algebra as algebra.
- We claim no proof unless Lean checks it. Each gap file lists every hypothesis with no Lean proof. For each one, it names the paper and theorem that prove it in mathematics. If no paper proves it, the file says `open`.
- AI tools draft the Lean code. Lean checks every claim. An independent judge pass checks each claim against the files. A human approves each push.

## How it relates to the other projects

This project is a Tier 1 pilot. It builds on no floor repo. It uses standalone Lean core, with no Mathlib import. The hub index is [physics-in-lean](https://github.com/richardsondx/physics-in-lean).

## Prior work

Physlib has electromagnetism files: Basic, FieldStrength, IsExtrema, and IsPlaneWave. None of them states the four Maxwell equations as PDE theorems on R3. Mathlib has gradient calculus and finite-dimensional spectral theory. No Mathlib file states the four Maxwell equations as a PDE system on R3. This repo builds the abstract layer under those results. Full detail is in [audit-v01.md](audit-v01.md).

## References

Full detail sits in [GAP-v01.md](GAP-v01.md) and [audit-v01.md](audit-v01.md).

## Citing the project

To cite this library, use:

```bibtex
@misc{lean-electromagnetism,
  author = {Dackam, Richardson and the Physics in Lean community},
  title = {lean-electromagnetism: Electromagnetism in Lean},
  year = {2026},
  publisher = {GitHub},
  journal = {GitHub repository},
  howpublished = {\url{https://github.com/richardsondx/lean-electromagnetism}},
}
```

Cite the hub for the program as a whole. Cite this repo for this library only.

## Author

Richardson Dackam, independent researcher, Toronto, Canada.
LinkedIn: https://linkedin.com/in/richardsondx
X: https://x.com/RichardsonDx

## License

MIT. See LICENSE.
