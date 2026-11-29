# Final report, Physics in Lean 2, lean-electromagnetism

- Version: final-report-v01
- Date: 2026-11-28
- Run: handover-physics-in-lean-02-em-2026-11-28
- Predicate: pred-em-v01

## Result

- Verifier passed all 8 checks.
- Units U1, U2, U3, and U5 are DONE.
- Unit U4 is pending.
- Cause: the judge has not run yet.
- Lean core passes fully.
- Audit passes fully.

## Evidence

- Lean exits 0.
- Lean file has no sorry and no admit.
- Nine theorems print only allowed axioms.
- The nine theorems are dot_cross_self_left, dot_cross_self_right, cross_antisymm, charge_continuity, potentials_gaussB, potentials_faraday, gauge_invariance_B, wave_speed, and energy_nonneg.
- Lean file SHA256 is 42507dff65d3741fc837349b15ba632f7caac25ab0b94472d065f9ce1b85e48b.
- Lean file has 450 lines.
- Verifier re-ran Lean, exit 0, and matched all 9 axiom outputs.
- Verifier re-fetched all 5 audit files raw, and matched every line count, SHA256, and identifier line.
- Kit doctor, drive, and evidence all exit 0.
- Wall time varied by run: coordinator re-run 6 minutes 50 seconds, verifier re-run 2 minutes 43 seconds, kit drive 528 seconds.
- Wall time is not a predicate check.

## Units

- U1, ladder and approval: DONE.
- U2, Lean pilot: DONE.
- U3, verification: DONE.
- U4, judge: pending, needs one more spawn.
- U5, gap file and final report: DONE, this file exists before the judge.

## Kit

- Physics in Lean EM formalization kit, draft, workspace/handover-physics-in-lean-02-em-2026-11-28/kit/.
- The kit holds check.sh with launch, doctor, drive, evidence, and cleanup.
- Reference kit, read only: Lean math formalization kit, draft, workspace/handover/handover-anti-vacuity-2026-11-27/kit/.

## Gaps

- F1, generator truncation: Fixed.
- F2, continuity form: Fixed.
- G1, Maxwell PDE on R3: Queued, next EM run.
- G2, Mathlib integration: Queued, next EM run.
- G3, wave equation derivation: Queued, next EM run.
- G4, Poynting theorem: Queued, next EM run.
- G5, Lorentz force and charges: Queued, next EM run.
- G6, gauge theory link: Queued, Yang-Mills run.
- G7, units: Queued, lean-units run.
- G8, judge: Queued, parent. The judge needs one more spawn beyond the Stage 2 cap of 3.

## Cost and envelope

- Cost spent: $0.00.
- Cost cap: $2.00.
- Model: Muse Spark only.
- Scope: Local only.
- Outward actions: None ran.
- Fix cycles used: 1 of 5.
- Spawns used: 3 of 3.
- Envelope kept: yes, except the judge spawn, which is flagged here, not taken.

## Next step

- Parent approves one more spawn for the judge, or accepts this report and the verifier PASS as the run result.
- Then parent starts run 3, lean-classical-mechanics.
- Run 3 should reuse this run's abstract scalar and vector pattern.
