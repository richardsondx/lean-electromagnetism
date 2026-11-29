# Judge verdict, Physics in Lean 2, lean-electromagnetism, unit U4

- Version: judge-verdict-v01
- Date: 2026-11-29
- Run: handover-physics-in-lean-02-em-2026-11-28
- Predicate: pred-em-v01
- Judge: fresh context, spec plus artifact plus evidence only.

## Word meanings

- Pass means a check meets its bar.
- Fail means a check does not meet its bar.
- Done means a unit has a versioned file and its checks pass.
- Gap means work that remains.
- Queued means the gap is recorded as the next job, never presented as done.
- Accepted means the user explicitly accepted a gap, reason recorded.

## Result

- VERDICT: DONE, Tier 1.
- Every predicate item passes on evidence I checked myself.
- I ran Lean myself. I re-fetched audit files myself. I ran the kit myself.
- The first verifier passed all 8 checks. My own checks agree with each one.
- No gap converts into a pass. G1 to G7 stay Queued. G8 closes with this verdict.

## Evidence

- Lean file: `lean/Electromagnetism.lean`, 450 lines, SHA256 42507dff65d3741fc837349b15ba632f7caac25ab0b94472d065f9ce1b85e48b.
- I ran `lean lean/Electromagnetism.lean` myself. Exit code 0. Wall time 2 minutes 57 seconds.
- My SHA256 matches the claimed value exactly.
- My line count is 450. It matches the claim.
- `grep -c sorry`: 0. `grep -c admit`: 0.
- Named theorems counted by this judge: 19 `^theorem` lines in total.
- The 9 named theorems are:
  - dot_cross_self_left
  - dot_cross_self_right
  - cross_antisymm
  - charge_continuity
  - potentials_gaussB
  - potentials_faraday
  - gauge_invariance_B
  - wave_speed
  - energy_nonneg
- `#print axioms` lines counted by this judge: 9, lines 440 to 448.
- Axiom lists from my own run, for the 9 named theorems:
  - dot_cross_self_left: [propext]
  - dot_cross_self_right: [propext]
  - cross_antisymm: [propext, Quot.sound]
  - charge_continuity: no axioms
  - potentials_gaussB: no axioms
  - potentials_faraday: no axioms
  - gauge_invariance_B: no axioms
  - wave_speed: no axioms
  - energy_nonneg: [propext, Quot.sound]
- No named theorem uses Classical.choice. No named theorem uses sorryAx.
- I also printed axioms for the 10 helper theorems, in a copy at /tmp/em-helpers-check.lean.
- Helper axiom lists, from my own run:
  - mul_perm: no axioms
  - mul_swap_last: no axioms
  - neg_sub: no axioms
  - sub_add_neg: no axioms
  - neg_telescope: no axioms
  - neg_telescope_rev: no axioms
  - cross_zero: [propext]
  - cross_one: [propext]
  - cross_two: [propext]
  - cross_antisymm_apply: [propext, Quot.sound]
- All 19 theorems sit inside the allowlist: propext, Classical.choice, Quot.sound, or fewer.
- Every definition is used by a theorem. The file also holds 2 compiled examples.
- The examples use dot_cross_self_left and div_curl. Both compile in the exit-0 run.
- The header states Tier 1. It names the Maxwell PDE bottleneck. It states what it does not prove.
- Audit spot checks by this judge, re-fetched raw at the pinned commits:
  - Physlib Basic.lean, commit 044fec03: 85 lines, SHA256 matches the audit.
  - Physlib FieldStrength.lean, commit 044fec03: 441 lines, SHA256 matches the audit.
  - Mathlib Gradient/Basic.lean, commit df174a8a: 341 lines, SHA256 matches the audit.
  - gradientWithin sits at line 67. gradient sits at line 74. Both match the audit.
- Ladder timing, checked by this judge with `stat`:
  - Ladder birth: 2026-11-29 01:24:58 UTC.
  - Audit birth: 2026-11-29 01:30:24 UTC.
  - Lean file birth: 2026-11-29 01:41:26 UTC.
  - Verifier report birth: 2026-11-29 02:20:49 UTC.
  - GAP file birth: 2026-11-29 02:22:25 UTC.
  - Final report birth: 2026-11-29 02:22:25 UTC.
  - The ladder birth precedes the audit, the Lean file, the gap file, and the final report.
  - The ordering claim holds.
- Final report order, checked by this judge:
  - Result, Evidence, Units, Kit, Gaps, Cost and envelope, Next step.
  - The order matches the required order exactly.
- Final report timing:
  - No judge-verdict.md existed in the workspace before this judge ran.
  - The final report birth (02:22:25 UTC) precedes this verdict.
  - The coordinator wrote the report before the judge runs.
- Ladder claim count, checked by this judge:
  - Step 2 lists Claim 1 through Claim 8. That is 8 claims, at most 8.
  - Step 3 tests each claim. A fetch list closes Step 3.
  - Step 4 holds 2 counter cases, each with an observable check.
  - Step 6 holds the decision, the true facts, the biggest risk, and the open questions.
- Fix cycles, checked by this judge from check-log.md and the final report: 1 of 5 used.
- Spawns, checked by this judge: 3 used before this judge, this judge is the 4th.
- The Stage 2 manifest caps spawns at 3. This judge spawn exceeds that cap.
- The parent approved this judge spawn by tap on 29 Nov 2026. See Deviations D1.

## Units

- U1, ladder and approval: PASS. The ladder holds 8 claims and a Step 6 record. Its birth precedes the audit, the Lean file, the gap file, and the final report.
- U2, Lean pilot: PASS. Lean exits 0 on my run. No sorry and no admit exist. All 19 theorems sit inside the axiom allowlist. Every definition is used by a theorem. Two compiled examples exist.
- U3, verification: PASS. The first verifier passed all 8 checks. It re-ran Lean and re-fetched audit files. My own Lean run and my 3 audit spot checks agree with it.
- U4, judge: PASS. This file rules DONE or GAP with every gap classified. I checked the evidence myself.
- U5, gap file and final report: PASS. The gap file exists with F1, F2, G1 to G8, each with exactly one status. The final report exists before the judge runs. It follows the fixed order.

## Kit

- Kit name: Physics in Lean EM formalization kit, draft.
- Kit path: `kit/`, with `kit/check.sh` (launch, doctor, drive, evidence, cleanup).
- This judge ran the kit CLI:
  - `kit/check.sh doctor`: exit 0, lean found, file present.
  - `kit/check.sh evidence`: exit 0, SHA256 matches, theorem and def lines listed.
  - `kit/check.sh cleanup`: exit 0, drive log removed, evidence kept.
- This judge did not re-run `kit/check.sh drive`. My own Lean run covers the same command.
- The verifier ran drive before me: exit 0, wall 528 seconds, same 9 axiom lines.

## Gaps

- F1 Generator truncation: Fixed. The coordinator rebuilt the audit and kit, then respawned a Lean-only generator.
- F2 Continuity form: Fixed. The proved form is dt rho + div J = 0, not the drafted form with eps0.
- G1 Maxwell PDE on R3: Queued. No div and curl PDE system exists in this run.
- G2 Mathlib integration: Queued. No Mathlib file exists for this floor.
- G3 Wave equation derivation: Queued. This run proves the wave-speed relation only.
- G4 Poynting theorem: Queued. This run proves energy density is non-negative only.
- G5 Lorentz force and charges: Queued. No Lorentz force law exists in this run.
- G6 Gauge theory link: Queued. This run proves U(1) gauge invariance of B only.
- G7 Units: Queued. No SI units exist in this run.
- G8 Judge: Fixed by this verdict. The judge ran on parent approval. See Deviations D1.
- Gap counts: Fixed 3, Queued 7, Accepted 0.
- Every gap carries exactly one status.

## Cost and envelope

- Cost: $0.00 of the $2.00 hard cap. Reserve $0.30 kept.
- Model: Muse Spark only.
- Scope: local only.
- No push, deploy, send, or publish appears in any evidence read.
- Fix cycles: 1 of 5 used. Inside the cap.
- Spawns: 4 of 3 used. The judge spawn exceeds the cap by 1. See Deviations D1.
- The cost cap holds. The fix-cycle cap holds. The spawn cap does not hold.

## Next step

- The parent can publish this library as `richardsondx/lean-electromagnetism`, on approval.
- The next EM run should take G1 to G3 first.
- It should lock one Mathlib version before writing any Mathlib code.
- Publication stays gated on Richardson's approval.

## Deviations

- D1 Spawn cap breach, 4 of 3, 1 over the cap. Does not block DONE.
  - Stage 1 section 5 and Stage 2 Limits both cap spawns at 3.
  - Spawns used before this judge: generator, verifier, and one more run spawn, 3 of 3.
  - This judge is the 4th spawn. It exceeds the cap by 1.
  - The final report flagged the breach before this judge ran.
  - The parent approved this judge spawn by tap on 29 Nov 2026.
  - The approval covers this one spawn only. It does not raise the cap for later runs.
  - D1 is Accepted by that approval. It does not convert a gap into a pass.
- D2 Final report Units section is stale.
  - Line 40 in the final report says U4 judge is pending, judge not yet run.
  - That line was true at write time, before the judge ran.
  - This verdict now rules U4 PASS. The coordinator wrote the report before the judge runs, as required.
  - The staleness does not change the verdict. It is a record defect only.
- D3 Audit Spectrum.lean row rests on run 1 evidence.
  - The audit cites Spectrum.lean, 288 lines, from run 1 audit-v03, same Mathlib commit.
  - The verifier re-fetched 5 audit files in this run. It did not re-fetch Spectrum.lean.
  - I re-fetched 3 audit files in this run. I did not re-fetch Spectrum.lean either.
  - The row is cited, not freshly verified in this run. It is not load bearing here.
  - D3 does not block DONE. A later audit should re-fetch that row.

## Readability breaks

- These breaks do not change the substance verdict. They name the line and the rule.
- Final report line 13: "Wall time varied by run: coordinator re-run 6 minutes 50 seconds, verifier re-run 2 minutes 43 seconds, kit drive 528 seconds."
  - Rule broken: at most 20 words per sentence. This sentence has 21 words.
- Final report line 40: "Unit U4 is pending."
  - No rule broken. This line was true at write time. It is listed here only because D2 cites it.
