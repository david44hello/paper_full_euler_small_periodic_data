<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The four main theorems and Corollary 4.2 are proved given the Cauchy theory on the line and the planar theorems on functions of bounded variation listed below. Five of the twelve compared results use named inputs from the literature. The other seven are supporting lemmas proved without those inputs. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof library builds and its terms pass Lean's kernel. | Passed |
| nanoda | An independent checker verified the exported proofs of the twelve compared results. | Passed |
| Comparator | All twelve compared results match the Lean declarations in `Challenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_full_euler_small_periodic_data/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# The Full 1D Euler Equations Have Global Entropy Solutions for Small Periodic Data, Solving a Problem Stated as Open by Qu and Xin (2016)

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_full_euler_small_periodic_data).

For the full existence and decay result, including confinement of every state to the regular gas chart, use `periodicEuler` or `globalClusters`. Each gives one global entropy solution with the variation bound at every time, convergence of the entropy and uniform decay of the acoustic jumps. The line Cauchy theory and the planar BV theorems are explicit theorem hypotheses. These external inputs are not proved here.

## Main statements

[Statements.lean](PeriodicEuler/Statements.lean) contains the first four proofs below. [Created](PeriodicEuler/Created.lean) gives the bound on variation created by shocks. The [claim map](CLAIM_MAP.tsv) links the numbered results and intermediate arguments to Lean. The [guide](WHAT_TO_READ.md) describes the precise analytic inputs and their sources.

| Declaration | Paper | Conclusion |
| --- | --- | --- |
| `globalEuler` | Theorems 1.1, 5.4 and 5.5 | Short form with the weak equations, variation, entropy limit, downward velocity jump decay and rates. This statement omits the explicit confinement bound. |
| `periodicEuler` | Theorem 4.1, Corollary 4.2 and Theorems 5.4–5.5 | For B ≥ B₀ ≥ 1 and the stated wave controls, the almost-everywhere interior cluster estimate and sums on finite intervals and the half-line. Also the full large-time conclusions. |
| `globalClusters` | Sections 4 and 5 | The preceding estimates together with a uniform short-step theorem for the same solver, wave caps on every slice and a quadratic peak sum on the global trajectory for each fixed large threshold and sufficiently small data. |
| `shortEntropy` | Lemma 4.8 | The initial data threshold and the wave threshold ε work for all B ≥ 1. At each reached time t with combined acoustic and contact mass at most ε, the estimate holds on [t, t + c₀/B], including zero sound. |
| `createdEntropy` | Proposition 5.1 applied to the global solution | On each window from time zero and on the half-line, the variation of the entropy change is bounded by a constant times the sum of the supremal gain in mean entropy and a cubic error. The resulting bound is quadratic in the data size. |

In these five applications the small initial profile has unit mass period, uses its right traces and has both supremum distance from the base state and total variation per period bounded by the given small size. Each theorem assumes `Gas.Regular`. The base specific volume is positive. The smooth, locally strictly convex internal energy has positive temperature. At fixed entropy the first and second pressure derivatives with respect to specific volume are negative and positive respectively. The state uses the continuous local inverse volume chart. In the last four statements, `FromCauchy` identifies every local line run with an orbit of one Cauchy solver that has the elementary Riemann property. Maximality refers to continuation by those runs. No uniqueness among all entropy solutions is asserted.

For the general cluster estimate the maximal trajectory must satisfy the bounds at time zero and almost everywhere on the time window. The nonnegative caps a and k on sound and contact mass obey a + k ≤ η(B). The initial distance must fit the common neighbourhood and be at most δ. The interior inequality holds for almost every t with t ≥ 1 and t + 1 in the window. For finite T > 0, let G be the supremum of the mean entropy gain on [0,T). For infinite time use [0,∞). The peak sum is at most C(G + a³), which is at most C′(δ² + a³). The two constants can depend on B.

To use the short step on the same global trajectory in `globalClusters`, require δ to fit both initial radii and 2Aδ ≤ ε, where Aδ bounds each wave mass and ε is the short-step threshold. For the quadratic peak sum also require B ≥ B₀ and δ ≤ dB(B). Its coefficient depends on B. The proof of `createdEntropy` makes these choices at B₀.

[InitialState](PeriodicEuler/InitialState.lean) derives the mass-coordinate result directly from an internal energy satisfying the hypotheses near the base state. It constructs the pressure chart. For data specified with arbitrary point values satisfying the bounds, the chosen right trace agrees with the initial profile almost everywhere.

The seven other compared results are supporting lemmas. They use no external theorem hypotheses. They prove bounded variation under clipping and projection to the three state components, summability of jump strengths under a linear bound and integrability of reciprocal speed for a continuous speed bounded away from zero. See the [exact statements](Challenge.lean) for the profile and coefficient conditions.

## External results

* [CauchyTheory](PeriodicEuler/EulerFields.lean) uses small-variation Cauchy theory on the line and its elementary Riemann solutions. The [precise estimates](PeriodicEuler/Cauchy.lean) concern compact perturbations of a constant state, in conserved coordinates. The proof checks the characteristic fields and entropy, constructs a common invariant domain, recovers the time and space boundaries of the weak laws, and proves the cone and height bounds for the fans.
* [RectBV.Theory](PeriodicEuler/Definitions.lean) uses the directional variation criterion, the structure and slicing theorems for functions of bounded variation, the chain rule and coarea on an open rectangle. The proof supplies the space and time variation bounds, excludes jumps with pure time normal, identifies the counting measure and keeps a jump on the periodic seam exactly once. It then restores arbitrary time cuts. This input is used by the first three declarations and by `createdEntropy`. The proof of `shortEntropy` needs only the line input.

The hypotheses specify the forms of the outside results used here. The guide explains the specializations of the published theorems. An axiom listing alone does not show which hypotheses a theorem requires.

## Periods and coordinates

[MassUnits](PeriodicEuler/MassUnits.lean) proves the mass-period version for every P > 0, including the weak equations, the entropy limit, shock decay and the P/t term in the estimate on the sum of the velocity and pressure variations. [SpaceChange](PeriodicEuler/SpaceChange.lean) constructs both coordinate maps on a slice, transfers physical initial data to the unit mass period and proves preservation of the variation bound and the physical period. The separate application [spatialEuler](PeriodicEuler/SpatialEuler.lean) also assumes the forward weak change of coordinates from Wagner. It gives a solution with the prescribed spatial data and the variation bound in space. The entropy limit refers to the mass coordinate. This additional input is absent from all twelve comparisons.

For the sampled partition count we use 0 < ε ≤ 1. For the final step of a chain of longer strips we restrict the endpoint to the working interval. The [guide](WHAT_TO_READ.md#precise-hypotheses) gives the exact conditions on the intermediate results.

## Examples

In the mass coordinate the sound speed c is the square root of −∂p/∂v at fixed entropy. The diffuse parts of the two acoustic measures are (du + dp/c)/2 and (du − dp/c)/2. At a jump their strengths β and α add to the velocity jump. Acoustic mass is the sum of the total variations of these two signed measures. For each family, measure an arc by the total variation of its signed wave measure on that arc. Take the supremum of sums of cubes of these masses over finite collections of disjoint arcs, each with mass at least B times its length. The cluster size is the sum of these two suprema.

[GasExample](PeriodicEuler/GasExample.lean) gives a smooth strictly convex gas law. [Example](PeriodicEuler/Example.lean) checks nonconstant stationary entropy waves with fixed pressure and velocity. [PulseExample](PeriodicEuler/PulseExample.lean) verifies a velocity step of height δ/2 with initial variation δ, acoustic mass δ, zero contact mass and combined cubic cluster size δ³/16 for every B ≥ 1 and sufficiently small positive δ. [PulseGlobal](PeriodicEuler/PulseGlobal.lean) places such data on a global trajectory with the peak sum estimate under the two analytic hypotheses. These examples test gas and data assumptions. They do not prove the analytic inputs.

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, Python 3, Bash and GNU coreutils. On Linux the comparison also requires bubblewrap with user namespaces available. The toolchain file selects Lean 4.37.1. The manifest pins Mathlib and its dependencies. From the `lean` directory, run

```bash
bash scripts/check.sh
```

The command checks the file hashes, builds the proof library, prints the twelve types and their axiom lists, and runs the standard comparison. It ends with `All named comparisons passed.` For the list alone after the build, run `lake --no-cache env lean PrintAxioms.lean`. The twelve open proof bodies in [Challenge.lean](Challenge.lean) are the independent comparison targets. They do not enter the proof library.

Copyright (C) Dave Goel 2026–now. All rights reserved.
