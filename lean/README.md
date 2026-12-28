# Sharp tolerance, observation costs and optimal phases

## Reference actions and finite tests

[GameMinimax](P10/GameMinimax.lean) proves the adaptive minimax reduction and the feasibility criterion. The value formula assumes a nonempty action space. [GameExhaustion](P10/GameExhaustion.lean), [GameGrid](P10/GameGrid.lean) and [GameFinite](P10/GameFinite.lean) establish the finite-test comparisons, the limiting formula under the coverage condition on the test sequence, and the rational finite-game result. [ZeroDual](P10/ZeroDual.lean), [ZeroUpper](P10/ZeroUpper.lean) and [GlobalControl](P10/GlobalControl.lean) supply projection, residual and transcript arguments at zero tolerance. These modules support the main proofs. The entry file requests separate axiom reports only for the declarations listed there.

## Theorem 10 and Corollary 11

The diagonal entries are known and equal. The paper normalizes their sum to one. The calculations on the hidden pair use units in which each diagonal entry is one. Target rank and output rank cap coincide. Contract (C) requires a correct answer on the diagonal reference with probability at least ρ. The risk is the probability of issuing an incorrect answer. It is unconditional. Here the Lean parameter m is n − r − 1.

* [Trace and pair obstruction](P10/Tolerance.lean) and [symmetric plans](P10/TolerancePlan.lean) lead to [common_exact and complex_exact](P10/ToleranceGame.lean). They give the least attainable risk ρ times the unread fraction, including the two extreme budgets, within the equality ranges.
* [Separating plans](P10/ToleranceSeparation.lean), [averaging](P10/ToleranceAverage.lean) and [the strict converse](P10/ToleranceStrict.lean) cover the remaining direction. For a positive response rate and a positive but incomplete unread fraction, `P10.Window.real_iff` gives the open real threshold 1/(2m+1). `P10.Window.complex_iff` includes the endpoint, with equality at every finite nonnegative tolerance for m = 0. The formal strict inequality uses a finite mixture of separating plans. The auxiliary quantitative gain in the written proof is outside this formalization.
* [P10.PairCost.prescribed](P10/MixedCost.lean) proves the least hard budget of distinct off-diagonal pairs for a prescribed nonnegative risk in those ranges. It counts repeated and reversed reads only once. The ceiling is clipped at zero. The cost limit is per run, including adaptive reads, and entry queries alone attain the minimum.

## Theorem 17 and other budgets leaving one unread pair

[TwoDiagram](P10/TwoDiagram.lean) proves `P10.Two.correct_reference`, the full value formula for contract (C) with uniform diagonal, equal target and output ranks and two unread columns. It covers real and complex inputs at every nonnegative tolerance, allowing complex outputs in both cases.

[Counting](P10/MixedRisk.lean) transfers an omitted-pair coefficient to arbitrary mixed column and entry budgets. [Lower bounds](P10/MixedRiskLower.lean) include the sign, phase and clipped angular cases. [One missing pair](P10/MixedRiskOne.lean) proves equality of game values and an attained optimum for both fields and the two response contracts. [Guessing](P10/MixedRiskGuess.lean) constructs a law with positive uniform success used by the strict converse.

## Corollary 18 and finite support

The [phase criterion](P10X/Criterion.lean) concerns the complex action game.

The diagonal is uniform. The budget is n − 2 columns, no individual entries are queried, and the output rank cap equals the target rank r. The Lean parameter q denotes the integer m = n − r − 1. Put E = εm. The assumptions are ε ≥ 0, E < 1 and 2E + ε ≥ 1. The reference contract is (C), or (I) when √(4 − E²) ≤ 1 + E + ε, including equality. The phase fraction is γ = arccos(C*)/π with the best weight from Theorem 17.

A minimizing probability law carried by a finite set of actions exists exactly when γ is rational. The rational construction places equal weights on a finite grid for each uniformly selected omitted pair. It covers all permitted amplitudes. To handle closed arc endpoints the proof counts grid points in the open complementary arc using a smaller closed cap at the antipode.

When γ is irrational, every minimizing law on compact actions is atomless. Each singleton has measure zero and every measurable set of positive measure contains a measurable subset of strictly smaller positive measure. Every countable set of actions has measure zero. The assertion concerns the law on actions. The tape space of an implementation need not coincide with that space.

The finite input games have values strictly below the full game value throughout this irrational branch. The test matrices can have arbitrary complex entries subject to the input constraints. In Example 1, the phase fraction is arcsin(1/4)/π. The example applies under both contracts and requires no assumption of irrationality from the caller.

### Proof of the phase criterion

| Module | Main declarations in namespace P10 | Role |
| --- | --- | --- |
| `P10X.Grid` | `Arc.null_of_irrational_cover` | One rotated grid penalizes a proposed atom. The counting argument integrates measurable indicators without selecting a measurable family of arc centers. |
| `P10X.Phase` | `Two.diffuse_of_null`, `Two.irrational_phase` | A finite open subcover and outer regularity turn vanishing point masses into the measurable splitting conclusion. The phase proof uses the previously established coverage bounds. |
| `P10X.Minimizers` | `Two.minimizer_exists`, `Two.phase_value`, `Two.minimizer_diffuse`, `Two.three_minimizer_diffuse` | These results quantify over minimizing probability laws of the actual game. |
| `P10X.Tests` | `Two.finite_tests_strict`, `Two.three_irrational`, `Two.three_finite_tests_strict` | The full value is irrational while finite game values are rational. |
| `P10X.Roots` | `Arc.complementary_count`, `Arc.grid_cost`, `Arc.rational_period` | Construct a finite angular grid whose failure probability is at most 1 − γ. |
| `P10X.Support` | `Two.finite_mixture`, `Two.finite_component` | Keep finite sets of full measure under pushforward and mixing. |
| `P10X.Criterion` | `Two.rational_minimizer`, `Two.finite_law_iff_rational` | The grid construction attains the exact game value and the two directions give the dichotomy. |

## Scope

The full zero-tolerance formula for unequal weights, the detector and its cost criterion, the asymptotic lower bound, the enlarged output-rank case and the transfer to and from arc laws in Proposition 19 lie outside the coverage claimed here. The formal phase criterion concerns existence of a finite optimal law. The exact size of its smallest support uses a written proof. See the [circle companion](https://github.com/Hatsuwr/orbit-records-and-transport/releases/tag/v1.0.0) for the separate conditional estimates.

## Reproduction

The project contains 235 Lean files including the entry file and supporting modules. [The entry file](Paper10Check.lean) prints the types and axiom reports for 94 named declarations. These include intermediate lemmas. Several declarations can contribute to one manuscript theorem.

The [toolchain](lean-toolchain) pins Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`). The [manifest](lake-manifest.json) pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and records all other dependency revisions. Run the commands from this directory with Lean and Lake available.

    lake exe cache get Paper10Check.lean
    lake build
    lake env lean -s65536 Paper10Check.lean

Compare the final output with [statements.txt](statements.txt), which lists the types followed by their axiom reports. [AXIOMS.txt](AXIOMS.txt) gives a shorter, dependency-only view. The listed declarations depend only on `propext`, `Classical.choice` and `Quot.sound`, or a subset. [SHA256SUMS.txt](SHA256SUMS.txt) lists the distributed files in this directory except the inventory itself.

For a separate kernel replay after the build, use the following command. The prefixes cover the project libraries and the entry module.

    lake env leanchecker -v P10 P10X Proof RPC Paper10Check

## Source and credit

Codex and supporting agents formalized the mixed-budget results, Theorem 10 and Corollary 11. Codex and a supporting Codex agent completed both directions of the phase criterion. Dot 1 and a reader audited the angle and measure arguments.

Original Lean code and configuration use the [MIT license](LICENSE-MIT). Dependencies retain their respective licenses.

The [Proof](Proof/) modules retain the notices from [Ezzeri Esa’s formalization](https://github.com/savarin/NLA-RA-01-rpcholesky-pivot-count/tree/c4dbdff1d150b9fba1d2dee1e5541b83b7475078) and the [Apache License 2.0](LICENSE). GaussianChange and Reduction mark compatibility changes. The identified Esa-derived portions of [BetterLaw](RPC/BetterLaw.lean), [Fourth](RPC/Fourth.lean) and [Law](RPC/Law.lean) also retain Apache coverage. Shared RPC modules come from the [earlier pivot-count project](https://github.com/Hatsuwr/rpcholesky-pivot-counts/releases/tag/v1.0.0).
