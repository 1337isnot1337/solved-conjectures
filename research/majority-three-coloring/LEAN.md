# Majority three-coloring of tournaments in Lean

[Section 5, Question 2 of Kreutzer, Oum, Seymour, van der Zypen and Wood](https://arxiv.org/pdf/1608.03040v1#page=7) asks whether every tournament has a majority three-coloring. The [main theorem](../../lean/Conjectures/MajorityTournament.lean) gives an affirmative answer for every finite tournament, including the empty one.

**Lean excerpt**
```lean
theorem majority_three_coloring {α : Type*} [Fintype α] (G : α → α → Prop)
    (loopless : ∀ x, ¬ G x x)
    (pair : ∀ x y, x ≠ y → (G x y ↔ ¬ G y x)) :
    ∃ c : α → Fin 3, ∀ x,
      2 * (univ.filter fun y => G x y ∧ c y = c x).card ≤ (univ.filter (G x)).card
```

Here `G x y` means that the arc goes from `x` to `y`. The first count is the number of out-neighbors of `x` with its color. The second is its outdegree. Equality is allowed. A sink has both counts zero. The three colors may be used in unequal numbers.

The theorem has no degree, size, score or certificate hypotheses. The [general digraph conjecture](https://arxiv.org/pdf/1608.03040v1#page=1) allows missing and opposite arcs and remains open in this work. The [written construction](TOURNAMENT.md#construction-and-reproduction) gives a deterministic polynomial-time algorithm. The Lean theorem proves existence. Analysis of the running time and verification of the [Python implementation](tournament.py) are outside its scope.

## How the proof fits together

[The main file](../../lean/Conjectures/MajorityTournament.lean) first proves the result for a relation on an arbitrary finite subset. This permits induction on the size of the subset, even when the ambient type is infinite. [Basic.lean](../../lean/Conjectures/MajorityTournament/Basic.lean) defines the out-neighbors, scores and validity used in the induction.

1. [Reduction](../../lean/Conjectures/MajorityTournament/Reduction.lean) handles a vertex of outdegree at most two or a pair of outdegree three. In the latter case the union of their outside successors has at most five vertices. Lean proves that reversing at most three arcs within this set gives a smaller tournament for which **every** valid coloring lifts. The lift changes at most one successor and gives the pair distinct colors. [The local plans](../../lean/Conjectures/MajorityTournament/ReductionPlan.lean) allow an unbounded exterior. If a proposed lift fails at a designated vertex, this gives information about the other two colors there. [The checked tables](../../lean/Conjectures/MajorityTournament/ReductionTables.lean) cover all three overlap sizes after relabeling.
2. [The starting coloring](../../lean/Conjectures/MajorityTournament.lean) applies when the minimum outdegree is at least three and at most one vertex has outdegree three. [Padding](../../lean/Conjectures/MajorityTournament/Padding.lean) adds vertices that beat every original vertex. This permits at least 160 triples and preserves all original out-neighborhoods. [An insertion argument](../../lean/Conjectures/MajorityTournament/Index.lean) gives the order. Some choice of independent cyclic shifts of the triples gives score at most 18. Restricting to the original vertices cannot increase this score.
3. [The repair lemma](../../lean/Conjectures/MajorityTournament/Repair.lean) takes **any** coloring of score at most 18 to a valid coloring by changing at most four vertices. The proof counts entries into each color and undoes the permutation used to name the colors in the table. The four-change bound applies before undoing the reductions.

## Why the numerical certificates differ

The Lean and [written proofs](TOURNAMENT.md) use the same score. Both need its expectation to be strictly below 19. The Lean proof uses different rounding and a less detailed table to keep the kernel computation small.

For one vertex let $a,b,f$ count external triples in which it has one, two and three wins respectively. Let $c$ count wins inside its own triple. The [distribution proof](../../lean/Conjectures/MajorityTournament/Distribution.lean) and [row estimate](../../lean/Conjectures/MajorityTournament/Score.lean) count all cyclic shifts, including the contribution of slack-one vertices that could block a change. For outdegrees 3 through 185 the [table checks](../../lean/Conjectures/MajorityTournament/CostCheck.lean) cover 549,282 choices of $a,b,f,c$. For all larger degrees the [tail estimate](../../lean/Conjectures/MajorityTournament/Tail.lean) bounds the combined contribution by $512(8/9)^{93}\lt 1/100$ independently of the number of vertices.

For the first 84 positions the [dynamic program](../../lean/Conjectures/MajorityTournament/Dynamic.lean) records external wins and the statistic $2b+5f$ in the weighted triples. [Every actual row](../../lean/Conjectures/MajorityTournament/WalkRows.lean) gives one walk on each side. [The comparison proof](../../lean/Conjectures/MajorityTournament/WalkDP.lean) shows that each walk is covered. [Taking maxima](../../lean/Conjectures/MajorityTournament/Stack.lean) accounts for wins outside the weighted triples. Each triple has internal counts $(0,1,2)$ or $(1,1,1)$. In the second case its third vertex has a tied prefix. This gives [nine checks per triple](../../lean/Conjectures/MajorityTournament/RowChecks.lean), 252 in total.

The [adjustments](../../lean/Conjectures/MajorityTournament/TransferSum.lean) charge each weighted pair once and cover tie discounts at preceding positions. Each row has a temporary allowance of one score unit that cancels on summation. In millionths the [first 84 rows](../../lean/Conjectures/MajorityTournament/Weighted.lean) therefore cost at most $46{,}674{,}529-28{,}629{,}780=18{,}044{,}749$. The [remaining budgets](../../lean/Conjectures/MajorityTournament/ExpectedBudget.lean) contribute at most 279,166, plus 640,000 for the possible outdegree-three vertex. The [averaging step](../../lean/Conjectures/MajorityTournament/Expected.lean) uses

```math
\mathbb E[Z]\lt \frac{18\,044\,749+279\,166+640\,000}{1\,000\,000}
  +\frac1{100}=18.973915\lt19.
```

The [repair enumeration](../../lean/Conjectures/MajorityTournament/RepairEnumerate.lean) also uses its own ordering of colors. [Its 224 lists of tags](../../lean/Conjectures/MajorityTournament/RepairFinite.lean) represent 36,798,998 orientation bits. The [C++ check](check_moves.cpp) uses 196 color layouts and 36,012,534 orientations. The Lean proof allows some redundant cases after relabeling. Both methods cover every layout they need. In Lean the [soundness proof](../../lean/Conjectures/MajorityTournament/RepairSound.lean) handles outside blockers and the [layout proof](../../lean/Conjectures/MajorityTournament/RepairLayout.lean) shows that every coloring needing repair is represented.

## Reproduction

The contributor check with Lean 4.35.0 covered 69 project modules. The audit found 3,020 declarations including 2,423 theorems. All eight requested endpoints use only the three standard axioms below.

Use the [pinned toolchain](../../lean/lean-toolchain) and [manifest](../../lean/lake-manifest.json). With Elan and Python 3.12 installed, run from the repository root.

```sh
(cd lean && lake exe cache get)
python3 scripts/verify_lean_target.py \
  --root Conjectures.MajorityTournament \
  --require MajorityTournament.majority_three_coloring \
  --require MajorityTournament.majority_three_colorable \
  --require MajorityTournament.start \
  --require MajorityTournament.reduced_start \
  --require MajorityTournament.repair_within_four \
  --require MajorityTournament.repair \
  --require MajorityTournament.reduction \
  --require MajorityTournament.pair_reduction \
  --out /tmp/majority-tournament-check
```

[The verifier](../../scripts/verify_lean_target.py) recompiles the complete local import closure with warnings as errors, [audits every owned declaration](../../scripts/audit_lean_all_owned.py), then [replays the compiled objects](../../scripts/replay_lean.py) with the pinned `leanchecker`. Its `receipt.json` records the input hashes and commands. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The finite computations use kernel reduction. No external solver, Python result or C++ result is assumed by the Lean proof.

To identify the exact source set on a checkout with LF line endings, the following command gives SHA-256 digest `6865d577cb34fa02688ddd60e8510932942434cf6f11b5ea6f39365b159c792c`.

```sh
git ls-files -- 'lean/Conjectures/MajorityTournament.lean' 'lean/Conjectures/MajorityTournament/*.lean' | xargs sha256sum | sha256sum
```
