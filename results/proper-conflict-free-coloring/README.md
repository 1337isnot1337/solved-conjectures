# Sharp bounds for proper h-conflict-free coloring

We prove Conjectures 7 and 11 of Chuet, Dai, Ouyang and Pirot and the list extension proposed by Cranston. For a positive integer $`h`$, a proper $`h`$-conflict-free coloring assigns distinct colors to adjacent vertices and gives every vertex $`v`$ at least $`\min\{h,d(v)\}`$ colors appearing exactly once among its neighbors.

For finite simple graphs of maximum degree $`\Delta`$, we prove both of the following with absolute constants $`b,\gamma,C>0`$ and $`\Delta`$ sufficiently large.

* **Arbitrary degrees.** If $`1\le h\le b\Delta`$, then $`h\Delta+1`$ colors suffice. In particular this holds for every fixed $`h`$. The examples of Dai, Ouyang and Pirot cited in [Proposition 6 of the source](https://arxiv.org/pdf/2505.04543v2#page=3) require that many colors for infinitely many maximum degrees for each fixed $`h`$.
* **Large neighborhoods.** There is a proper coloring with at most $`\Delta+1`$ colors in which every vertex of degree at least $`C\log\Delta`$ sees at least $`\gamma d(v)`$ singleton colors. Thus when the minimum degree is at least $`C\log\Delta`$, one coloring works for every $`h`$ up to $`\gamma`$ times the minimum degree.

Both statements also hold when each vertex receives its own arbitrary list of the indicated size and must use a color from that list. The [list theorem](LIST.md) includes [Cranston's question after Conjecture 47](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds25/pdf/#page=33).

The first result with $`h=1`$ settles the sufficiently large degree range of [Caro, Petruševski and Škrekovski's Conjecture 6.4](https://arxiv.org/abs/2203.01088). The general assertion starting at maximum degree three remains open here.

[Four colors on a random quartic graph](random/README.md) determines the typical optimum and limiting count law at degree four. The five-color question for all graphs of maximum degree four remains open.

## Proof

1. [The partial coloring lemma](PROOF.md) supplies many singleton colors in arbitrary large test sets. The first colors come from local minima of random priorities. A second palette fills most remaining places. Erasing a maximal disjoint collection of witnesses to two color collisions preserves enough singletons.
2. [The two deductions](APPLICATIONS.md) apply the lemma directly for large neighborhoods and use an auxiliary graph for the unrestricted bound. The latter application forces cliques for short neighborhoods and budgets at most $`h`$ forbidden colors for each intermediate constraint during completion.
3. [The list proof](LIST.md) replaces the common palettes by a [random greedy process](PROCESS.md) and [comparison with random injections](BLOCKS.md). It reuses the erasure estimate and the two greedy completions. See the [list audit](LIST-AUDIT.md), [list diagnostics](check_lists.py) and [Issue 1832](https://github.com/1337isnot1337/solved-conjectures/issues/1832).

[Original questions, v2, p. 3](https://arxiv.org/pdf/2505.04543v2#page=3) · [Journal article](https://doi.org/10.1002/rsa.70054) · [Source comparison and audit](AUDIT.md) · [Finite checks](check.py) · [Issue 1823](https://github.com/1337isnot1337/solved-conjectures/issues/1823)

## Lean verification

[`PCF.sharp_lists`](../../lean/Conjectures/PCFResult.lean) proves both bounds for arbitrary lists and for ordinary colors. The Lean proof takes equal lists to obtain the ordinary bounds. The same module states the two conjectures as `PCF.conjecture7` and `PCF.conjecture11`. The [Lean 4.35.0 check record](https://github.com/1337isnot1337/solved-conjectures/issues/1832#issuecomment-7880471302) covers these coloring bounds. The [random quartic graph result](random/README.md) has a separate written proof.
