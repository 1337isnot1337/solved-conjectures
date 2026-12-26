# Other Lean sources

The [mission archive](README.md) records the Prove2Me submissions and proofs written directly against the mission definitions. This page describes separate Lean developments. Each comparison concerns the named statement. The catalogue counts a proof only for the claim it establishes. The [shared Lean package](https://github.com/1337isnot1337/solved-conjectures/tree/main/lean) has its own build.

## Open Math Agents

The dates below refer to the [upstream submissions](https://github.com/lefttosolve2/open-math-agents). The proof and statement links open the adapted local files. Each file header links to its pinned original. OpenAI Codex and Cinna Davis preserved the proof bodies, replaced each unproved statement with its underlying proposition and referred to that proposition directly in the proof. The [Apache 2.0 license](open-math-agents/LICENSE), [notice](open-math-agents/NOTICE) and embedded MIT notices apply.

On 26 December 2026 we compiled the seven statements and seven proofs with Lean 4.33.1 and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Each final theorem used only `propext`, `Classical.choice` and `Quot.sound`. All seven proof modules passed separate stock kernel replays. These adaptations reuse the upstream arguments.

### Bevan’s two-coin asymptotic

[Proof by Mapika](https://github.com/lefttosolve2/open-math-agents/pull/96244), 29 November 2026. Statement by Sudharsan Rajendiran. Mapika proved the asymptotic for the minimum total denomination when one can use a coin twice. The error estimate in the written argument lies outside this statement. [NHLOCAL](https://github.com/NHLOCAL) contributed the earlier catalogue proof and formalization.

[Catalogue result](../../results/bevan-two-coin-asymptotic/) · [Statement](open-math-agents/OMAStatements/S_oeis_a165885.lean) · [Lean proof](open-math-agents/OMAProofs/P_oeis_a165885.lean) · [Original proof](https://github.com/lefttosolve2/open-math-agents/blob/9cacdd2f44e8451e61efdab6886a648d56988557/proofs/oeis-a165885.lean)

### Bogo–Li reciprocity

[Proof by Marcus Buffett](https://github.com/lefttosolve2/open-math-agents/pull/96322), 29 November 2026. Statement by Marcus Buffett. For primes other than 2 and 17, Marcus Buffett proved reflection symmetry at the specified degree of the two normalized coefficient polynomials. The interpretation as reduced partial Hasse polynomials needs a separate argument.

[Catalogue result](../../results/bogo-li-pi17-partial-hasse/) · [Statement](open-math-agents/OMAStatements/S_arxiv_2601_16944.lean) · [Lean proof](open-math-agents/OMAProofs/P_arxiv_2601_16944.lean) · [Original proof](https://github.com/lefttosolve2/open-math-agents/blob/346b15b3f0cb0dd1de90389419aef8dc93dce15b/proofs/arxiv-2601.16944.lean)

### Burstein’s three pattern classes

[Proof by @deetilya with Codex GPT-6.2-sol](https://github.com/lefttosolve2/open-math-agents/pull/230438), 9 December 2026. Statement by Sudharsan Rajendiran. For every rational power series satisfying the stated equation, its coefficients enumerate all three classes. [Evan Smith](https://github.com/evnsnclr/open-math-agents/blob/fcb0c9d3daa8618eefefaddc76fbc34bfb2fc8fb/proofs/oeis-a218225.lean) added the middle class to [Carlos Roberto Martim Junior’s formalization](https://github.com/1337isnot1337/solved-conjectures/pull/749). @deetilya adapted that proof.

[Catalogue result](../../results/burstein-a218225-enumeration/) · [Statement](open-math-agents/OMAStatements/S_oeis_a218225.lean) · [Lean proof](open-math-agents/OMAProofs/P_oeis_a218225.lean) · [Original proof](https://github.com/lefttosolve2/open-math-agents/blob/9cacdd2f44e8451e61efdab6886a648d56988557/proofs/oeis-a218225.lean)

### Lassalle refinement

[Proof by Peter Master (@pmaster) with Antigravity and Gemini 4 Carbon](https://github.com/lefttosolve2/open-math-agents/pull/143556), 30 November 2026. Statement by @pyaf. Peter Master completed the formalization using the Bernstein bounds and finite rows from Cinna Davis’s argument. The proof replaces the Bessel step and relates the coefficients to permutation counts. The final theorem states weak log-concavity. Its proof also establishes strict interior inequalities.

[Catalogue result](../../results/defant-engen-miller-lassalle/) · [Statement](open-math-agents/OMAStatements/S_arxiv_1809_01340.lean) · [Lean proof](open-math-agents/OMAProofs/P_arxiv_1809_01340.lean) · [Original proof](https://github.com/lefttosolve2/open-math-agents/blob/478eaed788e763b68b7b458400aeed5a8ade59d1/proofs/arxiv-1809.01340.lean)

### Mallik–Diwan–Kothari

[Proof by Genbox with Codex GPT-6.2](https://github.com/lefttosolve2/open-math-agents/pull/6168), 27 November 2026. Statement by Genbox. Genbox formalized the 16-vertex counterexample with extendability three. Ten vertices have degree four, while the proposed inequality requires at least 52/5. The shared proof covers the family.

[Catalogue result](../../results/mallik-diwan-kothari-degree-count/) · [Statement](open-math-agents/OMAStatements/S_arxiv_2404_06445.lean) · [Lean proof](open-math-agents/OMAProofs/P_arxiv_2404_06445.lean) · [Original proof](https://github.com/lefttosolve2/open-math-agents/blob/8be84599ad8c8ed3e78e4bb2142cf3161b722aff/proofs/arxiv-2404.06445.lean)

### Badalov’s first-index question

[Proof by @unbowedgod](https://github.com/lefttosolve2/open-math-agents/pull/130307), 30 November 2026. Statement by @AkiRA-COM-FP. The disproof uses the rank-five witness at 17 and adapts the [matroid construction and flag counts](../../results/caiolo-ferroni-hoster/FIRST-INDEX.md) from this collection. The coalescence construction is due to Bérczi, Coron, Eur and Li. The asymptotic and all-prime-power statements have a wider scope.

[Catalogue result](../../results/caiolo-ferroni-hoster/) · [Statement](open-math-agents/OMAStatements/S_arxiv_2609_13417.lean) · [Lean proof](open-math-agents/OMAProofs/P_arxiv_2609_13417.lean) · [Original proof](https://github.com/lefttosolve2/open-math-agents/blob/d8f429c8914ceb7073e941ab6688fb1620932456/proofs/arxiv-2609.13417.lean)

### Zhu’s palette reversal

[Proof by Alex Sieke with Codex GPT-6.3 Astra](https://github.com/lefttosolve2/open-math-agents/pull/324744), 19 December 2026. Statement by @SubhanAfz. Alex Sieke adapted the [original construction and strategies](https://github.com/1337isnot1337/solved-conjectures/tree/d1f6b6026bf600cc730547dfcf244f7b195c28ce/lean/Conjectures/ZhuColoringGame) and matched them to the statement’s game predicate. The reversal from six to seven colors refutes one-step monotonicity. The shared theorem treats every larger pair starting at six or above.

[Catalogue result](../../results/zhu-coloring-game/) · [Statement](open-math-agents/OMAStatements/S_wp_vertex_coloring_game.lean) · [Lean proof](open-math-agents/OMAProofs/P_wp_vertex_coloring_game.lean) · [Original proof](https://github.com/lefttosolve2/open-math-agents/blob/9cacdd2f44e8451e61efdab6886a648d56988557/proofs/wp-vertex-coloring-game.lean)

### Checking a proof

Use one module at a time. Several solutions use the same declaration name. In the [Open Math Agents directory](open-math-agents/) run the following commands for Bevan’s result. Substitute another proof module for a different result.

```sh
lake exe cache get
lake build OMAProofs.P_oeis_a165885
lake env leanchecker OMAProofs.P_oeis_a165885
```
