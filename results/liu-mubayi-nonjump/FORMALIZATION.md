# Non-jumps below 4/9 in Lean

The [combined theorem](../../lean/Conjectures/MubayiResult.lean) is `LiuMubayiNonjump.nonjump_intervals`. It has no hypotheses. Each of its four conclusions disproves the lower assertion of [Liu and Mubayi, Conjecture 1.2](https://arxiv.org/pdf/2605.13567v1#page=3), which says every density below $4/9$ is a jump for simple 3-uniform hypergraphs.

**Lean excerpt**

```lean
theorem nonjump_intervals :
    (∃ x : ℝ, 0.33025 < x ∧ x < 0.331 ∧ ¬ IsJump 3 x) ∧
    (∃ a b : ℝ, 2/5 < a ∧ a < b ∧ b < 81/200 ∧
      ∀ x ∈ Set.Icc a b, ¬ IsJump 3 x) ∧
    (∃ a b : ℝ, 5/12 < a ∧ a < b ∧ b < 3/7 ∧
      ∀ x ∈ Set.Icc a b, ¬ IsJump 3 x) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Set.Ico (4/9-ε) (4/9), ¬ IsJump 3 x
```

The first conclusion is the [chain theorem](CHAIN.md), `LiuMubayiNonjump.liu_mubayi_nonjump_below_one_third`. The same module gives the disproof directly as `LiuMubayiNonjump.liu_mubayi_conjecture_lower_false`.

## Definitions

`UniformHypergraph r n` is a set of $r$-element subsets of `Fin n`. `IsJump r α` is the jump notion of Erdős and Frankl–Rödl, stated with edge counts. It says there is $c>0$ with the following property. For every $\varepsilon>0$ and every $m\ge r$ there is an $n_0$ such that every $r$-graph on $n\ge n_0$ vertices with at least $(\alpha+\varepsilon)\binom nr$ edges has an $m$-vertex set spanning at least $(\alpha+c)\binom mr$ edges. A non-jump is a number that is not a jump.

## The blow-up criterion and the chain

The [chain module](../../lean/Conjectures/LiuMubayiNonjump.lean) proves the Frankl–Rödl blow-up criterion as `not_jump_of_seq`. It needs, for every $\delta>0$, a finite 3-graph whose Lagrangian is bounded by $\beta/6$ with $\beta\lt\alpha+\delta$ and exceeds $\alpha/6$ at some weighting. The proof blows up the graph by class sizes $\lfloor Nw_v\rfloor$ on exactly $N$ vertices. Edges inside a vertex set are counted exactly by the edge polynomial at the class sizes (`blow_count`), and homogeneity bounds the count on $m$-sets.

The chain is built explicitly. It starts from the 27-vertex graph $B$, with $\lambda(B)=91/2187$, and its two-clone graph $T_0$. The step $T_j\to T_{j+1}$ adds $x$ and $y$, and the top $G_n$ adds $X$, $Y$ and $Z$. The proof establishes the following bounds and identities.

* The upper envelope `T_upper`, through $A$, and the strict bound `T_strict`, through $H$.
* The maximizer facts of Section 4 (`prop_step`) and the replacement induction (`repl_all`).
* The parametrization of the top (`top_bound`).
* The bounds $M_n\ge L'$ (`Mn_lower`), with the explicit test weighting, and $M_n\lt U=331/6000$ (`Mn_upper`).
* Strict decrease (`Mn_strict`), which gives $L'\le\mu\lt M_n$ for $\mu=\inf_n M_n$.

Here $L'=27523557628697/500000000000000$, so $6L'\gt0.33025$, and $6U=0.331$.

The finite polynomial inequalities are proved in [the certificate module](../../lean/Conjectures/LiuMubayiNonjump/Certificate.lean). They are checked by a Bernstein subdivision checker with a Lean proof of soundness (`certify_sound`). The checker runs on exact natural-number data with kernel `decide +kernel`, split into subtrees to stay within the kernel's memory limit. The proof uses no `native_decide`.

## Finite witnesses for the intervals

The [written interval proof](PROOF.md) uses countable trees. The Lean proof works with finite graphs throughout. For a proposed density $6x$, it suffices to find, for every $\varepsilon>0$, a finite 3-graph with maximum edge polynomial $y$ satisfying $x<y\le x+\varepsilon$. The [crossing argument](../../lean/Conjectures/MubayiCrossing.lean) finds such a graph along a finite sequence whose maxima start at or below $x$ and end above $x$. If every upward step is at most $\varepsilon$, the first maximum above $x$ works.

[Finite tree replacements](../../lean/Conjectures/MubayiFlex.lean) give arbitrarily small upward steps while keeping a positive total gain. Attaching a tree to [eight or sixteen singletons](../../lean/Conjectures/MubayiIntervals.lean) yields the two closed subintervals. The [interval module](../../lean/Conjectures/MubayiInterval.lean) also proves `Canopy.infinitely_many`, the conclusion of the [cut argument](CUTS.md), by using the second subinterval. The separate construction by cuts remains a written proof.

For the [left neighborhood](../../lean/Conjectures/MubayiLeft.lean), the proof varies the number of parts in a cone. The resulting intervals reach every density in $[4/9-\varepsilon,4/9)$ for some $\varepsilon>0$. This statement excludes $4/9$ itself.

## Verification record

The [verification record](https://github.com/1337isnot1337/solved-conjectures/issues/1546#issuecomment-7880160589) reports strict Lean compilation of the combined theorem. Its proof uses [79 new modules](https://github.com/1337isnot1337/solved-conjectures/commit/b943ce0560df759928c671967d1432eeb02b61d1) and the two existing chain modules. The earlier axiom audit of the chain theorem and its disproof corollary reported only `propext`, `Classical.choice` and `Quot.sound`.
