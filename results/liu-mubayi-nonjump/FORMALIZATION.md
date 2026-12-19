# Lean formalization of the non-jump below one third

The target is the theorem in [CHAIN.md](CHAIN.md): some number strictly between $0.33025$ and $0.331$ is a non-jump for simple 3-uniform hypergraphs. The final statement is `LiuMubayiNonjump.liu_mubayi_nonjump_below_one_third`. The consequence `LiuMubayiNonjump.liu_mubayi_conjecture_lower_false` says that the lower assertion of [Liu and Mubayi, Conjecture 1.2](https://arxiv.org/pdf/2605.13567v1#page=3) fails. That assertion says every density below $4/9$ is a jump for 3-graphs.

**Lean excerpt**

```lean
theorem liu_mubayi_nonjump_below_one_third :
    ∃ α : ℝ, 0.33025 < α ∧ α < 0.331 ∧ ¬ IsJump 3 α

theorem liu_mubayi_conjecture_lower_false :
    ¬ ∀ α : ℝ, 0 ≤ α → α < 4/9 → IsJump 3 α
```

## Definitions

`UniformHypergraph r n` is a set of $r$-element subsets of `Fin n`. `IsJump r α` is the jump notion of Erdős and Frankl–Rödl, stated with edge counts. It says there is $c>0$ with the following property. For every $\varepsilon>0$ and every $m\ge r$ there is an $n_0$ such that every $r$-graph on $n\ge n_0$ vertices with at least $(\alpha+\varepsilon)\binom nr$ edges has an $m$-vertex set spanning at least $(\alpha+c)\binom mr$ edges. A non-jump is a number that is not a jump.

## What is proved

The proof has no hypotheses. The Frankl–Rödl blow-up criterion is proved as `not_jump_of_seq`. It needs, for every $\delta>0$, a finite 3-graph whose Lagrangian is bounded by $\beta/6$ with $\beta\lt\alpha+\delta$ and exceeds $\alpha/6$ at some weighting. The proof blows up the graph by class sizes $\lfloor Nw_v\rfloor$ on exactly $N$ vertices. Edges inside a vertex set are counted exactly by the edge polynomial at the class sizes (`blow_count`), and homogeneity bounds the count on $m$-sets.

The chain is built explicitly. It starts from the 27-vertex graph $B$, with $\lambda(B)=91/2187$, and its two-clone graph $T_0$. The step $T_j\to T_{j+1}$ adds $x$ and $y$, and the top $G_n$ adds $X$, $Y$ and $Z$. The following results are proved:

* the upper envelope `T_upper`, through $A$, and the strict bound `T_strict`, through $H$;
* the maximizer facts of Section 4 (`prop_step`) and the replacement induction (`repl_all`);
* the parametrization of the top (`top_bound`);
* the bounds $M_n\ge L'$ (`Mn_lower`), with the explicit test weighting, and $M_n\lt U=331/6000$ (`Mn_upper`);
* strict decrease (`Mn_strict`), which gives $L'\le\mu\lt M_n$ for $\mu=\inf_n M_n$.

Here $L'=27523557628697/500000000000000$, so $6L'\gt0.33025$, and $6U=0.331$.

The finite polynomial inequalities are proved in [the certificate module](../../lean/Conjectures/LiuMubayiNonjump/Certificate.lean). They are checked by a verified Bernstein subdivision checker whose soundness (`certify_sound`) is proved in Lean. The checker runs on exact natural-number data with kernel `decide +kernel`, split into subtrees to stay within the kernel's memory limit. The proof uses no `native_decide`.

## Checks

The axiom audit in `scripts/verify_lean.sh` reports only `propext`, `Classical.choice` and `Quot.sound` for both final theorems. Both files compile with `lake env lean -DwarningAsError=true`. The certificate module takes about two minutes, and the main file takes under a minute.

## Scope

The module covers the complete chain theorem of [CHAIN.md](CHAIN.md). Two parts of the result folder are not formalized here: the interval results in [PROOF.md](PROOF.md), namely the nondegenerate interval in $(0.4,0.405)$ and the left neighborhood of $4/9$, and the cut construction in [CUTS.md](CUTS.md).


[Lean source](../../lean/Conjectures/LiuMubayiNonjump.lean) · [Certificate module](../../lean/Conjectures/LiuMubayiNonjump/Certificate.lean)
