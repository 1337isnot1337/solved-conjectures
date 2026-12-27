# Four-agent EFX when three agents have a middle preference

This is a partial result for https://github.com/1337isnot1337/solved-conjectures/issues/2451 . The inventory is arbitrary. The argument uses Yaqiao Li's offer theorem and the structure of incomplete three-agent assignments from https://arxiv.org/html/2612.36871v1 .

**Theorem.** Consider a finite set of indivisible goods, three agents with nonnegative additive valuations and a fourth with any monotone valuation. Suppose one of the first three, called M, respects the other two agents' unanimous weak comparisons. In symbols, for all bundles $X,Y$,

```math
v_1(X)\ge v_1(Y),\quad v_2(X)\ge v_2(Y)
\quad\Longrightarrow\quad v_M(X)\ge v_M(Y).
```

Then a complete EFX allocation exists. Here EFX requires each agent to prefer her bundle weakly to any other agent's bundle with any one good deleted, including a good worth zero to her.

In particular it suffices that the three additive rows have rank at most two. If one row is zero, choose it for M. Otherwise normalize the rows to sum one. Their span has dimension at most two and its intersection with the sum-one hyperplane is at most a line. A row between the other two is a convex combination of them, which gives the hypothesis. This includes four additive agents of rank two, the four-agent case of the existence part of Open Question 1(a) at https://arxiv.org/pdf/2601.03438#page=26 .

## Offers and the three comparisons

For an empty inventory give everyone the empty bundle. Otherwise first assume the additive agents give distinct values to distinct subsets. They are called the offerers. The fourth agent is the chooser. A set $S$ is an offer if the three offerers can take disjoint bundles outside it, possibly leaving spares, such that they are mutually EFX and none violates EFX toward $S$. This assignment of three bundles is a witness.

Fix an inclusion-maximal favorite offer for the chooser. Such a choice exists by finiteness, monotonicity and feasibility of the empty offer. By Section 2 and Theorem 4 of Li's paper, a complete witness suffices. Indeed, Li shows that one can then choose a complete witness in which every deletion from each of the three bundles is itself an offer. The chooser weakly prefers $S$ to all those deletions.

Suppose instead that no complete witness exists. Choose a witness maximizing the sum of the three utilities. This gives a Pareto-maximal partial EFX allocation on the goods outside $S$. An EFX improvement there would maintain the three EFX inequalities toward $S$.

We record exactly the consequences of Li's Lemma 4 and its proof in Appendix A.2–A.3, especially (16)–(17), used below. They concern a Pareto-maximal incomplete EFX allocation of three additive agents with distinct subset sums. Write the offerers as $e,n,t$, also using their letters for their valuations. There is a spare good $g$. The only envy edge is $`e\to t`$. Their bundles are respectively $`E=U\sqcup L`$, $`N=V\sqcup H`$ and $T$. Write $`K=U\sqcup\{g\}`$. Only $n$ prefers $K$ to her own holding. Moreover

```math
e(H)>e(L)>e(g),\qquad n(H)>n(g)>n(L),\qquad
t(g)>\max\{t(H),t(L)\}.
```

The last inequality for $L$ follows in the paragraph after Li's (17). These are structural consequences of three-agent Pareto maximality, independent of Li's bound on the number of goods in the four-agent case.

Each of the three agents now opposes a strict majority in a comparison of disjoint sets.

| Comparison | Agent on one side | Agents on the other side |
| --- | --- | --- |
| $L$ against $`\{g\}`$ | $e$ prefers $L$ | $n,t$ prefer $`\{g\}`$ |
| $H$ against $`\{g\}`$ | $t$ prefers $`\{g\}`$ | $e,n$ prefer $H$ |
| $K$ against $T$ | $n$ prefers $K$ | $e,t$ prefer $T$ |

The third row uses $`n(K)>n(N)>n(T)`$, $`e(T)>e(E)\ge e(K)`$ and $`t(T)>t(K)`$. No agent can serve as M. This proves the theorem in the case of distinct subset values.

## Ties

Choose positive additive weights $w$ distinguishing all subsets, for instance consecutive powers of two. For sufficiently small positive $`\varepsilon`$, replace the three rows by

```math
v'_1=v_1+\varepsilon^2 w,\qquad
v'_2=v_2+\varepsilon^2 w,\qquad
v'_M=v_M+\varepsilon(v_1+v_2)+\varepsilon^2w .
```

The signs of the differences are determined by the first nonzero coefficients, simultaneously for all pairs by finiteness. If the first two perturbed rows agree strictly, their original comparisons are weakly in that direction. So is M's. In case of a tie for M the linear perturbation breaks it in the same direction if at least one original comparison was strict. If both were ties, $w$ decides all three. This proves the hypothesis for the perturbed profile. Every original strict comparison is preserved, so any EFX allocation for this profile is EFX for the original one. The chooser is unchanged.

## A second sufficient condition

The first two rows of the table show something different. For any spare $g$, the three lists of subsets preferred to $`\{g\}`$ must be pairwise distinct. In fact the two disjoint sets $L,H$ already distinguish the three lists.

Consequently it also suffices that for each good some pair of the three offerers agree on **all** comparisons of that singleton against bundles, including ties. The agreeing pair may vary with the good. To handle ties here, add the same small positive multiple of $w$ to all three rows. This preserves the agreement and all strict comparisons. The proof applies without the middle-preference hypothesis.

These deductions use Li's theorem as an input. The rank-two corollary also follows by applying the three-type rank-two Pareto completion theorem of Wu and Peng, https://doi.org/10.5281/zenodo.24991541 , to the witness outside the chooser's bundle, then invoking Li's Theorem 4. The deductions give neither Pareto optimality nor unrestricted four-agent existence.

OpenAI Codex developed these deductions for Cinna Davis's project.
