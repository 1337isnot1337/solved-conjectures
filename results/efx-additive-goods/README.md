# Pareto-preserving EFX completion for additive goods

**Lean status:** partial. [`EFXAdditiveGoods.lean`](../../lean/Conjectures/EFXAdditiveGoods.lean) proves the main completion theorem in its normalized line form, its strong form and corollaries, the ordered-preference theorem and the main layered results, using only the standard axioms. The reduction from rank two to the line form and some layered criteria are not formalized. See the [formalization scope](FORMALIZATION.md).

Written partial theorem with an author audit and an [internal review](https://github.com/1337isnot1337/solved-conjectures/pull/2477#issuecomment-7718572286) by a second Codex worker.

The [ordered-preference extension](ORDER.md) covers some full-rank matrices. [Successive groups of goods](LAYERS.md) give further existence results, including two ranges for three types of goods. The [source and scope audit](SOURCES.md) records the literature screen and checks.

[ProofAtlas 352](https://www.proofatlas.ai/open-problems/#problem-existence-of-efx-allocations-for-additive-indivisible-goods) asks for a complete EFX allocation for arbitrary nonnegative additive valuations. [Issue 2451](https://github.com/1337isnot1337/solved-conjectures/issues/2451) tracks the full problem. This note proves a **partial result** for the rank-two question of [Davidiuk, Dementiev, Ignatiev and Sagunov, Open Question 1(a)](https://arxiv.org/pdf/2601.03438#page=26). It uses the path and exchange arguments of [Wu and Peng, Sections 2–4](https://doi.org/10.5281/zenodo.24991541).

## Complete allocations for four agents

**Theorem.** Four agents with nonnegative additive valuations admit a complete EFX allocation whenever there are at most three types of goods. Goods of a type have the same value to each of the four agents. Their multiplicities are arbitrary, and the comparison tests deletions of zero-valued goods too.

The [reduction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/efx-additive-goods/THREE-TYPES.md) uses Yaqiao Li's [offer theorem and structural lemmas](https://arxiv.org/html/2612.36871v1). It forces a counterexample, after putting aside equal shares, to have exactly three copies of a common top type. The [rounding proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/efx-additive-goods/ROUNDING.md) splits the two copies held by the envied agent and allocates the lower types so that two agents improve and the third loses nothing. This contradicts the choice of the partial allocation.

A [separate result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/efx-additive-goods/OFFERS.md) allows any number of goods types and a monotone fourth agent when one of the three additive agents respects all unanimous weak comparisons of the other two. A second condition suffices on its own. For each good, some pair of the three additive agents must agree on every comparison of that good with a bundle, including ties. The pair may vary with the good.

These written results concern existence. They give no Pareto optimality guarantee. The [source audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/efx-additive-goods/FOUR-AUDIT.md) compares earlier bounds and the [review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/efx-additive-goods/FOUR-REVIEW.md) records the independent checks. The [integer checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/efx-additive-goods/check_rounding.py) tests the rounding step on 10,000 examples. The new results have no Lean proof here. OpenAI Codex developed them for Cinna Davis's project.

**Four new goods.** [Yunpeng Li](https://hexagonmath.org/pdf/2612.11073v1#page=1) allows arbitrary nonnegative additive valuations if at most four goods remain unallocated and each agent values each such good at most as much as every allocated good. An EFX allocation of the old goods then extends to a complete EFX allocation with no loss of utility. Each old bundle stays intact but can change hands. Our completion theorem places conditions on the valuation rows and allows any number of unallocated goods.

## The result

Consider finitely many indivisible goods and a positive finite number of agents. Allow empty bundles. Scale each nonzero valuation row by a positive constant so the rows have the form

```math
v_t=(1-t)a+tb,\qquad 0\le t\le 1,
```

where $a,b$ are nonnegative additive valuations. This is possible in rank at most two. Normalize nonzero rows to sum to one. Their affine span has dimension at most one, so take the two outermost normalized rows as endpoints. In rank one use the same endpoint twice.

Write $U_i=v_i(X_i)$ for the utility of agent $i$ with parameter $t_i$, using $v_i$ as shorthand for the valuation at that parameter. A partial allocation has disjoint bundles $X_i$ and may leave some goods unused. It is EFX if

```math
U_i\ge v_i(X_j\setminus\{h\})
\quad\text{for all }i,j\text{ and every }h\in X_j.
```

This tests even goods worth zero to the observer.

**Theorem.** Fix a good $g$. Consider two disjoint nonempty sets $D,F$ of other goods. Suppose the affine difference $v_t(D)-v_t(g)$ crosses from nonnegative to negative at $p$, and $v_t(F)-v_t(g)$ crosses from negative to nonnegative at $q$. Precisely, the first difference is strictly decreasing with root $p$ and the second strictly increasing with root $q$, both roots in the closed unit interval. Say the pair obstructs $g$ if $p\lt q$.

If no good has such an obstruction, **every partial EFX allocation has a complete EFX allocation weakly improving every agent's utility**. In fact, for arbitrary data on the line, any partial EFX allocation can be improved weakly to one where every missing good has an obstruction. For each such good the two sets can be taken from the same two extreme source bundles defined below.

There is no limit on the number of different agent valuations, item values or goods. Completion allows reassignment of old goods. It makes no Pareto optimality claim.

**Preserving utility and Pareto optimality.** [Mahabadi, Ramakrishnan and Tarnawski, Theorem 1](https://arxiv.org/pdf/2610.29201v3#page=2) give four agents and eight goods with strictly positive valuations for which every complete EFX allocation admits a Pareto improvement. A completion theorem can preserve the starting utilities without selecting a Pareto optimum.

Two immediate cases illustrate the scope.

* **Lower convex boundary.** Suppose each good $g$ minimizes $v_t$ among all individual goods for some parameter $t$, which may depend on the good and need not be an agent. If $p\lt q$, at every parameter at least one of $D,F$ is strictly cheaper than $g$. At a minimizing parameter this is impossible by nonnegativity and nonemptiness. Geometrically, each point $(a(g),b(g))$ has a supporting line from below with nonnegative normal. This allows arbitrarily many column directions. For example, take any distinct positive numbers $x$ and goods with coordinates $(x,1/x)$. The functional with weights $(1,x^2)$ is minimized at that good by the arithmetic–geometric mean inequality.
* **Two rays.** Suppose the nonzero columns of the valuation matrix are positive multiples of either of two nonnegative vectors. Each good can have its own multiplier. This property persists under positive row scaling and restriction to the two endpoint rows. For any nonzero column $g$, all other columns lie weakly on the same side of the line through the origin and $g$. Hence so do all bundle sums. Opposite crossings would give determinants of opposite signs against $g$, since the first difference has endpoint signs $({\ge}0,\lt 0)$ and the second has signs $(\lt 0,{\ge}0)$. If a coordinate of $g$ vanishes one of these patterns is already impossible. Zero columns cannot be obstructed either.

## Proof

Freeze the bundles of zero-row agents. Those agents never envy anyone. Improving all remaining utilities maintains EFX towards the frozen bundles. If every row vanishes, distribute the remaining goods arbitrarily.

Draw a directed edge from $i$ to $j$ if $i$ strictly prefers $X_j$ to $X_i$. A source is a vertex with no incoming edge. Every agent values a source bundle at most at her own utility. On a directed cycle one can give each agent her successor's bundle. All participants strictly gain and the comparison bundles are unchanged as a collection.

Call a set envied if some agent values it strictly above her old utility. An inclusion-minimal envied set has all its one-good deletions bounded by all old utilities. Call its strict enviers champions. Given vertex-disjoint directed paths from sources, we may give each internal vertex and each nonterminal start its successor's bundle and give each terminal a minimal envied set it champions. The sets must be pairwise disjoint and drawn only from the freed source bundles and unused goods. Length-zero paths are allowed. Every path vertex strictly gains. EFX holds because all old and new comparison bundles pass the deletion tests at the old utilities. These are the path shifts of Wu and Peng, Lemma 1.

Among partial EFX allocations weakly improving the initial one, maximize the sum of utilities and then the number of allocated goods. This is a finite choice. The resulting graph is acyclic. Fix any unallocated $g$. For each source $s$, the enlarged bundle formed by adding $g$ must be envied, since otherwise one could assign it to $s$. Choose an inclusion-minimal envied subset of that bundle. It contains $g$, since $X_s$ is unenvied. Write

```math
Z_s=K_s\sqcup\{g\},\qquad X_s=K_s\sqcup D_s.
```

No champion of $Z_s$ is reachable from $s$, by the path shift. Thus $s$ does not champion it. Every champion $c$ satisfies

```math
v_s(D_s)\ge v_s(g),\qquad v_c(D_s)\lt v_c(g).
```

The second inequality uses $v_c(Z_s)>U_c\ge v_c(X_s)$ and cancellation of $K_s$. In particular $t_c$ cannot equal $t_s$.

Choose a leftmost source $L$ and a rightmost source $R$. Every vertex strictly left of $L$ is reachable from $L$ by a path staying at or left of $L$. Indeed, start with a path from some source to this vertex and consider the last edge entering the strict left region. At its tail the head bundle beats $X_L$ strictly, and at its head it beats $X_L$ weakly. Interpolation gives a strict comparison at $L$, so replace the path up to that head by one edge from $L$. The reflected assertion holds at $R$. This is Wu and Peng's source shortcut, Lemma 3.

It follows that every champion $x$ of $Z_L$ lies strictly right of $L$, and every champion $y$ of $Z_R$ lies strictly left of $R$. There must be two distinct source parameters, since otherwise a champion of the chosen single extreme source could lie on neither side. The two differences for $D_L,D_R$ therefore have the required slopes and roots, with

```math
t_L\le p\lt t_x,\qquad t_y\lt q\le t_R.
```

Both discarded sets are nonempty. Otherwise the corresponding $Z_s$ is the whole enlarged bundle, whose minimality permits giving it to $s$ even if the source is indifferent. This would increase the number of allocated goods without a loss.

### Why the roots must be strictly separated

Suppose instead $p\ge q$. Then $t_y\lt q\le p\lt t_x$. At $x$ the right discard is worth at least $g$, so $x$ cannot champion $Z_R$. Similarly $y$ cannot champion $Z_L$. Cancelling the common good gives

```math
H(t)=v_t(K_R)-v_t(K_L),\qquad H(t_y)>0>H(t_x).
```

We now use the two outer paths from Wu and Peng's Lemma 7. Here are the details to account for every other source and all endpoint ties.

The pool consisting of $K_R$ and $D_L$ is envied. If $H(t_L)>0$, it improves on $X_L$ at $L$. Otherwise $H$ is strictly decreasing and $t_y\lt t_L$. Then $y$ values $D_L$ at least as much as $g$, and already champions $Z_R$.

Take a minimal envied subset $E_L$ of this pool. If $L$ champions it, use the length-zero path. Otherwise the affine function

```math
d(t)=v_t(E_L)-v_t(X_L)
```

is nonpositive at $t_L$ and bounded above everywhere by $H$. It is strictly negative at $t_x$ and beyond, and nonpositive between $t_L$ and $t_x$ by interpolation. Because $X_L$ is a source bundle, every champion of $E_L$ lies strictly left of $L$. The shortcut supplies a path confined to that side, including its start.

Exchanging left and right gives a minimal envied subset $E_R$ from $K_L$ and $D_R$, with a path on or right of $R$. The paths are disjoint since $t_L\lt t_R$. The pools are disjoint because they repartition the two old source bundles. Shifting on both paths strictly improves every participant, a contradiction. This argument also covers coincident roots. Hence $p\lt q$, proving the theorem.

## What remains open

The obstruction is necessary for a good to remain unused in the chosen maximal state. Its presence alone does not imply failure. For example the good $(3,3)$ and the other two goods $(4,0),(0,4)$ give roots $1/4$ and $3/4$. With just the two endpoint agents, giving each her preferred axis good and adding the middle good to either bundle is EFX.

The remaining rank-two case allows a missing good above the lower boundary, with the two discarded sets each cheaper than that good throughout the open interval between the roots. Higher rank also loses the source shortcut used here. The full rank-two question and the unrestricted additive EFX problem remain open.

See [sources and checks](SOURCES.md) for the target screen and scope of verification.
