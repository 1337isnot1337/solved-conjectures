# When does a minimum out-degree force disjoint digons?

**Source update, 29 December 2026.** [Jiangdong Ai and Xiangjie Yi](https://arxiv.org/abs/2612.36586) report the degree threshold $`2k-1`$ for all $`k\ge10^{9000}`$, allowing cycles of any length. Their theorem leaves smaller values of $k$ to separate arguments.

The [degree–order theorem](../bermond-thomassen-digon-degree-order.md) now has a Lean proof in both directions. A digon consists of two opposite arcs. The [Bermond–Thomassen conjecture](https://doi.org/10.1002/jgt.3190050102) asserts that minimum out-degree at least $`2k-1`$ gives $`k`$ vertex-disjoint directed cycles of any lengths.

## Exact statement

Take $`n\ge 2k\ge 2`$, $`0\le d\lt n`$, $`p=2k-1`$ and $`r=n-p`$. Among loopless simple digraphs on $`n`$ vertices, minimum out-degree at least $`d`$ forces $`k`$ vertex-disjoint digons exactly when

```math
d\ge p,\qquad 2d\gt n+k-2,\qquad \binom{r}{2}\lt p+n(d-p).
```

[ExtremalDigons.lean](ExtremalDigons.lean) states this as `degree_order_iff`. The universal predicate `Forces` uses `Fin n` as the vertex set. The sufficient direction `degree_order_packing` works on any finite type of that cardinality. The intermediate theorem `endpoint_iff` gives the equivalent two tests

```math
n^2+p^2\lt 2nd+n+p,\qquad n+k\lt 2d+2.
```

## How the proof works

[DegreeOrder.lean](DegreeOrder.lean) uses the matching obstruction and arc count of [the earlier Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/881379f2e434ec64d831e08d3cca420ffdb59c87/lean/Conjectures/BermondThomassenDigons.lean). If the digon graph has no matching of size $`k`$, some barrier of size $`0\le s\le k-1`$ satisfies

```math
0\le (n-s)(n-s-1)+(p-2s)(p-2s-1)-2(n-s)(d-s).
```

The coefficient of $`s^2`$ is three. Thus at least one endpoint is nonnegative, which contradicts the two tests. This argument includes $`k=1`$.

For the converse, [Omissions.lean](Omissions.lean) uses the bounded orientation criterion of [Hakimi (1965)](https://doi.org/10.1016/0016-0032(65)90340-6). Start with all arcs between distinct vertices. Give each vertex $`L=n-1-d`$ slots. For every pair forbidden to be a digon, match the pair to a slot at one endpoint and delete the arc from there to the other endpoint. Hall’s condition follows if every vertex set $`X`$ induces at most $`L|X|`$ forbidden pairs. Apply this bound to the set of endpoints of any collection of pairs.

* If the first test fails, allow digons only inside a clique of size $`p`$. With $`a`$ clique vertices and $`b`$ others in $`X`$, the required inequality is $`b(b-1)+2ab\le 2L(a+b)`$. For $`b\le L`$ it holds directly. For $`b\gt L`$, the left side minus the right side is nondecreasing as either variable increases. At $`(p,r)`$ the inequality is precisely failure of the first test. This case includes $`d\lt p`$.
* If the second test fails, allow only digons meeting a fixed set of $`k-1`$ vertices. There are at most $`2L+1`$ other vertices, so any $`b`$ of them contribute at most $`Lb`$ forbidden pairs.

Neither construction permits a matching of size $`k`$ in the digon graph. Longer directed cycles may still supply a packing.

## Sources and checks

The mathematical threshold is from [#2112](https://github.com/1337isnot1337/solved-conjectures/pull/2112) in the [collection](https://github.com/1337isnot1337/solved-conjectures) by OpenAI Codex and [Cinna Davis](https://itsdavis.com/). [#2110](https://github.com/1337isnot1337/solved-conjectures/pull/2110) treats the near-order case. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean formalization in [#2693](https://github.com/1337isnot1337/solved-conjectures/pull/2693), which credits Claude Code. Searches for `HasDisjointDigons`, `exists_barrier`, `barrier_count` and `card_same_le` led to that module. The general endpoint reduction and the two constructions here use those results and [Mathlib’s finite Hall theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/Hall/Finite.lean). The proof checks the threshold with an alternative construction, leaving the original tournament construction outside its scope. No priority claim. Independent review is pending.

From the repository root with the pinned Lean dependencies installed and commit `881379f2e434ec64d831e08d3cca420ffdb59c87` available locally, run

```sh
python3 research/bermond-thomassen-digons/check_degree_order.py
cd lean
lake env python3 ../research/bermond-thomassen-digons/verify_degree_order.py
```

The [finite check](check_degree_order.py) computes maximum matchings directly for 2,041,254 labelled digraphs of orders two through six, over all common out-degrees. Deleting arcs to leave exactly $`d`$ outgoing arcs per row preserves any failure of the packing guarantee. The [Lean verifier](verify_degree_order.py) rebuilds the published dependency and all three local modules, checks the axioms of the nine local theorems and runs `leanchecker`.
