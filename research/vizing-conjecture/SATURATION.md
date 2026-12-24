# Equality in one-sided saturation forces a join

[Issue #594](https://github.com/1337isnot1337/solved-conjectures/issues/594) · [Weighted bound](../vizing-one-sided-saturation.md) · [Lean proof](Saturation.lean) · [Packing comparison](PackingExample.lean)

Let $`K,G,H`$ be finite nonempty simple graphs. A map $`A:V(K)\to V(G)`$ sends adjacent vertices to equal or adjacent vertices. Write $`m_g=\lvert A^{-1}(g)\rvert`$, $`h=\lvert V(H)\rvert`$ and $`t=\gamma(H)`$, where $`\gamma`$ denotes the minimum size of a dominating set.

**Strictness theorem.** Suppose every $`m_g\ge t`$ and $`t\lt h`$. If $`\gamma(K\square H)=t\gamma(G)`$, then $`H`$ is a nontrivial join. Its vertices split into two nonempty sets with every edge between the sets. Consequently

```math
3\le t\lt h \quad\Longrightarrow\quad \gamma(K\square H)\ge t\gamma(G)+1.
```

This gives strict [Vizing](https://doi.org/10.1070/RM1968v023n06ABEH001252) when $`\gamma(K)=\gamma(G)`$. Without preservation, the right side uses the quotient. Being a join is necessary for equality but not sufficient. Equality can occur at $`t=2`$, as in $`K_2\square C_4`$ with the first factor projected to a single vertex. The unrestricted conjecture remains open.

## Counting a placement

Take any dominating set $`D`$ in the Cartesian product. Let $`F`$ be the set of all $`g`$ for which every row over $`g`$ occurs in $`D`$. Delete the entries over $`F`$ and choose a column with the fewest remaining entries. Project those entries to a set $`P`$ in the quotient.

For $`g\notin F`$, choose a row over $`g`$ absent from the whole placement. In any column, the product vertex on this row needs a witness in that very column. The witness projects to $`g`$ or to a neighbor. Thus $`F\cup P`$ dominates $`G`$. The two sets are disjoint, and counting entries before and after deletion gives

```math
\lvert D\rvert\ge\sum_{g\in F}m_g+h\lvert P\rvert.
```

This proves the earlier weighted bound for $`w(g)=\min(m_g,h)`$, since the displayed right side pays for the weight of the entire dominating set.

## What equality forces

Under the fiber hypotheses the count is at least $`t(\lvert F\rvert+\lvert P\rvert)+(h-t)\lvert P\rvert`$. If $`\lvert D\rvert=t\gamma(G)`$, then $`P`$ is empty and $`F`$ is a minimum dominating set. All its fibers have size exactly $`t`$. Every row over them occurs once and no other row occurs.

Fix $`f\in F`$. Let $`T`$ be the nonempty set of columns occupied over $`f`$. Since $`\lvert T\rvert\le t\lt h`$, choose $`b\notin T`$. If another member of $`F`$ were adjacent to $`f`$, we could delete $`f`$ from the dominating set of $`G`$. Every vertex outside $`F`$ still has a witness by applying the absent-row argument in column $`b`$. This contradicts minimality.

For $`a\in T`$ take an entry $`(x,a)`$ over $`f`$. For any $`c\notin T`$, a witness for $`(x,c)`$ cannot come from its column. There is no entry over $`f`$ there, and no other occupied fiber is adjacent to $`f`$ in the quotient. Its only possible witness is $`(x,a)`$. Thus $`a`$ is adjacent to $`c`$. This proves the join assertion. One vertex from each side dominates $`H`$, excluding equality for $`t\ge3`$.

## A family separating the bounds

Let $`H`$ consist of a clique of order $`t\ge3`$ with one private leaf per center. Each leaf needs itself or its center and the centers suffice, giving $`\gamma(H)=t`$. For the [fractional neighborhood packing bound](../vizing-neighborhood-block-packing.md) at fiber floor $`t`$, we have

```math
\sigma_t^f(H)=t.
```

Indeed the closed neighborhood of a target block $`S`$ meets at least $`\min(t,\lvert S\rvert)`$ centers. A block containing a center reaches all of them, while a block of leaves reaches their distinct centers. Multiply by the nonnegative block weights and sum. The capacity inequalities at the centers give an upper bound of $`t`$. Weight one on the full block attains it. The empty block in the Lean sum has zero contribution.

Thus for the same quotient with all fibers of size $`t`$, the earlier packing bound yields $`t\gamma(G)`$ while strictness yields at least one more. For $`K=K_3`$ projected to a point and $`t=3`$, the bounds are 3 and 4. [Direct enumeration](check_saturation.py) gives 5. The numerical optimum in this example was checked in Python.

## Prior work and checks

The [collection](https://github.com/1337isnot1337/solved-conjectures) by OpenAI Codex and [Cinna Davis](https://itsdavis.com/) gives the saturation and weighted projection argument in [#2313](https://github.com/1337isnot1337/solved-conjectures/pull/2313) and the packing bound in [#2316](https://github.com/1337isnot1337/solved-conjectures/pull/2316). See also the [survey, §6](https://users.fmf.uni-lj.si/klavzar/preprints/VizingJGT.pdf#page=18) on projection and [Clark and Suen](https://www.combinatorics.org/Volume_7/PDF/v7i1n4.pdf) on layer counting. The Lean proof reuses [`FiscusGrid.Dominates`](../../lean/Conjectures/FiscusGridGame.lean) from [#801](https://github.com/1337isnot1337/solved-conjectures/pull/801) with Mathlib's Cartesian product. The additional arguments here are the equality obstruction and the exact comparison for this family. No priority claim is made.

With the pinned Lean dependencies available, run from the repository root

```sh
python3 research/vizing-conjecture/check_saturation.py
cd lean
lake env python3 ../research/vizing-conjecture/verify_saturation.py
```

The [verifier](verify_saturation.py) rebuilds the three modules, audits 19 local theorems and replays them with `leanchecker`. The finite check computes domination by covering closed neighborhoods, including all 1,099 labelled partners of orders one through five paired with a clique of order $`\gamma(H)`$. These tests supplement the Lean proofs. Independent mathematical review is pending.
