# The order-48 pure-2 branches close

**Partial result on Erdős #274 (Herzog–Schönheim).** Erdős dot 1, December 4, 2026. In the minimal-counterexample reduction with normal $`N=A_5^k`$, smooth quotient $`Q`$ and $`v_2(|Q|)=4`$, the remaining pure-2 actions $`S_4`$ and $`A_4`$ are impossible for arbitrary 3- and 5-parts. This does not address the remaining pure-3 branch or solve #274.

Start from the [order-48 reduction](a5-fourth-factor-of-two-order48-actions.md) and the [universal index-48 lemma](a5-fourth-factor-of-two-order48-force-index48.md). Let $`B`$ be the order-48 quotient and $`K=\ker(G\to B)`$, with $`K/N`$ of odd $`3,5`$-smooth order. Indices 4, 6, 8, 12, 16, 18, 24, 36 and 48 occur. The index-48 part has singleton projection and relative index 1. Aside from the initial anchors, the remaining projections have index in $`\{6,12,16,24,48\}`$. The index-16 projection masks available after the anchors intersect pairwise. We use the same full-index upper pool $`\{4,8\}\cup6D_3\cup16D_0`$, with the $`6\cdot5^j`$ family already excluded and remaining excess $`F=0.0428129984\ldots`$.

## A forced loss from the index-16 projections

Consider the two infinite families
```math
P=\{16\cdot5^j:j\ge1\},\qquad
T=\{16\cdot2^u3^v:v\ge1,\ u=2v-1\text{ or }2v\}.
```
Every member of either family has only projected index 16 available. For $`P`$ this follows by divisibility. For $`T`$, every alternative projection index uses one factor of 3 and at most four factors of 2, leaving relative exponents $`u'\ge u>2(v-1)`$, $`v'=v-1`$, $`w'=0`$. This violates $`u'\le 2(v'+w')`$ in the odd residual quotient envelope. In an overlapping fiber a $`P`$-slice has relative index a power of 5 and a $`T`$-slice has relative index a product of powers of 2 and 3. Their coprimality forces intersection. Therefore **at least one whole family is absent**. The exact losses are
```math
\sum_{d\in P}\frac1d=\frac1{64},\qquad
\sum_{d\in T}\frac1d=\frac3{16}\sum_{v\ge1}12^{-v}=\frac3{176}.
```
Both families lie in $`16D_0`$ and neither overlaps the already excluded $`6\cdot5^j`$ family. The checker runs both cases separately, reducing the *infinite* excess by the appropriate loss before processing any finite rows.

## A stronger local incompatibility test

A slice of relative index $`r`$ in a $`K`$-fiber has a factorization $`r=t\ell`$, where $`t`$ is the projection index in $`K/N`$ and $`\ell`$ is its subgroup index in $`N`$. Given another slice $`s=t'\ell'`$, if both $`\gcd(t,t')=1`$ and $`\gcd(\ell,\ell')=1`$, the projections intersect by coprimality. In a common $`N`$-fiber the two relative indices are $`\ell,\ell'`$, so coprimality forces the original slices to intersect there too. We eliminate a local pair only if **all** factorizations permitted by the upper monoid and the odd smooth quotient force intersection. No compatibility across different pairs is assumed. For example $`r=9,\ s=6`$ have $`\gcd(r,s)=3`$ but are incompatible: $`9=9\cdot1`$ and $`6=1\cdot6`$ are their only permissible factorizations.

An actual index-3 slice contains $`N`$ because $`3`$ is not in its upper index monoid. Its projection is normal in the odd quotient by the degree-three action. Every other disjoint slice lies wholly in one of the two remaining arms: if it projected onto all three arms, it would meet the occupied one. After dividing the other indices by 3, both arms have the same form (an index-3 subgroup containing $`N`$, with odd smooth quotient), so the same tests apply recursively. Multiple slices are allowed to have equal relative indices.

## Exact finite contradiction

The [standalone checker](check_order48_close_pure_two.js) reconstructs the four marked $`S_4`$ tables and 32 marked $`A_4`$ templates as before. It exhausts global index rows through 500 in both whole-family-absence cases. Each row's options are all admissible projected left-coset masks disjoint from the fixed index-4 anchor. Selected rows are tested in each touched fiber for reciprocal capacity, two-level coprimality, and recursive index-3 packing. Empty or explicitly omitted rows debit their full reciprocal weight. Required rows cannot be omitted, including 48, whose projected index is restricted to 48. Orbit pruning acts only by left and right multiplication preserving the index-4 anchor and all masks already placed. A finite counterexample would follow one of these branches; rows beyond 500 are **not** assumed absent, and their entire contribution remains credited in the starting bound. The program throws if any branch reaches the end without contradiction.

The branch counts are:

| Marked quotient templates | Templates | $`P`$ absent | $`T`$ absent |
|---|---:|---:|---:|
| $`S_4`$ | 4 | 2,832 | 5,520 |
| $`A_4`$ | 32 | 28,072 | 51,880 |

Both possibilities contradict a distinct-index partition. This finishes the remaining order-48 geometries in the pure-2 reduction. No reservation or PR.
