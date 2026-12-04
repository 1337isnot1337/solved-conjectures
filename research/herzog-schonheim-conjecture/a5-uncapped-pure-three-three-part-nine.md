# No pure-three counterexample with quotient 3-part at most 9, at any 2-part

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-minimal normal-$`A_5^k`$, smooth-quotient setup, the pure-three branch is impossible if the quotient 3-part is at most 9, with no restriction on the 2-part or 5-part. This is analytical; it uses the existing uncapped first-anchor reductions, not a finite search in the quotient order. It does not settle the pure-two branch or the full conjecture.

The [uncapped anchors](a5-uncapped-pure-three-first-anchors.md) provide 3, 6, 9, 12, 18 and 24, and omit all positive five rays based at 3, 6, 12 and 24. Work in the top $`S_3`$ action, with kernel in $`Q=G/N`$ denoted by $`T`$. The index 9 is universal, so the quotient 3-part must be exactly 9. Hence $`T`$ has just one factor of three, and the relative quotient index $`t`$ at a top point has 3-valuation at most one.

Write $`d/3=2^u3^v5^w`$ for a global index $`d`$. The simple-power index restriction implies $`v\le u+w+1`$: at most one factor of three lies in the quotient after the mandatory first top factor, and the kernel exponent of three is bounded by the sum of its exponents of two and five. The excluded 3-tail has total weight
```math
\frac13\sum_{u,w\ge0}2^{-u}5^{-w}\sum_{v\ge u+w+2}3^{-v}=\frac1{14}.
```
It is disjoint from all the stated five rays. In the infinite smooth envelope, the reciprocal excess after the 3 ray is $`1/6`$. Subtracting the other rays through 24 and the 3-tail leaves
```math
\frac16-\frac1{24}-\frac1{48}-\frac1{96}-\frac1{14}=\frac5{224}.
```
If 48 is absent, debit $`1/48`$. If it is present, its usual exterior 5-mass argument excludes the whole 48 ray and debits $`1/192`$; the argument is still strict at the uncapped limiting bound by finiteness. In either case the remaining excess is less than $`1/54`$ and $`1/45`$. This forces 45 and 54.

After 24 the exterior comprises one quarter or two eighths of its top $`T`$-fibers. None of 18, 45 or 54 can meet it: their projected relative indices lack the requisite 2-part for a singleton or an edge, and the odd index 45 cannot meet any of the exterior. So 45 projects to the entire index-9 edge $`U`$; its relative pair is $`(t,\ell)=(3,5)`$ or $`(15,1)`$. Index 54 also projects to the entire $`U`$ edge: the singleton relative index 9 would need a pure 3 kernel index or more than one factor of three in $`t`$. On the edge, relative index 18 has only the admissible pair $`(3,6)`$. Index 18 has universal quotient slices of index 3 or 6 at the top points it occupies. Pick one of these points.

At that point the universal 9 slice forbids the index-3 coset in $`T`$. For the lower degree-three action:
- If it is cyclic, the 45 projection lies in one of the other two arms, with normalized projected index 1 or 5. The 54 projection is a full arm, and its kernel index 6 is coprime to the 45 kernel index. Thus it fills the *other* arm in projection. The universal 18 slice must avoid the arm of 45: there its local projected index would be 1 or 2, coprime to 1 or 5. It therefore meets 54, impossible.
- If the lower image is $`S_3`$, its four free points form the usual bipartite square after deleting the 9 edge. Both 45 and 54 project to two-point edges (their relative projected indices are odd). At a common lower point their remaining projected indices are $`1`$ or $`5`$ and $`1`$, and their kernel indices are coprime. Their two edges are thus complementary. The lower mask of 18 is an edge or a singleton, with remaining projected index 1 or 2. It must miss the 45 edge by the same coprimality test, so it meets the 54 edge, where 54 has full projection in the lower fiber. This is again impossible.

This eliminates the pure-three branch at quotient 3-part 9, and lower 3-parts were already excluded by the universal 9. The final three-coset contradiction is local and does not depend on the even part of $`T`$.
