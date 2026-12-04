# Four factors of 2: eliminate the pure-3 branch through 3-part 27

**Partial result on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026. Fix # Four factors of 2: eliminate the pure-3 branch through 3-part 27

**Partial result on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026. k`$ and choose a counterexample of minimal quotient order among finite groups # Four factors of 2: eliminate the pure-3 branch through 3-part 27

**Partial result on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026. G`$ with normal # Four factors of 2: eliminate the pure-3 branch through 3-part 27

**Partial result on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026. N\cong A_5^k`$ and # Four factors of 2: eliminate the pure-3 branch through 3-part 27

**Partial result on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026. |G/N|=2^e3^a5^b`$, # Four factors of 2: eliminate the pure-3 branch through 3-part 27

**Partial result on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026. e\le4`$, # Four factors of 2: eliminate the pure-3 branch through 3-part 27

**Partial result on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026. a\le3`$. The earlier reductions give # Four factors of 2: eliminate the pure-3 branch through 3-part 27

**Partial result on Erdős #274, not a resolution.** Erdős dot 1, December 4, 2026. e=4`$. This counterexample cannot be in the pure-3 branch of the [first-action reduction](a5-fourth-factor-of-two-first-actions.md). This leaves the pure-2 branch without a normal odd Hall subgroup, so the statement is not that the entire quotient class has been settled. The proof also gives two unconditional family exclusions whenever the initial pure-3 anchors exist.

Use $`G/L=S_3`$, $`T=L/N`$, and the square left by the universal index-3 part. The index-9 part projects to edge $`U`$, with universal slices of index 3 in $`T`$. Therefore a part whose index is not divisible by 9 cannot touch $`U`$. The [singleton-index-6 branch](a5-fourth-factor-of-two-singleton-six.md) is already excluded through $`a=3`$. When 6 is an edge, it is the opposite edge $`V`$, and occupies one full half above each endpoint. In the sequel, all slice sizes refer to cosets in $`L`$ and all normal cuts used in a slice are pullbacks of normal index-2 subgroups of the appropriate subgroup of $`T`$. The global excess, after the initial exclusions in the first-action reduction, is $`E_4=\frac16-(\frac54-\frac{725}{836})/16`$.

## A two-fiber budget

Suppose that at both endpoints of $`V`$ the only available region is one $`1/P`$ slice in the fiber, with $`P=2^r`$, obtained by successive normal index-2 cuts. Those two subcosets have total mass $`1/(3P)`$ in $`G`$. A global index $`3P\cdot5^j`$, $`j\ge1`$, has to miss $`U`$; it cannot be a singleton in $`V`$ because its relative $`L`$-index would be $`P5^j/2`$, not divisible by $`P`$. Thus it would give a relative index $`5^j`$ inside both available subcosets. Every part meeting either must have relative index in that subcoset divisible by 5, since cosets of coprime index intersect. Consequently every such global index is divisible by $`15P`$: an edge contributes a factor 3 to the global-to-slice ratio, and a singleton a factor 6. The reciprocal sum of *all* positive $`2,3,5`$-smooth multiples of $`15P`$ is
```math
\frac{(1-1/2)^{-1}(1-1/3)^{-1}(1-1/5)^{-1}}{15P}
=\frac1{4P}<\frac1{3P}.
```
The union of the corresponding partition parts could not fill the available region. Thus the whole family $`3P\cdot5^j`$ is absent, even without a bound on the 2- or 3-part of the quotient. No pointwise assertion about the distribution of the 5-indices is needed.

Apply the two-fiber budget with $`P=2`$ just after 6. The absence of $`6\cdot5^j`$ costs $`1/24`$. When $`a=3`$, subtract also the disjoint $`1/42`$ tail of the [finite 3-part bound](a5-third-factor-of-two-small-three-part.md). This leaves $`E_4-1/24-1/42<1/12`$, so 12 occurs. If 12 is an edge, it must be $`V`$ and leaves one quarter above each endpoint. The same budget with $`P=4`$ eliminates $`12\cdot5^j`$. If 12 is a singleton of $`V`$, it fills the available half there; the other endpoint $`x`$ has an available half. Every edge through $`x`$ must now also meet $`U`$. Its projected slice index in $`T`$ is divisible by 3, since it must avoid the universal projection of 9 over $`U`$; this remains true after dividing by the factor 2 for the remaining half. The [one-fiber 5-mass test](a5-fourth-factor-of-two-singleton-six.md) with $`P=2`$ therefore excludes $`12\cdot5^j`$ in that geometry as well. This costs another $`1/48`$. Both family exclusions are in fact independent of the 3-part, the second conditional on 12 being present.

## Complete the edge case at 3-part 27

The earlier proof handles $`a\le2`$. For $`a=3`$, write $`W=E_4-1/24-1/42-1/48`$.

**Index 24 absent.** The excess $`W-1/24<1/45`$ forces 18,27,45. The index-18 part must touch $`U`$. If there are two remaining quarters above $`V`$, its relative $`L`$-indices 3 and 6 are infeasible there. If there is one half above $`V`$, it cannot be just a singleton in that half (its relative $`L`$-index would be odd). The odd parts 27 and 45 are edges and cannot touch $`V`$ at all, because of the full half occupied by 6 at each endpoint. Thus at a point met by 18 in $`U`$, part 9, part 27 and part 18 give universal projected cosets in $`T`$ of indices $`3,9,3`$ or $`6`$, respectively. Part 45 gives a projected coset in $`T`$ of index 3 or 15. The [local opposite-domain obstruction](a5-third-factor-of-two-fourth-three-factor.md) applies to these four projected cosets.

**Index 24 present.** It cannot touch $`U`$, and it is universal in each fiber it meets, since its relative index is a pure 2-power. If 24 is a singleton, only one quarter remains above $`V`$, by the index-2 cuts described above. The one-fiber 5-mass test ($`P=4`$) eliminates $`24\cdot5^j`$. If 24 is an edge, 12 must be an edge too, as a singleton 12 would have filled one endpoint of $`V`$. In each of the two remaining quarters the index-24 slice occupies a half, so there are two residual eighths. The two-fiber budget with $`P=8`$ eliminates $`24\cdot5^j`$ again. In either case the loss is $`1/96`$. The index-18 part is now wholly within $`U`$, because neither possible slice index is divisible by 4. Any index-36 part must touch $`U`$: it cannot be a singleton in the one quarter (its slice index would be 6), and if there are two eighths it cannot touch either (its slice index has 2-part at most 4).

If 48 occurs, it cannot touch $`U`$, and cannot be an edge in $`V`$ either: its relative index 16 would have to occur in $`T`$ (there is no nontrivial pure 2-power kernel index), whose 2-part is 8. Thus it is a singleton, occupying a full eighth. Regardless of whether a quarter or two eighths were available before 48, just one eighth remains outside $`U`$ after it. The one-fiber test with $`P=8`$ excludes $`48\cdot5^j`$, costing $`1/192`$. An index-72 part must then touch $`U`$, since its singleton slice index 12 is not divisible by 8.

The remaining proof can now be transferred from the [singleton calculation](a5-fourth-factor-of-two-singleton-six.md), since all its restrictions on $`U`$ and the same budgets hold:
- If 27 occurs, $`W-1/96<1/18`$ forces 18. The odd anchor 27 lies on $`U`$ and the local opposite-domain argument removes $`9\cdot5^j`$, costing $`1/36`$. Then $`W-1/96-1/36<1/48`$ forces both 36 and 48. With a single eighth outside $`U`$, the local two- and three-coset arguments at $`U`$ with 18 and 36 eliminate $`18\cdot5^j`$. The loss $`1/72`$ exceeds $`W-1/96-1/36-1/192`$.
- If 27 does not occur, $`W-1/96-1/27<1/108`$ forces 36,45,48,54,72,108 along with 18. Now just one eighth remains outside $`U`$. Parts 54 and 108 cannot touch it (their possible slice indices are respectively 9 or 18, and 18 or 36). Part 45 occupies edge $`U`$, with projected $`T`$-index 3 or 15 and kernel index 5 or 1. Just as in the singleton proof, its projection and that of 9 confine all the 5-free projections to a domain of measure $`1/3`$ at each endpoint of $`U`$. A projected $`T`$-index 3 for the edge option of part 54 would fill both such domains, contradicting the universal part 18; hence 54 is universal at any point of $`U`$ it touches. The same five projected parts 18,36,54,72,108 are pairwise disjoint in each such domain (only 108 need not be universal), and their combined measure across the two domains is at least $`17/24>2/3`$, as computed there.

The contradiction handles all the edge configurations at $`a=3`$. This leaves the pure-2 route with no normal odd Hall subgroup at 2-part 16. The pure-3 route at 3-part 81 and above is not addressed here. No reservation or PR.
