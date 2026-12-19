# A normal $`A_5^k`$ kernel with smooth quotient 2-part at most 16

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. Let $`G`$ be finite with normal $`N\cong A_5^k`$ and $`|G/N|=2^e3^a5^b`$, $`e\le4`$. Every partition of $`G`$ into at least two left subgroup cosets repeats an index. There is no bound on $`a,b,k`$. This does not resolve Herzog–Schönheim for arbitrary groups.

Fix $`k`$ and take a counterexample of least quotient order in the stated class, which is closed under passing to subgroups containing $`N`$. The [three-factor theorem](a5-quotient-at-most-three-factors-of-two.md) handles $`e\le3`$; the [order-48 conclusion](a5-fourth-factor-of-two-order48-close-pure-two.md), with its earlier reductions, handles the pure-two branch at $`e=4`$. The first-action reduction excludes the possibility of neither pure-two nor pure-three. It remains to consider the pure-three branch at $`e=4`$.

## Forced parts and families

Use the [pure-three forcing proof](a5-fourth-factor-of-two-pure-three-force-24.md): indices 3, 6, 9, 12 and 24 occur and the $`c5^j`$ families, $`j\ge1`$, for $`c=3,6,12,24`$ are absent. In $`G/L=S_3`$, $`T=L/N`$, the pure index 9 projects to an edge $`U`$ of the four-point residual square, and its slices project to full $`T`$-cosets of index 3. After 24, outside $`U`$ there is one quarter or two eighths, each obtained by consecutive normal half cuts and universal over its $`T`$-projection. Denote the global excess by
```math
M=\frac16-\frac{5/4-725/836}{16}
     -\frac1{24}-\frac1{48}-\frac1{96}
  =0.0698265550\ldots .
```
This upper bound has **no** finite 3-exponent deduction.

If 18 is absent, $`M-1/18<1/48`$, forcing 27, 36 and 48. In fact $`36`$ must meet $`U`$: a singleton at the quarter has relative index 6, and an edge or singleton at an eighth has relative index 12 or 6, all infeasible. Where it meets $`U`$ it has universal $`T`$-index 6 or 12. Index 27 and all $`9\cdot5^j`$ are odd and must project to $`U`$, since they cannot meet any of the residual 2-power domains outside $`U`$. Applying the [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md) at the point met by 36 excludes $`9\cdot5^j`$ (its $`T`$-index is $`3\cdot5^i`$). This would cost $`1/36>M-1/18`$. Thus 18 occurs.

If all pure powers $`3^s`$, $`s\ge3`$, are absent, the infinite loss is $`1/18`$. Again $`M-1/18<1/48`$, so 36, 45, 48 and 54 occur. The index-48 part can only be a singleton outside $`U`$; its relative index is 8 and the edge option would have pure index 16 in $`T`$, which has 2-part 8. It leaves one eighth outside $`U`$, excluding $`48\cdot5^j`$ by the [one-fiber test](a5-fourth-factor-of-two-singleton-six.md). Now $`M-1/18-1/192<1/108`$, so 72 and 108 also occur. The [45-domain obstruction](a5-fourth-factor-of-two-pure-three-force-24.md) gives a contradiction with 18,36,54,72,108. Its local argument has no 3-part cap: 45 has $`T`$-index 3 or 15 and $`N`$-index 1 or 5, and confines those 5-free projections to total size $`2/3`$ across both $`T`$-copies; the five projections require at least $`17/24`$. In particular, a nonuniversal slice from 54 could only have $`T`$-index 3 and $`N`$-index 6 on both endpoints, contradicting 18 in the confined domain. Thus some pure $`3^s`$, $`s\ge3`$, is present. Its slices and those of 9 and 18 now exclude $`9\cdot5^j`$ by the opposite-domain lemma as in the bounded case.

We may now require 36. If 48 is absent, $`M-1/36-1/48<1/36`$. If 48 is present but 36 absent, then $`M-1/36-1/192-1/36<1/72`$, forcing 72. In the one remaining eighth geometry 72 must meet $`U`$, as it cannot project to a singleton at the eighth with relative index 12. The [local two- and three-coset tests](a5-fourth-factor-of-two-singleton-six.md) for 18 and 72, against 9 and the second pure anchor, exclude $`18\cdot5^j`$, at cost $`1/72`$, a contradiction. With 36 present, the same tests applied to 18 and 36 exclude $`18\cdot5^j`$ in all three shapes (one quarter, two eighths, or one eighth). Explicitly these parts stay inside $`U`$ because their slice indices there would otherwise have 2-part at most 2. If 18 is a singleton it blocks them at one endpoint and 36 excludes their singleton at the other. If 18 is an edge they must also be edges and have even projected $`T`$-indices $`6\cdot5^i`$; at the endpoint met by 36 this gives the three-coset obstruction. The excess is now
```math
\begin{cases}
 M-1/36-1/72-1/48=0.0073265550\ldots,&48\text{ absent},
 \\ M-1/36-1/72-1/192=0.0229515550\ldots,&48\text{ present}.
\end{cases}
```
In either case 27 occurs, since omitting it costs $`1/27`$.

## Finite exact contradiction with the full infinite tail

Apply the [same local packing relaxation](a5-fourth-factor-of-two-three-part-81.md) to both endpoints of $`U`$. All new slices have pair $`(t,\ell)`$ of $`T`$- and $`N`$-indices. After an action fiber of relative index $`h`$, the normalized pair is $`(t/h,\ell)`$. The $`t`$-index divides the (unbounded in odd part) order of the local quotient, and $`\ell`$ satisfies the upper monoid constraint. For global parts meeting a remaining quarter or eighth outside $`U`$, require divisibility by 4 or 8 of $`t`$, respectively; the appropriate factor is divided out in that normalized fiber. Allow every edge and singleton of the remaining top shape: when there are two eighths the full square is available, and when there is one outside point just two edges and three singletons are possible. The two endpoints of $`U`$ have the same normality type for the index-3 slice from 9. Its normal type gives two free arms and its nonnormal type four points of an $`S_3`$ square. At every resulting fiber use reciprocal capacity, two-level coprimality and further action splits around universal local indices 2 and 3. These are only necessary tests, so formal placements that cannot be realized by a group are harmless.

The [exact checker](check_pure_three_unbounded.js) uses mandatory rows 18, 27 and 36. It debits absent rows from the excesses above and tests all allowed placements of the other rows. The starting bound already deducts the infinite 5-families, but includes the full mass of eligible indices beyond the finite row search. No 3- or 5-adic cutoff is used on that tail. In the omission case, 48 is excluded from the rows after its mass is charged; in the presence case it is treated as an anchor already installed. All density and omission comparisons are exact rational weights scaled to integers. Symmetry pruning fixes every previous local projection and preserves the relaxed domains. Execution reports:

| Outside $`U`$ | Rows through | Normal index 3 | Nonnormal index 3 |
|---|---:|---:|---:|
| One quarter (48 absent) | 450 | 36 | 116 |
| Two eighths (48 absent) | 450 | 34 | 115 |
| One eighth (48 present) | 1,200 | 550 | 44,983 |

All branches contradict the necessary conditions. This proves the theorem for quotient 2-part at most 16 with unrestricted 3- and 5-parts. Quotient 2-part 32 and the unrestricted conjecture are not addressed here. No reservation or PR.
