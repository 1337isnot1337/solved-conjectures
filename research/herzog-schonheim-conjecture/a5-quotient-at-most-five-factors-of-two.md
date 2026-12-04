# The quotient 2-part at most 32: all odd parts

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. Suppose $`G`$ is finite with $`N\cong A_5^k`$ normal and
```math
|G/N|=2^e3^a5^b,\qquad e\le5.
```
Then every partition of $`G`$ into at least two left subgroup cosets repeats an index. There is no bound on $`a,b,k`$, and the extension need not split. This is not a solution of the full Herzog–Schönheim conjecture.

Fix $`k`$ and choose a counterexample of least quotient order. The [2-part-16 theorem](a5-quotient-at-most-four-factors-of-two.md) covers $`e\le4`$. At $`e=5`$ a pure-prime-power part is necessary by the mixed-only reciprocal budget, pure five is impossible by coprimality, and the [pure-two branch](a5-fifth-factor-of-two-pure-two-closed.md) is already excluded. Use the pure-three deductions and the [normal odd Hall reduction](a5-fifth-factor-of-two-pure-three-order96.md). The quotient $`B`$ has order 96; all projected indices are $`3\cdot2^i`$ ($`0\le i\le5`$). The index-9 edge lifts to a 32-point set $`X`$ in $`B`$, with a universal relative index-3 slice from 9 in each fiber. There is just one uncovered point $`p`$ outside $`X`$. The remaining quotient within a $`B`$-fiber is the odd-order group $`O`$ over $`N`$; write the relative pair as $`(t,\ell)`$, with $`t`$ in $`O`$ and $`\ell`$ in the $`A_5^k`$ kernel. A projected coset through $`p`$ is a singleton of projected index 96 or a two-point edge of projected index 48. The latter also touches $`X`$.

## One further absent family

The [third-layer deduction](a5-fifth-factor-of-two-pure-three-third-layer.md) forces 108 and excludes the $`27\cdot5^j`$ and $`54\cdot5^j`$ families. Write $`V`$ for the at least 29 points occupied in $`X`$ by the projected masks of 18, 36, 72, 144. At such a point the 9 and $`V`$ slices fill two index-3 arms of $`O`$, and 27 and 81 lie in the third. Write $`W\subset V`$ for the points also in the 54 or 108 masks, with $`|W|\ge18`$. In the remaining arm over $`W`$ (an $`O_1`$-coset), the 27 slice has normalized index 3, 81 has normalized index 9, and 54 or 108 has normalized index 3. As in the [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md), relative $`O`$-indices with 3-valuation at most two cannot occur in a further part at a point of $`W`$.

The [higher-anchor checker](check_pure_three_32_higher_odd_layers.js) first omits 162 and 216 separately, then omits all pure $`3^s`$ with $`s\ge5`$ together (reciprocal debit $`1/162`$). It retains the whole permitted global tail beyond its finite cutoff and additionally uses the safe exterior upper bound of the [second-layer computation](a5-fifth-factor-of-two-pure-three-second-layer.md). The omission counts are:

| Omission | Cutoff | Normal relative index 3 | Nonnormal relative index 3 |
|---|---:|---:|---:|
| 162 | 1,500 | 246 | 18,577 |
| 216 | 1,500 | 700 | 52,701 |
| All pure powers from 243 | 1,300 | 498 | 11,110 |

Thus 162 and 216 are mandatory, as is some pure $`3^s`$, $`s\ge5`$. The 162 part projects to index 6, with $`t=27,\ell=1`$. Otherwise it would project to index 3 over all $`X`$, with relative index 54. To put $`3^3`$ into $`t`$ would leave the forbidden pure kernel index 2; putting less into $`t`$ would be impossible at every point of $`W`$. The genuine projected index 6 gives pure relative index 27, hence trivial kernel index.

The 16-point mask of 162 meets $`W`$. In that fiber the 81 slice is in an index-3 arm of $`O_1`$ (an $`O_2`$-coset), and every later pure $`3^s`$ slice must enter that same arm, as all other arms are filled. In this $`O_2`$-coset, 81 has normalized index 3, the higher pure power has normalized index $`3^{s-3}\ge9`$, and 162 has normalized index 3; they are universal. A candidate $`81\cdot5^j`$ projects to all $`X`$, and at the chosen point its projected relative index must have 3-valuation three (smaller valuations are impossible on $`W`$). It would give projected index $`3\cdot5^i`$ in $`O_2`$, which the opposite-domain lemma forbids. This excludes the whole $`81\cdot5^j`$ family, costing $`1/324`$.

The total spare global reciprocal mass is now exactly
```math
S=E_5-\sum_{d\in\{24,48,96,192,36,72,384,144,288,108,216,324\}}\frac1d
 =\frac{10655}{2166912}.
```

## The final exterior contradiction

All calculations in this section concern the single $`B`$-fiber at $`p`$, normalized to mass one. A possible singleton row has global index $`96r`$, mass $`1/r`$, and $`r\in D_0`$. A possible edge row has global index $`144q`$, mass $`1/(3q)`$, and $`q\in D_0`$, since an edge touches $`X`$ where its $`t`$ must be divisible by 3. Recall $`D_0=\{2^u3^v5^w:u,v,w\ge0,\ u\le2(v+w)\}`$ and its reciprocal mass $`2175/836`$.

**No normalized pure 3-power at $`p`$.** If one occurred, its kernel index would be 1, so every remaining exterior term would have $`3\mid t`$. The global indices $`96\cdot2^u5^w`$ with $`w\ge1,\ 1\le u\le2w`$ would all be absent: their global 3-valuation is one, so they can only be exterior singletons, and their $`t`$ cannot have a factor 3. Their reciprocal mass is
```math
\frac{1}{96}\left(\frac{55}{38}-1-\frac14\right)=\frac5{2432}.
```
Also absent are $`96\cdot2^u3^v5^w`$ with $`v\ge1,w\ge0,\ u\in\{2(v+w)-1,2(v+w)\}`$. Under any permitted $`B`$-projection their relative 2-exponent is at least $`u`$. Using even one odd factor in $`t`$ would leave at most $`v+w-1`$ odd factors in $`\ell`$, impossible by the kernel monoid bound. Thus $`t=1`$, so they cannot touch $`X`$ or coexist with the pure 3-power at $`p`$. The mass of this second family is
```math
\frac3{96}\sum_{v\ge1}12^{-v}\sum_{w\ge0}20^{-w}=\frac5{1672}.
```
The families are disjoint from each other and from all already charged omissions. Their combined mass is $`135/26752>S`$, a contradiction.

There are also no normalized pure 2-powers, because the remaining quotient at $`p`$ is odd and the kernel monoid has none. Normalized pure 5-powers would be $`96\cdot5^j`$ singletons, already excluded. Normalized index one would duplicate 96 or 48. Thus every exterior term is mixed.

**A $`144\cdot5^j`$ edge is necessary.** The mixed singleton pool has mass at most $`2175/836-7/4`$, removing the unit and the pure 3 and 5 powers. For an even $`q`$ on an exterior edge, the same global index $`144q`$ is counted more heavily by the singleton option $`r=3q/2\in D_0`$, except when $`r`$ is pure 3, i.e. $`q=2\cdot3^v,\ v\ge1`$. The exceptional edge contributions sum to $`1/12`$. For odd $`q`$, the mixed condition requires $`5\mid q`$, and the sum of the extra edge contributions is at most $`1/8`$. Thus the overall exterior pool is at most
```math
M=\frac{2175}{836}-\frac74+\frac1{12}+\frac18=\frac{5317}{5016}.
```
If there is no $`144\cdot5^j`$ edge ($`j\ge1`$), the odd-edge pool loses $`1/12`$, for $`M-1/12=1633/1672<1`$. So at least one such edge is used.

**Neither kernel split for that edge can work.** Fix such an edge with normalized index $`3\cdot5^j`$, relative pair $`(t_0,\ell_0)`$, $`3\mid t_0`$, and $`\ell_0`$ a power of 5.
- If $`\ell_0=1`$, two-level coprimality forces every exterior $`t`$ to be nontrivial. The singleton candidate $`r=2^u3^v5^w`$ then needs $`u\le2(v+w-1)`$. The loss from the two maximal 2-exponent levels over all $`v+w\ge1`$ is $`93/209`$ in exterior mass. The even-edge overlap bound still holds with the reduced singleton pool: $`3q/2`$ has one more factor 3 and one fewer factor 2 than $`q`$, and violates the stricter bound only in the already accounted pure-3 exception. Therefore the mass is at most $`M-93/209=3085/5016<1`$.
- If $`5\mid\ell_0`$, any exterior term with $`t=1`$ must have $`5\mid\ell`$, again by two-level coprimality. In particular the singleton pool loses its no-5 terms $`2^u3^v`$ with $`v\ge1,\ u\in\{2v-1,2v\}`$, since those would force $`t=1`$. Their normalized mass is $`3/11`$. The same overlap check for $`3q/2`$ with even $`q`$ shows that no newly removed singleton weight was needed to account for edges. Hence the exterior mass is at most $`M-3/11=359/456<1`$.

Both cases contradict coverage of the last fiber. This completes the pure-three branch at $`e=5`$ and hence the stated quotient class. No reservation or PR; the full conjecture remains unresolved.
