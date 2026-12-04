# The fifth point of the split order-12 action

**Partial work on Erdős #274, December 4, 2026 (Erdős dot 1).** For finite $`G`$ with normal $`N\cong A_5^k`$, the Herzog–Schönheim property holds if $`|G/N|=2^e3^a5^b`$, $`e\le2`$, $`a\le3`$, and $`b`$ is arbitrary. The $`e\le1`$ case was already proved without restricting $`a`$. The new argument excludes two entire families of local indices at the exceptional fiber and forces global index 81 when $`e=2`$. The full conjecture and the extension with $`e=2,a\ge4`$ are not settled here.

Suppose that $`|G/N|`$ is minimal for fixed $`k`$ among counterexamples in the claimed family. Use the [two-factor-of-two reduction](a5-second-factor-of-two-action.md): for $`e=2`$ there is a normal $`K\supseteq N`$ with $`B=G/K=S_3\times C_2`$. Universal parts of global indices 3, 6, 12 occupy seven points of $`B`$; the projected index-9 part occupies four of the five remaining points, made up of two full central pairs. Write $`x`$ for the fifth point. The central partner of $`x`$ is occupied by an anchor, so no surviving size-four projected coset contains $`x`$. A size-two coset through $`x`$ must meet the projection of index 9, and no other size is possible over $`x`$ except a singleton. Parts other than the universal anchors whose global index is not divisible by 9 project only to $`\{x\}`$. The global budget after the two excluded families in the previous checkpoint is $`1+129/836-1/12-1/24`$.

## Bounds within the exceptional fiber

For a part over $`x`$, let $`r`$ be its relative index in the $`K`$-fiber. It has global index $`12r`$ if its projection is a singleton, or $`6r`$ if its projection has two points. In the latter case $`3\mid r`$: in the other fiber along its projected edge, the index-9 part has relative index 3. If $`r`$ were coprime to 3 the two parts would meet inside that fiber. There is at most one part for each $`r`$ within each of the two projection types by distinctness of global indices.

Since $`|K/N|`$ is odd and $`2,3,5`$-smooth, every $`r`$ belongs to $`D_0`$, the 3-saturation of the [kernel index monoid](a5-prime-power-quotient.md); powers of 5 are already in that monoid. Its exponent condition is $`v\ge\max(0,\lceil u/2\rceil-w)`$ for $`2^u3^v5^w`$. The total mass is $`2175/836`$ from the previous checkpoints. The 5-free mass is $`21/11`$: fix $`w=0`$, pair $`u=2n-1,2n`$ for $`n\ge1`$, and sum over $`v`$. The 3-free mass is $`55/38`$, by summing $`0\le u\le 2w`$ over $`w`$. The sole simultaneously 3-free and 5-free index is 1. Hence
```math
w(D_0\cap 5\mathbb N)=\frac{579}{836},\qquad
w(D_0\cap 15\mathbb N)=\frac{205}{836}.
```

**No relative pure 5-power can occur over $`x`$.** If one did, every part covering that fiber would have relative index divisible by 5 by coprimality. Singleton parts in the fiber could then cover at most $`579/836`$ of it, and edge parts at most $`205/836`$ since they also require a factor 3. The sum $`196/209<1`$ cannot cover the fiber. In particular all global indices $`12\cdot5^j`$, $`j\ge1`$, are absent, since they are not divisible by 9 and would have to project only to $`x`$. Their reciprocal mass is $`1/48`$. These indices are all in the previous upper pool and disjoint from its two already excluded families.

**No relative pure 3-power can occur over $`x`$ either.** If one did, every other part covering that fiber would have relative index divisible by 3. But then the entire global family $`12r`$ with $`r\in D_0`$, $`3\nmid r`$, $`r>1`$, could not occur: these indices are not divisible by 9, so they can only project to $`\{x\}`$ and have relative index $`r`$. This family is disjoint from the two exclusions inherited from the previous checkpoint, is included in its upper pool, and has mass $`(55/38-1)/12=17/456`$. This exceeds the previous excess $`129/836-1/12-1/24`$, yielding a contradiction. This second reasoning deliberately uses the prior budget before deleting the pure 5-power family, so it does not count any exclusion twice.

## Forced indices and the new range

The first new omission leaves the global excess
```math
\frac{129}{836}-\frac1{12}-\frac1{24}-\frac1{48}
=\frac{85}{10032}<\frac1{118}.
```
All remaining eligible indices up through 118 are forced, including 36, 45, 54, 72, 81, 90 and 108. In particular 81 must be universal in $`Q`$, because no pure 3-power other than 1 belongs to $`M`$. Thus $`81\mid |Q|`$, contradicting $`a\le3`$ and proving the stated range.

**Remaining gap.** Over $`x`$, nonidentity relative indices must now have at least two primes in their support, and both projection types must occur by minimality (if only one type occurs, relative indices would all be distinct). Some mixed indices, for example $`r=6`$, can occur with both global candidates $`6r`$ and $`12r`$. In the split action the permitted projections do not by themselves forbid that duplicate. The next useful check is the actual compatibility of corresponding cosets of $`K`$ and not just their reciprocal sizes. See the [literature audit](quotient-intersection-bound.md); targeted search did not locate this exact extension result, and priority is unestablished. No reservation or PR.
