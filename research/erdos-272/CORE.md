# The cost of a common progression

This is an auxiliary result for [the bound with a common point of the nonprogressions](ANCHOR.md). We give the argument to specify exactly which external input is being used.

**Wu's common AP core lemma.** Suppose a finite family of distinct finite nonprogressions of integers has all pairwise intersections arithmetic progressions (APs). Suppose also that every member contains an AP $`C`$ of at least two points. Then the family has cardinality at most the number of points in its union outside $`C`$.

See [Wu's manuscript, Appendix E, input 1](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/blob/5677c4f71e1aff67062a141adc75a318878bb1f8/erdos272_arxiv_en.pdf#page=42), and [the materials-v1 release](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/releases/tag/materials-v1). The proof is in `theory/C80V17_proof_v2.md` in the high-range certificate archive within `erdos272_full_proof_and_certificates.zip`. We use the divisor argument of that proof. The version below uses the exponent of two throughout and counts the two kinds of members on the same layers, simplifying the small exceptions.

## Proof

Delete any member with a point outside $`C`$ occurring in that member alone. Each deletion removes at least one point from the union, so it suffices to treat the remaining family. Every point in it occurs at least twice if the family is nonempty. Indeed its members are nonprogressions, so a single remaining member would have a point outside $`C`$.

Translate $`C`$ to $`\{0,g,\ldots,kg\}`$ with $`k\ge 1`$. For $`d\mid g`$ define a layer

```math
L_d=\{x\in[0,kg]\cap\mathbb Z:g/\gcd(g,x)=d\}.
```

Thus $`L_1=C`$ and $`\lvert L_d\rvert=k\varphi(d)`$ for $`d>1`$. The grid of step $`g/a`$ across the interval is the union of $`L_d`$ for $`d\mid a`$. Every member $`A_i`$ inside this interval is a union of such grids, since every point is shared with some other member and the intersection is an AP containing $`C`$. Let $`S_i`$ be its set of layer indices, closed under divisors, and $`a_i=\mathrm{lcm}(S_i)`$. In particular all prime powers dividing $`a_i`$ belong to $`S_i`$.

For $`i\ne j`$, the AP $`A_i\cap A_j`$ has step

```math
g/\gcd(a_i,a_j).
```

Indeed the trace of this AP is a full grid of step $`g/b`$, where $`b`$ belongs to both index sets. Every prime power dividing both labels also occurs in the grid, so divides $`b`$. This proves the formula. By sharing points outside the interval, every coordinate of $`A_i`$ is divisible by $`g/a_i`$. Also $`a_i>1`$, since otherwise sharing the two extreme points with other members would fill out a single AP of step $`g`$.

We count against the points outside $`[0,kg]`$ and at most $`\varphi(d)`$ units on each occupied layer $`d>1`$.

### Incomplete grids

First suppose $`S_i`$ omits a divisor of $`a_i`$. Then $`a_i`$ divides no other label, by the intersection formula. Choose a divisor $`s_i\mid a_i`$ minimal for this property under divisibility. It is neither one nor a prime power. In the prime-power case its layer is present and a point of it is shared with another member. Every proper divisor of $`s_i`$ occurs as a layer in $`A_i`$, by minimality and the intersection formula.

Remove the entire power of the least prime $`p`$ from $`s_i`$ and count the member on the remaining factor $`d>1`$. This layer is occupied and odd. For fixed $`d`$ the removed primes are distinct, since two choices of the same prime would make one exclusive divisor divide the other. If $`r`$ is the least prime of $`d`$, there are at most $`(r-1)/2\le\varphi(d)/2`$ primes less than $`r`$. In particular a count on layer three requires the presence of layer two, since the removed prime then equals two.

### Complete grids

For every other member the trace is the full grid of step $`g/a_i`$. Pick a point $`z_i`$ of the member beyond a gap in that grid, on either side of $`[0,kg]`$. There is such a point since the member is not an AP. Write $`v_i`$ for the exponent of two in $`a_i`$.

Look for another complete-grid member $`A_j`$ containing $`z_i`$ with $`v_j\ge v_i`$. When none exists, pay for the member with $`z_i`$. Such payments use distinct exterior points by comparison of the two exponents.

Otherwise choose $`j`$ to maximize $`u_i=\gcd(a_i,a_j)`$ among these choices. We have $`u_i\lt a_i`$, since equality would fill the gap to $`z_i`$. Also $`a_i/u_i`$ is odd. For any prime $`p`$ of this quotient, count $`A_i`$ on the occupied layer $`d=u_i p`$.

For a fixed $`u`$ and a fixed side, the quotients of all members with $`u_i=u`$ are pairwise coprime. Indeed, of two selected exterior points on the same side, the nearer lies in the other member, since both are multiples of $`g/u`$ and the farther is joined to the core by a full grid of that step. Their two labels have the same exponent of two as $`u`$. A common prime of the quotients would therefore give the nearer point's member an eligible partner with a larger gcd, a contradiction. Ties of distance cause no problem.

Hence at most two members of this second kind use $`d`$ for each odd prime divisor $`p`$ of $`d`$, one on each side since $`u=d/p`$ is fixed. If there are $`b`$ distinct odd prime divisors, then $`4b\le\varphi(d)`$ unless $`d=3,6`$. For $`b\ge2`$ this follows from $`2\cdot 4^{b-1}\ge4b`$, and for $`b\le1`$ it is immediate.

Together the counts are thus at most $`\varphi(d)`$ on every layer other than three and six. Layer six receives no counts of the first kind, so its capacity two is enough. Layer three can exceed two by at most one, and only if layer two is present. Layer two has capacity one and receives no counts of either kind. This pays for the potential excess and proves the lemma.
