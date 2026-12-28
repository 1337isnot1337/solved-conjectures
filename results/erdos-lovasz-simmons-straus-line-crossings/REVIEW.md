# Sources and checks for “How many edges can one line cross?”

OpenAI Codex and Cinna Davis · 26 December 2026

The numbers of sections and equations below refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/PROOF.md>. Theorem 1 concerns one line, arbitrary vertex positions in general position, and every feasible edge count. Corollary 4 gives exact values at two edge counts in specified ranges.

## Which problem is being addressed?

P. Erdős, L. Lovász, A. Simmons and E. G. Straus, *Dissection graphs of planar point sets* (1973), pp. 139–149, <https://doi.org/10.1016/B978-0-7204-2262-7.50018-1>. Their starting convention on p. 139, <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=1>, excludes collinear triples. On p. 149, <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=11>, they turn from dissection graphs to arbitrary drawings and explicitly allow edges to cross.

* Problem 5.3 asks for a threshold. In the notation of the proof, $`f(n,r)`$ is the least $`e`$ with $`I(n,e,1)\ge r`$ when such an $`e`$ exists.
* Conjecture 5.4 asks for $`k^2`$ edges meeting a line when $`e\gt nk`$. Here $`k`$ measures the edge density. The crossing count requested in the preceding problem is a separate parameter.
* At $`n=2k+1`$ the complete graph has exactly $`nk`$ edges, so the strict premise first becomes feasible at $`n=2k+2`$. Retaining just $`nk+1`$ edges suffices for the lower bound. Conversely an example with $`nk`$ edges and no line meeting more than $`k(k+1)`$ proves the lower bound on $`f(n,k(k+1)+1)`$. It need not give a lower bound of $`nk+1`$ on $`f(n,k^2)`$.

N. Alon and M. A. Perles, *On the intersection of edges of a geometric graph by straight lines*, Discrete Mathematics **60** (1986), 75–90, <https://doi.org/10.1016/0012-365X(86)90004-X>. Page 75, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=1>, defines edges as a set of open segments and takes the maximum over unions of $`m`$ lines. We use $`m=1`$. Their $`I(n,e,1)`$ minimizes that maximum over drawings. Remark (2) on p. 84, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=10>, explicitly reads Conjecture 5.4 as $`I(n,nc+1,1)\ge c^2`$, with their $`c`$ equal to our $`k`$.

The convention about intersections matters. A line through a vertex of a polygon could count both incident sides if mere contacts with closed edges counted. For a square a diagonal would count all four sides. This would invalidate the polygon argument on p. 149. With open segments Section 1 explains how to perturb the line, even if it contains one of the edges. Several edges cut at a common interior point count separately.

## What Alon and Perles established

For clarity put $`e=n(a-1)+s`$, $`0\le s\lt n`$, and $`sa=nt+r`$, $`0\le r\lt n`$. Their equation (1.3) and its one-line specialization on p. 76, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=2>, give

```math
 h(n,e,1)=a(a-1)+2t+\min(2,\lceil r/a\rceil).
```

At $`e=nk+1`$ we have $`a=k+1`$, $`s=1`$, $`t=0`$, $`r=a`$, so the proposed value is $`k(k+1)+1`$. Taking $`s=0`$ gives $`k(k+1)`$ at $`e=nk`$.

Theorem 3.1, p. 77, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=3>, gives the upper examples. Theorem 5.1, p. 85, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=11>, determines the entire convex optimum. Their Conjecture 4.5 asks whether that optimum holds for unrestricted drawings at every admissible triple $`n,e,m`$. A lower bound proved only for convex drawings would leave the crucial minimization over vertex positions untreated.

Lemmas 4.1–4.2 and Corollary 4.3, pp. 80–81, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=6> and <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=7>, supply the separated-set splitting and partition into $`2p`$ parts by $`p`$ lines. Section 2 proves the needed form directly. With one line Theorem 4.4 becomes $`pC\ge e-S(n,2p)`$. In equation (2) this is exactly the case $`j=3p`$.

Theorems 4.6 and 4.7, p. 82, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8>, give several exact cases. At $`e=nk+1`$ the density condition of Theorem 4.6 for one line is $`2(k+1)\ge n`$. Among feasible orders this reaches $`n=2k+2`$. The two one-line intervals in Theorem 4.7 have different endpoints.

| Edge count | Range in Theorem 4.7 for an integer $`p\ge 1`$ | Exact value |
| --- | --- | --- |
| $`nk`$ | $`2pk-p+1\le n\le 2pk+3p-1`$ | $`k(k+1)`$ |
| $`nk+1`$ | $`2pk\le n\le 2p(k+1)`$ | $`k(k+1)+1`$ |

Remark (1) on p. 84, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=10>, also announces the formula for one line if $`e\le 3n/2`$, if $`n`$ is odd and $`e\ge n(n-3)/2`$, or if $`3\mid n`$ and $`e=n^2/3+1`$. At our feasible $`nk+1`$ these cover $`k=1`$, $`n=2k+3`$, and $`n=3k`$, respectively. The middle equivalence follows from $`n(n-3-2k)\le 2`$ and odd $`n\ge 2k+3`$. Remarks (2)–(3) give the $`nk+1`$ equality and the corresponding inverse threshold in the second interval of the table, in particular whenever $`n\ge 2k^2`$.

## When each inequality changes the integer answer

Fix **any** $`j=3p+d`$, $`p\ge 1`$, $`d\in\{1,2\}`$. Take $`k=3a`$ with $`a\ge p+1`$ and $`n=2ja`$. Then $`k\gt j`$ and $`3n=2jk`$. At $`e=nk+1`$, equation (14) reads

```math
 j\big(C-k(k+1)\big)\ge 3.
```

The convex example proves that the resulting integer bound is sharp. For every **other** index $`i\ge 3`$, the scalar bound (2) at that index permits $`C=k(k+1)`$. Indeed, for $`i\lt j`$ the largest possible upper endpoint $`2i(k+1)+2`$ is $`2(j-1)(k+1)+2=2jk-2(k-j)\lt 3n`$. For $`i\gt j`$ the smallest lower endpoint $`2ik-2`$ is $`2jk+2k-2\gt 3n`$. This compares the numerical implications of the inequalities on the same counts. It makes no claim about all methods for proving an individual sharp value.

For instance, taking $`a=2`$ with $`p=1`$ gives $`k=6`$. At $`n=16`$, $`e=97`$, equation (1) gives $`4C\ge171`$. At $`n=20`$, $`e=121`$, it gives $`5C\ge213`$. Each forces $`C\ge43`$. In the first example the Alon–Perles inequality $`tC\ge e-S(n,2t)`$ gives $`C\ge41`$ at $`t=1`$ and $`C\ge 73/2`$ at $`t=2`$. In the second it gives $`C\ge31`$ and $`C\ge81/2`$. For $`t\ge 3`$ the right side after division by $`t`$ is at most $`e/3`$, so the best lower bound from Theorem 4.4 after rounding in either example is 41.

## The two estimates on one pair of lines

The rows in Section 2 are labels assigned by successive cuts. In applying (4) to $`Y,Z`$ in Lemma 2, a vertex changing twice helps set the size of a row but remains a **change vertex** in the edge count. Counting it as an agreement there would lose the extra crossings needed by the proof.

For a direct check, here are the contributions of the average of two cuts to one edge. A change means an endpoint whose sign differs between the cuts. The next two columns are the contributions before deductions in (4) and (5), respectively.

| Type of edge | Average | $`e-\delta(T)/2`$ | $`\delta(T)/2`$ |
| --- | ---: | ---: | ---: |
| Two agreements, same sign | 0 | 1 | 0 |
| Two agreements, opposite signs | 1 | 1 | 0 |
| One change | $`1/2`$ | $`1/2`$ | $`1/2`$ |
| Two changes, same final sign | 0 | 0 | 1 |
| Two changes, opposite final signs | 1 | 0 | 1 |

The first row of the table requires the row cuts or the deduction $`P`$ in (4). The fourth row requires the same-sign pair deduction in (5). The second and fifth rows account for $`F`$ and the internal part of $`E`$. The remaining part of $`E`$ comes from row cuts on edges with one change.

### Why the selection rank works

In Lemma 2 the two lists have $`n+b`$ entries together. If the prefix contains masses $`u,v`$ in $`L_+,L_-`$, equality of $`u`$ and $`|L_-|-v`$ is equivalent to the prefix length being $`|L_-|`$. This length can differ from $`(n+b)/2`$ at odd $`n`$ when the two ranks are equal.

At a swap the common count belongs to $`\frac12\mathbb Z`$. A split double makes it a strict half-integer. An interchange of two singles at the boundary cannot jump from $`q-1/2`$ to $`q+1/2`$, since then the boundary would have to split a double at the same time. Two different vertices may tie in projection but three cannot. The only possible unit jumps therefore have integer endpoints. This is why an exact integer $`q`$ can be attained by a strict cut.

### Incidences at a vertex changing twice

For the notation in Lemma 2 take $`x\in O`$, sign $`z`$, row $`i`$. The sum $`\delta(O)`$ counts incidences. It counts an edge with both ends in $`O`$ twice. Split the other vertices into four classes.

| Final sign and comparison | Count left after using the indicated edges |
| --- | ---: |
| $`z`$, agrees between $`Y,Z`$ | At most $`q_i-c_i`$ after using the other rows in $`E`$ |
| $`z`$, changes between $`Y,Z`$ | $`t_z-1`$ other candidates, including all other vertices of $`O`$ |
| $`-z`$, agrees between $`X,Z`$ | Zero after using $`F`$ |
| $`-z`$, changes between $`X,Z`$ | At most $`D_{-z}-t_{-z}`$ after using the opposite last changes in $`E`$ |

The two comparisons in the first and last halves of the table use different pairs of lines. All vertices of $`O`$ have sign $`z`$, so every opposite last change really is an endpoint change. No subtracted edge is needed at a second vertex of $`O`$.

One can verify the cancellation in (6) by keeping row and endpoint contributions separate. The change in the row deduction after adding the row part of the incidence bound is

```math
 B(q_i-c_i)-B(q_i)+c_i(q_i-c_i)=-B(c_i).
```

The change on the terminal side after adding the rest of the incidence bound is

```math
 B(D_z-h)-B(D_z)+h(D_z-h-1+v_{-z}-v_z)
 =-B(h+1)+h(v_{-z}-v_z).
```

Both expressions are changes to a deduction, so their signs reverse in the lower bound. The rank difference is $`|Y^+|-|X^+|=v_+-v_-`$. At complementary median ranks the second contribution to the lower bound is at least $`B(h+1)-(n\bmod 2)h`$. This estimate is zero at odd $`n`$ and $`h=1`$. At equal ranks the signed correction vanishes identically. This explains why using equal ranks does not cost a unit, although it changes the nominal terminal sizes.

The condition $`pb\le n`$ on the second line of (8) ensures the chosen $`q`$ fits the sweep. Dropping the condition would require another justification. For example, $`n=12,b=10,p=3`$ gives $`N=11`$. Removing one part of an equitable four-part split of 11 leaves at least eight, whereas the upper limit on $`q`$ is six. This checks a limitation of the choice of quotas only. At $`b=n`$ the interval for $`q`$ can even be empty if $`n`$ is odd, which is why (8) treats that case by the ordinary median cut.

## From continuous sectors to strict cuts

J. G. Ceder, *Generalized sixpartite problems*, Boletín de la Sociedad Matemática Mexicana (2) **9** (1964), 28–32. The measure convention is on p. 28, <https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=1>. Theorem 3 on p. 30, <https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=3>, allows any three nonnegative masses summing to half the total, with the same masses in opposite sectors. Equality of all six masses would be insufficient for the two prescribed change sizes in Section 4.

The proof uses positive smooth densities so that a median of any fixed direction has a unique offset. An order reversal twice is impossible because the difference of two projections onto a turning normal is a nonzero sinusoid with consecutive zeros a half-turn apart. The resulting inclusion of mismatch sets is required on only **one** initial side for each comparison. Which side works may vary. The equality of the two mismatch masses by bisection then gives monotonicity for the whole difference. This avoids assuming that individual points all cross a moving median only once.

The six patterns in (10) exclude $`+-+`$ and $`-+-`$, exactly the two patterns that would change twice. The first change occupies positions 2 and 5, the second positions 3 and 6. These are opposite pairs on the cycle. In odd order the three positive ranks can be checked from the signs of the rounding increments.

| Cut | Positive cells, starting at 1 | Sum of increments |
| --- | --- | ---: |
| $`X`$ | 1, 5, 6 | $`+1/2`$ |
| $`Y`$ | 1, 2, 6 | $`-1/2`$ |
| $`Z`$ | 1, 2, 3 | $`+1/2`$ |

An interval that loses half a unit still holds its previous integer demand, including a singleton of mass $`1/2`$ rounded to zero. The matching argument uses the entire set of sign-compatible cells of each point, which is an interval. The cells in which a particular point has positive limiting fractional mass might form a smaller set. Restricting to this smaller set would need a separate argument. Independent perturbations of the three limiting lines are allowed because no concurrence is required after assignment.

If a change has size zero, the corresponding two sign patterns of cuts agree at every vertex. If $`t_1+t_2=n`$, the two outer cuts have opposite signs at every vertex. Both degeneracies require even $`n`$ by parity and are included in the continuous argument and the assignment.

## Arithmetic of the three lists

A way to reconstruct the table in Section 6 is to let $`L=2p+2`$ for $`d=1`$ and $`L=2p`$ for $`d=2`$. These are the numbers of parts for the endpoint pair. For $`r`$ large parts in total, choose

```math
 T=\max\left(\left\lfloor\frac{r+1}3\right\rfloor,
              \left\lceil\frac{r-L}2\right\rceil\right),
 \qquad z_1=\lfloor T/2\rfloor,\quad z_2=\lceil T/2\rceil .
```

The first candidate for $`T`$ puts about a third of the large parts in each list. The second enforces the endpoint capacity $`w=r-2T\le L`$. For $`r=6a+s`$ the first candidate gives $`T-2a`$ equal to $`0,0,1,1,1,2`$, respectively, as $`s`$ runs from zero to five. Thus $`w-2a`$ is $`0,1,0,1,2,1`$. If $`a\lt p`$ this fits. If $`a=p`$, only $`d=2`$, $`s=1,3`$ require increasing $`T`$, in each case by one. This yields precisely the two replacement rows.

At $`d=2,Q=2,r=6p+1`$ the replacement gives $`u_1=1,u_2=-5`$. Then $`t_1=1,t_2=3`$, so a claim that both changes always have size at most $`Q`$ would be false. The actual requirements are $`t_1+t_2\le n`$ and $`pt_i\le n`$, and $`n=6p+3`$ suffices. At $`d=1`$ the requirement $`b\le 2Q`$ controls both ends of the interval in (9). This is the point where the two choices of $`d`$ use different parts of the arithmetic.

## Limits of the conclusion

Theorem 1 is an unconditional lower bound on a maximum over **one** line. The auxiliary lines need not be chosen simultaneously in the three applications. Each individual cut crosses at most $`C`$ edges, so summing the estimates remains valid even when some cuts coincide or several lines cross the same edge. No lower bound for the union of a prescribed collection of lines is being asserted.

Section 7 exhibits a family on which all of (2) together fail to force $`k^2`$. The convex construction there witnesses sharpness only in the indicated ranges. The proof supplies neither an obstruction to stronger estimates outside those ranges nor the full inverse function.

OpenAI Codex wrote these checks. Separate OpenAI Codex readings examined the degree argument through (7)–(8), its equal-rank version and the rounding leading to (1). Their scope was the underlying arguments. These notes do not certify a formal proof or establish priority.

## Checks on the companion arguments

Independent OpenAI Codex reviews of the sparse bound checked the angular decomposition, the two cases of width seven with $`m=24,26`$, the endpoint $`m=23`$ and the sharp convex example. The two width-seven cases had been omitted in an earlier calculation. Section 10 of the [sparse argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/SPARSE.md) includes both.

Three separate reviews of the [six-cut argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/SIX-CUTS.md) checked the dense sweep and first fractional orders, the incidence counts for returning vertices and both corrections for matched pairs, and the two rational estimates with their integer thresholds. At $`k=404`$ and $`n=1699`$ the final scaled margin is $`6267`$. At $`k=405`$ and $`n=1703`$ the same calculation gives $`-1187`$. That sign identifies a limitation of the estimate and gives no counterexample to the conjecture. These reviews concern the written proof. The [Lean proof of Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/README.md#external-lean-proof-of-the-mission-goal) was checked separately.
