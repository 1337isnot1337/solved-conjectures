# Completing the squarefree seven-prime case

**Theorem.** Let $`M`$ be a product of seven distinct odd primes. For every integer $`t\ge0`$, every cyclotomic Littlewood polynomial of length $`2^t M`$ has the Borwein–Choi factorization.

We continue [the arbitrary-height argument](free.md). All references F are to [Kevin Fathi's 4 December 2026 preprint](https://doi.org/10.5281/zenodo.24850536). In particular the signed count, witness construction, large first-jump reduction and signed departure test are from F. The remaining estimates below handle several small primes at once.

It suffices to force a constant first prime block after normalization. A binary contraction lowers $`t`$ and an odd contraction leaves six squarefree odd primes, covered by F, Theorem H.23. The odd-length case is the theorem of Borwein and Choi. Assume then that $`t\ge1`$ and that no such block exists. By [the necessary condition](free.md) the set $`Q`$ of common odd primes in the first lower boundary is nonempty.

## Parameters in one group

Retain $`h,G,e,f,d,S,m`$ from [the signed count](seven.md), grouping by $`G,e`$ and the full dyadic gcd as in [the previous note](free.md). An outside prime means a prime of $`M`$ outside $`Q`$. An exterior prime means a member of $`S`$, outside both $`G`$ and $`e`$. The smallest upper odd jumping divisor $`a`$ is prime to all of $`Q`$. The upper jumps prime to $`Q`$ have gcd one. Thus $`h\nmid\gcd U`$ and lower positions with odd gcd $`h`$ are silent. We have $`J>0`$ and need at least $`J`$ qualifying pairs by F, Lemma H.7.

Write $`A_1>A_2`$ for the two largest prime factors of $`a`$. By avoiding both grids below,

```math
a\ge h A_1 A_2,\qquad
A_1 A_2\ge35,\qquad A_1 A_2\ge77\quad\text{if }h>3.
```

For the last bound, $`a`$ has at least three primes. At three primes each is at least $`h`$, while at four or more the two largest are at least eleven and seven.

We may assume $`a>h^2`$ in the presence of a qualifying pair. This is the reduction in F, proof of Theorem H.25, which works also at the small primes. Indeed $`a`$ omits at least one outside prime, since otherwise a jumping divisor prime to $`Q`$ and missing one of its primes would be a smaller divisor. Thus it has at most five primes. Through four, split its primes into two parts of at most two, and avoid each part in turn below. Both complementary products are at least $`h`$, and equality in their product is impossible. At five, $`Q`$ is a singleton and F, Lemma H.24, excludes $`a\lt h^2`$ since $`\gcd(e,f)\lt h`$. Squarefreeness excludes equality.

Use the integers

```math
V=e/h,\qquad z=\gcd(V,f/d),\qquad R=f/(dz),\qquad
g=\omega(G),\quad v=\omega(V).
```

Here $`\omega`$ counts distinct prime factors. Since $`\gcd(G,e)=h`$, $`\gcd(G,f)=d`$ and $`M`$ is squarefree, we have $`\gcd(e,f)=z\gcd(h,d)`$. In particular

```math
V>h,\qquad z\mid 2h-d,\qquad f=dzR,\qquad R>1.
```

Indeed $`dz\le d(2h-d)\lt h^2\lt f`$. The primes of $`R`$ are exactly the exterior primes in $`f`$. Since $`G`$ contains $`Q`$ and at least two outside primes,

```math
g+v+m=7,\qquad g\ge3,\qquad v,m\ge1.
```

A further useful restriction is that if $`e/\gcd(e,f)`$ or $`f/\gcd(e,f)`$ is prime to $`Q`$, that quotient needs at least three prime factors. It meets every lower degree since the common part is below $`h`$, so F, Lemma A.7, applies. Also, removing any one outside prime from the outside part of $`G`$ leaves a product at least $`h`$. To see this, use a jumping divisor missing that prime and prime to $`Q`$.

For $`g=3,4,5`$ the number of possible distances in a group is at most $`2,5,9`$, respectively. As in F, (H.6), the distances and $`h`$ form a divisibility antichain in the divisors of $`G`$. These bounds follow from the middle binomial coefficient minus one. We use much smaller counts in several cases.

For each exterior prime $`p>3`$ the witness construction costs a factor $`1/(p-3)`$ if it is prescribed and $`(p-2)/(p-3)`$ otherwise. Multiply by two for the directions. At three replace both factors by one. Indeed, if three is exterior, all prime factors of $`h`$ exceed three. Allow $`3\mid k'+h`$ for witnesses. The upper bit at odd gcd $`3h`$ vanishes by the size of $`a`$. The lower bit vanishes because some upper jump misses a prime of $`h`$, meeting $`3h`$ in at most $`3h/5`$. This uses the small-prime modification of F, Theorem H.29. The remaining gcd and disjointness checks are unchanged.

## Groups with at least two exterior primes

### Three exterior primes

Here $`g=3,v=1`$. We have $`G=qxy`$ with $`Q=\{q\}`$ and $`x,y\ge h`$ by the removal restriction. Thus $`h`$ and $`d`$ are prime. Since $`e=hV`$ has just two primes it must contain $`q`$, so $`h=q`$. The distance is $`x`$ or $`y`$. Since $`V`$ is prime and exceeds $`h`$, $`z=1`$. Hence $`f=dR`$ is prime to $`Q`$ and requires at least two exterior primes.

If all three exterior primes are at least seven the bound $`15/32`$ of [the first count](seven.md) applies. Otherwise the smallest exterior prime is three or five and strictly below $`h`$. For $`h=3`$ the only distance would be five, already in $`G`$. A triple $`f`$ cannot use a prime below $`h`$, while a four-prime $`f`$ needs all three. Thus both larger exterior primes are prescribed. If three is exterior the ratio is at most $`4/(2\cdot4)`$. If five is the smallest it is at most $`4(3/2)/(4\cdot8)`$.

### Two exterior primes with $`z=1`$

Write $`S=\{r,s\}`$ with $`r\lt s`$. First bound groups in which every correction has $`z=1`$. Here $`R>A_1 A_2/2`$. For $`h=3`$ there is only the distance five, so both exterior primes are at least seven. Prescribing a pair or a singleton of size at least nineteen gives a ratio at most $`2/(4\cdot8)+4(5/4)/16\lt1`$.

For $`h>3`$ we need $`R>77/2`$. If $`r\ge7`$, allow five distances, either the pair or one of two singletons at least 41. This gives at most

```math
10\left(\frac1{4\cdot8}+\frac{2(5/4)}{38}\right)\lt1.
```

For $`r=5`$ we need $`s\ge11`$ and only $`s`$ can work alone. If $`s\lt41`$ the bound is $`10/(2\cdot8)`$. Otherwise simply prescribe $`s`$, giving $`10(3/2)/38`$.

For $`r=3`$ we need $`s\ge13`$, and prescribing $`s`$ suffices for the count. The bound $`10/(s-3)`$ is strict unless $`s=13`$. Then $`A_1 A_2\lt78`$ forces $`A_1 A_2=77`$ and $`a`$ divides $`3\cdot5\cdot7\cdot11`$. Thus $`h\le15`$. Since three is exterior, all divisors of $`G`$ below $`2h`$ other than one are prime. At most three distances remain, giving $`6/10`$.

### Two exterior primes with a possible nontrivial $`z`$

Now $`v\ge2`$, so $`g=3,v=2`$ and $`G=qxy`$ with $`x,y\ge h`$ as before. Both $`h,d`$ are prime. If $`h\ne q`$ then $`e`$ is a triple prime to $`Q`$, whose primes are at least $`h`$, excluding $`z>1`$. Thus $`h=q`$. For the entire group, $`d`$ is $`x`$ or $`y`$, and $`f/\gcd(e,f)=dR`$ must use three primes. Both exterior primes are prescribed.

For $`r\ge5`$ the bound is $`4/(2\cdot4)`$. For $`r=3,s\ge11`$ it is $`4/8`$. If $`r=3`$ and $`s=5`$ or $`7`$, allow both primes to divide $`k'+h`$ in the witness construction. The possible new odd gcd $`3sh`$ is below $`a`$, and cannot occur below since a lower degree with precisely the two outside primes $`3,s`$ would require both to be at least $`h>3`$. The bound becomes $`4/(s-2)`$, sufficient for seven.

At $`s=5`$ we show there is at most one distance. The jump $`f`$ cannot be a triple, since it uses three, below $`h`$. Thus $`f=15dz`$ with a shared prime $`z`$. The pair bound gives $`h\le15`$. Here $`h`$ is one of seven, eleven and thirteen. As in [the free-row calculation](free.md), a prime $`z`$ other than three and five dividing $`2h-d`$ with $`d`$ prime leaves only $`h=13,d=19`$. The resulting bound is $`2/3`$.

## One exterior prime

Now $`S=\{r\}`$ and necessarily $`R=r`$. The bound for $`r\ge23`$ is $`18/(r-3)\lt1`$. If the group allows only $`z=1`$, either $`h>3`$ forces $`r\ge41`$ or $`h=3`$ allows only one distance and $`r\ge19`$. We may therefore take $`r\le19`$ and $`z>1`$. Indeed in this range a contribution with $`z=1`$ would require $`h=3,d=5`$ and $`5r\ge a\ge105`$, impossible. We must have $`g=3,v=3`$ or $`g=4,v=2`$.

### Three primes in $`G`$

Again $`G=qxy`$, with $`x,y\ge h`$ and $`h,d`$ prime. If $`d\ne q`$, the quotient $`f/\gcd(e,f)=dr`$ is prime to $`Q`$ and too small in prime count. So $`d=q`$ and $`h`$ is one of $`x,y`$. The four-prime $`e`$ is prime to $`Q`$, so $`z`$ is a single prime, since the quotient $`e/z`$ needs three primes. There is just one distance, sufficient if $`r\ge7`$.

Suppose $`r=3`$ or $`5`$. Then $`h>r`$ since $`h=3`$ is impossible when $`z>1`$. From $`a\le qzr`$, $`z\mid 2h-q`$ we obtain

```math
A_1 A_2\lt rh,\qquad A_1 A_2\lt 2rz.
```

Neither $`x`$ nor $`y`$ can divide $`a`$ since $`A_2\ge5`$. This leaves the four primes in $`rV`$, including $`r,z\lt h`$. Any triple would contain a prime below $`h`$, hence all four divide $`a`$. Therefore $`7\le A_2\lt2r`$, forcing $`r=5,A_2=7`$. The three smaller primes of $`a`$ are three, five and seven. We need $`z=A_1`$, since otherwise $`A_1\lt10`$. The pair bound now gives $`11\le z\lt h\le15`$, hence $`z=11,h=13`$, forcing $`q=15`$, a contradiction.

### Four primes in $`G`$

Here $`V`$ has two prime factors, so $`z\lt h\lt V`$ is a single prime. If $`Q`$ has two members, the two outside primes in $`G`$ are at least $`h`$. Neither $`h`$ nor $`d`$ can be a single outside prime, since after removing the shared part the corresponding quotient would have at most two primes and be prime to $`Q`$. A product of an outside prime with another prime would be too large. Thus $`h,d`$ are the two common primes in a fixed order. One distance suffices for $`r\ge7`$. For $`r=3,5`$ the bound $`A_1 A_2\lt rh`$ excludes both outside primes of $`G`$ from $`a`$, leaving only $`rV`$, which cannot supply a triple as $`z\lt h`$.

It remains that $`Q=\{q\}`$. Write the outside primes of $`G`$ as $`x\lt y\lt w`$. Each pair has product at least $`h`$. We cannot have $`q\mid h,d`$. Otherwise $`h`$ contains at most one outside prime, so $`e/\gcd(e,f)`$ is prime to $`Q`$ and has at most two primes. Nor can both $`h,d`$ miss $`q`$, since the two disjoint quotients would need six outside primes in addition to $`z`$.

**First case, $`q\mid h`$.** The quotient $`f/\gcd(e,f)`$ is prime to $`Q`$, so $`d`$ must contain at least two outside primes not dividing $`h`$. It has exactly two since three would give at least $`3h`$. Thus $`d=uv`$ for outside primes $`u\lt v`$, $`f=uvzr`$ is a four-prime jump prime to $`Q`$, and $`ur\ge h`$ implies $`v\lt2r`$. For $`r=3,5`$ this is impossible by the calculation for a two-prime distance in [the free-row proof](free.md). At $`r\ge11`$ there are at most three pairs, giving $`6/(r-3)\lt1`$.

For $`r=7`$, there is just one pair if $`h`$ is composite, since only one pair avoids its outside prime. If $`h=q`$, then $`u,v`$ belong to $`\{3,5,11,13\}`$. The constraints $`uv/2\lt h\lt uv`$ and $`h\le7u`$ give the following possible odd primes other than seven and the pair itself.

| Pair | Possible $`h`$ |
| --- | --- |
| 3, 5 | 11, 13 |
| 3, 11 | 17, 19 |
| 3, 13 | none |
| 5, 11 | 29, 31 |
| 5, 13 | none |
| 11, 13 | 73 |

For fixed $`h`$ at most one distance remains. Its bound is $`2/4`$.

**Second case, $`q\mid d`$.** Since $`e/\gcd(e,f)`$ needs three primes and $`V/z`$ supplies just one, $`h`$ contains at least two outside primes not dividing $`d`$. The pair bound in $`G`$ forces $`h=xy`$, leaving $`d=q`$ or $`qw`$. At most one of these lies between $`h`$ and $`2h`$. It suffices to exclude $`r=3,5`$.

Write $`V=zb`$. The four-prime jump $`e=xyzb`$ is prime to $`Q`$, so $`z,b>y`$ by the pair bound applied with $`x`$. In particular $`y\ge7`$ since $`r`$ is three or five and $`x,y`$ are distinct from it. We have

```math
A_1 A_2\lt rh,\qquad A_1 A_2\lt 2rz
```

because $`a\le dzr`$ and $`dz\lt h^2`$. A triple for $`a`$ would require every prime to be at least $`h>r`$, impossible. In fact $`A_2\ge11`$. For five or more factors this is immediate, and with four factors $`A_2\le7`$ would force the pair three and five, whose product is below $`h=xy\ge21`$. Hence $`A_1\lt z`$ and $`a`$ omits $`z`$.

Put $`Y=\{y,w,b\}`$ and $`P_Y=ywb`$. The support available for $`a`$ is $`Y\cup\{x,r\}`$. Since $`rx\lt h`$, a four-prime jump cannot contain both $`x,r`$. We obtain

```math
a=A P_Y,\qquad A\in\{x,r,xr\}.
```

For each $`i\in Y`$ apply F, Corollary 6.5, with common prime $`q`$. It gives an active odd index $`c_i>a`$ missing $`q,i`$, satisfying $`c_i\equiv\pm a\pmod q`$ and $`\gcd(f,c_i\mp a)\ge h`$ with the matching sign. Here the activity comes from Lemma 6.4. Consequently $`c_i`$ is divisible by a jumping divisor by inversion of the odd jump bits. Any such divisor is at least $`a`$ and must contain $`z`$, since $`xr P_Y/i\lt a`$. It cannot be a triple since $`z\lt h`$. A four-prime jump cannot contain both $`x,r`$. Hence

```math
c_i=s_i z P_Y/i,\qquad s_i\in\{x,r,xr\}.
```

For $`d=q`$, cancellation gives $`Ai\equiv\pm s_i z\pmod q`$. The three distinct odd primes $`i`$ are below $`z\lt h\lt q`$. They give distinct classes up to sign modulo $`q`$, all different from that of $`z`$, because two positive odd numbers below the odd prime cannot sum to it. Thus the three $`s_i`$ are distinct and none can equal $`A`$. This is impossible.

For $`d=qw`$ take $`i=w`$. Exactly one of $`a,c_w`$ contains $`w`$, and exactly one contains $`z`$. Thus $`\gcd(f,c_w\mp a)\le rq\lt h`$, since $`w\ge11>2r`$ and $`qw\lt2h`$. This contradicts the signed conclusion.

Every group has now given strictly fewer qualifying pairs than its disjoint pool of witnesses. The total falls short of $`J>0`$, proving the theorem.
