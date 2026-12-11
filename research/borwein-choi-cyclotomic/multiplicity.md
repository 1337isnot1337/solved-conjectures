# Counting the seven odd prime factors with multiplicity

**Partial theorem.** Every cyclotomic Littlewood polynomial of length $`2^tM`$, where $`t\ge0`$, $`M`$ is odd and $`\Omega(M)\le7`$, has the Borwein–Choi factorization. Here $`\Omega`$ counts prime factors **with multiplicity** and $`\omega`$ counts distinct primes.

This extends [the squarefree argument](common.md). As in the preceding notes, [F](https://doi.org/10.5281/zenodo.24850536) denotes Kevin Fathi's 4 December preprint. We use its Corollary 9.6 for $`\Omega(M)\le6`$ and Theorem 1.3 for $`\omega(M)\le4`$. At seven distinct primes we have [the squarefree result](common.md). At five distinct primes with one prime cubed, Theorem 3.25 applies if the smallest prime occurs once, and Theorem H.17 applies otherwise. Indeed in the former case one of the second and third primes occurs once, and in the latter both do. Thus we need only consider

```math
\Omega(M)=7,\qquad 5\le\omega(M)\le6,\qquad p^3\nmid M\quad(p\text{ prime}).
```

We prove a first block after normalization. The odd-length theorem starts induction, and twice odd length is F, Theorem 3.1. An odd prime contraction reduces $`\Omega`$, while a binary contraction reduces $`t`$.

## A comparison valid below the top

Suppose a normalized word without a first block exists. Keep the [tower notation and transfer rules](free.md). Consider any free even row with odd jumps which agrees through $`2h+1`$, where $`h`$ is the least shared divisor for the row and its reflection. Let $`U`$ be the upper odd jumping divisors, $`a=\min U`$ and $`Q`$ the common odd primes of the lower row. Call a divisor outside $`Q`$ if it is prime to every member of $`Q`$. The first jump $`a`$ is outside $`Q`$. Every jumping divisor outside $`Q`$ still has a divisor at least $`h`$ after deleting any two of its prime factors, counted with multiplicity. In fact one can avoid the two corresponding prime grids entirely in the lower row. This requires at least three **distinct** primes in each such jump. Writing $`A_1>A_2`$ for the two largest full prime powers in $`a`$ gives

```math
a\ge h A_1 A_2,\qquad A_1 A_2\ge35.
```

We claim that the lower row changes at $`h`$ or $`2h`$. Suppose both are silent. As in [the free-row argument](free.md), the minimum is interior, $`J>0`$ and F, (H.2), requires at least $`J`$ qualifying pairs. In particular $`h\nmid\gcd U`$. Lower positions of odd gcd $`h`$ are therefore silent. If $`Q`$ is nonempty the jumping divisors outside $`Q`$ have gcd one, so the claimed lower change would itself be impossible.

For a qualifying pair retain the group $`G,e`$, dyadic gcd, distance $`d`$ and second jumping divisor $`f`$ of [the original count](seven.md). In particular

```math
h=\gcd(G,e),\quad d=\gcd(G,f),\quad
h\lt d\lt2h,\quad c=\gcd(e,f)\mid 2h-d.
```

Any one of $`e/c,f/c`$ that is outside $`Q`$ needs at least three distinct primes, since its grids cover the lower degrees. Put

```math
V=e/h,\quad L=M/\mathrm{lcm}(G,e),\quad
z=\gcd(V,f/d),\quad R=f/(dz).
```

Comparing prime exponents gives $`c=z\gcd(h,d)`$ and $`R\mid L`$. More explicitly the exponent in $`R`$ is the positive part of that in $`f`$ minus the maximum of those in $`G,e`$. Thus

```math
g+v+m=7,\qquad g=\Omega(G),\quad v=\Omega(V),\quad m=\Omega(L).
```

### Residue weights

The comparison with $`J`$ now has to account for a possible second power. For one direction and a fixed distance, keep $`G,e`$ and the dyadic gcd. The numerator counts possible $`k`$ with upper gcd $`e`$ at $`k+\varepsilon h`$, and the witnesses have that gcd at $`2k'+h`$. The witness normally has odd gcd $`h`$ at $`k'+h`$. We can allow odd gcd $`3h`$ as well when it divides $`M`$. It is below $`a`$, and some upper jumping divisor misses a prime power of $`h`$. If that power is a power of three it is still missing in the gcd with $`3h`$. Otherwise the new gcd is at most $`3h/5`$. So the lower bit also vanishes.

At a prime $`p`$ write $`i,j`$ for its exponents in $`G,e`$, and $`B`$ for its exponent in $`M`$. If $`p\nmid L`$ the ratio contributed is one or less. Halving the coordinate, with the sign chosen for the direction, preserves the required gcd data. For $`p\mid L`$ the following are upper bounds. A requirement of one or two powers refers to the exponent required in $`R`$.

| Occurrences in $`L`$ | No requirement | One power | Two powers |
| --- | --- | --- | --- |
| One, $`p>3`$ | $`(p-2)/(p-3)`$ | $`1/(p-3)`$ | — |
| One, $`p=3`$ | 1 | 1 | — |
| Two, $`p>3`$ | $`(p-2)/(p-3)`$ | $`1/(p-3)`$ | $`1/(p(p-3))`$ |
| Two, $`p=3`$ | $`3/2`$ | $`3/2`$ | $`1/2`$ |

Indeed for $`i=j\lt B`$, after dividing by $`p^i`$ there are $`p-2`$ choices of the next digit in the numerator, excluding zero and the residue that would enlarge $`e`$. There are $`p-3`$ in the witness, as in F, Theorem H.20. Each required power prescribes one digit successively by $`2k+\varepsilon d`$. At three retain the otherwise excluded residue making $`k'+h`$ divisible by one more power, but not two more. When two powers remain this leaves two lifts out of three. When $`i\ne j`$ and one power remains, we get the better bounds one and $`1/(p-1)`$. If $`i>j`$, all nonzero choices after removing $`p^i`$ are available in the witness. If $`j>i`$ we have $`i=0,j=1,B=2`$. Fixing the exact valuation at the upper endpoint leaves $`p-1`$ lifts in either count, and a required second power in $`f`$ prescribes one lift. This proves the table.

Multiply the local factors, sum over admissible prescriptions and multiply by two for directions. The witness groups remain disjoint since $`G,e`$ and the dyadic gcd are recovered. We next show the resulting ratio is strictly below one, with one possible equality group treated explicitly.

## No common lower prime

Suppose $`Q`$ is empty. The coprime quotients $`e/c,f/c`$ each need three distinct primes. Hence there are six distinct primes, the quotients each use three, and just one prime is repeated in $`M`$. Each of $`e,f`$ has three or four prime factors counted with multiplicity. When $`c>1`$ both have four and $`c`$ is prime. For a three-factor jump every prime is at least $`h`$, and for four factors every pair has product at least $`h`$. In either case if the jump has just three distinct prime divisors, each of their full powers in the jump is at least $`h`$, by avoiding the other two.

### Three factors in $`e`$

Here $`c=1`$, $`h`$ is prime and $`v=2`$. The distance divides $`G/h`$. A three-factor $`f`$ requires a prime distance, and even for a four-factor $`f`$ we have $`\Omega(d)\le2`$, since any three factors have product at least $`3h`$. Consequently $`f/d=R`$ uses at least two factors of $`L`$. Since $`G`$ contains both $`h,d`$, this leaves $`m=2,3`$.

For $`m=3`$, $`G/h`$ is prime and fixes the distance. If $`L`$ is squarefree, summing over the prescribed pairs gives at most $`17/32`$ as in [the squarefree count](free.md) when three is absent. If three is present, a three-factor $`f`$ cannot use it, since either $`h>3`$ or three already divides $`e`$. A four-factor $`f`$ must prescribe all three. Prescribing both larger primes therefore suffices, at cost at most $`2/(2\cdot4)`$.

If $`L=p^2r`$ with $`p,r`$ different primes, $`R`$ needs both prime labels because $`f`$ has three distinct primes. When both are at least five the ratio is again at most $`2/(2\cdot4)`$. A simple factor $`r=3`$ is impossible by the full-power bound on a jump with just three distinct primes and by coprimality with $`e`$. For $`p=3`$ both powers are required by that same bound, so the ratio is at most $`2(1/2)/(r-3)\le1/2`$.

For $`m=2`$, $`R=L`$ and both factors are required. These are distinct. Indeed with a prime distance, $`f`$ needs three distinct primes. With $`d=uv`$ for different primes $`u,v`$, both are below $`h`$. Then all four factors of $`f`$ must be distinct, since a repetition would either leave one of these small primes simple in a jump on three primes or yield fewer than three distinct primes. With $`d=u^2`$, the other two factors of $`f`$ must be different from one another and from $`u`$ to reach three distinct primes. At most two distances are possible among divisors of $`G/h`$ with $`\Omega(G/h)=2`$. The ratio is at most $`4/(2\cdot4)`$ unless three occurs. Then $`f`$ has four factors, so the sole distance is $`G/h`$. The other exterior factor cannot be five. That would give $`h\le15`$, whereas the distance is a product of two primes at least seven. Hence the bound is at most $`2/4`$.

### Four factors in $`e`$

Here $`\mathrm{lcm}(e,f)=M`$ because $`\Omega(f/c)\ge3`$. Put $`D=G/h`$. Taking valuations gives

```math
f/c=DL,\qquad R=L,\qquad d=D\gcd(h,d).
```

Indeed $`G\mid\mathrm{lcm}(e,f)`$, so the excess exponent of $`G`$ over $`e`$ is exactly the excess of $`d`$ over $`\gcd(h,d)`$. The product $`DL`$ is squarefree on three prime labels. In particular all exterior factors are prescribed. Distances $`D`$ and $`cD`$ with $`c>1`$ cannot coexist.

If $`d=cD`$ with $`c>1`$, write $`h=cx`$. Then $`x`$ is prime by incomparability and the pair bound on $`e`$. Each prime of $`f/c`$ exceeds $`x`$ by the pair bound applied with $`c`$ and by $`\gcd(h/c,f/c)=1`$. Thus $`x\lt D\lt2x`$ forces $`D`$ prime. Both remaining factors of $`f/c`$ are at least seven, since for $`x=3`$ five is already $`D`$. With at most two choices of $`c`$ dividing $`h`$ the bound is at most $`4/(4\cdot8)`$.

Take $`d=D`$, so $`\gcd(h,f)=1`$. Again $`\Omega(D)\le2`$. If $`D=uv`$ for primes $`u\lt v`$, $`L=r`$ is prime and $`f=uvrc`$ has four distinct factors by the preceding argument with $`u,v\lt h`$. Now $`ur\ge h`$ and $`uv\lt2h`$ give $`v\lt2r`$. As in [the squarefree argument](free.md), $`r=3`$ leaves no pair, and $`r=5`$ forces $`D=21`$ and $`h=11,13`$. Neither $`2h-21=1`$ nor $`2h-21=5`$ gives a prime $`c`$ distinct from $`r`$. Thus $`r\ge7`$ and the bound is at most $`2/4`$.

For prime $`D`$, $`L`$ consists of two different primes, giving at most $`1/2`$ except at $`L=15`$. If either of three or five has already occurred in $`G`$ or $`e`$, it cannot occur in both by $`\gcd(h,f)=1`$. The improved factor $`1/(p-1)`$ then gives strict inequality. Otherwise the [extra witness calculation](free.md) applies. Indeed $`h>5`$, $`h\le15`$, $`\gcd(h,15)=1`$ and $`c`$ is a prime different from three and five dividing $`2h-D`$. This forces $`h=13,D=19,c=7`$. The added choice $`k'=-h`$ modulo five gives odd gcd $`15h`$ at $`k'+h`$. If the lower bit there vanishes we gain a witness. Otherwise its lower type, with $`G'=15h`$ and the same $`e`$, gives a group with a positive witness count and strict saving, since $`\gcd(G',e)=h`$ and $`M/\mathrm{lcm}(G',e)=19`$. This proves a strict total bound.

## A common lower prime

Now $`Q`$ is nonempty. Every occupied lower degree has at least two distinct primes outside $`Q`$. Even on removing one outside prime power its outside part is at least $`h`$, by using an outside jump missing that prime.

The jump $`a`$ has at most four distinct prime divisors. Indeed five would use all available outside primes, with at most one repeated. An outside jump missing the largest prime would then be smaller than $`a`$, since even an extra occurrence of a smaller prime cannot compensate. Partition the full prime powers of $`a`$ into two sets of size at most two. The products are coprime and each at least $`h`$ by avoidance, so

```math
a>h^2,\qquad V>h,\qquad R>1.
```

For the last inequality use $`f\ge a`$ and $`dz\le d(2h-d)\lt h^2`$. Thus $`g\ge3`$ and $`1\le m\le3`$. For $`h>3`$ we have $`A_1 A_2\ge63`$. In fact a jump on three primes needs each full power at least $`h`$, and on four it has two largest powers at least eleven and seven. Below 77 the only possibility is $`a=5\cdot7\cdot9=315`$, $`h=5`$. At 77 we have $`a\mid3\cdot5\cdot7\cdot11`$ and $`h\le15`$.

The possible distances together with $`h`$ form an antichain among the divisors of $`G`$. Map a divisor to an ordinary subset of the $`g`$ prime occurrences by using an initial segment for each prime. By Sperner's inequality there are at most two, five and nine distances for $`g=3,4,5`$, respectively. For $`g=3`$ we have $`G=qxy`$, $`Q=\{q\}`$ and $`x,y\ge h`$ by removal, so $`h,d`$ are prime.

### Three factors in $`L`$

Here $`g=3,v=1`$. The jump $`e=hV`$ uses at most two primes so it contains $`q`$ and $`h=q`$. The distance is $`x`$ or $`y`$, and $`z=1`$ because $`V`$ is prime and exceeds $`h`$. Thus $`f=dR`$ is outside $`Q`$ and requires two distinct primes from $`L`$ different from $`d`$.

For squarefree $`L`$ with primes at least seven the bound is $`15/32`$ as in [the first count](seven.md). If three is present it cannot be used in a three-factor $`f`$, since $`h=q`$ and $`f`$ misses $`q`$. A four-factor $`f`$ requires all three exterior factors. Prescribing both larger primes gives at most $`4/(2\cdot4)`$. The same reasoning with five smallest gives at most $`4(3/2)/(4\cdot8)`$ when $`h\ge5`$. At $`h=3`$ only the distance five occurs, and summing over all pairs gives at most $`17/32`$.

For $`L=p^2r`$, $`p,r`$ distinct, both primes are required, giving at most $`4/(2\cdot4)`$ if both are at least five. The case $`r=3`$ is impossible by the full-power bound. At $`p=3`$ we have $`h>3`$ since $`q`$ already occurs in $`G`$, and both powers are required. Here $`r\ge7`$ since $`r\ge h`$ and $`r\ne q`$. The ratio is at most $`4(1/2)/4`$.

### Two factors in $`L`$ with $`z=1`$ throughout the group

We have $`g\le4`$ and $`R>A_1 A_2/2`$. At $`h=3`$ the only distance is five, and $`R>35/2`$. Otherwise $`R>63/2`$.

If $`L=p^2`$, the case $`p=3`$ is impossible. For $`h=3`$ and $`p\le17`$ both powers are required and the ratio is at most $`2/(5\cdot2)`$. For $`p\ge19`$ one power gives at most $`2/16`$. For $`h>3`$, $`p\ge7`$ is necessary, and through $`p=31`$ two powers are required, giving at most $`10/(7\cdot4)`$. Larger primes give at most $`10/34`$.

Write $`L=rs`$ with primes $`r\lt s`$. At $`h=3`$ and $`r=3,5`$, $`s\ge7`$ is required. Prescribing $`s`$ gives at most $`2(3/2)/4`$. For $`r\ge7`$ count the pair and allow two possible singleton prescriptions of size at least nineteen, giving at most $`2/(4\cdot8)+4(5/4)/16`$.

Take $`h>3`$. If $`s\ge37`$, any possible $`R`$ uses a prime at least 37. Two choices give at most $`10\cdot2(3/2)/34`$. Otherwise both primes are needed.

- For $`r\ge7`$ the bound is $`10/(4\cdot8)`$. For $`r=5,s\ge11`$ it is $`10/(2\cdot8)`$. At $`r=5,s=7`$, $`A_1 A_2\lt70`$ forces $`h=5`$ with at most two distances, giving $`4/(2\cdot4)`$.
- For $`r=3`$ we need $`s\ge11`$. From seventeen on the bound is $`10/14`$. At eleven we again need $`h=5`$, giving $`4/8`$. At thirteen we have $`A_1 A_2\lt78`$, so $`h\le15`$. There are at most four distances. Indeed equality in the four-element Sperner bound would require all six pairs, by counting maximal chains. These must be six distinct divisors, so the primes would all be different. Then the largest pair is at least 77, too large. This gives $`8/10`$.

### Two factors in $`L`$ with some $`z>1`$

Now $`g=3,v=2`$ since $`V>h>z`$. As before $`G=qxy`$, and $`h,d`$ are prime. If $`h\ne q`$, then $`e`$ is outside $`Q`$ with just three factors, each at least $`h`$, excluding $`z>1`$. Thus $`h=q`$. For the entire group, $`d=x`$ or $`y`$ and $`f/c=dR`$ needs three distinct primes. Hence $`L=R=rs`$ with primes $`r\lt s`$ different from $`d`$.

This gives at most $`4/(2\cdot4)`$ when $`r\ge5`$ and at most $`4/8`$ when $`r=3,s\ge11`$. If $`r=3`$ and $`s=5,7`$, then $`h>s`$. Indeed $`q`$ is neither $`3`$ nor $`s`$, and $`h=5,s=7`$ would require the prime distance seven, excluded. Both small primes are below $`h`$ so $`f`$ must have four distinct prime factors by the full-power bound. Neither three nor $`s`$ can occur in $`G`$ or $`e`$, as $`\gcd(G,f)=d`$ and $`\gcd(e,f)=z`$.

As in [the common-prime count](common.md), the additional witness residue at $`s`$ gives odd gcd $`3sh`$ at $`k'+h`$. This is below $`a`$ and silent below by the outside removal bound. The ratio becomes at most $`4/(s-2)`$, sufficient for seven. At five the pair bound in $`f`$ gives $`h\le15`$ and the same small-divisor calculation as for $`L=15`$ above leaves just $`h=13,d=19,z=7`$. We obtain $`2/3`$.

### One factor in $`L`$

Let $`L=r`$ be prime. Then $`R=r`$. For $`r\ge23`$ the ratio is at most $`18/(r-3)\lt1`$. If $`r\le19`$ every contribution must have $`z>1`$. Indeed $`z=1`$ would require $`h=3`$ by $`R>A_1 A_2/2`$ in that case, and then $`f=5r\lt105`$. Thus $`h>3`$ and $`v\ge2`$. We will use

```math
A_1 A_2\lt rh,\qquad A_1 A_2\lt 2rz,
```

since $`h A_1 A_2\le a\le f=dzr`$, $`dz\lt h^2`$ and $`d\lt2h`$. At $`r=3,5`$ these inequalities exclude every prime at least $`h`$ from $`a`$, because $`A_2\ge5`$. They also exclude an $`a`$ on just three primes, since that would give $`A_1 A_2\ge h^2`$.

**Case $`g=3,v=3`$.** We have $`G=qxy`$ with $`x,y\ge h`$. As $`h,d`$ are different primes, $`f/c=dr`$ cannot be outside $`Q`$, so $`d=q`$. Just one distance gives at most $`2/(r-3)`$ for $`r\ge7`$. At $`r=3,5`$, excluding both $`x,y`$ leaves at most three distinct primes outside $`Q`$ for $`a`$, impossible.

**Case $`g=4,v=2`$.** Here $`z`$ is prime, since it properly divides the two-factor $`V`$. If $`G`$ has only three distinct prime divisors, they are one common prime $`q`$ and two outside primes whose full powers in $`G`$ are both at least $`h`$. Each of $`h,d`$ must be divisible by $`q`$. Otherwise the corresponding quotient $`e/c`$ or $`f/c`$ is outside $`Q`$, and would need two distinct primes from $`h`$ or $`d`$ respectively, since $`V/z`$ and $`r`$ are single primes. But using both outside primes costs at least $`3h`$, since one is simple in $`G`$. Nor can the simple outside prime be used together with $`q`$. The available divisors containing $`q`$ below $`2h`$ are now comparable, impossible.

Suppose then $`G`$ is squarefree. If two primes are common below, its other two primes are at least $`h`$. Neither outside prime can occur with any other in $`h`$ or $`d`$, or occur alone by the same quotient argument. Hence $`h,d`$ are the two common primes, in a fixed order. This gives just one distance for $`r\ge7`$ and leaves too few primes for $`a`$ at $`r=3,5`$.

Finally let $`G=qxyw`$ where $`Q=\{q\}`$ and $`x\lt y\lt w`$. Each outside pair has product at least $`h`$. If $`q`$ divides both $`h,d`$, each has at most one outside prime. Thus both quotients $`e/c,f/c`$ use at most two prime factors each, so both need $`q`$, violating coprimality. If $`q`$ divides neither, both quotients need three distinct outside primes, six in all. Exactly one of $`h,d`$ contains $`q`$.

- Suppose $`q\mid h`$. The quotient $`f/c`$ needs three outside primes. Thus $`d`$ uses two outside primes not dividing $`h`$, and cannot use all three by the pair bound in $`G`$. Write $`d=uv`$ with primes $`u\lt v`$. The outside jump $`f=uvzr`$ must have four distinct prime factors since $`u,v\lt h`$. As above, $`ur\ge h`$ gives $`v\lt2r`$, ruling out $`r=3,5`$. For $`r=7`$ the [pair table](common.md) gives at most one distance if $`h=q`$, since $`h`$ is distinct from $`u,v,r`$. If $`h`$ is composite there is just one possible pair avoiding it. The bound is $`2/4`$. For $`r\ge11`$ there are at most three pairs, giving $`6/(r-3)`$.
- Suppose $`q\mid d`$. The quotient $`e/c`$ needs two outside primes from $`h`$ not dividing $`d`$. Thus $`h=xy`$ by the pair bound in $`G`$, and $`d=q`$ or $`qw`$. At most one works, sufficient for $`r\ge7`$.

In the last case take $`r=3,5`$. Write $`V=zb`$. The outside jump $`e=xyzb`$ has four distinct factors since $`x,y\lt h`$, and the pair bound gives $`z,b>y`$. Neither $`z`$ nor $`b`$ is $`w`$ since $`\gcd(G,e)=h`$. Thus $`q,x,y,w,z,b`$ exhaust the six available labels. Now $`r`$ cannot be $`x,y`$ because neither divides $`d`$, so $`r=q`$, $`y\ge7`$ and $`w\ge11`$. In particular $`d=qw`$. Only $`q`$ is repeated in $`M`$. Since $`a`$ has at least four distinct prime factors and omits $`q=3`$ or $`5`$, $`A_2\ge11`$. We obtain $`A_1\lt z`$ from $`A_1 A_2\lt2rz`$, so $`a=xywb`$.

Use F, Lemma 6.4, in the flat row, with lower grid $`q`$ and divisor $`w`$ of its first jump. Freeness supplies a departure from the $`w`$-grid. The lemma and its proof give an odd Euler index $`j>a`$ dividing $`M`$ and missing $`q,w`$, with a lower change at $`(j\pm a)/2`$ for one sign. Necessarily $`z\mid j`$, since $`xyb\lt a`$. Exactly one of $`j,a`$ contains $`z`$ and exactly one contains $`w`$. Thus

```math
\gcd(f,j\pm a)\le q^2\lt h
```

because $`f=q^2wz`$, $`w>2q`$ and $`qw\lt2h`$. This contradicts the definition of $`h`$ at that lower change.

All groups have now given a strict total deficit against $`J>0`$. This proves the claimed local comparison. In particular an upper free row with the required agreement and nonempty odd support cannot have any common odd prime below.

## Descent

At the top the only-even case would give a binary block, so we have odd jumps and agreement at every distance. The comparison gives a change at $`h`$ or $`2h`$ in $`D_1`$ and $`D_1`$ is free. Thus $`h\mid\gcd U`$ and $`h\mid315`$ by F, Theorem 3.13. By the transfer and lifting rules in [the squarefree descent](free.md) and F, Theorem H.23, $`D_1`$ agrees through $`h`$ and $`h`$ is a first odd jump in $`D_1`$ or $`D_2`$. As there, a prime power in $`D_2`$ is impossible by F, Theorem 3.5. A first odd jump in $`D_1`$ needs three distinct primes by freeness and agreement through three. Thus $`h\ge15`$, giving agreement through three in $`D_2`$ too. If $`D_2`$ is free its first jump likewise needs three primes. If it has a common odd prime, $`D_1`$ has odd jumps and the outside gcd-one family forces two additional outside primes in every change in $`D_2`$. Hence

```math
h=105\quad\text{or}\quad315.
```

If $`D_1`$ jumps at $`h`$, this first jump misses all common primes of $`D_2`$. Avoiding five and seven there bounds the least shared divisor from $`D_1`$ by nine. The local comparison applies since $`D_1`$ agrees through at least 105. It forces a change with odd gcd a prime power in $`D_2`$, impossible. Therefore $`D_2`$ jumps first at $`h`$.

If $`D_2`$ has a common prime, exactly one of three, five and seven is common because of the two outside primes. Use an outside jump in $`D_1`$ missing one of the two outside primes of $`h`$. Meeting $`h`$ again gives least shared divisor at most nine, so the same comparison excludes this case. Thus $`D_2`$ is free. In particular it is an even row and $`D_3`$ exists.

If $`D_1`$ has odd jumps, write $`u`$ for its least shared divisor with $`D_2`$. The same argument excludes $`u\lt7`$. By transfer, or repetition in the absence of odd jumps, $`D_2`$ agrees through seven. Thus $`D_3`$ agrees through three. If $`u\lt19`$, the comparison forces a change at $`u`$ or $`2u`$ in $`D_2`$. By the even-position rule $`u`$ must be an odd jump in $`D_2`$ or $`D_3`$. This precedes the first odd jump in $`D_2`$. In $`D_3`$ it is also impossible. A free $`D_3`$ needs three distinct primes already in its first odd jump. Otherwise the outside gcd-one family of $`D_2`$ requires at least three distinct primes in any change there. In either case the least possible such index is 105.

Consequently $`D_2`$ agrees through nineteen. Its first jump $`h`$ misses the common primes below it. Avoiding five and seven in $`D_3`$ gives a least shared divisor at most nine. The comparison again forces a prime-power odd gcd in $`D_3`$, contrary to F, Theorem 3.5. This finishes the induction and the partial theorem.
