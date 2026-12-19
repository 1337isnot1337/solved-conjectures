# Seven squarefree odd primes at arbitrary binary height

We continue [the signed count](seven.md), using the same notation and reference [F](https://doi.org/10.5281/zenodo.24850536).

**Necessary condition.** Let $`M`$ be the product of seven distinct odd primes. In a normalized cyclotomic sign word of length $`2^t M`$ without a constant first prime block, with $`t\ge1`$, an odd prime must divide every positive occupied degree of the first reflected boundary $`D_1`$.

The condition concerns a single reflection. A common prime below does not immediately give a prime block above. The point is that we can now use the signed divisor restrictions of F, Section 6, at every such height.

## Notation for a pair of rows

Use the reflection tower of F, Theorem 3.8. In each row $`D`$ the coefficients of $`D/(1-x)`$ are odd integers. Say that a row agrees through $`R`$ when the cyclic absolute differences of these integers equal those of their sign representatives modulo four for distances one through $`R`$. Call a row free, as in F, Theorem H.23, when no odd prime divides all its positive occupied degrees.

Here are the properties of this tower that we use. They apply under the assumption on the top word in the statement.

- Each row is flat, its coefficient at degree one is zero and its value at one is zero. The bottom odd row cannot be free by F, Lemma A.9. A free even row with odd jumps has even odd-Euler parity by the flat version of Theorem 2.3, as in Theorem 3.8. A row without odd jumps is the next one evaluated at $`x^2`$.
- Consider a free even row with odd jumps and agreement through three. By the opening argument of F, Theorem 3.19, using (3.3) and Lemma N.26, odd jumping divisors and lower changes intersect, so $`h\ge3`$. Let $`Q`$ be the set of common odd prime divisors in the next row. The first odd jump $`a`$ is prime to $`Q`$ by the grid identity, Lemma A.4. By Lemma A.7 a lower degree can avoid any two primes outside $`Q`$. Consequently any $`Q`$-free jump has at least three prime factors, and deleting its largest two leaves a product at least $`h`$. In particular $`a\ge35h`$, and $`h`$ is attained at an interior degree. If $`Q`$ is nonempty the $`Q`$-free jumping divisors have gcd one by Lemma 6.4 and its consequence. Thus each lower degree then has at least two primes outside $`Q`$.
- If the upper row agrees through $`2s-1`$ and $`s\le h`$, the lower row agrees through $`s`$. This is the cancellation below span $`2h`$ at the start of F, Lemma H.7, or the proof of Proposition H.37 using the actual least shared divisor. With no odd jumps, the same transfer holds without the bound on $`s`$ by repetition.
- Suppose in addition that the upper row agrees through $`2h+1`$, and that the lower positions $`h,2h`$ are silent. Then $`J>0`$ and at least $`J`$ qualifying pairs are required, by Lemma H.7 as applied in Theorem H.23. In particular some two upper jumping divisors have gcd below $`h`$. Thus $`h\nmid\gcd U`$, and every lower position of odd gcd $`h`$ is silent, since an occupied one would force every upper jump to be divisible by $`h`$.

Use $`G,e,f,d,S,m`$ from [the seven-prime proof](seven.md) for any qualifying pair. The grouping now retains the **full dyadic gcd** of the position with the lower length. The Chinese remainder calculation has the same ratios because the dyadic multiplicity is identical in the comparison group. It will be useful to put $`z=\gcd(e,f)`$. We always have

```math
\gcd(G,e)=h,\qquad \gcd(G,f)=d,\qquad
z\mid 2h-d,\qquad h\lt d\lt 2h.
```

The two numbers $`h,d`$ are incomparable under divisibility.

## Two local comparisons

In both comparisons assume upper agreement through $`2h+1`$.

**A common prime below and small $`h`$.** If $`Q\ne\varnothing`$ and $`h`$ is at most every prime outside $`Q`$, the following cases are impossible.

1. $`Q`$ is a singleton.
2. $`h=3`$ and every prime in $`Q`$ is greater than seven.

In the first case the proof in [the previous note](seven.md) applies verbatim after replacing the argument from the three pairs by the hypothesis on $`h`$. Indeed $`G`$ contains the common prime and two more primes, all jumps missing the common prime have at least three prime factors, and $`a\ge35h`$. These are all the inputs used after establishing the bound on $`h`$. In either case the lower positions $`h,2h`$ are silent, since an occupied one would make $`h`$ divide the gcd of the $`Q`$-free jumps. In the second case with at least two common primes, $`d=5`$, and $`e,f`$ are $`Q`$-free since $`G`$ contains $`Q`$. They are coprime since $`2h-d=1`$. They require six primes outside $`Q`$, of which at most five are available.

**No common prime below.** If $`Q=\varnothing`$, then a lower change at $`h`$ or $`2h`$ is forced.

Assume both positions are silent. For any qualifying pair, each of $`e/z,f/z`$ meets every lower degree in a prime, since $`z\lt h`$. With no common prime below, each quotient has at least three prime factors by Lemma A.7. Thus $`e,f`$ each have three or four prime factors. A three-prime jump has all its primes at least $`h`$. In a four-prime jump every two primes have product at least $`h`$, by avoiding the other two. If $`e,f`$ share a prime, both have four factors and $`z`$ is that one prime.

For a group with $`3\notin S`$ use (H.4) as before. When $`3\in S`$ and $`\gcd(h,f)=1`$, allow the witness position $`k'+h`$ to be divisible by three. At that prime there is one choice excluding zero and $`-h/2`$ for $`k'`$. The odd gcd at $`k'+h`$ is then $`3h`$. Its upper bit vanishes since $`3h\lt a`$, and its lower bit vanishes since it meets $`f`$ in at most three, below $`h`$. We may therefore replace the witness factor $`3-3`$ by one in these groups, as in F's small-prime variant in Theorem H.29. In all resulting ratios the numerator counts both directions.

### Three primes in the upper divisor at the even end

Suppose $`e`$ has three prime factors. Then $`z=1`$, $`h`$ is prime and the possible distances divide $`G/h`$. The other two primes of $`e`$ lie outside $`G`$, so $`m=5-\omega(G)`$. The primes of $`f/d`$ are in $`S`$. A triple $`f`$ has $`d`$ prime since all its primes are at least $`h`$. For a four-prime $`f`$, any product of three of its primes is at least $`3h`$, so $`d`$ contains at most two. In either case at least two primes of $`S`$ are required. Hence only $`m=2,3`$ are possible.

- If $`m=3`$, then $`G/h`$ is prime and fixes the distance. When three is not exterior, summing (H.4) over the three possible prescribed pairs gives at most $`2(9+5+3)/(2\cdot4\cdot8)=17/32`$, using the smallest possible exterior primes $`5,7,11`$. When three is exterior, a triple $`f`$ cannot use three because $`h>3`$. A four-prime $`f`$ must use all three exterior primes. Thus both primes other than three are prescribed and the ratio is at most $`2/(2\cdot4)=1/4`$.
- If $`m=2`$, both exterior primes are prescribed. At most two distances can occur, since $`G/h`$ has two prime factors and the interval cannot contain a proper divisor and a multiple. If three is absent the ratio is at most $`4/(2\cdot4)=1/2`$. If three is present, $`f`$ must have four factors and the distance must be the whole of $`G/h`$, giving only one choice. The other exterior prime cannot be five. Otherwise $`h\le15`$ by the pair bound in $`f`$, whereas $`d`$ is a product of two primes at least seven, above $`2h`$. The ratio is at most $`2/4=1/2`$.

### Four primes in the upper divisor at the even end

Now $`e`$ has four prime factors. Every prime outside $`e`$ belongs to $`f`$, since $`f/z`$ needs three primes. Put $`D=G/h`$. Then $`D>1`$ by incomparability and $`m=3-\omega(D)`$. Every exterior residue is prescribed. The possible distances are $`D`$ and $`zD`$ with $`z>1`$ a prime of $`h`$. The first option cannot coexist with any of the latter.

If $`d=zD`$ with $`z>1`$, write $`h=zx`$. Here $`x`$ is prime since $`h`$ is a proper divisor of $`e`$ and any product of three of its primes exceeds $`h`$. Every prime of $`f/z`$ exceeds $`x`$ by the pair bound with $`z`$. Thus $`x\lt D\lt 2x`$ forces $`D`$ prime. Both exterior primes are at least seven, since for $`x=3`$ the prime five is already $`D`$. There are at most two choices of $`z`$. The bound is $`4/(4\cdot8)=1/8`$.

It remains to consider $`d=D`$. Now $`\gcd(h,f)=1`$. We have $`\omega(D)\le2`$ by the pair bound in a four-prime $`f`$ or the single-prime bound in a triple $`f`$.

If $`D=uv`$ for primes $`u\lt v`$, the jump $`f`$ has four factors and $`z>1`$ lies outside $`G`$. Denote the unique exterior prime by $`r`$. From $`ur\ge h`$ and $`uv\lt2h`$ we obtain $`v\lt2r`$. For $`r=3`$ there are no two eligible primes. For $`r=5`$ they must be $`3,7`$, forcing $`21/2\lt h\le15`$. Since $`h`$ is odd and coprime to $`3\cdot5\cdot7`$, only 11 and 13 remain. Neither $`2h-21=1`$ nor $`2h-21=5`$ admits the required shared prime outside $`G`$ and different from $`r`$. Thus $`r\ge7`$ and the ratio is at most $`2/4`$.

If $`D`$ is prime there are two exterior primes. The ratio is at most $`1/2`$ unless $`S=\{3,5\}`$. In that last case the modified witnesses give ratio at most one. We show why equality cannot suffice.

Since the primes three and five both belong to $`f`$ and $`h>5`$, the divisor $`f`$ has four factors, so $`h\le15`$. The integer $`h`$ is one of $`7,11,13`$. The prime $`z`$ divides $`2h-D`$ and is different from three and five. At seven no such prime is smaller than $`h`$. At eleven it could only be seven, giving $`D=15`$. At thirteen it can be seven or eleven, giving $`D=19`$ or $`15`$. Thus only $`h=13,D=19`$ can contribute.

In this group the usual modified witnesses have $`\gcd(k'+h,M)=3h`$. Take also the choice $`k'=-h`$ modulo five, keeping the other coordinates and dyadic data fixed. The gcd becomes $`15h`$ and the upper bit there is still zero since $`a\ge35h`$. If the lower bit is zero this supplies an additional witness in the same group. If the lower bit is one, we have a lower change of odd gcd $`15h`$. Pair its type with the same $`e`$. The witness construction works with $`G'=15h`$, retaining the new lower change's dyadic gcd, because $`\gcd(G',e)=h`$ and the only remaining exterior prime is nineteen. This is a different group with a positive witness count and a strict ratio bound, whether or not it admits any correction.

In all cases the total is strictly below $`J`$. Indeed if no group approaches equality the strict group bounds suffice, and any group in the exceptional case supplies a strict saving somewhere. The witness sets are disjoint across groups, and $`J>0`$. This contradicts (H.2) and proves the second local comparison.

## Following the forced change

Suppose now that $`D_1`$ is free. We may take $`t\ge3`$ by F, Theorem 3.1 and [the height-two result](seven.md). At the top there is an odd jump since equal consecutive pairs would give a binary block. The second local comparison forces a lower change at $`h`$ or $`2h`$. This puts every upper odd jumping divisor on the $`h`$-grid, so $`h\mid315`$ by F, Theorem 3.13. The upper row agrees at all distances, and the transfer gives agreement through $`h`$ in $`D_1`$.

The even-index change rule in F, Section 2, makes $`h`$ an odd jump of $`D_1`$ or $`D_2`$. It is the first odd jump wherever it occurs. Indeed all interior changes in $`D_1`$ have odd gcd at least $`h`$ by the definition of the minimum. Each interior change in $`D_2`$ lifts to a change of the same odd gcd in $`D_1`$ by the argument of F, Theorem 3.5.

We recall the argument of F, Theorem H.23, identifying this divisor. In the free row $`D_1`$ a first odd jump has at least three prime factors. A prime in $`D_2`$ is excluded by Theorem 3.5. Hence $`h`$ is composite and at least fifteen. Transfer now gives agreement through three in $`D_2`$ as well, since the least shared divisor at $`D_1`$ is at least three when it has odd jumps. If $`D_2`$ is free, the same first-jump bound applies. If a prime is common to $`D_2`$, then $`D_1`$ has odd jumps, as otherwise it would inherit that prime. Each $`D_2`$ change then has at least two primes outside its common primes, by the gcd-one family at $`D_1`$. Thus $`h`$ has at least three primes. Its squarefreeness and $`h\mid315`$ give $`h=105`$.

First suppose $`D_1`$ jumps at 105. Its first jump is prime to the common primes of $`D_2`$. Avoiding five and seven in $`D_2`$ shows that the least shared divisor at $`D_1`$ is three. Agreement through seven is available. If $`D_2`$ has common primes they are greater than seven, contradicting the first comparison. If it is free, the second comparison forces a change at three or six in $`D_2`$, contrary to Theorem 3.5. Hence $`D_2`$ jumps at 105.

The row $`D_2`$ is free. Otherwise its common primes divide 105. At least two of the three primes of this jump must be outside the common primes. Thus exactly one prime is common. Write the other two as $`u\lt v`$. A jumping divisor of $`D_1`$ avoiding the common prime and $`v`$ exists by the gcd-one property. Meeting 105 gives an upper bound $`u`$ for the least shared divisor at $`D_1`$. This $`u`$ is the smallest prime outside the common prime, and $`u\le5`$. The first local comparison applies since $`D_1`$ agrees through 105, a contradiction.

Finally, if $`D_1`$ has odd jumps, its least shared divisor must be at least seven. A smaller value would be three or five, and the second comparison would force an impossible prime-power change in $`D_2`$ by Theorem 3.5. Consequently $`D_2`$ agrees through seven, by transfer or repetition if $`D_1`$ has no odd jumps. We have a free row jumping first at 105 with seven distances of agreement. Exactly as for $`D_1`$, avoiding five and seven one row below gives least shared divisor three. Either the common primes below are all greater than seven or there are none. The two local comparisons again give a contradiction, using Theorem 3.5 in $`D_3`$ in the latter case. This proves the necessary condition.
