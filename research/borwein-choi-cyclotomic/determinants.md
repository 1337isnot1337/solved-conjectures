# The maximum determinant for two fixed primes

This concludes the [graph lemma](two-small.md#proof-of-the-graph-lemma). Keep all its notation. In particular, a vertex $`cU`$ has rough part $`U`$, its fixed factor $`c`$ uses only primes of $`S`$, and $`|S|\le2`$. For a large rough part $`U`$ we sign each opposite vertex $`v`$ to make $`[U,v]>0`$. We use the equation

```math
 \sum_{(c,v):\, [cU,v]=\delta}\zeta_c^{\,s v^{-1}}=0
 \quad(s\text{ a unit modulo }D)
```

in characteristic two. The sum runs over maximizing pairs, so $`v`$ is coprime to $`cU`$. The root $`\zeta_c`$ has order $`c`$, with $`\zeta_1=1`$. When comparing sizes we use actual integer values sufficiently far out on the subsequence, keeping all order comparisons fixed by a further finite selection. A signed vertex has the same absolute determinant bounds as the original vertex.

## Geometry at the largest endpoint

Among **endpoints of maximizing pairs** in the chosen plane, let $`u=aU`$ be the largest. It is large. Thus the equation at $`U`$ applies, and every $`c`$ in it satisfies $`c\le a`$. Write $`V`$ for the nonempty set of signed neighbors of $`u`$ at determinant $`\delta`$.

For $`v,w\in V`$ we have

```math
 w-v=2jU,\qquad |[v,w]|=\frac{2|j|}{a}\delta
 \quad(j\in\mathbb Z).
```

Indeed the difference is a fixed rational multiple of $`U`$. Its denominator must be one because $`U`$ has no bounded prime factors. The multiplier is even since all labels are odd. Also $`|v|,|w|\lt aU`$, so $`|j|\lt a`$. All members of $`V`$ are distinct modulo $`a`$. They occupy slots $`v_0+2jU`$ in an interval of $`a`$ consecutive integer indices. If $`|j|>a/2`$ in the difference formula, some prime of $`S`$ outside $`a`$ must divide both signed neighbors, hence must divide $`j`$. Otherwise their absolute determinant is at most $`\delta`$ by [the plane property](two-small.md#a-rational-plane).

We need a second bound.

**Size bound.** An endpoint $`v`$ of a maximizing pair with fixed factor one satisfies $`|v|\le u/3`$.

Indeed suppose $`|v|>u/3`$. Its rough part $`|v|`$ is large and no odd multiple greater than one of it can occur as a maximizing endpoint. Its equation consists of copies of $`1`$, so there must be two distinct signed neighbors at determinant $`\delta`$. They differ by $`2j|v|`$ with $`0\lt|j|\lt3`$, since their sizes are at most $`u`$. These two odd neighbors are coprime since each is coprime to $`v`$ and $`|j|`$ is one or two. Their determinant has magnitude $`2|j|\delta`$, impossible. This proves the bound, and in particular excludes $`a=1`$.

## A consequence of the root equation

For each $`p^e\parallel a`$, partition the units modulo $`p^e`$ into fibres by their residues modulo $`p^{e-1}`$. Each fibre has $`p`$ members if $`e\ge2`$, and the single fibre has $`p-1`$ members for $`e=1`$. Form the zero-one array of $`V`$ in the unit residues modulo $`a`$, using one coordinate per prime.

* For $`a=p^e`$ the array is constant on every fibre.
* For $`a=p^eq^f`$ the restriction to any pair of fibres is a sum of a row function and a column function modulo two. In particular two rows are equal or complementary, as are two columns.

Here is a proof accounting also for the terms $`c\lt a`$. View the root equation as an equation of functions of $`s`$ over the algebraic closure of the field of two elements. The Chinese remainder theorem splits this space as a tensor product, one factor for each prime of $`D`$. At a prime $`p^e\parallel a`$ take the quotient by functions depending only on the residue modulo $`p^{e-1}`$. Every term with $`c\lt a`$ dies in some such quotient, since $`a\nmid c`$.

For a primitive root $`\eta`$ of order $`p^e`$, the vectors $`s\mapsto \eta^{s i}`$ indexed by units $`i\bmod p^e`$ have, in this quotient, exactly the relations summing each whole fibre. First, before quotienting, a relation is a polynomial of degree below $`p^e`$ vanishing at all primitive roots, hence divisible by

```math
 1+X^{p^{e-1}}+\cdots+X^{(p-1)p^{e-1}}.
```

Thus its coefficients are constant on fibres. For $`e\ge2`$ the span has zero intersection with the functions of $`s\bmod p^{e-1}`$. Summing over all lifts to $`p^e`$ annihilates the exponential vectors and preserves such functions because $`p`$ is odd. For $`e=1`$ the unit vectors are independent before quotienting and sum to the constant one. Extra digits in $`D`$ have no effect on these statements.

In the terms with $`c=a`$, the exponents at each prime are inverses of $`v`$ times a fixed unit by the Chinese remainder theorem. This permutes fibres and their elements. The kernel in one coordinate is therefore precisely the span of fibre indicators. In the two-coordinate case the kernel is the sum of the two kernels tensored with the full opposite spaces, as seen by extending bases of the kernels. This gives the two assertions.

## A prime power at the largest endpoint

Suppose $`a=p^e`$, $`e\ge2`$. Choose an occupied fibre. Its $`p`$ members occupy indices of one residue modulo $`p^{e-1}`$ among the $`a`$ slots. Thus they occupy a full progression with spacing $`p^{e-1}`$. The largest power of two $`b`$ below $`p`$ exceeds $`p/2`$. The index difference $`b p^{e-1}`$ contradicts the difference formula and its prime requirement.

Let $`a=p`$. Now $`p-1`$ of the $`p`$ slots are occupied. If $`p\ge7`$, both differences $`p-2,p-3`$ occur, since for each there are two disjoint pairs of slots at that distance. Both exceed $`p/2`$, and a single prime outside $`p`$ cannot divide both.

**The case $`a=3`$.** The two neighbors are $`t-U,t+U`$, with $`t`$ even. Their two nontrivial cube roots sum to one. Thus some maximizing pair with $`c=1`$ occurs, with opposite vertex $`z`$. We have $`[U,z]=\delta`$ and $`z=3t+jU`$ for an odd integer $`j`$, by the same denominator and parity argument as before. The determinants with the two neighbors have magnitudes

```math
 \frac{|j-3|}{3}\delta,\qquad \frac{|j+3|}{3}\delta.
```

Both cannot be at most $`\delta`$ since $`j\ne0`$. If a magnitude exceeds $`\delta`$, the corresponding neighbor and $`z`$ share a prime $`q\in S`$ different from three. It divides the corresponding even integer $`j\pm3`$ since the neighbor is coprime to $`U`$. That integer has absolute value at least ten. The other has absolute value at least four and would require the same prime, which cannot divide their difference six.

**The case $`a=5`$.** The two end slots cannot both occur, since difference four is impossible. Four consecutive slots occur. Their endpoints differ by $`6U`$ and must both be divisible by three, forcing $`S=\{3,5\}`$. Write the four vertices as $`t-3U,t-U,t+U,t+3U`$ with $`t`$ even and divisible by three. The two middle ones have fixed factor one.

The four terms for $`c=5`$ sum to one. Only $`c=1,3`$ remain possible. For $`c=3`$ an opposite vertex $`z`$ obeys $`[U,z]=\delta/3`$. Its fixed factor is coprime to those of the two end vertices. Both determinants with them are bounded by $`\delta`$ in magnitude, and their difference has magnitude $`2\delta`$. Hence $`[t,z]=0`$, determining $`z`$ uniquely together with $`[U,z]`$. A single term for $`c=3`$ cannot occur since it varies when $`s\bmod3`$ varies. There must be a term for $`c=1`$, with opposite vertex $`z`$ satisfying $`[U,z]=\delta`$. Using the two middle vertices gives $`[t,z]=0`$ in the same way. Thus $`z=5t`$ is even, impossible.

## Two primes at the largest endpoint

Suppose $`a=p^eq^f`$, $`p\lt q`$. Each member of $`V`$ has fixed factor one. Its absolute value is strictly below $`u/3`$ by the size bound and coprimality with $`u`$. The slot indices therefore have span less than $`a/3`$.

Choose a nonzero subarray on a pair of fibres. Its slots all agree modulo $`a/(pq)`$. In units of this spacing, they lie in an interval of length less than $`pq/3`$. Put the $`p`$-coordinate on the rows and the $`q`$-coordinate on the columns. In each row there are at most $`\lceil q/3\rceil`$ entries equal to one, since their indices in these units differ by multiples of $`p`$. Each column contains at most $`\lceil p/3\rceil`$ ones.

Neither a full row nor a full column is possible. Hence two rows are different, so complementary, and likewise for two columns. In particular, if there are $`r`$ rows and $`s`$ columns then

```math
 p-1\le r\le 2\lceil p/3\rceil,\qquad
 q-1\le s\le 2\lceil q/3\rceil .
```

For odd primes this forces $`p,q\in\{3,5,7\}`$ and $`e=f=1`$. Moreover every row has exactly half the columns occupied, since the bound is attained by any complementary pair and each row has a complement. Thus there are $`(p-1)(q-1)/2`$ ones.

* For $`a=35`$ this requires twelve occupied slots among at most twelve consecutive indices. At least one of every five consecutive slots is forbidden by divisibility by five.
* For $`a=21`$ we need six among at most seven consecutive slots. At least two in any seven consecutive slots are forbidden by divisibility by three.
* For $`a=15`$ there must be four among five consecutive slots. Their index span is exactly four since four consecutive slots include a multiple of three in the vertex values. Take the two extreme vertices. Their difference is $`8U`$. No maximizing term $`c=3`$ is possible, since its opposite vertex would have determinants with these two differing by $`8\delta/3>2\delta`$. Both extremes have fixed factor one.

It remains to check the root equation in this last case. The only possible $`c`$ are $`1,3,5,9,15`$. We have just excluded three. If nine occurs, sum over the three lifts of a unit modulo three to units modulo nine, fixing the residue modulo five. This kills every term of order nine and preserves those of orders one, five and fifteen. The same reduced equation holds directly if nine is absent.

The order-fifteen terms must therefore be independent of $`s\bmod3`$ at each fixed unit $`s\bmod5`$. The two rows of the array must be identical. Indeed, subtract the equations for the two choices modulo three. Each column acquires the same nonzero factor from the difference of the two primitive cube roots. The four functions on units modulo five given by the nontrivial fifth roots are independent, as proved above before quotienting. Thus each column has equal entries in its two rows. This contradicts the presence of complementary rows.

All maximizing endpoints have been excluded. This completes the graph lemma and hence the [two-small-primes theorem](two-small.md).
