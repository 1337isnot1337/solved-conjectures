# A strict collision bound for two consecutive power bases

Let $`\alpha`$ be a nonzero algebraic integer of degree $`d`$ that is not a root of unity. Let $`W`$ be the sum of independent fair binary digits times $`1,\alpha,\ldots,\alpha^{2d-1}`$, and let $`W'`$ be an independent copy. The collision probability and largest mass satisfy

```math
 \Pr(W=W')\le (3/8)^d e^{-d/64000},\qquad
 \sup_y\Pr(W=y)\le 2^{-d-d/392}.                     \tag{1}
```

A basis followed by a signed permutation of itself attains both reference values $`(3/8)^d`$ and $`2^{-d}`$. For example, for $`\alpha=(1+\sqrt5)/2`$ the sixteen four-bit words yield eight singleton and four double fibers. Their collision probability is $`24/256`$, their largest mass is $`2/16`$, and their Shannon entropy is $`(7/2)\log2`$. Keeping all four first-block words and just $`0,\alpha^3`$ in the second gives eight distinct sums, since $`\alpha^3=1+2\alpha`$ is outside the first-block difference set. A reduction satisfying the same binary word equalities preserves both probabilities. [Finite-horizon comparison using consecutive bases](the-finite-horizon-for-independent-binary-blocks-in-a-repeating-basis.md)

For comparison, any two rational bases already have at least $`3^d`$ distinct binary sums. In a list of vectors the number of binary sums bounds the number of independent subsets from below by deletion and contraction: adding a nonzero vector gains at least one value on each line parallel to it that meets the old sumset. For two bases the span of any $`j`$ independent columns contains at most $`2j`$ columns. Counting successive extensions gives at least $`2^j\binom dj`$ independent sets of size $`j`$. The improvement in (1) concerns the distribution of multiplicities.

## Rank distance of a multiplication matrix

Write $`A`$ for multiplication by $`\alpha`$ in the power basis. More generally let $`B`$ represent multiplication by $`\beta\in\mathbb Q(\alpha)`$, with $`\beta\ne\pm\alpha^u`$ for every integer $`|u|<d`$. For every signed permutation matrix $`S e_i=s_i e_{\pi(i)}`$, with indices starting at zero,
```math
                          k=\mathop{\mathrm{rank}}(B-S)>d/8.           \tag{2}
```
Partition the indices into classes with the same sign $`s_i`$ and displacement $`\pi(i)-i=u`$. Within each class, the corresponding columns of $`B-S`$ represent distinct basis powers times the same nonzero field element $`\beta-s_i\alpha^u`$. They are linearly independent. Each class therefore has at most $`k`$ indices.

For $`1\le h<d`$ the commutator $`A^h S-SA^h`$ has rank at most $`2k`$, since $`A^h`$ commutes with $`B`$. At all indices with $`i+h<d`$ and $`\pi(i)+h<d`$ its columns are
```math
                   s_i e_{\pi(i)+h}-s_{i+h} e_{\pi(i+h)}.
```
There are at least $`d-2h`$ such indices. The nonzero columns give signed edges between two partial permutations, so the graph has degree at most two, counting a loop twice. A path's columns are independent by deletion of end vertices. In a cycle of length at least two, deleting an edge leaves a path, and a nonzero loop is itself independent. Thus the rank is at least half the number of nonzero columns, even for parallel edges. At least $`(d-2h-4k)_+`$ pairs $`i,i+h`$ consequently belong to the same class. The total number of same-class pairs is at most $`d(k-1)/2`$. If $`k\le d/8`$, putting $`b=d-4k`$ and summing over $`h`$ gives
```math
       (b^2-2b)/4\le \sum_{h\ge1}(b-2h)_+\le d(k-1)/2.
```
It follows that $`(d-8k)(d-2k)+8k\le0`$, a contradiction. For $`\beta=\alpha^d`$ the excluded equalities would make $`\alpha`$ torsion.

## From rank distance to word probabilities

Let $`X,Y`$ be independent uniform points of $`\{0,1\}^d`$. For any nonsingular integral matrix $`B`$, the two-cube theorem gives

```math
 \sup_y \Pr(X+BY=y)\le 2^{-d-k/49},\qquad
 \Pr(X+BY=X'+BY')\le (3/8)^d e^{-k/8000},
```

where the primes denote independent copies and $`k`$ is the minimum rational rank distance from $`B`$ to a signed permutation. The second inequality follows by comparing the product ternary law with masses $`1/6,2/3,1/6`$ to its image under $`B`$. The weights arise by squaring and normalizing the single-coordinate probabilities of a binary word difference. [Two-cube theorem and proof](rank-distance-and-the-largest-fiber-of-two-binary-cubes.md)

In the power basis the first block is $`X`$ and the second is $`A^dY`$. This matrix is integral and nonsingular. Equation (2) now gives (1). More generally the same bounds apply to two bases separated by any integral power $`A^m`$ with $`m\ge d`$. For a nonunit algebraic integer even a single nonzero signed word cannot vanish: after removing leading zero sites its constant and leading coefficients are $`\pm1`$, so every irreducible factor with that root would have unit constant term. All $`4^d`$ words then have different sums.

If a rational prime $`p`$ and a root $`x`$ of the minimal polynomial modulo $`p`$ satisfy $`p>(2d)^d M(\alpha)^{2d-1}`$, the first $`2d`$ powers of $`x`$ have exactly the native word partition. Indeed each nonzero native difference has nonzero integral norm of absolute value at most the stated cutoff, and a modular collision would force $`p`$ to divide that norm. Hence (1) also gives the two probabilities at each such reduction.

## A linear Shannon entropy gain

Write $`\mathsf H`$ for Shannon entropy in nats. Suppose $`B`$ is nonsingular modulo five. For independent fair binary cubes $`X,Y`$ and the same rational rank distance $`k`$,
```math
       \mathsf H(X+BY)\ge \tfrac32 d\log2+k/4500.                    \tag{3}
```
For the first $`2d`$ powers of a nontorsion algebraic unit this gives a gain of at least $`d/36000`$ over the entropy of a repeated basis. For a nonunit the entropy is exactly $`2d\log2`$ by the signed-word argument above.

To prove (3), write $`BY=2Q+R`$ with coordinate remainders in $`\{0,1\}`$. The parity $`P`$ of $`X+BY`$ is uniform and independent of $`Y`$. Given $`P=p`$, the quotient after removing parity is $`K_p(Y)=Q+R\odot(1-p)`$, with coordinatewise product. The pair $`(K_p(Y),K_{1-p}(Y))`$ determines $`R`$ by signed differences, then $`Q`$ and $`Y`$. Consequently
```math
 \mathsf H(X+BY)=\tfrac32 d\log2+
        \tfrac12\mathbb E_p I(K_p(Y);K_{1-p}(Y)).
```
This parity identity also holds for nonsingular integral matrices of arbitrary determinant.

Under the joint law the difference at coordinate $`i`$, oriented as $`K_0-K_1`$ at that coordinate, lies in $`\{0,1\}`$. Now use independent $`Y,Y'`$ for the two marginals and write their integer outputs on this coordinate as $`2a+r,2b+s`$. The two parity orientations give $`a+r-b`$ and $`b+s-a`$. Their difference is exactly $`(2a+r)-(2b+s)`$. If its absolute value is at least two, at most one orientation passes. Let $`v`$ be the number of these coordinates. Given $`Y,Y'`$, independence of the parity bits makes the probability of passing every coordinate at most $`2^{-v}`$.

Relative entropy of the joint law against the product of the marginals is at least the negative log of the product law's probability of passing. Average over $`p`$ and use Jensen's inequality to get average mutual information at least $`-\log\mathbb E 2^{-v}`$. The modulo-five estimate for violations gives $`\mathbb E 2^{-v}\le e^{-k/2250}`$, proving (3). [Cube estimate allowing failed coordinates](rank-distance-and-the-largest-fiber-of-two-binary-cubes.md#a-bound-allowing-row-failures)

## Keeping all choices in the first block

For a nontorsion algebraic unit, keep the first $`d`$ binary digits unrestricted. In each of the next $`m\ge1`$ consecutive blocks of length $`d`$ one can select
```math
                K=\left\lfloor\exp\!\left(\frac{d}{4000(2m-1)}\right)\right\rfloor
```
words so that all $`2^d K^m`$ joint sums are distinct. When $`m=1`$ the available number of second words is at least $`e^{d/4000}`$. For nonunits all block words can be kept.

Inductively, suppose the previous small blocks have chosen-sum set $`T`$ of size $`K^{j-1}`$, with $`T=\{0\}`$ initially. A pair of words in the next block can interfere only when its difference under $`B_j=A^{jd}`$ lies in one of the $`|T-T|\le K^{2(j-1)}`$ translates of $`\{-1,0,1\}^d`$. By (2) and the translated modulo-five estimate, a pair of uniform words has probability at most $`K^{2(j-1)}e^{-d/4000}`$ of interference. Joining distinct interfering words by edges gives a graph whose average degree plus one is at most $`2^d`$ times that probability bound, including equal pairs. A random ordering, keeping each vertex that precedes all its neighbors, gives an independent set of size at least the vertex count divided by one plus the average degree. This supplies at least $`e^{d/4000}/K^{2(j-1)}\ge K`$ words for $`j\le m`$, preserving every earlier choice. [Translated cube estimate](rank-distance-and-the-largest-fiber-of-two-binary-cubes.md#keeping-the-entire-first-cube)

The same induction accepts increasing integer targets $`q_1,\ldots,q_t`$ whenever $`q_t\prod_{i<t}q_i^2\le e^{d/4000}`$. In particular take $`q_j=\lceil e^{cj}\rceil`$. A sufficient condition, with rounding included, is
```math
                 ct^2+\frac{2}{e^c-1}\le\frac{d}{4000}.
```
Indeed $`\log q_j\le cj+e^{-cj}`$. The first $`d`$ sites still give the full cube, and the next $`t`$ blocks of $`d`$ sites each contribute the successive factors $`e^c,e^{2c},\ldots,e^{tc}`$ independently. Here a fixed positive $`c`$ works through a number of blocks proportional to $`\sqrt d`$; the total number of sites used is $`(t+1)d`$.

For $`c=\log2`$ there is no rounding. The exact targets $`2,4,\ldots,2^t`$ require only $`t^2\log2\le d/4000`$ and give $`2^{d+t(t+1)/2}`$ different sums. At width $`N=(t+1)d`$ the same product is realized in a single prime field at every linear reduction with $`p>N^d M(\alpha)^{N-1}`$, by the norm argument above.
