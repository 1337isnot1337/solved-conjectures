# Reciprocal factors with uniform binary growth after splitting over a CM field

For a complex algebraic unit $`\alpha`$, let $`a_j(\alpha)`$ count relations among $`j`$ distinct powers with assigned signs. Count only relations having no proper vanishing subsum, shift the lowest exponent to zero, and keep both overall signs. Write $`S_n(z)`$ for the ordinary binary sums of $`1,z,\ldots,z^{n-1}`$.

Fix $`H`$. Suppose $`\alpha`$ is a root of a monic integer polynomial $`f`$ with constant term $`\pm1`$ and squared coefficient norm at most $`H^2`$. Suppose that over some totally real or CM number field $`K`$, the monic minimal polynomial $`P`$ over $`K`$ of $`\alpha`$ is not associated to its conjugate reversal
```math
                    P^\dagger(X)=X^{\deg P}\overline{P}(1/X).
```
There are constants $`C_H\ge1`$ and $`c_H>0`$ depending only on $`H`$ such that
```math
             a_j(\alpha)\le C_H^j,\qquad |S_n(\alpha)|\ge e^{c_H n}.
```
The coefficient field can have arbitrary degree and can vary with the root. Rationally reciprocal irreducible polynomials can satisfy the hypothesis. The classical extension of the nonreciprocal Mahler bound to these fields is due to Schinzel and Bazylewicz. Here the assertion counts the primitive signed collisions separately at every arity. [Smyth's survey, §5.2](https://www.maths.ed.ac.uk/~chris/papers/Smyth240707.pdf#page=8)

## Counting sites by averaging over the coefficient field

In a totally real field take the bar to be the identity. In a CM field it is the distinguished involution, and every embedding commutes with it in the sense that $`\sigma(\bar a)=\overline{\sigma(a)}`$. Write $`f=P^mQ`$ over $`K`$. The coefficients of $`P,Q`$ are algebraic integers because these monic factors have algebraic integer roots. Put
```math
              U=P(P^\dagger)^{m-1}Q,\qquad V=(P^\dagger)^m Q .
```
Then $`U(\alpha)=0`$ and $`V(\alpha)\ne0`$. At every embedding $`\sigma`$, both $`\sigma U`$ and $`\sigma V`$ have the absolute value of $`f`$ on the unit circle. Parseval bounds each of their squared coefficient norms by $`H^2`$. For a nonzero algebraic integer $`a\in K`$, the averages of $`|\sigma a|`$ and of $`|\sigma a|^2`$ over all embeddings are each at least one by the arithmetic-geometric mean inequality and the integer norm. Therefore $`U`$ and $`V`$ each have at most $`H^2`$ sites. Every individual embedded coefficient has magnitude at most $`H`$.

Give the monomials of $`U`$ and $`V`$ separate labels forming the basis of a free abelian group. Impose $`e_i-e_j=e_k-e_l`$ whenever two ordered pairs in the expansion of $`|U|^2-|V|^2`$ have the same frequency on the original circle, and quotient by the saturation of these relations. The original exponents define a homomorphism from this free quotient to $`\mathbb Z`$. At every embedding the coefficient sum of each original frequency class is zero, so it still cancels in the quotient. There are finitely many possible partitions of the ordered label pairs. For each partition the saturated quotient lattice and its labels are fixed. At every embedding the lifted trigonometric polynomials $`U_0,V_0`$ on its torus satisfy $`|U_0|=|V_0|`$. Their coefficients belong to the disk of radius $`H`$, so their derivatives of each fixed order are uniformly bounded on this finite collection of tori.

Choose an integer $`s>H^2`$ and set $`l=s+2`$. Off the common zero set, a derivative of order $`k\le s`$ of $`V_0^l/U_0`$ is bounded near that set by $`C(H)|U_0|^{l-1-k}`$. This follows by the product and quotient rules with $`|U_0|=|V_0|`$. The derivatives extend by zero through order $`s`$, since the preceding derivative vanishes faster than distance to a zero. The same derivative bounds are uniform away from the zeros, using the displayed powers and the uniform upper bounds. Sobolev summation, with $`2s`$ larger than the dimension, bounds the sum of absolute Fourier coefficients by a constant depending only on $`H`$. Specializing the torus back to the unit circle can only reduce this sum.

If $`W`$ is a primitive signed relation, monic division gives $`W/P\in\mathcal O_K[X]`$. Thus
```math
       Z=\frac{V^l W}{U}=(P^\dagger)^{m(l-1)+1}Q^{l-1}(W/P)
```
is integral. At every embedding the convolution estimate just proved gives $`\|\sigma Z\|_1\le C(H)j`$. Averaging once more bounds the number of positions of $`Z`$ by $`C(H)j`$. In the coefficient identity $`UZ=V^l W`$, join translates of the supports of $`U`$ and $`V^l`$ whenever they meet, using one vertex for each coefficient of $`Z`$ and $`W`$, respectively. Each connected component gives its own identity on disjoint output positions. A component containing only $`Z`$ is impossible, and evaluation at $`\alpha`$ makes the signed subsum of $`W`$ in every component zero. Hence primitivity makes the graph connected. The ambient degree is bounded in terms of the two support sizes, uniformly in the exponents. A traversal of a spanning tree from the marked position zero now gives at most exponentially many vertex sets in $`j`$. The $`2^j`$ sign assignments preserve this bound.

For the ordinary support bound put $`A=C_H^2`$, enlarging $`C_H`$ to at least one. Then $`a_j\le A^{j-1}`$ for $`j\ge2`$. Choose two independent binary words with independent Bernoulli digits of bias $`q\le1/2`$. Their difference has mass $`(1+2u)^{-1}`$ at zero and $`u/(1+2u)`$ at either sign, where $`u=q(1-q)/(1-2q(1-q))`$. Choose $`q`$ to give $`u=1/[4(1+A)]`$. Each signed return decomposes into disjoint primitive ones by successive removal of a minimal zero subsum. At width $`n`$ each normalized shape has at most $`n`$ translates. Thus the sum of $`u^{|\mathrm{supp}\,W|}`$ over all signed returns, including the zero word, is at most $`\prod_{j\ge2}(1+u^j)^{n a_j}`$ by counting arbitrary subsets of primitive translates. The logarithm of this product is at most $`n u(Au)/(1-Au)\le nu/3`$. Meanwhile $`\ln(1+2u)\ge4u/3`$. The equality probability of the two binary sums is at most $`e^{-nu}`$. By Cauchy–Schwarz it is at least $`1/|S_n|`$, giving $`c_H=1/[4(1+C_H^2)]`$ at every width.

For a fixed algebraic unit the native rate is at most $`\ln M(\alpha)`$. Indeed the conjugate bounding box of the binary sums has side lengths at most $`2n\max(1,|\sigma\alpha|)^{n-1}`$. Two different endpoints differ by a nonzero algebraic integer, so their norm difference has absolute value at least one. Dividing this box into cubes of side $`1/2`$ in the real Minkowski coordinates therefore gives $`|S_n|\le (C n)^{\deg\alpha}M(\alpha)^{n-1}`$.

## A reciprocal family with arbitrarily small expansion at each individual conjugate

For each integer $`k\ge1`$ take
```math
    F_k(X)=(1+X^{2k+1})^2-2(X^{k+1}-X^k)^2 .
```
Its five coefficient values in increasing degree are $`1,-2,6,-2,1`$, so $`H=\sqrt{46}`$. Over $`\mathbb Q(\sqrt2)`$ its factors $`1+X^{2k+1}\pm\sqrt2(X^{k+1}-X^k)`$ are reversals. They have no common root, as a common root would have to be $`0`$ or $`1`$ and neither annihilates $`1+X^{2k+1}`$. Every irreducible factor of either is therefore distinct from its reversal up to scalar. This gives **the same constants for every root of every $`F_k`$**.

There are no roots on the unit circle. On that circle conjugate reversal preserves a root at its own position, which would make it a common root of the two real-coefficient factors. The monic rational factors have constant term $`\pm1`$. Since $`F_k`$ is reciprocal, its nonreciprocal factors occur in reversal pairs with equal multiplicities, each contributing a square in absolute value at $`-1`$. But $`|F_k(-1)|=8`$, which is not a square. There is therefore a reciprocal irreducible rational factor for every $`k`$.

Every such reciprocal factor has maximal power-substitution index one. If it had the form $`P(X)=Q(X^t)`$ with $`t>1`$, every occupied residue class of the five exponents modulo $`t`$ would separately vanish at its root. This follows by evaluation at all $`t`$th-root-of-unity multiples of that root and Fourier inversion. A singleton cannot vanish. If there were more than one class, one would have exactly two terms. A rational binomial relation at a reciprocal unit forces a nonzero power to be rational and equal to its own inverse, which would give a root of unity. Thus all five exponents are in one class. Their gcd after removing the initial exponent zero is one, since the support includes $`2k`$ and $`2k+1`$.

For any root of modulus $`R\ge1`$ the two-factor formula gives $`R^{2k+1}\le 1+\sqrt2(R^{k+1}+R^k)`$ and hence $`R^k\le1+2\sqrt2`$. Every conjugate has modulus between $`(1+2\sqrt2)^{-1/k}`$ and $`(1+2\sqrt2)^{1/k}`$ by reciprocity of the full host. The reciprocal factors just exhibited thus have houses tending to one even after maximal power compression. Their degrees tend to infinity by finiteness of monic integer polynomials of bounded degree with roots of bounded modulus, and by exclusion of roots of unity. Since their binary rate stays positive, the native upper bound $`\lim n^{-1}\ln|S_n|\le\ln M`$ also forces the number of exterior conjugates to grow at least linearly in $`k`$.

## One prime set handles polynomially growing indices

Fix any $`L>0`$ and any $`0<\eta<\ln2/\ln3`$. On a set of primes of relative density one, for $`n=\lfloor\log_2 p\rfloor`$ and $`m=\lfloor\eta n\rfloor`$, every root $`y\in\mathbb F_p`$ of every $`F_k`$ with $`k\le n^L`$ has
```math
                         |S_n(y)|\ge e^{c_H m}.
```
In fact the entire binary equality partition on the first $`m`$ sites agrees with that of a native root. Choose any monic irreducible rational factor $`P\mid F_k`$ whose reduction vanishes at $`y`$. For a signed word $`W`$ of width $`m`$ with $`P\nmid W`$, exclude the prime divisors of the nonzero resultant. The logarithm of its absolute value is at most $`(\deg P)\ln m + m\ln H`$, by the product over roots and $`M(P)\le M(F_k)\le H`$. There are $`O_L(n^{2L}+1)`$ candidate factors counted with repetition, and at most $`3^m`$ words. Thus only $`3^m n^{O_L(1)}`$ primes in the dyadic interval are removed. This is negligible against $`2^n/n`$ by the strict choice of $`\eta`$. On the remaining primes $`W(y)=0`$ if and only if $`P\mid W`$ for every word on the prefix. This proves the assertion for all roots that exist in the prime field, with no choice of a preferred reduction.

## Full-width growth for indices as large as a power of the prime

One can recover the original width without the factor $`\eta`$. Fix $`0<\theta<1/2`$. On one set of primes of relative density one, simultaneously for every $`k\le p^\theta`$ and every reduced root $`y`$ of $`F_k`$, one has
```math
     |S_n(y)|\ge
     \bigl(e^{-c_H n}+n^{O(1)}p^{-(1-2\theta)}\bigr)^{-1}.
```
In particular this is at least $`(1-o(1))e^{c_H n}`$ whenever $`2\theta+c_H/\ln 2<1`$. There is also a constant $`B`$ independent of $`\theta`$ such that
```math
        Bn\lt k\le p^\theta \quad\Longrightarrow\quad
                   |S_n(y)|\ge p^{1-2\theta}/n^{O(1)} .
```
For $`Bn<k\le n^L`$ the same argument yields $`|S_n(y)|\ge p/n^{O_L(1)}`$.

For the proof fix a dyadic width and put $`J=\lceil 2^{\theta(n+1)}\rceil`$. For each distinct monic irreducible $`P\mid F_k`$ choose one binary representative of each of its $`N_P=|S_n(\alpha_P)|`$ native endpoints. Draw two such representatives independently and uniformly. The contribution to the collision probability from equal native endpoints is $`1/N_P`$. For a difference $`W`$ with distinct native endpoints, a collision at any reduced root forces $`p`$ to divide the nonzero integer $`\mathrm{Res}(P,W)`$. The total charge from this event summed over dyadic primes is at most $`[(\deg P)\ln n+n\ln M(P)]/(n\ln2)`$, uniformly in the two representatives. This upper bound applies to their expectation even though the sampling distribution depends on $`P`$.

Sum over $`k\le J`$ and its factors. Their degrees add to at most $`4k+2`$ and their log measures to at most $`\ln H`$. Hence the total expected charge summed over primes is $`O(J^2\ln n/n+J)`$. Discard primes at which the sum of these probabilities exceeds $`n^3(J^2+J)/2^n`$. Markov's inequality removes $`o(2^n/n)`$ primes. At every remaining prime the collision probability at every marked root of every candidate $`P`$ is at most $`1/N_P+n^3(J^2+J)/2^n`$. Cauchy–Schwarz and $`N_P\ge e^{c_H n}`$ give the first inequality.

For the second inequality each root has $`c_H\le \ln M(P)\le (\deg P)\ln(1+2\sqrt2)/k`$. If $`k>Bn`$ with $`B=\ln(1+2\sqrt2)/c_H`$, every marked $`P`$ has degree greater than $`n`$. All $`2^n`$ native words are then distinct. Substitute $`N_P=2^n`$ in the collision estimate. Taking $`J=\lceil n^L\rceil`$ gives the polynomial-index version. The prime sets may depend on the fixed parameters.

## The remaining Galois obstruction

For the splitting field $`E`$ of the rational minimal polynomial let $`G=\mathop{\mathrm{Gal}}(E/\mathbb Q)`$, let $`c`$ be complex conjugation in the chosen embedding, and let $`N`$ be the normal subgroup generated by $`gcg^{-1}c^{-1}`$ for $`g\in G`$. The fixed field $`E^N`$ is the largest subfield of $`E`$ contained in the compositum of totally real and CM fields. Indeed that compositum is Galois with central conjugation, as is seen on each finite normal compositum. Conversely conjugation is central on $`E^N`$, so either it acts trivially there or its fixed field is totally real of index two and $`E^N`$ is CM. The roots above a single factor over this maximal coefficient field are exactly an $`N`$-orbit. For a rationally reciprocal unit the test in the first paragraph is precisely
```math
                           c(\alpha)^{-1}\notin N\cdot\alpha .
```
If any conjugate is on the unit circle, its own conjugate inverse fixes that point. Conjugation is central modulo $`N`$, so its conjugate inverse preserves the corresponding orbit at every root. In particular the test gives no uniform bound for Salem numbers. The full finite cyclic group exponential-growth statement remains open.
