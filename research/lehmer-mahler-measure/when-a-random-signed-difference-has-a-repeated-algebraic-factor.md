# When a random signed difference has a repeated algebraic factor

Let $`D(T)=\sum_{i=0}^{n-1}(B_i-B'_i)T^i`$, where all the bits are independent and fair. For $`h>0`$ let $`\mathcal E_n(h)`$ be the event that $`D\ne0`$ and $`P^2\mid D`$ for some monic irreducible $`P\in\mathbb Z[T]`$ with $`P(0)\ne0`$ and $`H(P)=\ln M(P)\ge h`$. There are absolute constants $`c,C>0`$ such that

```math
                 \Pr(\mathcal E_n(h))
                   \le Cn\exp[-cn\min(h,1)].                         \tag{1}
```

In particular, a fixed positive lower bound for the Mahler measure in logarithmic scale gives an exponentially small probability uniformly over all higher measures and all degrees. The reciprocal part of the bound already applies to simple divisors. For nonreciprocal divisors of degree at most $`\delta n`$, one occurrence is exponentially unlikely for an absolute $`\delta>0`$. Above that degree the argument uses the repeated occurrence.

Peled, Sen and Zeitouni proved an exponential upper bound in the degree of a double root for a class of ternary laws containing this one. Kogler used the reciprocal of one factor and conditioning on sums of opposite coefficients in the ordinary Bernoulli polynomial model. Here a short initial segment of an integral polynomial identifies a nonreciprocal divisor from a bounded list, and adjacent pairs of free coefficients treat reciprocal divisors without an upper bound for their Mahler measures. [Peled–Sen–Zeitouni, Lemma 1.3](https://arxiv.org/pdf/1409.2034#page=3) · [Kogler, Lemma 3.1 and Proposition 3.2](https://arxiv.org/pdf/2609.26771#page=7)

## Opposite coefficients and reciprocal factors

For a root $`\alpha`$ of a monic irreducible unit polynomial, every finite set $`J`$ of exponents contains $`I\subseteq J`$ of size at least $`c_0\min(H(P),1)|J|`$ on which the binary subset sums of $`\alpha^j`$ are distinct. Indeed the periodic dissociation theorem supplies a periodic set of that density, after reducing the absolute constant. One of its translates retains the required fraction of $`J`$. Conditioning on all remaining bits also bounds every atom of an arbitrary binary sum on $`J`$ by $`2^{-|I|}`$. A signed difference on $`J`$ has the same upper bound for each atom by conditioning on its second binary word. [Periodic dissociated power sets](periodic-dissociated-powers-and-the-mahler-gap.md)

Put $`N=n-1`$, write $`d_i=B_i-B'_i`$, and reveal $`s_i=d_i+d_{N-i}`$ for $`i<N/2`$, together with the middle digit when present. This determines the polynomial $`S=D(T)+T^N D(1/T)`$. The probability of $`S=0`$ is at most $`(3/8)^{\lfloor n/2\rfloor}`$. Every reciprocal irreducible factor of $`D`$ divides $`S`$, which therefore lists at most $`n`$ candidates when nonzero.

If $`s_i=\pm1`$, the two possible orders of $`(0,s_i)`$ remain equally likely. These choices are conditionally independent across pairs. Group the indices $`i<N/2`$ into disjoint pairs $`j,j+1`$. With failure probability $`O(e^{-c_1 n})`$, at least $`c_1n`$ such pairs have both folded sums of absolute value one, by the binomial bound with success probability $`1/4`$. Write $`J`$ for their initial indices.

For a candidate root $`\alpha`$ define $`b_i=\alpha^i-\alpha^{N-i}`$. Each remaining fair choice contributes $`b_i`$ times a fair bit, up to sign and translation. The signs can all be absorbed by complementing bits and adjusting the translation. The identity

```math
            b_{j+1}-\alpha^{-1}b_j=(\alpha-\alpha^{-1})\alpha^{j}      \tag{2}
```

lets us use the set $`I\subseteq J`$ supplied above. The scalar $`\alpha-\alpha^{-1}`$ is nonzero because $`H(P)>0`$. For fixed values $`t,s`$, let $`A_t,B_s\subseteq\{0,1\}^I`$ be the fibers of the two lists $`(b_{j+1})_{j\in I}`$ and $`(b_j)_{j\in I}`$. The map $`(u,v)\mapsto u-v`$ is injective on $`A_t\times B_s`$. Indeed equal differences imply $`u-u'=v-v'`$, which annihilates both lists and hence the right side of (2). Dissociation forces $`u=u'`$ and $`v=v'`$. Consequently

```math
          \max_t|A_t|\,\max_s|B_s|\le 3^{|I|}.                       \tag{3}
```

One of the two independent lists has every atom at most $`(\sqrt3/2)^{|I|}`$. Conditioning on all other choices proves the same upper bound for $`\Pr(D(\alpha)=0\mid (s_i))`$ on the good folded data. The optional middle digit is understood as part of these data. Taking the union over the candidates in $`S`$ gives (1) for even a single reciprocal factor.

## Recovering a nonreciprocal factor from an initial segment

Except on an event of probability $`O(2^{-n/4})`$, the first nonzero coefficient occurs before site $`n/4`$. Remove those initial zeros, calling the resulting polynomial $`D_0`$. Its constant is $`\pm1`$. Every nonzero-root irreducible divisor may be taken monic with constant $`\pm1`$, by the two end coefficients of $`D_0`$. Fix a sufficiently small absolute $`\delta>0`$ and put $`l=2\lfloor\delta n\rfloor+1`$. Reveal the first $`l`$ coefficients of $`D_0`$, counting the first nonzero digit as the first. The remaining sites still have the original independent distribution.

For a nonreciprocal candidate $`P`$ of degree $`d\le\delta n`$, set $`P^*(T)=T^dP(1/T)`$ and form the integral polynomial $`Q=(D_0/P)P^*`$. On the unit circle $`|P^*|=|P|`$, so Parseval gives $`\sum_j|Q_j|^2=\sum_j|(D_0)_j|^2\le n`$. There are at most $`[C_2(1+\sqrt{n/l})]^l`$ possible integer vectors of the first $`l`$ coefficients of $`Q`$, padded by zeros. To obtain this bound, put disjoint unit cubes about the vectors inside the Euclidean ball of radius $`\sqrt n+\sqrt l/2`$ and use the usual ball volume.

For each vector, formal division by the revealed prefix of $`D_0`$ determines $`P^*/P`$ modulo $`T^l`$. Two such rational functions of numerator and denominator degrees at most $`\lfloor\delta n\rfloor`$ with the same jet are equal, since their cross difference has degree less than $`l`$ and vanishes to order $`l`$ at zero. Irreducibility and nonreciprocity give coprime numerator and denominator. The reduced monic denominator is precisely $`P`$. Thus the revealed data specify at most $`\exp[O(\delta\ln(e/\delta)n+ \ln(2n))]`$ candidates.

Smyth's theorem gives an absolute positive lower bound for $`H(P)`$ at each such nonreciprocal unit. The suffix has at least $`n/2`$ sites for large $`n`$ and small $`\delta`$. The native atom bound on those sites gives $`\Pr(D_0(\alpha)=0\mid\text{revealed data})\le e^{-c_2n}`$ for each listed candidate, since evaluation of the suffix is multiplied by a nonzero power of $`\alpha`$. Choose $`\delta`$ so that the list costs at most $`e^{c_2 n/2}`$ for sufficiently large $`n`$. This proves the asserted exponential bound for all low-degree nonreciprocal divisors. [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169)

Finally the coefficients of $`D\bmod2`$ are independent fair bits. For any monic polynomial $`R`$ of degree $`d`$ over $`\mathbb F_2`$, divisibility by $`R^2`$ has probability exactly $`2^{-2d}`$ when $`2d\le n`$. Indeed its remainder is uniform by the first $`2d`$ digits. There are $`2^d`$ possible monic $`R`$ including reducible polynomials. Summing over $`\delta n<d\le(n-1)/2`$ gives $`O(2^{-\delta n})`$. Every repeated native irreducible factor in this degree range reduces to one of these squares. The three estimates prove (1).

## The native exponential rate and Lehmer's conjecture

Write $`p_n`$ for the probability that $`D\ne0`$ has any repeated irreducible factor other than $`T`$ or a cyclotomic polynomial. Then $`p_n\le Ce^{-cn}`$ for some fixed $`c,C>0`$ and all $`n`$ if and only if Lehmer's conjecture holds. Equation (1) gives this probability estimate under Lehmer’s conjecture. Conversely, for any fixed nontorsion unit $`\alpha`$ with minimal polynomial $`P`$ and $`H=H(P)`$, the value and ordinary derivative of a binary word polynomial $`W`$ at $`\alpha`$ determine its residue modulo $`P^2`$. At a conjugate $`z`$, the two coordinates are bounded in modulus by $`n\max(1,|z|)^n`$ and $`n^2\max(1,|z|)^n`$. In each product of small fixed mesh boxes in all embeddings there is at most one algebraic integer, since a nonzero difference has absolute norm at least one. Counting both coordinates, with two real dimensions at each complex place, gives at most $`C_P n^{3\deg P}e^{2nH}`$ remainders. Cauchy–Schwarz and subtraction of the zero difference give

```math
                 p_n\ge C_P^{-1}n^{-3\deg P}e^{-2nH}-2^{-n}.        \tag{4}
```

An exponential upper bound with exponent $`c`$ forces $`2H\ge\min(c,\ln2)`$ for every nontorsion unit. Factorization reduces a general lower bound below measure two to those units. In particular, failure of Lehmer would give $`n^{-1}\ln p_n\to0`$. The fixed-precision mean over primes draws on (1) by testing which repeated native factors can mark a full residue class of lifts. [Native jets and the prime-power mean](when-one-average-of-binary-collisions-modulo-a-prime-power-detects-the-mahler-gap.md)
