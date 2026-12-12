# A constant-factor lower bound for primitive partitions of one power word

On a list in an abelian group, let $`K`$ count the distinct subset sums, including zero. A signed word assigns a sign to each of its occupied sites. A primitive return is a nonempty set of occupied sites whose signed sum vanishes and whose proper nonempty subsums are all nonzero. Let $`Z(W)`$ count unordered partitions of the occupied sites of $`W`$ into primitive returns, using its given signs.

If Lehmer's conjecture fails, there are prime cyclic power lists on which one word satisfies

```math
 Z(W)\ \ge\ \left(\frac{1}{22h}\right)^n,
 \qquad n=\lfloor\log_2p\rfloor,\qquad h=\frac{\ln K}{n}\longrightarrow0 .
```

The bound holds with the following simultaneous restrictions. Prescribe any sequence of scales $`a_j\downarrow0`$, any finite integers $`G_j`$, and any function $`f(n)\to\infty`$. For all sufficiently large stages $`j`$, a set of primes of positive relative natural density admits a multiplier of order greater than $`p^{1/3}`$ with $`a_j/2\le h\le3a_j`$. The entire list has no nonempty signed return on at most $`G_j`$ sites. Every part in the displayed count lies inside an interval of length at most $`f(n)`$. One may take the word to occupy at least $`(1-O(h))n`$ sites. The positive density and the onset in the prime may depend on the stage. [Finite cyclic formulation of Lehmer's conjecture](https://arxiv.org/abs/1810.13363)

## A finite counting inequality

Consider any sequence of abelian lists of length $`N`$, write $`L=\ln K\ge\ln2`$, $`h=L/N\to0`$, and let $`g\ge2`$ be a lower bound for the size of every nonempty signed return. For $`0<q<1/2`$, set $`\theta=2q(1-q)`$, write $`H_2(q)=-q\ln q-(1-q)\ln(1-q)`$, and fix $`0<\gamma<\ln2-H_2(q)`$. There exists a signed word on at least $`N-L/\ln2`$ sites satisfying

```math
 \frac{\ln Z(W)}{N}
 \ \ge\ \left(1-\frac1g\right)
       \left(\ln(1/h)+\ln\gamma+\frac{1-\theta}{\theta}\ln(1-\theta)\right)
       -\frac{\gamma}{\theta}-o(1).
```

The error tends to zero for fixed $`q,\gamma`$, uniformly in $`g`$. In particular, when $`g/\ln(1/h)\to\infty`$, the lower limit of $`hZ(W)^{1/N}`$ is at least

```math
 C_* = \gamma_*\exp(-25\gamma_*/8)\,(17/25)^{17/8}
       =0.0465025\ldots>1/22,
 \qquad \gamma_*=\ln2-H_2(1/5).
```

Take $`q=1/5`$ in the inequality, then let $`\gamma`$ increase to $`\gamma_*`$. The estimate concerns the maximum count, so it suffices to take a maximizing word among those meeting the stated occupancy.

### Choosing disjoint returns with many colorings

With $`v\ge N\sqrt h`$ unused sites, take $`s=\lfloor\gamma v/L\rfloor`$. Assign independent uniform labels from $`1`$ through $`s`$ to these sites. For a *fixed* labeling, read a binary tape as the vector of its $`s`$ subset sums, one per label. There are at most $`K^s`$ readings. Fix $`\delta>0`$ small enough that $`\ln2-\gamma-\delta>H_2(q)`$. Discard all fibers of size below $`2^v e^{-(\gamma+\delta)v}`$. Their total fair binary probability is at most $`e^{-\delta v}`$.

On a retained fiber $`A`$, let $`p_i`$ be the marginal bit probabilities for its uniform law. Entropy subadditivity gives $`\ln|A|\le\sum_i H_2(p_i)`$. The function $`\phi`$ defined by $`\phi(H_2(t))=2t(1-t)`$ for $`0\le t\le1/2`$ is increasing and convex. Its derivative on the interior is $`x/\mathop{\mathrm{arctanh}}x`$ with $`x=1-2t`$, which increases with $`t`$. The mean Hamming distance of two independent draws from $`A`$ is therefore at least $`v\phi(\ln|A|/v)`$. This exceeds $`(\theta+\epsilon)v`$ for some fixed $`\epsilon>0`$. Since distances are at most $`v`$, a fraction at least $`\epsilon/(1-\theta)`$ of pairs differ on at least $`\theta v`$ sites.

By Cauchy–Schwarz the sum of the squared fair masses of retained fibers is at least $`(1-e^{-\delta v})^2 K^{-s}`$. Thus two independent fair tapes have equal readings and differ on at least $`\theta v`$ sites with probability at least $`cK^{-s}`$ for a fixed $`c>0`$ at large $`v`$. This estimate holds for every labeling. Average over the labels and then condition on the signed difference of the tapes. Some fixed difference on $`u\ge\theta v`$ sites admits at least $`c e^{-sL}s^u`$ labelings with every signed color sum zero.

Choose one primitive refinement of each such coloring, by splitting its nonempty zero classes. A partition into $`k`$ primitive parts is compatible with at most $`s^k`$ colorings, since each part must be monochromatic. Here $`k\le u/g`$. This produces at least $`c e^{-sL}s^{(1-1/g)u}`$ distinct primitive factorizations of that signed difference. Fix the difference and remove its $`u`$ sites. The construction repeats on disjoint sets. Independent choices of a factorization at each step give distinct unordered partitions of their union.

### The cost over all steps

The residual lengths satisfy $`\sum v\le N/\theta`$ and the number of steps is $`O_\theta(1+\ln(1/h))`$. The omitted tail has length at most $`N\sqrt h`$, so its fraction times $`\ln(1/h)`$ tends to zero. Throughout the iteration,

```math
 \ln s\ge \ln(1/h)+\ln\gamma+\ln(v/N)-o(1).
```

For $`x=u/v`$ put $`A(x)=-(1-x)\ln(1-x)/x`$, extended by $`A(1)=0`$. This function decreases. The integral of $`\ln(N/t)`$ over $`[v-u,v]`$ exceeds $`u\ln(N/v)`$ by exactly $`u(1-A(x))`$. If $`r`$ sites remain at stopping, summation gives

```math
 \sum u\ln(N/v)
 \ \le\ N-r(1+\ln(N/r))-(N-r)(1-A(\theta))
 \ \le\ N A(\theta),
```

with the limiting convention at $`r=0`$. Also $`\sum sL\le\gamma N/\theta`$ and the accumulated $`\ln c`$ costs are $`o(N)`$. Taking logarithms in the product proves the counting inequality. To fill the mask, remove any signed return from the remaining sites and fix a primitive decomposition of it. Repeat until the residual list has all its binary sums distinct. Its length is then at most $`L/\ln2`$. Appending these fixed pieces retains every counted factorization.

## Realizing the two size restrictions at primes

Here are details of how failure of Lehmer supplies the lists needed by the finite inequality. At a fixed stage put $`a=a_j`$ and choose an integer $`k\ge\max(G_j,\lceil\ln^2(1/a)\rceil,2)`$.

Failure supplies nontorsion algebraic units of arbitrarily small positive logarithmic Mahler measure. The leading and constant coefficients of an irreducible of measure below two have magnitude one, apart from the monomial. Group the conjugates of such a unit by root-of-unity ratios and take the product within each class. The classes have equal size by Galois transitivity. Products from distinct classes have nontorsion ratios, since each product is a root of unity times the corresponding power of a class representative. The distinct class products form one conjugacy orbit. A class product $`\eta`$ thus has the original log measure $`H_0`$ and every positive power has the same degree as $`\eta`$. In particular $`\ln M(\eta^t)=tH_0`$.

At $`\eta`$ there are at most $`B(k)`$ primitive signed polynomials of at most $`k`$ terms after translating the least exponent to zero, uniformly in $`\eta`$. Indeed, fix the signs, move the constant term to the other side, and apply the nondegenerate unit-equation bound in the product of at most $`k-1`$ copies of the cyclic multiplicative group generated by $`\eta`$. Nontorsion makes each exponent recoverable from its value. For each polynomial with exponent gcd $`d`$, dividing the exponents by $`d`$ gives a polynomial vanishing at $`\eta^d`$ with Mahler measure at most $`\sqrt{k}`$ by Parseval and Jensen. Hence $`dH_0\le\ln(\sqrt{k})`$. A positive power can have a signed relation of size at most $`k`$ only if its exponent divides one of these gcds. [Amoroso and Viada, Theorem 6.2](https://doi.org/10.1215/00127094-2009-056)

Choose a prime $`t`$ in $`[H_0^{-1/2},2H_0^{-1/2}]`$ dividing none of the gcds. This is possible for all sufficiently small $`H_0`$ at fixed $`k`$. The logarithm of their product is $`O_k(1+\ln(1/H_0))`$, whereas the sum of the logarithms of the primes in this interval is asymptotic to $`H_0^{-1/2}`$. Then $`\beta=\eta^t`$ and every positive power of $`\beta`$ have no signed relation through size $`k`$ at any width.

Write $`b(z)=\lim_{m\to\infty}m^{-1}\ln|S_m(z)|`$, where $`S_m(z)`$ is the set of binary sums on the first $`m`$ powers. The limit exists by subadditivity. For any fixed unit $`z`$, $`b(z)\le\ln M(z)`$ by lattice counting in its embeddings. The radii of the coordinate boxes are at most $`m\max(1,|\sigma z|)^{m-1}`$, and a fixed fundamental cell for the order enlarges each box by only a fixed distance. Thus $`b(\beta)\le2\sqrt{H_0}<a`$ once the initial measure is sufficiently small. For every $`z`$, inclusion of the even sites gives $`b(z^2)\le2b(z)`$. A sufficiently large dyadic power of $`\beta`$ has a conjugate of modulus at least two, so dominance at the largest differing site distinguishes all its binary sums. At the first dyadic power $`\alpha`$ whose rate reaches $`a`$ we therefore have $`a\le b(\alpha)<2a`$. All sparse exclusions persist. This tuning uses only the binary support rates.

Choose a width $`N`$ sufficiently large at each stage so $`h_N=N^{-1}\ln|S_N(\alpha)|`$ agrees with $`b(\alpha)`$ to relative error tending to zero across stages. The finite inequality with $`g=k+1`$ provides a signed template on at least $`N(1-h_N/\ln2)`$ sites. Since $`g/\ln(1/h_N)\to\infty`$, we may choose templates for which the lower limit of $`h_N Z(W)^{1/N}`$ is at least $`C_*`$.

For the transfer to primes fix this source $`\alpha`$ first, of degree $`d`$ and log measure $`H`$. For $`2^n\le p<2^{n+1}`$, a nonzero difference of two native binary endpoints has nonzero integer norm of absolute value at most $`n^d e^{(n-1)H}`$. Each such norm has $`O_\alpha(1)`$ prime divisors in this interval. There are at most $`|S_n(\alpha)|^2`$ distinct differences. Thus the number of primes in the interval admitting an extra binary collision at any reduction is at most

```math
 O_\alpha(1)\exp\big((2b(\alpha)+o(1))n\big).
```

At our sufficiently small stages $`2b(\alpha)<\ln2`$, so these exceptional primes have density zero among primes. This counting argument permits a large value of $`H`$ after tuning. The completely split primes in the normal closure have positive density by Chebotarev. Those where any reducing root has order at most $`p^{1/3}`$ have density zero, since on $`[X,2X]`$ they divide the product of the nonzero norms of $`\alpha^i-1`$ for $`i\le(2X)^{1/3}`$. Its logarithm is $`O_\alpha(X^{2/3})`$. On the remaining split primes all signed returns, including all subsums of every part, agree with the native returns at the original width, and $`h\to b(\alpha)`$ at this fixed stage.

Repeat the template on consecutive disjoint intervals and omit the incomplete last copy. Once $`f(n)\ge N`$, every counted part has the required span. The counts multiply and the discarded fraction is at most $`N/n`$. Taking $`p`$ sufficiently large at each fixed stage makes both its contribution to the exponent and its contribution to the occupancy arbitrarily small. The strict margin $`C_*>1/22`$ gives the stated bound at all sufficiently large stages.

Consequently an upper bound of $`(1/(22h))^n`$ on these restricted counts, uniformly on a density-one set of primes at sufficiently small $`h`$, would imply Lehmer's conjecture. Establishing the required upper estimate for consecutive powers remains open.
