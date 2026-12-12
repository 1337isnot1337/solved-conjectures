# How two original binary returns isolate their common algebraic factor

At an odd prime $`p`$ put $`n=\lceil\log_2p\rceil`$ and take $`x\in\mathbb F_p^\times`$ of order greater than $`\sqrt p`$. Let $`W(T)`$ be the difference of two independent fair binary words on $`1,T,\ldots,T^{n-1}`$. Put $`e^{-E}=\Pr(W(x)=0)`$ and $`h=E/n`$. A return sampled under this conditioning retains the original digits. Strip any initial power of $`T`$ from a nonzero signed word and normalize its leading sign. Its nonconstant monic divisors are then unit polynomials, meaning integral polynomials with constant term $`\pm1`$. For such a divisor $`G`$ write $`H(G)=\ln M(G)`$, counting every factor with multiplicity, and set $`H(1)=0`$.

## Two observed words at fair activity

Fix **any** nonzero signed word $`U`$ of width at most $`n`$. For a nonzero return $`W`$ let $`G=\gcd(U,W)`$ after normalization. Write $`\tau(U)`$ for the number of monic divisors of the normalized $`U`$, including one. For $`t>0`$ there is the finite bound
```math
 \Pr\big(W=0\ \text{or}\ H(G)\ge t\mid W(x)=0\big)
 \le 2^{-n}e^E+\tau(U)\exp[E-nI(t)],
 \quad I(t)=v\,\mathrm{arctanh}(v)-t,\quad v=\sqrt{1-e^{-2t}}.          \tag{1}
```
The $`W=0`$ event means the zero polynomial. Formula (1) applies conditionally on any independent nonzero first return in place of the prescribed $`U`$.

At **every** sequence of such marks with $`p\to\infty`$ and $`h\to0`$, two independent fair returns are both nonzero and satisfy, with probability tending to one,
```math
 H(G)\le (1+o(1))\,E/n,\qquad \deg G\ll E/\ln(2+n/E).                  \tag{2}
```
The error is uniform in the first nonzero word and depends only on $`h`$ and $`n`$. The total measure includes every other factor of the observed gcd when the pair retains a distinguished marked factor. We give the probabilities of retaining this factor below.

For each monic unit divisor $`B`$ of $`U`$, the unconditional event $`B\mid W`$ is a binary collision in $`\mathbb Z[T]/(B)`$. Its probability is at most the largest atom there, which is at most $`\exp[-nI(H(B))]`$ by the finite Gaussian estimate, valid for reducible and repeated factors. Divide by the actual return probability and sum over divisors, using monotonicity of $`I`$. This proves (1). [Finite full-polynomial atom bound](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

Uniformly in the signed word $`U`$,
```math
 \ln\tau(U)\le B_n=C\big(n^{2/3}\ln(2n)+\ln^5(2n)\big)=o(E).            \tag{3}
```
Indeed $`M(U)\le\sqrt n`$ by Jensen and Parseval. Its distinct cyclotomic factors have total degree at most $`n`$. Since $`\varphi(j)\ge\sqrt{j/2}`$, their number is $`O(n^{2/3})`$. Each nontorsion factor has degree at most $`n`$ and log measure $`\gg1/\ln^3(2n)`$ by Dobrowolski, with bounded degrees included. There are $`O(\ln^4(2n))`$ of these factors by multiplicativity. Each exponent in a divisor has at most $`n+1`$ choices. Finally the every-prime dissociated rank bound gives $`E\gg n(\ln\ln n/\ln n)^3`$ at the stated orders. Since $`I(t)=t-2t^2/3+O(t^3)`$ at zero, taking $`nI(t)=E+B_n+s`$ gives failure probability $`2^{-n}e^E+e^{-s}`$ in (1). Any $`s\to\infty`$ with $`s=o(E)`$ gives the first bound of (2). [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401) · [Finite rank at the original width](how-the-depth-of-a-scattering-channel-controls-the-exceptional-multiplier-count.md#applying-the-two-estimates)

## From sparse activity to the full fair bridge

At activity $`0<r\le1`$ use independent signed digits with probabilities $`1/(1+r),r/[2(1+r)],r/[2(1+r)]`$ at $`0,1,-1`$, and condition on $`W(x)=0`$. Write $`\Pr_{x,r}`$ for this conditional law. The fair difference has $`r=1`$. For absolute constants $`A,C,c>0`$, all sufficiently large primes, sufficiently small $`h`$, and every $`Ah\le r\le1`$, the following holds with probability at least $`1-e^{-cE}`$ for two independent such returns:
```math
 \begin{aligned}
 &W_1,W_2\ne0,\qquad
 |\mathrm{supp}\,W_i|\le \min(n,\lceil4\mathrm e nr\rceil),
 \\ &H(\gcd(W_1,W_2))\le Ch,\qquad
 \deg\gcd(W_1,W_2)\le\frac{CE}{\ln(2+nr/E)} .
 \end{aligned}                                                          \tag{4}
```
The gcd bounds, nonvanishing and support bound for the second word also hold for any prescribed nonzero first signed word. Thus activity $`r=Ah`$ uses $`O(E)`$ occupied digits per observation while controlling the total common measure. At $`r=1`$ both observations come from the original fair law.

Here is the dissociation estimate used in the proof. If $`B`$ is **any** nonconstant monic unit polynomial of degree $`d`$, and $`b_m(B)`$ is the largest number of the first $`m`$ powers with distinct binary subsums in $`\mathbb Q[T]/(B)`$, then
```math
 b_m(B)\gg m\min(1,H(B)),\qquad b_m(B)\ge\min(m,d).                     \tag{5}
```
Put $`\beta(B)=\lim_m b_m(B)/m=\inf_m b_m(B)/m`$ by subadditivity, and set $`\beta(1)=0`$. When $`H(B)\ge1`$ the cited atom estimate gives at least $`e^{mI(1)}`$ different binary sums. The shattering bound $`Y\le\sum_{j\le b_m(B)}\binom mj`$ therefore gives $`\beta(B)\ge c_0>0`$. For the shattering bound, take the lexicographically first representative of each sum. Its shattered coordinate sets must be dissociated, since an earlier pattern of the same sum could replace a later one on those coordinates. [Binary shattering argument](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions)

Let $`V=\mathbb Q[T]/(B)`$ and let $`S`$ be multiplication by $`T^2`$. The $`S`$-invariant subspace spanned by the even powers is cyclic on the vector $`1`$. The quotient by that subspace is cyclic on the image of $`T`$, since the odd powers together with the even ones span $`V`$. Write $`B_0,B_1`$ for the two cyclic annihilators under $`S`$, using the polynomial one on a zero space. Their product is the characteristic polynomial of $`S`$ on $`V`$. Its roots are the squares of the roots of $`B`$, counted with algebraic multiplicity. Its monic rational factors $`B_i`$ are integral unit polynomials by Gauss's lemma. Consequently
```math
 \deg B_0+\deg B_1=d,\qquad H(B_0)+H(B_1)=2H(B),\qquad
 \beta(B)\ge\tfrac12(\beta(B_0)+\beta(B_1)).
```
For the last inequality combine dissociated masks in the even subspace and odd quotient at width $`m`$ to form a dissociated mask at width $`2m`$. Projection to the quotient first forces every odd coefficient in a signed relation to vanish. The even ones then vanish in their subspace. This calculation allows repeated roots and requires no invariant complement.

For $`0<H(B)<1`$ iterate the two-child construction. Stop a branch when its log measure reaches one, where it is at most two since its parent's was below one. Branch weights split in half. The sum of degrees over all still active nodes at level $`j`$ is at most $`d`$, so their remaining weighted log measure is at most $`d2^{-j}`$. Conservation of weighted log measure gives total stopped weight at least $`H(B)/2`$ in the limit. Each stopped node has $`\beta\ge c_0`$, proving (5). The degree bound there follows from the power basis. [Irreducible power-rank predecessor](periodic-dissociated-powers-and-the-mahler-gap.md#erasing-positions-from-prescribed-supports)

Let $`Z_B(r)`$ be the unconditional probability that the activity-$`r`$ word vanishes modulo $`B`$. This equals the Haar mean over the character torus of a product of nonnegative factors $`f_r(v)=(1+r\cos(2\pi v))/(1+r)`$. Define $`Z_x(r)`$ similarly over the finite field. Both decrease with $`r`$, so $`Z_x(r)\ge e^{-E}`$. Write $`m=\min(d,n)`$. There is an absolute $`c_1>0`$ such that
```math
 -\ln Z_B(r)\ge
 \max\left\{c_1n\min(r,1,H(B)),
               \frac m2\ln\!\left(1+\frac{nr}{2m}\right)\right\}.      \tag{6}
```
For the first bound set $`b=b_n(B)`$. Translating a maximum dissociated mask and intersecting with the length-$`n`$ list covers each site $`b`$ times among $`2n-1`$ masks. On each mask the exponential chord bound and orthogonality give a subgaussian estimate, since no nonempty signed subsum vanishes. Hölder across the masks yields $`\ln[(1+s)^n Z_B(s)]\le n(2n-1)s^2/(2b)`$ for $`0\le s\le1`$, by $`1+s\cos v\le e^{s\cos v}`$. Choose $`s=\min(r,c_2 b/n)`$ with a sufficiently small absolute $`c_2`$. Then $`-\ln Z_B(r)\ge-\ln Z_B(s)\gg ns`$ and (5) proves the claim. [Translated-mask calculation](where-the-complex-zeros-of-the-original-binary-return-accumulate.md#finite-bounds-and-the-converse-at-the-original-width)

For the second bound use $`q=\lfloor n/m\rfloor`$ disjoint blocks of $`m`$ consecutive powers and discard trailing factors, each at most one. Within each block the $`m`$ powers are rationally independent by the power basis and invertibility of $`T`$, so their character phases have joint uniform torus law. Hölder over the $`q`$ blocks and $`\theta=2r/(1+r)`$ give
```math
 Z_B(r)\le\left[\int_0^1(1-\theta\sin^2(\pi v))^q\,dv\right]^m
 \le (1+q\theta)^{-m/2}.
```
The last inequality integrates $`(1+q\theta\sin^2(\pi v))^{-1}`$, a pointwise upper bound whose integral is $`(1+q\theta)^{-1/2}`$. Now $`\theta\ge r`$ and $`q\ge n/(2m)`$.

For any divisor $`B\mid U`$ we have $`\Pr_{x,r}(B\mid W)\le e^E Z_B(r)`$. If $`H(B)>Ch`$ or $`d>CE/\ln(2+nr/E)`$, (6) bounds this probability by $`e^{-2E}`$ upon choosing $`C`$ and then $`A`$ large enough. For the degree test put $`v=nr/E\ge A`$. The function $`u\ln(1+v/(2u))`$ increases with $`u`$, and at $`u=C/\ln(2+v)`$ it is at least $`C/2`$ for all sufficiently large $`v`$. Here $`d\le n`$ since $`B\mid U`$. Summing over (3) costs $`e^{o(E)}`$. The conditional probability of the zero word is at most $`e^E(1+r)^{-n}\le e^{E-nr/2}`$. The unconditional mass above $`\lceil4\mathrm e nr\rceil`$ occupied sites is at most $`2\cdot4^{-\lceil4\mathrm e nr\rceil}`$ by the binomial tail, and conditioning costs at most $`e^E`$. This proves (4).

## When the observed gcd contains a marked factor

At **every** sufficiently large prime with sufficiently small $`h`$ there is one nontorsion irreducible unit polynomial $`P_x`$ with $`P_x(x)=0\bmod p`$ such that, under two independent actual returns, the probability of (4) together with $`P_x\mid G`$ is at least
```math
                 e^{-2\omega}-e^{-cE},
 \qquad \omega=Cn\exp[-c_3\exp(c_4/h)] .                                \tag{7}
```
Indeed the every-prime comparison of biased binary differences applies with retention $`2r/(1+r)`$ on every site. It gives $`Z_{P_x}(r)/Z_x(r)\ge e^{-\omega}`$ simultaneously for every $`r`$. The negative log largest atom in that result is at most $`E`$. Hence two independent returns are both divisible by $`P_x`$ with probability at least $`e^{-2\omega}`$. Subtract the failures in (4). For $`h\to0`$ one has $`\omega=o(E)`$, so (7) gives a lower bound $`\exp[-o(E)]`$, tending to one when $`\omega=o(1)`$. At fair activity choose $`s=4\omega+\sqrt E`$ in (1). The coefficient-one conclusion (2) holds on the marked event with the same $`\exp[-o(E)]`$ probability lower bound, and with probability tending to one when $`\omega=o(1)`$. [Every-prime comparison for biased differences (1)](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#the-projection-supplied-by-the-lift)

On one **density-one set of primes**, a marked factor belongs to the gcd together with (4) with probability at least $`1-O(X^{-1/3})-e^{-cE}`$ uniformly for $`Ah\le r\le1`$ on $`X<p\le2X`$ whenever $`h\le h_0`$ for a sufficiently small absolute $`h_0`$. This factor can be selected at fair activity and shared across all the activities. For each pair of positive support sizes $`i,j\le n`$ sample independent uniform signed words in the respective shells. Take the monic squarefree part of their product after stripping powers of $`T`$ and normalizing the sign. Its degree is at most $`2n`$ and its Mahler measure is at most $`n`$. Its nonzero discriminant has log absolute value $`O(n\ln(2n))`$ by the Vandermonde discriminant bound. Use discriminant one for the constant polynomial. Each distinct repeated root modulo $`p`$ costs a factor $`p`$ in this discriminant, by the nullity of multiplication by the derivative in the power basis. For a fixed word pair, summing its number of repeated roots across the dyadic primes gives $`O(\ln(2n))`$. Average over the shells. Markov's inequality discards $`O(X^{1/2}n^2\ln(2n))`$ primes covering all exceptional marks and shells, including both possible widths. At the remaining primes every shell pair has probability at most $`X^{-1/2}`$ of this repeated-root event at each given mark. [Squarefree discriminant accounting](when-the-entire-binary-collision-bridge-lifts-at-the-original-width.md#one-sampled-polynomial-per-source)

For each nonzero returning word choose one irreducible factor reducing to zero at $`x`$ by a fixed ordering. Different selected factors for two words force the repeated-root event just bounded. The bound survives any mixture of the positive support shells. For independent activities $`r,r'\ge Ah`$, the unconditional probability of both words returning and being nonzero is at least $`e^{-2E}/4`$ by the preceding zero-word bound. Conditional on both being nonzero returns, the probability of disagreement between the selected factors is at most $`4X^{-1/2}e^{2E}=O(X^{-1/3})`$ after decreasing $`h_0`$. At fair activity the largest probability assigned to a factor is at least the probability of equal selections in two independent draws. Compare this most probable factor with any other activity using independent draws: a different selection there incurs the same disagreement bound up to a factor two. This supplies one marked factor for the entire interval. Its degree is at most $`n`$ and a cyclotomic polynomial of such degree has order at most $`2n^2`$, so the factor is nontorsion at the specified orders. The fair coefficient-one bound and presence of the factor therefore hold jointly with probability $`1-o(1)`$ on this prime set along every slow sequence.

The leading coefficient in (2) is sharp if nontorsion units of arbitrarily small positive log measure exist. For each fixed such unit of log measure $`H<\ln2`$ and degree $`d`$, every sufficiently large reducing prime has $`d\ln n+(n-1)H<\ln p`$. The integer norm of any signed word nonzero at the unit is then less than $`p`$, so its entire fair partition agrees with the native one. Reductions of order above $`\sqrt p`$ occur on positive proportions of large dyads. The power-basis embedding box bounds the native support by $`C_P(1+n)^d e^{nH}`$. Hence $`E/n\le H+o_P(1)`$, whereas the finite bound used in (1) gives $`E/n\ge I(H)=H-O(H^2)`$. Taking a diagonal with $`H\to0`$ and these primes sufficiently large gives $`H(G)/(E/n)\to1`$ in probability, since both nonzero returns contain the marked factor. More precisely, the fair difference estimate for a full monic unit polynomial of small log measure $`v`$ bounds its collision probability by $`\exp[-n(v-113v^3/2940-O(v^4))]`$. In the divisor union, first use (1) to discard all divisors above a fixed small measure. On the remaining interval a lower envelope $`v-113v^3/2940-Cv^4`$ is increasing. On the diagonal take $`(B_n+\sqrt E)/n=o(H^3)`$ and $`E/n\le H+o(H^3)`$, increasing the prime at each fixed unit. Inverting the lower envelope in the same divisor union shows that the remaining factors together have log measure at most $`(113/2940+o(1))H^3`$ with probability tending to one. The marked factor is consequently simple in the gcd. [Seven-site estimate for the ordinary fair differences](biased-binary-differences-and-the-largest-polynomial-residue-class.md#a-sharp-coefficientwise-moment-bound-for-one-fair-layer)

A uniform positive lower bound for $`E/n`$ over all high-order marks remains open. [Fixed reducing primes and the original-width support bound](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## Multiplicities detected by sparse returns

Let $`Q`$ be a monic irreducible nontorsion unit polynomial, $`a\ge1`$ an integer, and $`v=aH(Q)`$. For all word lengths $`N`$ and $`0<r\le1`$, the zero atom for the sparse signed word satisfies
```math
 -N^{-1}\ln Z_{Q^a}(r)\ge v\bigl(1-Ce^{-c r/v}\bigr)
                 \qquad(0\lt v\le c_0 r).                                  \tag{8}
```
The constants are absolute, including when the degree and the multiplicity vary. For a prescribed nonzero first word $`U`$, (8) bounds the probability that a second sparse return at the original multiplier shares any given multiplicity of any nontorsion factor. There are at most $`C\ln^4(2n)`$ such choices: their count is the sum of the multiplicities of nontorsion factors of $`U`$, bounded using $`H(U)\le\tfrac12\ln n`$ and the degree-uniform Dobrowolski bound in (3).

In particular put $`h=E/n`$ and suppose $`h\to0`$, $`r/h\to\infty`$. With probability tending to one, for **every** nontorsion primary factor $`Q^a`$ of the observed gcd,
```math
 aH(Q)\le h\bigl(1+C e^{-c r/h}\bigr)
                +O\bigl((\ln\ln(3n)+w)/n\bigr) ,                        \tag{9}
```
where $`w\to\infty`$ is arbitrary with $`w=o(E)`$. The estimates hold conditionally on any nonzero first word. To see this, the argument for (4) already discards $`H(G)>C_1h`$ with probability $`e^{-cE}`$, so only $`v\le C_1h`$ need be tested. For each candidate, the conditional probability is at most $`e^E Z_{Q^a}(r)`$. Insert (8), sum over the polylogarithmic list and absorb $`\ln\ln(3n)+w`$ in the cutoff. The failure probability is $`O(e^{-w}+e^{-cE})`$. In particular any marked factor of measure greater than $`(1/2+\delta)h`$ for fixed $`\delta>0`$ occurs simply whenever it is recovered, outside an event of this vanishing probability. This applies at $`r\to0`$, where (4) uses $`O(nr)=o(n)`$ occupied digits.

In fact, for any fixed $`\delta>0`$, activity $`r=A_\delta h`$ suffices for simplicity above $`(1/2+\delta)h`$. A repeated such factor would have $`v>(1+2\delta)h`$. After discarding $`v>C_1h`$ as above, choose $`A_\delta`$ so that (8) costs at least $`(1+\delta)E`$ in the unconditional exponent. The divisor union now costs only $`e^{-c_\delta E}`$ in probability after conditioning on a modular return. By (7), the probability that both nonzero observations contain the selected marked factor is at least $`e^{-o(E)}`$. Consequently simplicity above this threshold still holds with probability tending to one conditional on both observations recovering that factor, at every prime along a slow sequence. These observations occupy $`O_\delta(E)`$ sites each, by (4) and the same comparison of failure probabilities.

Here is a proof of (8) that retains the multiplicity through each change of variable. Write $`f_r(\phi)=(1+r\cos\phi)/(1+r)`$. For a positive integer $`k`$, $`f_r^k`$ is the characteristic function of the sum of $`k`$ independent signed digits. Write $`\lambda(B,k)`$ for the limiting negative log zero probability per site for these digits modulo $`B`$. It exists and lower bounds every finite-length rate: returns on two separate blocks can be concatenated, so their negative log probabilities are subadditive.

Let $`\beta`$ be a root of $`Q`$, and let $`J`$ be the minimal polynomial of $`\beta^2`$. Inside $`\mathbb Q[T]/(Q^a)`$, the cyclic algebra on $`T^2`$ has annihilator $`J^a`$, because substitution $`S=T^2`$ preserves the multiplicity at the nonzero root $`\beta`$. If squaring preserves the field degree, split a length-$`2m`$ signed sum into $`A+TB`$, whose pieces before multiplication by $`T`$ are independent and identically distributed on the even algebra. Cauchy–Schwarz for their endpoint probabilities bounds the zero probability by $`\Pr(A=A')`$ with $`A'`$ an independent copy. The new digit characteristic function is $`f_r^{2k}`$, and $`H(J^a)=2H(Q^a)`$. Hence $`\lambda(Q^a,k)\ge\lambda(J^a,2k)/2`$. If the field degree drops, it halves, $`Q(T)=J(T^2)`$, and the even and odd powers are independent subspaces over the rationals. The zero event then requires both halves to vanish, giving $`\lambda(Q^a,k)=\lambda(J^a,k)`$ and $`H(J^a)=H(Q^a)`$.

Start at $`k=1`$ and continue until $`1/4\le kv\le1/2`$, taking $`c_0\le1/4`$. Only finitely many field-degree drops can occur. The resulting primary modulus $`D`$ has $`H(D)=kv`$ and the original rate is at least $`\lambda(D,k)/k`$. For $`|\phi|\le\pi`$, the kernel $`f_r(\phi)^k`$ is at most $`e^{-\sigma^2\phi^2/2}`$ with $`\sigma^2=4kr/[\pi^2(1+r)]`$. The centered integer Gaussian digit of weights proportional to $`e^{-j^2/(2\sigma^2)}`$ has characteristic function at least this large by pairing opposite translates in Poisson summation. Fourier inversion and the reflected Gaussian estimate for full polynomial relations, valid with multiplicities, therefore give
```math
 \lambda(D,k)\ge\ln(D_\sigma/D_{\sigma e^{-kv}}),\qquad
                     D_t=\sum_{j\in\mathbb Z}e^{-j^2/(2t^2)} .
```
Indeed that estimate reflects the inside roots of $`D`$ while preserving the coefficient norm of every multiple, and sums the discrete Gaussian over the resulting cofactor pivots of spacing $`e^{kv}`$. As $`1/4\le kv\le1/2`$, Poisson summation gives a log ratio at least $`kv-Ce^{-c kr}`$ when $`r/v`$ is large. Divide by $`k`$ to obtain (8). [Reflected Gaussian estimate for a sparse word](what-random-thinning-retains-at-one-slow-prime-multiplier.md#a-finite-lower-bound-from-the-masked-collision-kernel) · [The double-root case](when-one-uninterrupted-return-detects-a-double-root.md)
