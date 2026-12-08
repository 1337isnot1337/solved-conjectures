# What a short relation at a power proves at the original multiplier

Let $`p`$ be a sufficiently large prime, $`n=\lceil\log_2 p\rceil`$, and $`x\in\mathbb F_p^\times`$ have order greater than $`\sqrt p`$. For independent fair bits $`B_i,B'_i`$ write $`E_m(y)=-\ln\Pr(\sum_{i<m}(B_i-B'_i)y^i=0)`$ and $`h=E_n(x)/n`$. A relation at any positive power of $`x`$ can certify growth at $`x`$ itself.

Suppose $`P\in\mathbb Z[T]`$ has degree $`t\ge1`$, coefficient sum $`W=\sum_i|P_i|\ge2`$, and $`P(x^k)=0\bmod p`$ for an integer $`k\ge1`$. Put $`f(t)=(\ln(3+t)/\ln\ln(5+t))^3`$. With an absolute implicit constant,
```math
 h\gg\min\left\{\frac1{f(t)},\ \frac n{kt},
                     \frac{\ln(2+\ln W)}{\ln(2W)}\right\}.              \tag{1}
```
In particular, for any fixed nonconstant $`P`$ and fixed $`C`$, every such $`x`$ with $`k\le Cn`$ has at least $`\exp(c_{C,P}n)`$ distinct endpoints at the original binary width. This includes, for example, every power hitting a root of $`T^2-T-1`$. Earlier estimates treat rational targets and polynomials with no algebraic-unit root at every prime. [Moving rational returns, (2)](binary-growth-from-the-order-or-a-moving-rational-return.md)

## A bound from the field of the target

We may assume $`h`$ is smaller than an absolute constant. The single-multiplier inverse theorem supplies a nontorsion algebraic unit $`\alpha`$, marked at $`x`$, such that $`d=[\mathbb Q(\alpha):\mathbb Q]\ll nh/\ln(2+1/h)`$ and $`H=\ln M(\alpha)\ll h`$. Here marking means that evaluation at $`x`$ defines a surjection $`\mathbb Z[\alpha]\to\mathbb F_p`$. Write $`h_{\mathrm W}`$ for absolute logarithmic Weil height. [Single-mark inverse and norm inequality, (3)–(4)](binary-growth-from-the-order-or-a-moving-rational-return.md#separating-a-power-return)

If $`P(\alpha^k)\ne0`$, its norm is a nonzero integer divisible by $`p`$. Indeed multiplication by $`P(\alpha^k)`$ has singular reduction on the power order since its image maps to zero at $`x`$. At each embedding $`\sigma`$ the value has modulus at most $`W\max(1,|\sigma\alpha|)^{kt}`$. Consequently
```math
                 \ln p\le d\ln W+ktH.                                  \tag{2}
```
Either $`h\gg n/(kt)`$ or $`h\ln W/\ln(2+1/h)\gg1`$. Inverting the latter increasing expression in $`h`$ gives the third term in (1).

If $`P(\alpha^k)=0`$, put $`K=\mathbb Q(\alpha^k)`$, $`d_k=[K:\mathbb Q]\le t`$ and $`e_k=d/d_k`$. The norm $`\nu=N_{\mathbb Q(\alpha)/K}\alpha`$ is an algebraic unit of $`K`$. Its conjugate factors over $`K`$ differ from $`\alpha`$ by roots of unity, so $`\nu`$ is $`\alpha^{e_k}`$ times a root of unity and is nontorsion. Hence
```math
 H=d_k h_{\mathrm W}(\nu)\ \ge\ \ln M(\nu)\ \gg\ 1/f(t).               \tag{3}
```
The final inequality is Dobrowolski's in degree at most $`t`$, with bounded degrees included by Northcott. This proves (1). In this branch one may retain the stronger input $`d_k`$ times the least positive height of a unit in $`K`$. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

Conversely, along any sequence with $`h\to0`$, every arithmetic progression of powers
$`x^a,x^{a+k},\ldots,x^{a+kt}`$ has all its binary sums distinct whenever
```math
    kt\le c n/h,\qquad
    t\le\exp\!\left(c h^{-1/3}\ln(2/h)\right),                         \tag{4}
```
for sufficiently small absolute $`c`$. A collision supplies a nonzero signed $`P`$ of degree at most $`t`$ and $`W\le t+1`$, after dividing out the initial unit. The first restriction makes the $`ktH`$ term in (2) smaller than $`(\ln p)/2`$. The second makes $`d\ln(t+1)=o(n)`$ and $`f(t)\ll c^3/h`$ in the growing range where its upper envelope is largest. Thus neither (2) nor (3) is possible. Equivalently one can allow arbitrary integral coefficients with $`\ln W\le c\ln(2+1/h)/h`$ under the same two restrictions. This exclusion is simultaneous over starts, strides and coefficients at the actual prime.

## Returning from the powered entropy to the original word

Let $`\alpha`$ be the scalar source chosen by the all-mask collision theorem, so it has the preceding bounds and $`0\le E_n(\alpha)-E_n(x)\le\epsilon_h E_n(x)`$, where $`\epsilon_h=C\exp[-c\exp(c'/h)]`$. In particular the same choice works at **every** stride $`k`$. With $`e_k=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$,
```math
             \frac{e_k}{k}E_n(x^k)\le(1+\epsilon_h)E_n(x).              \tag{5}
```
Here $`E_n(\alpha)`$ denotes the collision entropy over the number field. A scalar projection through a marked irreducible factor can only decrease that native entropy. [All-mask comparison for the full relation polynomial, (1)–(2)](what-many-simultaneous-power-relations-cost-in-one-binary-word.md) · [Single-source comparison on arbitrary masks](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md)

To prove (5), group the original $`n`$ indices by their classes $`s\bmod k`$ and denote the class sizes by $`m_s`$. Over $`K=\mathbb Q(\alpha^k)`$, any $`e_k`$ consecutive powers of $`\alpha`$ are independent. This is true even for a cyclic interval of classes modulo $`k`$, since wrapping replaces a vector by a nonzero $`K`$-multiple of itself. In the selected classes the native return probability factors exactly into the individual lane probabilities. Adding the other independent bits can only decrease collision probability, by contraction of the counting-measure $`\ell^2`$ norm. Reduction gives $`E_{m_s}(\alpha^k)\ge E_{m_s}(x^k)`$. Choose the cyclic interval that captures the largest sum of these modular entropies. Averaging all starting classes pays a fraction $`e_k/k`$. Finally $`\sum_s E_{m_s}(x^k)\ge E_n(x^k)`$, by concatenating independent consecutive blocks of lengths $`m_s`$ and asking them all to return. Empty classes cost zero, so uneven lengths and $`k>n`$ require no change.

The factor in (5) can be tested quantitatively against the native measure. For any marked nontorsion unit $`\alpha`$ put $`H_k=(k/e_k)H`$ and retain $`d_k=d/e_k`$. If $`d_k\ln n+(n-1)H_k<\ln p`$, every signed word through width $`n`$ vanishes at $`x^k`$ exactly when it vanishes at $`\alpha^k`$, by the norm test in its own field. For $`0<H_k\le h_0`$ with $`h_0`$ an absolute small constant one then has
```math
  n H_k(1-Ce^{-c/H_k})\le E_n(x^k)\le nH_k+d_k\ln(Cn).                 \tag{6}
```
The upper bound counts native values in the archimedean box with radii $`n\max(1,|\sigma(\alpha^k)|^{n-1})`$ by unit-scale cells and uses Cauchy–Schwarz. The lower bound is the reflected Gaussian collision estimate at this single unit, uniform in degree and width. [Finite Gaussian bound, (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

Consequently, whenever $`d\ln(2n)=o(nH)`$ and $`H_k\to0`$, the actual ratio $`E_n(x^k)/E_n(x)`$ is $`(1+o(1))k/e_k`$, simultaneously throughout such ranges. Indeed $`e_k\le k`$ implies $`H\le H_k`$, both norm tests hold eventually, and the relative upper error at the powered multiplier is only $`d\ln(Cn)/(knH)`$. Thus a power preserving the field degree can multiply the entropy by its whole stride. If the relative degree is the whole stride the two rates agree. The assertion is an implication for any such sequence. It also gives explicit bounds from (6) at each fixed small measure.

The same estimates describe the actual overlap inside the original $`n`$ sites. Here $`k=o(n)`$ follows from $`k=H_k e_k/H\le H_k d/H`$. Each lane has $`m_s=\lfloor n/k\rfloor`$ or $`\lceil n/k\rceil`$ sites. Applying (6) at that width gives $`E_{m_s}(x^k)=(1+o(1))E_n(x)/e_k`$, uniformly in the lane and stride under these hypotheses. Indeed its leading term is $`m_s H_k=(1+o(1))nH/e_k`$ and its relative upper error is $`O(d\ln(Cn)/(nH))`$. Let $`\rho_k`$ be the probability that every lane subtotal agrees in two independent words, conditional on their full endpoints agreeing at $`x`$. Independence before conditioning gives the exact identity $`-\ln\rho_k=\sum_s E_{m_s}(x^k)-E_n(x)`$. Thus the conditional cost is $`(k/e_k-1+o(k/e_k))E_n(x)`$. When $`e_k=1`$, each single lane retains asymptotically all the original collision entropy. When $`e_k=k`$, the conditional probability is exactly one, by native lane independence and the two exact norm tests.

## A numerical obstruction at high multiplicative order

There are unconditional examples where even squaring nearly doubles the collision entropy. Let $`\tau=1.1762808\ldots`$ be Lehmer's Salem number and $`H=\ln\tau`$. At every sufficiently large prime with a reduction $`z`$ of $`\tau`$, the original-width entropy satisfies $`E_n(z)\le nH+O(\ln n)`$. The positive powers of $`\tau`$ all have degree ten since $`\tau`$ is the unique conjugate of largest modulus. At $`z^2`$, norm transfer is exact because $`2H<\ln2`$. The reflected Gaussian estimate at stride two gives
```math
 \frac{E_n(z^2)}n\ \ge\ \frac12\ln\frac{D_1}{D_{\tau^{-4}}}
       \ \ge\ 2H-\frac{1}{\exp(2\pi^2/\tau^8)-1}\ >\ 1.97H .          \tag{7}
```
Here $`D_v=\sum_{j\in\mathbb Z}e^{-j^2/(2v^2)}`$. For the second inequality apply Poisson summation, then $`\sum_{j\ge1}e^{-u j^2}\le1/(e^u-1)`$ and $`\ln(1+s)\le s`$. The defining polynomial gives $`1.176<\tau<1.1763`$, so $`H>0.16`$ and $`2\pi^2/\tau^8>5.37`$. There are high-order reductions in a positive proportion of every sufficiently large dyad. [The Salem polynomial and the dyadic order sieve](when-two-geometric-walks-have-the-same-dyadic-relation-code.md#an-explicit-pair-and-a-certificate-for-its-true-returns)

The same obstruction holds with unbounded relative degree. Put $`K=\mathbb Q(\tau)`$ and choose a homomorphism $`v:\mathcal O_K^\times\to\mathbb Z`$ with $`v(\tau)\ne0`$, using the free abelian unit group modulo torsion. Choose an odd prime $`\ell\nmid v(\tau)`$. For each $`k=\ell^j`$, put $`\alpha=\tau^{1/k}`$ and $`e=[K(\alpha):K]`$. The relative norm of $`\alpha`$ is a unit whose $`k`$th power is $`\tau^e`$. Applying $`v`$ gives $`k\mid e`$, while $`T^k-\tau`$ gives $`e\le k`$. Since $`\mathbb Q(\tau^2)=K`$, this proves $`[\mathbb Q(\alpha):\mathbb Q(\alpha^{2k})]=k`$. At any prime-field reduction $`x`$ of $`\alpha`$, grouping the word into its $`k`$ classes gives
$`E_n(x)\le nH+O(k\ln(2+n/k))`$ by applying the archimedean support bound used in (6) separately to the lane lengths at base $`\tau`$. As $`k=o(n)`$ the error is $`o(n)`$, while (7) applies to $`z=x^k`$. For each fixed $`k`$ such roots of order greater than $`\sqrt p`$ occur at a positive proportion of the primes in each sufficiently large dyadic interval. Taking the dyads successively large gives $`k\to\infty`$ and $`\liminf E_n(x^{2k})/E_n(x)>1.97`$. Thus even after accounting for the field-degree loss, a proposed uniform bound near equality of the two ordinary entropies fails on genuine prime cycles. These examples have a fixed positive original entropy rate. A uniform positive rate for every original high-order multiplier remains open. [High-order reductions for a fixed nontorsion unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)
