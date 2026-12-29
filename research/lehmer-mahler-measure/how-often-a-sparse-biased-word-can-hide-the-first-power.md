# How often a sparse biased word can hide the first power

At an odd prime $`p`$, fix $`x\in\mathbb F_p^\times`$ and a width $`n\ge1`$. Write $`Y_n`$ for the number of endpoints of ordinary binary words on $`1,x,\ldots,x^{n-1}`$. For independent Bernoulli $`q`$ bits on the tail $`x,\ldots,x^{n-1}`$, let $`\nu`$ be their sum law. Its overlap with its translate by one is $`\rho=\sum_z\min(\nu(z),\nu(z+1))=1-\tau`$. Complementing every bit reflects and translates the tail law, so take $`0<q\le1/2`$. Put $`K=\rho/q`$. Let $`b`$ be the maximum size of a subset of the original sites with all its binary sums distinct. With absolute constants, whenever $`K\ge2`$,
```math
 \frac b n\ll\frac{\ln(2K)}K,\qquad
 \frac{\ln Y_n}n\ll\frac{\ln^2(2K)}K .                                  \tag{1}
```

Consequently, along any sequence of marks with widths tending to infinity, $`\ln Y_n=o(n)`$ if and only if some choice $`q\to0`$ gives $`\rho/q\to\infty`$. This includes overlaps that tend to zero. At $`n=\lceil C\ln p\rceil`$ and order at least $`\kappa n`$, every sufficiently large prime and every bias $`0<q\le1/2`$ satisfy
```math
 \rho\ll_{C,\kappa}q\left(\frac{\ln n}{\ln\ln n}\right)^3.                \tag{2}
```
Under Lehmer's conjecture the bound is $`O_{C,\kappa}(q)`$. The linear dependence on the bias occurs at actual multipliers. For $`n\ge3`$ and $`x^2=x+1`$, the two tail patterns using just one of $`x,x^2`$ have the same probability and sums differing by one. Keeping the other bits identical gives $`\rho\ge q(1-q)`$.

## Adding independent copies of the tail

Put $`m_z=\min(\nu(z),\nu(z+1))`$. Give the fair pair $`\{z,z+1\}`$ mixture mass $`m_z`$. The mass used at $`z`$ is $`(m_{z-1}+m_z)/2\le\nu(z)`$, so a draw from $`\nu`$ supplies a fair jump of one with probability $`\rho`$. In $`r`$ independent copies, expose which draws use a pair, their starting residues and the other draws. Up to translation the conditional sum is an ordinary fair binomial reduced modulo $`p`$, with $`D\sim\mathrm{Bin}(r,\rho)`$ trials. Its distance from its unit translate is at most $`\sqrt{2/(D+1)}`$, by unimodality and the central binomial bound before reduction. Convexity, Cauchy–Schwarz and the binomial identity give
```math
 \|\nu^{*r}-(1+\nu^{*r})\|_{\mathrm{TV}}
 \le\sqrt{2\,\mathbb E[(D+1)^{-1}]}
 =\sqrt{\frac{2[1-(1-\rho)^{r+1}]}{(r+1)\rho}} .                       \tag{3}
```
Here $`1+\nu^{*r}`$ denotes translation. If $`\rho>0`$, take $`r=\lceil8/\rho\rceil`$, which makes (3) at most $`1/2`$.

Form a background sum on $`2n-1`$ consecutive sites with independent $`\mathrm{Bin}(r,q)`$ digits. For each $`0\le i<n`$ the part on sites $`i+1,\ldots,i+n-1`$ has the law of $`x^i`$ times a draw from $`\nu^{*r}`$. Thus the background has variation at most $`1/2`$ under translation by each $`x^i`$. Add independent fair bits on the $`b`$ sites with distinct sums. Each costs at most $`(\ln2)/2`$ in entropy even after the preceding additions. Indeed, when the two conditional laws of a fair-bit observation have common mass $`1-v`$, that part can be drawn independently of the bit and its mutual information is at most $`v\ln2`$. The added bits alone have entropy $`b\ln2`$, so the background has entropy at least $`b(\ln2)/2`$.

A nonnegative integer digit of mean $`s`$ has entropy at most $`G(s)=(1+s)\ln(1+s)-s\ln s`$ by comparison with the geometric law of that mean. The background therefore has entropy at most $`(2n-1)G(rq)`$. Since $`rq\le9/K`$, we have $`G(rq)\ll\ln(2K)/K`$ for $`K\ge2`$. This proves the rank bound. The lexicographically least endpoint representatives shatter only sets with distinct sums, since a collision on a shattered set would allow a smaller replacement there. Sauer–Shelah gives $`Y_n\le\sum_{i=0}^b\binom ni`$, proving the support bound in (1). [Binary rank and support](growth-between-consecutive-layers-of-prime-cycle-subset-sums.md)

Conversely set $`u=(\ln Y_n)/n`$. For iid bias $`q`$ let $`h_j`$ be the endpoint entropy at width $`j`$. The increment $`h_n-h_{n-1}`$ is the mutual information about the first bit. It decreases with width by convolution, hence is at most $`h_n/n\le u`$. Pinsker applied to each conditional law relative to their mixture bounds it below by $`2q(1-q)\tau^2`$. Thus when $`u\to0`$, taking $`q=\sqrt u`$ eventually gives $`\tau\to0`$. Choosing $`q=4u`$ instead gives $`K\ge1/(8u)`$ for $`u\le1/8`$.

## Exact transfer at logarithmic width

Put $`L=\ln p`$ and $`E=-\ln\max_z\Pr(X_n=z)`$ for the **fair** sum $`X_n`$. At $`n=\lceil C L\rceil`$, (1) gives $`E\le\ln Y_n\ll n\ln^2(2K)/K`$. Suppose
```math
                 K\ge A_C\ln n\,(\ln\ln n)^2                              \tag{4}
```
with a sufficiently large fixed $`A_C`$. The observed-atom lifting theorem at $`w=(\ln2)L/(8E)`$ then has $`e^w>\sqrt n`$. Indeed $`K/\ln^2(2K)`$ increases for large $`K`$, so it suffices to check the threshold (4). The theorem selects a width $`t\ge n`$, a rational subspace of multiples of a polynomial with a marked irreducible unit factor $`P`$, and the orthogonal projection of the width-$`t`$ modular relation lattice off that subspace. Every nonzero vector in this projected lattice has norm greater than $`e^w`$. A signed return at the original width, padded by zeros, has norm at most $`\sqrt n`$. Its projection must vanish, so it vanishes at a root $`\alpha`$ of $`P`$. Conversely every native equality reduces at $`x`$. Thus the entire binary partition agrees, and the two conditional tail distributions have exactly the same overlap at $`x`$ and at $`\alpha`$ for every bias. [Observed-atom lift and projected-lattice separation](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

The root $`\alpha`$ is nontorsion if $`\mathrm{ord}_p x\ge\kappa n`$ and $`n`$ is sufficiently large. A root of unity of order $`s`$ would satisfy $`\mathrm{ord}_p x\mid s`$. Its first $`\ell=\lfloor\min(1,\kappa)n/A_0\rfloor`$ powers have fair minimum entropy at least $`c\ell`$ by the uniform cyclotomic prefix bound, with $`A_0`$ sufficiently large absolute. Conditioning on the other bits then contradicts $`E=o(n)`$ from (4) and exact transfer. [Cyclotomic prefix bound](near-full-binary-entropy-for-prefixes-of-high-order-roots-of-unity.md)

Let $`H=\ln M(P)`$ and $`d=\deg P`$. The two real linear observations of a native word taking its first jump to one have tail squared coefficient sums at most $`(e^{2H}-1)^{-1}`$ and $`(2^{d/n}-1)^{-1}`$, respectively. For either observation let $`Z`$ be its biased tail sum with variance $`\sigma^2`$. Every half-open interval of length one has mass at most $`\tau`$, by testing the difference of the distribution functions of $`Z`$ and $`Z+1`$. Smoothing with an independent uniform variable on an interval of length one thus gives density at most $`\tau`$ and variance $`\sigma^2+1/12\ge1/(12\tau^2)`$. The lower bound follows by filling the interval nearest the mean first. Since $`\tau^{-2}-1\ge\rho`$ and $`\sigma^2`$ is $`q(1-q)`$ times the squared coefficient sum, this gives
```math
             e^{2H}-1\le12/K,\qquad 2^{d/n}-1\le12/K .                   \tag{5}
```
In particular $`H\ll1/K`$ and $`d\ll n/K`$. For a nontorsion unit of degree at most $`n`$, Dobrowolski gives $`H\gg(\ln\ln n/\ln n)^3`$ for all large $`n`$. This proves (2) above (4), and below (4) it follows from $`\ln n\,(\ln\ln n)^2=o((\ln n/\ln\ln n)^3)`$. Under Lehmer the observed-atom theorem gives $`E\gg_{C,\kappa}n`$ outright at these orders, by its native minimum-entropy bound and the same cyclotomic branch. Equation (1) then bounds $`K`$ by a constant at all scales. [Native linear observations](how-many-disjoint-sets-can-match-the-first-binary-power.md#a-linear-observation-shared-by-the-matchings) · [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

The native scale can also be read in the other direction. For a fixed nontorsion unit of log measure $`H`$, its limiting first-bit information at bias $`q`$ is at most $`H`$ by the native embedding-box bound and the decreasing entropy increments. Thus $`\tau_\infty(q)\le\sqrt{H/[2q(1-q)]}`$ by the same Pinsker bound. For small $`H>0`$ take $`q=9H/8`$. Together with the stable observation in (5), which applies at every native width before taking the limit, this yields the following as $`H\to0`$. [Native embedding-box bound](how-much-information-the-next-binary-power-adds.md#the-two-native-prediction-estimates)
```math
 \frac{8/27-o(1)}H\le
 \sup_{0\lt q\le1/2}\frac{1-\tau_\infty(q)}q
 \le\frac{12}{e^{2H}-1}.
```
