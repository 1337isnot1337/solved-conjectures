# How many nearly lossless frequencies represent each translated product?

On the prime field let $`x`$ have multiplicative order greater than $`\sqrt p`$. Take $`m\ge n=\lceil\log_2p\rceil`$. For the fair binary sum on $`1,x,\ldots,x^{m-1}`$, put

```math
 F(h)=\prod_{j=0}^{m-1}\cos^2(\pi h x^j/p),\qquad
 S_c=\{h:F(h)\ge c\},\qquad N(c)=|S_c|.
```

Set $`c_0=e^{-\pi^2/1024}`$, $`Q=\ln p`$ and $`A=\ln(p/N(c_0))`$. Suppose $`p\to\infty`$ and $`A=o(Q)`$. Then one can select a transmission level $`C\to1`$ from the data at each prime, with $`N=N(C)=p^{1-o(1)}`$, such that simultaneously for all $`b,d\in\mathbb F_p`$ and $`v\in\mathbb F_p^\times`$,

```math
 \#\{(h,k)\in S_C^2:(h-b)(k-d)=v\}
       =(1+o(1))N^2/p.                                                   \tag{1}
```

There is also a result at the prescribed level $`c_0`$. Consider lists of $`r`$ fractional linear maps with distinct poles on the projective line. In affine coordinates these are $`u\mapsto b_i+v_i/(u-d_i)`$ at distinct finite poles, with at most one map $`u\mapsto b_i+v_i u`$. All $`v_i`$ are nonzero. A configuration is a finite field element away from the finite poles whose images under all maps belong to the specified set. At $`c_0`$ the largest admissible length $`1\le r\le p+1`$ for which **every** such list has a configuration is of order $`Q/A`$, with absolute implied constants. At the selected level $`C`$, the number of configurations is $`(1+o(1))p(N/p)^r`$ uniformly for every list of length $`1\le r\le (Q/(1+A))^{1/16}`$.

## Raising the transmission level

The centered integer tapes $`([hx^j]_p)_{j<m}`$ for $`h\in S_{c_0}`$ have Euclidean norm at most $`p/32`$. Indeed $`-2\ln\cos(\pi y)\ge\pi^2 y^2`$ on the centered interval. The first deficient window in the fixed-level count supplies a rational subspace of dimension at most $`\ell\le A/\ln4`$ containing the full tapes. To see the full dimension, the constrained middle interval satisfies an order-$`s_0`$ recurrence with nonzero end coefficients and has $`\ell-s_0`$ omitted boundary entries. For the rank bound, equation (4) of that count has nonnegative extra term $`(m+1-2\ell)\ln M(D)`$ after collecting the term $`\ell\ln4`$. Its count uses the larger energy ball. Along the sequences here $`N(c_0)\ge2`$ eventually. [Common recurrence and determinant bound](counting-nearly-lossless-affine-channels-at-a-fixed-transmission-level.md)

Intersect this subspace with the integer lattice. For any integer $`2\le q<p`$, take the largest residue class of the tapes modulo $`q`$ times the resulting lattice. Subtract one tape of the class from every member and divide by $`q`$. There are at least $`N(c_0)q^{-\ell}`$ resulting tapes. Their coordinates are integral, have norm at most $`p/(16q)`$, and reduce to the required powers times the difference of the two starts divided by $`q`$. Centering is automatic and different starts give different tapes. The inequality $`-2\ln\cos(\pi y)\ll y^2`$ for $`|y|\le1/4`$ gives, for an absolute constant $`D`$,

```math
                N(e^{-D/q^2})\ge N(c_0)q^{-\ell}.                        \tag{2}
```

Also $`A\ge\ln n-O(1)`$. Membership in $`S_{c_0}`$ implies $`\sum_{j<n}\cos(2\pi hx^j/p)\ge n+2\ln c_0`$ by $`\ln t\le t-1`$ applied to each squared cosine. For large $`p`$ the first $`n`$ powers are distinct up to sign, so this sum has uniform second moment $`n/2`$.

## Counting lists of fractional linear maps

Write $`\langle f\rangle=p^{-1}\sum_h f(h)`$ and $`\|f\|_{\mathcal A}=\sum_\xi|\widehat f(\xi)|`$ using the Fourier transform normalized by $`1/p`$. Each squared cosine has nonnegative Fourier coefficients summing to one. Thus $`\|F^k\|_{\mathcal A}=1`$ for all nonnegative integers $`k`$. For functions $`f_i`$ and any admissible list $`\phi_i`$ with $`d`$ finite poles, Fourier expansion gives

```math
 \left|\sum_{u\,\text{away from poles}}\prod_{i=1}^r f_i(\phi_i(u))
            -(p-d)\prod_{i=1}^r\langle f_i\rangle\right|
       \ll r\sqrt p\prod_{i=1}^r\|f_i\|_{\mathcal A}.                    \tag{3}
```

Every nonzero vector of Fourier indices gives a rational phase with a simple pole at a private pole of an active map, possibly at infinity. A function of the form $`g^p-g+\mathrm{constant}`$ cannot have a simple pole. The additive character bound for a rational function with at most $`r`$ simple poles gives $`O(r\sqrt p)`$, including the omission of at most $`r`$ further points. The zero vector gives the displayed main term. [Cochrane and Pinner, Theorem 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf)

For the fixed-level lower bound choose a constant $`b`$ with $`\sqrt{c_0}<b<1`$. A fixed $`q`$ in (2) gives $`N(b)/p\ge e^{-D_1(1+A)}`$ for an absolute $`D_1`$. Write $`w_k=\langle F^k\rangle`$, so $`w_k\ge b^k e^{-D_1(1+A)}`$. Choose an even $`k`$ of order $`1+A+\ln(2r)`$, with a sufficiently large absolute multiplier, so that $`r c_0^{k/2}\le w_k/4`$. Use (3) with $`f_i=F^k`$. On the part where $`F(\phi_j(u))<c_0`$, bound the $`j`$th factor by $`c_0^{k/2}F(\phi_j(u))^{k/2}`$ and use (3) again. Summing those upper bounds costs at most $`(p-d)w_k^r/4+O(r^2\sqrt p)`$, since $`w_{k/2}\le1`$. All weights are at most one. For $`1\le r\le c Q/A`$ with sufficiently small absolute $`c>0`$, we have $`\ln(2r)=O(A)`$ and $`p w_k^r\ge p^{3/4}`$. Hence the number of configurations in $`S_{c_0}`$ is at least

```math
                   \tfrac12 p w_k^r\ge\tfrac12 p e^{-D_2 r A}.           \tag{4}
```

For the converse, fix $`r`$ distinct finite poles and residues one, and choose the $`b_i`$ uniformly and independently. The expected count is $`(p-r)e^{-rA}`$. For $`r=\lfloor Q/A\rfloor+1`$ it is below one, so some list has no configuration. Extending an empty list keeps it empty. This proves the claimed order at the original level.

## A cutoff with small relative approximation error

Put $`L=(Q/(1+A))^{1/16}`$, $`a=1-2/L`$, $`b=1-1/L`$, $`s=\lceil(1+A)L^2\rceil`$ and $`K=\lceil s L^4\rceil`$. For large $`p`$, equation (2) with $`q=\lceil D_3\sqrt L\rceil`$, $`D_3`$ an adequate absolute constant, gives $`N(b)\ge p\exp[-O((1+A)\ln(2L))]`$. The moment $`W=\sum_h F(h)^s`$ satisfies

```math
              W\ge b^s N(b),\qquad \ln(p/W)=O((1+A)L).                  \tag{5}
```

Draw a level $`C`$ with density $`s c^{s-1}N(c)/W`$ on $`0<c<1`$. Integration in $`c`$ shows its total mass is one. We have $`\Pr(C<a)\le p a^s/W=o(1)`$ by the bound on $`N(b)`$ and $`(a/b)^s\le e^{-s/L}`$. Also $`\Pr(N(C)<W/L)\le1/L`$ by integration of $`s c^{s-1}`$.

For $`a\le c<1`$ consider $`g_c(u)=(c/u)^s\mathbf 1_{\{u\ge c\}}`$, extended by zero at $`u=0`$. There exist polynomials of degree at most $`K`$, with $`P_c^-\le g_c\le P_c^+`$ on $`[0,1]`$, whose sums of absolute monomial coefficients are $`e^{O(K)}`$ and which satisfy

```math
       \sup_{0\le u\le1}\int_a^1(P_c^+-P_c^-)(u)\,\frac{dc}{c}
              \ll \frac{1}{a(K+1)}.                                      \tag{6}
```

Here is the construction. Express $`g_c(u)`$ as the integral over $`0<t<1`$ of the indicator of $`c\le u\le\min(1,ct^{-1/s})`$. Substitute $`u=(1+\cos(2\pi\theta))/2`$. The preimage consists of at most two circle arcs. When the upper endpoint is clipped at one, it is a single arc across zero, whose only endpoints come from the level $`c`$. On each arc use Selberg's degree-$`K`$ trigonometric interval majorant and minorant. Their gap is bounded by an absolute constant times $`(K+1)^{-1}`$ times the sum of the Fejér kernels at the two endpoints, kernels normalized to integral one. The pointwise inequalities extend to the closed arc by continuity from its interior and exterior. [Vaaler's periodic approximation, Theorems 18–19](https://doi.org/10.1090/S0273-0979-1985-15349-2)

At each moving endpoint with level $`v=c`$ or $`v=ct^{-1/s}\le1`$, we have $`dc/c=dv/v`$. On a monotone angular branch the absolute density is at most $`\pi/a`$ times angular Lebesgue measure. Integrating each translated kernel in its endpoint and then in $`t`$ proves (6). Average the majorants and minorants under $`\theta\mapsto-\theta`$. They are uniformly bounded since the normalized kernel divided by $`K+1`$ has maximum one. Each Fourier cosine mode of order $`j`$ is the Chebyshev polynomial $`T_j(2u-1)`$, with monomial coefficient sum at most $`7^j`$ by its recurrence. The bounded Fourier coefficients give the claimed polynomial coefficient bound after integrating in $`t`$.

Set $`G_c^\pm=(F/c)^sP_c^\pm(F)`$ and $`D_c=G_c^+-G_c^-`$. Then $`G_c^+\ge\mathbf 1_{S_c}\ge G_c^-`$, and the Wiener norms of $`G_c^+`$ and $`D_c`$ are $`e^{O(K+s)}`$ since $`c\ge a\ge1/2`$. Averaging the gap relative to the actual count gives

```math
 \mathbb E\left[\mathbf1_{\{C\ge a\}}\frac{\sum_h D_C(h)}{N(C)}\right]
  =\frac{s}{W}\sum_h F(h)^s\int_a^1(P_c^+-P_c^-)(F(h))\,\frac{dc}{c}
  \ll s/(aK).
```

The expectation is $`O(L^{-4})`$. Thus some $`C\ge a`$ has $`N=N(C)\ge W/L`$ and $`\sum_hD_C(h)\le L^{-2}N`$. Select this one level for every subsequent list. Write $`G=G_C^+`$, $`D=D_C`$ and $`I=\mathbf1_{S_C}`$. We have $`N/p\le\langle G\rangle\le(1+L^{-2})N/p`$, $`\langle D\rangle\le L^{-2}N/p`$, and $`\ln(p/N)=O((1+A)L+\ln L)`$.

## Uniformity in every prescribed product

In a product of $`r`$ indicators the pointwise difference upon replacing them by majorants is nonnegative and bounded by

```math
       \sum_{j=1}^r D(\phi_j(u))\prod_{i\ne j}G(\phi_i(u)).
```

Apply (3) to the product of majorants and to each summand. Relative to $`p(N/p)^r`$, the error from the means is $`O(rL^{-2}+r/p)`$ for $`r\le L`$. The absolute Fourier error is $`O(r^2\sqrt p)\exp(O(r(K+s)))`$. In this range $`r(K+s)=O((1+A)L^7)=o(Q)`$ and $`r\ln(p/N)=o(Q)`$. The relative Fourier error is therefore $`p^{-1/2+o(1)}`$, uniformly in the list. Taking the two functions $`u\mapsto b+u`$ and $`u\mapsto d+v/u`$ proves (1).

At $`m=\lceil\log_2p\rceil`$, the sharp fixed-level exponent shows that failure of Lehmer's conjecture is equivalent to existence of a sequence with $`A=o(Q)`$. On any such sequence the unweighted translated-product counts have (1) at selected levels tending to one. Conversely the existence of these selected sets of size $`p^{1-o(1)}`$ already gives $`A=o(Q)`$ by inclusion. Thus even pointwise multiplicative equidistribution of the surviving frequencies is compatible with the precise obstruction. The outstanding estimate is an absolute $`\delta>0`$ with $`A\ge\delta\ln p`$ for all eligible multipliers at the binary width. [Fixed-level exponent, equation (5)](counting-nearly-lossless-affine-channels-at-a-fixed-transmission-level.md)

## A common finite test at each prime

There is an equivalent covering question using the same maps for **all** eligible multipliers at a prime. Set $`m=n`$, denote the level set by $`S_{c_0}(x)`$, and minimize its deficit over the eligible multipliers to obtain $`A_*`$. Fix the ordered poles $`0,1,\ldots,p-1`$. Let $`R_p`$ be the least $`r`$ for which there exist translations $`b_0,\ldots,b_{r-1}`$ such that for every eligible $`x`$ and every $`u`$ outside the first $`r`$ poles, at least one frequency in the following list has transmission below $`c_0`$.

```math
                 b_i+\frac1{u-i},\qquad 0\le i\lt r.
```

For all sufficiently large primes there is an absolute lower constant in the bounds

```math
                Q/A_*\ll R_p\le\lceil Q/A_*\rceil+2.                     \tag{7}
```

For the upper bound put $`u_n(x)=p^{-1}\sum_h F(h)`$ for the multiplier $`x`$. Fourier orthogonality identifies this with the probability that the difference polynomial of two independent fair binary words vanishes at $`x`$. That polynomial is identically zero with probability $`2^{-n}`$. Every other difference polynomial is nonzero modulo $`p`$ and has at most $`n-1`$ roots. Summing over eligible multipliers gives

```math
             \sum_x e^{-A_x}\le c_0^{-1}\sum_x u_n(x)
                    \le c_0^{-1}(p2^{-n}+n-1)\le n/c_0,
             \qquad A_x=\ln(p/|S_{c_0}(x)|).
```

The cosine second-moment bound gives $`e^{A_*}\ge 2(n+2\ln c_0)^2/n>n/c_0`$ eventually. Choose the translations independently and uniformly. The expected total number of surviving pairs $`(x,u)`$ is $`(p-r)\sum_xe^{-rA_x}<(p-r)e^{-(r-2)A_*}`$. Taking $`r=\lceil Q/A_*\rceil+2`$ makes it smaller than one. This choice is less than $`p`$ eventually by $`A_*\ge\ln n-O(1)`$. For the lower bound, an arbitrarily small ratio $`R_p A_*/Q`$ would force $`A_*/Q\to0`$ on a subsequence. There (4) applied to a multiplier attaining the minimum would give a common survivor for every list of $`R_p`$ tests, contradicting its definition.

Thus Lehmer's conjecture is equivalent to $`\sup_p R_p<\infty`$ over sufficiently large primes. The pole positions and residues are prescribed, and only the translations are chosen at each prime. No uniform upper bound on the number of required tests follows from the counting argument.
