# How much binary endpoint information survives parity constraints

Let $`a_0,\ldots,a_{n-1}\in\mathbb F_p`$, with $`p`$ odd. Write $`X(w)=\sum_i a_iw_i`$ for $`w\in\mathbb F_2^n`$, reading each entry as the integer zero or one. Let $`u(I)`$ be the collision probability of the fair binary sum on a set of sites $`I`$. Put $`E(I)=-\ln u(I)`$ and $`E=E([0,n))`$. For the uniform law on any prescribed binary affine coset of codimension $`k`$, there is a single $`I`$ omitting at most $`2k`$ sites such that the largest endpoint atom $`\delta`$ satisfies

```math
                    -\ln\delta\ge E(I)/12.                                \tag{1}
```

For geometric directions $`a_i=x^i`$ at *every* $`x\in\mathbb F_p^\times`$ and every integer $`s\ge1`$, one has

```math
      12(2s-1)\ln(1/\delta)\ge E-n\ln2\,\min(1,2k/n)^s.                  \tag{2}
```

Thus if $`E\to\infty`$, $`E=o(n)`$ and $`k=O(E)`$, every coset incurs negative log peak at least $`(1-o(1))E/36`$. This holds at all multiplicative orders.

## Two independent parity corrections

Let $`H`$ be a binary check matrix for the coset. Take $`S_1`$ to be a basis of its columns and $`S_2`$ a basis of the columns remaining after deleting $`S_1`$. Let $`I`$ be the complement of their union. Each $`u\in\mathbb F_2^I`$ lifts linearly to a vector $`L_1u\in\ker H`$ using corrections only on $`S_1`$. A second lift $`L_2u`$ uses only $`S_2`$, since the syndrome of $`u`$ lies in the span of that second basis. In particular a uniform word in the original coset projects uniformly on $`I`$.

Choose a uniform starting word $`w`$ in the coset, and independent uniform $`u,v\in\mathbb F_2^I`$, independent of $`w`$. All four words $`w,w+L_1u,w+L_2v,w+L_1u+L_2v`$ have a prescribed endpoint of mass $`\delta`$ with probability at least $`\delta^4`$. Indeed, on each coset of $`\mathrm{im}(L_1)+\mathrm{im}(L_2)`$, parametrize the uniform starting word by independent uniform inputs to the two lifts. The four words are the images of a random rectangle in that Cartesian product. Two applications of Cauchy–Schwarz give the fourth power of the density there. Convexity averages over the cosets.

For all four endpoints to coincide, their alternating sum must vanish. Every reserved coordinate cancels. On $`I`$ the alternating sum, up to an overall sign, is $`2\sum_{i\in I}\varepsilon_i a_i u_iv_i`$, with independent fair signs $`\varepsilon_i=(-1)^{w_i}`$ independent of $`u,v`$. Fourier inversion and the bijection $`h\mapsto2h`$ give

```math
 \delta^4\le\frac1p\sum_{h\in\mathbb F_p}
     \prod_{i\in I}\frac{1+\cos^2(\pi ha_i/p)}2\le u(I)^{1/3}.            \tag{3}
```

For the second bound let $`f_y`$ be the indicator of the binary fiber on $`I`$, of density $`p_y`$. Walsh expansion and Parseval on the residues identify the middle expression with $`\sum_y\|T_{1/\sqrt2}f_y\|_2^2`$, where $`T_\rho`$ multiplies the Walsh coefficient on $`S`$ by $`\rho^{|S|}`$. Hypercontractivity bounds this by $`\sum_y p_y^{4/3}\le(\sum_y p_y^2)^{1/3}`$. [Walsh identity and Bonami–Beckner estimate, formula (2)](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#visits-to-the-antipode-under-the-collision-law)

For geometric directions, translating indices by an integer scales the sum by a nonzero multiplier. Entropy $`E(I)`$ increases under inclusion since every squared binary Fourier factor lies in $`[0,1]`$. On disjoint unions it is subadditive since equality separately on both parts implies equality of their sum. Keep $`I`$ and take $`s-1`$ additional independent uniform translates modulo the *index length* $`n`$. Some choice leaves at most $`n(1-|I|/n)^s`$ sites uncovered by averaging. Each wrapped translate splits into at most two ordinary integer translates of subsets of $`I`$. Discard overlaps and cover the remaining sites one by one at cost $`\ln2`$ each to obtain (2).

## Additive energy inside each large word fiber

Let $`A_y=\{w:X(w)=y\}`$. For $`A\subseteq\mathbb F_2^n`$ let $`\mathcal E_\oplus(A)`$ count ordered quadruples with $`w_1+w_2=w_3+w_4`$ in the binary vector space. For any fixed $`C>0`$ along any sequence of geometric lists with $`E\to\infty`$ and $`E=o(n)`$, one has uniformly in $`y`$

```math
 2^{-n}|A_y|\ge e^{-CE}
 \quad\Longrightarrow\quad
       \mathcal E_\oplus(A_y)\le e^{-cE}|A_y|^3                           \tag{4}
```

for an absolute $`c>0`$ once the sequence is far enough depending on $`C`$. This includes the largest fiber, since its density is at least $`e^{-E}`$.

Put $`K=|A_y|^3/\mathcal E_\oplus(A_y)`$. The quantitative Balog–Szemerédi–Gowers theorem gives a subset $`A'`$ of size $`\gg K^{-1/2}|A_y|`$ with $`|A'+A'|\ll K^4|A'|`$. The polynomial Freiman–Ruzsa theorem in characteristic two covers $`A'`$ by $`O(K^{48})`$ cosets of one subgroup of size at most $`|A'|`$. Some coset has relative $`A_y`$-density at least $`c_1K^{-48}`$ and size at least $`c_2K^{-49}|A_y|`$. If $`\ln K\le E`$, its codimension is $`O_C(E)`$. Formula (2) with $`s=2`$ gives $`48\ln K+O(1)\ge(1-o(1))E/36`$, proving (4). These fibers incur a loss exponential in $`E`$ in their normalized additive energy. The exponent still depends on the original collision probability. [Reiher–Schoen, Theorem 1.2](https://arxiv.org/abs/2308.10245) · [Gowers–Green–Manners–Tao, Theorem 1.2](https://arxiv.org/abs/2311.05762)

## Predicting the endpoint from binary linear measurements

Let $`n=\lceil C\ln p\rceil`$ with fixed $`C>0`$ and assume the geometric directions are distinct. For any rank-$`n-m`$ binary linear map $`L`$, any decoder $`D`$ of the endpoint from its output and a uniform input word $`W`$, one has

```math
       \Pr[D(LW)=X(W)]\ll_C \exp[-c_C\sqrt m\,\ln(2+m)].                 \tag{5}
```

Take $`h`$ independently and uniformly in $`\ker L`$. Given the parity answers, $`W,W+h`$ are independent uniform words with those answers. The square of the success probability is at most $`\Pr[X(W)=X(W+h)]`$ by conditional Cauchy–Schwarz. An information set of $`\ker L`$ has $`m`$ coordinates on which $`h`$ has independent fair bits. At least $`m/3`$ are occupied except with probability $`O(e^{-cm})`$. Conditional on any such $`h`$, the difference of endpoints is a sum of independent uniform signed powers on occupied sites, since $`W`$ is uniform on the whole cube. Replacing signed choices by twice fair bits followed by a translation preserves the peak in odd characteristic. The arbitrary-mask estimate bounds the zero probability by the right side of (5) with adjusted constants. [Largest atom on any retained list of distinct powers, formula (1)](how-concentrated-can-binary-sums-on-an-arbitrary-set-of-powers-be.md)

Recovery with any fixed positive success probability therefore requires $`n-O_C(1)`$ parity measurements, with the constant also depending on that probability. At the original width $`n=\lceil\log_2p\rceil`$, for example, the golden-ratio reductions have at most $`F_{n+3}-1`$ endpoints, where $`F_j`$ denotes the Fibonacci sequence. An unrestricted encoding consequently needs at most $`n\log_2\varphi+O(1)`$ bits for zero error. Both golden roots have order above $`\sqrt p`$ on a positive proportion of primes in each sufficiently large dyadic interval. [Golden endpoint counts and order sieve](when-neighboring-multipliers-both-pass-the-binary-prefix-test.md)
