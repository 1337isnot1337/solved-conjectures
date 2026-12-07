# How many nonreal eigenvalues a slow punctured affine walk forces

On $`\mathbb F_p`$, let $`D_x`$ be the transition matrix of $`z\mapsto xz+B-B'`$ for two independent fair bits $`B,B'`$. Delete the row and column indexed by zero to obtain $`K_x`$. Write $`u_j=D_x^j(0,0)`$ for the probability that two binary walks from zero agree at time $`j`$. Fix $`C>0`$, put $`n=\lceil C\ln p\rceil`$, and take any $`x`$ of multiplicative order $`q>\sqrt p`$. Let $`h=-\ln(u_n)/n`$. For $`0<\eta\le1/4`$, let $`N_\eta`$ count the **nonreal** eigenvalues of $`K_x`$ in the open disk $`|1-z|<\eta`$, with algebraic multiplicity.

For every sufficiently large prime, uniformly in the mark and radius,
```math
  h\ge \frac{c_C\eta}{1+N_\eta},
  \qquad c_C=\min\{1/100,1/(4C)\}.
                                                                        \tag{1}
```
In particular, on any sequence with $`h\to0`$, each fixed such disk contains an unbounded number of conjugate pairs. The Perron eigenvalue already tends to one at every mark. Equation (1) concerns the other eigenvalues. By contrast, for $`x=2`$ at every sequence of odd primes, the largest modulus of a non-Perron eigenvalue tends to $`1/2`$. We also locate individual complex eigenvalues at that modulus below. [Earlier bound on the Perron eigenvalue](when-two-binary-affine-walks-first-meet-again.md#the-entries-of-the-punctured-transition-matrix)

## A marked vertex and the positive real eigenvalues

For $`1\le t<q`$, each word of difference digits defines an affine permutation with linear coefficient $`x^t\ne1`$ and exactly one fixed start. Hence $`\mathop{\mathrm{Tr}}(D_x^t)=1`$. Its contribution is missing from $`\mathop{\mathrm{Tr}}(K_x^t)`$ precisely when its closed path visits zero. In particular, the event that its closed start is zero gives
```math
                 \mathop{\mathrm{Tr}}(K_x^t)\le 1-u_t .
```
For a hole at any vertex $`a`$, rotation of the closed word and a union bound give $`1-\mathop{\mathrm{Tr}}(K_{x,a}^t)\le t u_t`$. Indeed each rotated start is a scalar multiple of the difference of two independent ordinary endpoints, a law whose maximum occurs at zero by Cauchy–Schwarz. [The single-vertex trace defect](isospectral-binary-affine-walks-with-different-logarithmic-growth.md)

On a nonzero frequency orbit the full matrix is a cyclic shift with weights $`\cos^2(\pi h'/p)`$, where $`h'`$ traverses a coset of $`\langle x\rangle`$. Their geometric mean is the spectral radius on that orbit. Their arithmetic mean is at most $`1/2+o(1)`$ uniformly at these orders, by the additive character bound for multiplicative subgroups. Thus all nonconstant eigenvalues of $`D_x`$ have modulus at most $`r_*\le1/2+o(1)`$. Fourier inversion also gives $`u_t\ge1/p`$ for all $`t`$, since the product of the Fourier weights is nonnegative at every frequency. [Bourgain's subgroup exponential-sum bound, Theorem 1](https://www.ias.edu/sites/default/files/math/pdf/Exponential_Sums.pdf#page=1)

Write $`V(z)=\sum_{t\ge0}(u_t-1/p)z^t`$. In $`|z|<1/r_*`$ the series converges and the cofactor identity gives
```math
 \det(I-zK_x)=\frac{\det(I-zD_x)}{1-z}
               \bigl[p^{-1}+(1-z)V(z)\bigr].                            \tag{2}
```
Indeed the $`(0,0)`$ entry of $`(I-zD_x)^{-1}`$ is $`\sum u_tz^t`$ near zero, and the eigenvalue one of $`D_x`$ is simple. The factor outside the brackets has no zero in the indicated disk. For positive real $`z>1`$, $`(z-1)V(z)`$ is strictly increasing there, and $`V(z)\ge1-1/p`$. The bracket is positive at $`z=1`$ and negative at $`1+2/p`$ for large $`p`$. Its unique root in this real interval is simple and gives the Perron eigenvalue $`r_1\ge(1+2/p)^{-1}`$. Indeed the substochastic matrix $`K_x`$ has spectral radius at most one, attained by a real nonnegative eigenvalue. There are no other real positive eigenvalues of $`K_x`$ above $`r_*`$. Consequently every eigenvalue in $`|1-z|<\eta`$ other than $`r_1`$ is nonreal for the primes in (1).

## Counting eigenvalues by the signs of their power sums

Write $`Q=\ln p`$ and $`E=nh`$. Independent concatenation and monotonicity of binary collision probabilities give $`u_t\ge u_n^{\lceil t/n\rceil}\ge e^{-h(t+n)}`$ for every $`t\ge1`$. Since even the first bit has collision probability $`1/2`$, we have $`h\ge(\ln2)/n`$. We first suppose $`E\le Q/8`$. Set
```math
  L=\lceil4/\eta\rceil,\qquad
  \phi(z)=\frac1L\sum_{i=1}^{L}z^i,\qquad
  k_0=\lceil3\log_2p\rceil,\qquad J=\left\lfloor\frac{\eta}{100h}\right\rfloor.
```
We prove $`N_\eta\ge J`$. If $`J=0`$ this holds immediately. Otherwise, for each $`1\le j\le J`$, let $`T`$ be the sum of $`jk_0`$ independent uniform integers from one to $`L`$. For large $`p`$, $`L\le5/\eta`$ and $`k_0\le5Q`$, so
```math
      1\le T\le jk_0L\le Q/(4h)=O_C(Q^2)\lt q,\qquad u_T\ge p^{-3/8}.
```
Averaging the closed-path bound gives $`\mathop{\mathrm{Tr}}(\phi(K_x)^{jk_0})\le1-p^{-3/8}`$. The Perron contribution is $`\mathbb E r_1^T\ge1-O_C(Q^2/p)`$. For $`|z|\le1`$ and $`|1-z|\ge\eta`$, the geometric series gives $`|\phi(z)|\le2/(L\eta)\le1/2`$. All eigenvalues outside the open disk, with the already removed Perron eigenvalue omitted throughout, therefore contribute in total at most $`p2^{-k_0}\le p^{-2}`$ in modulus.

Write $`w_\nu=\phi(\lambda_\nu)^{k_0}`$ for each remaining eigenvalue in the disk. For every $`1\le j\le J`$, the sum $`s_j=\sum_\nu w_\nu^j`$ is real because its multiset is closed under conjugation. Subtracting the preceding estimates makes $`s_j`$ strictly negative. If there were fewer than $`J`$ such eigenvalues, the identity of formal power series
```math
           \prod_{\nu=1}^{N_\eta}(1-w_\nu z)
                   =\exp\!\left(-\sum_{j\ge1}s_jz^j/j\right)
```
would give a strictly positive coefficient at degree $`N_\eta+1`$ on the right and zero on the left. This proves $`N_\eta\ge J`$, including repeated eigenvalues and possible nondiagonalizability of $`K_x`$. Thus $`h>\eta/[100(1+N_\eta)]`$. In the remaining case $`E>Q/8`$, the bound $`n\le2CQ`$ gives $`h>1/(16C)\ge \eta/(4C)`$, proving (1).

A fixed upper bound $`M`$ for $`N_\eta`$, uniform over the permitted marks at a fixed radius $`\eta>0`$, now gives $`Y_n(x)\ge1/u_n\ge \exp[c_C\eta n/(M+1)]`$ for the ordinary binary support. At any deleted vertex the trace defect is at most $`n\exp[-c_C\eta n/(M+1)]`$. These deductions retain the same exceptional primes. At $`n=\lceil\log_2p\rceil`$, a bounded-count theorem on a density-one set of primes would therefore imply Lehmer's conjecture by the binary growth criterion. Indeed a fixed nontorsion unit of arbitrarily small log Mahler measure would give arbitrarily small support exponents on positive proportions of each sufficiently large dyad at these orders. The argument establishes this direction of implication. [Native support bound and high-order prime reductions](isospectral-binary-affine-walks-with-different-logarithmic-growth.md#a-positive-proportion-at-orders-above-the-square-root) · [Breuillard and Varjú, Theorem 4](https://arxiv.org/pdf/1810.13363#page=3)

## The first non-Perron eigenvalues for doubling

For $`x=2`$ the full nonconstant eigenvalues all have modulus $`1/4`$, since on every doubling orbit the product of $`1+e^{2\pi i h'/p}`$ is one by telescoping. Let $`r_2(K_2)`$ be the largest modulus of the punctured eigenvalues after removing one Perron root. At all odd primes, as $`p\to\infty`$, with $`L=\lfloor\log_2p\rfloor`$ we have
```math
 r_2(K_2)=\tfrac12+O(1/L),\qquad
 \lambda_{p,j}=\tfrac12\exp\!\left[-2\pi i j/L+O_j(L^{-2})\right]
                 \quad(j\in\mathbb Z\setminus\{0\}\text{ fixed}).          \tag{3}
```
Each $`\lambda_{p,j}`$ in (3) is an actual eigenvalue. In particular the lower bound on $`r_2`$ is $`1/2-O(L^{-2})`$.

For $`r_t`$ the least nonnegative residue of $`2^t\bmod p`$, counting the binary interval from zero to $`2^t-1`$ in each residue class gives
```math
                u_t-\frac1p=\frac{r_t(p-r_t)}{p\,4^t}.
```
For $`t<L`$ we have $`u_t=2^{-t}`$, and for every $`t\ge L`$ the displayed difference is at most $`p/(4\cdot4^t)`$. The bracket $`G_p(z)=p^{-1}+(1-z)V(z)`$ from (2) is analytic throughout $`|z|<4`$. On the circle $`|z|=R=2\exp(-A/L)`$ with a large fixed $`A`$ and $`L`$ sufficiently large, the prefix discrepancy of $`V(z)`$ from $`\sum_{t\lt L}(z/2)^t`$ is at most $`p^{-1}\sum_{t\lt L}R^t=O((R/2)^L)`$. Its tail satisfies the same bound since $`2^L\le p<2^{L+1}`$. Consequently
```math
 \left|(1-z/2)V(z)-1\right|\le C(R/2)^L=C e^{-A}
```
with absolute $`C`$. Since $`|1-z|\ge R-1\ge1/2`$, this compares $`G_p(z)`$ on that circle with $`(1-z)/(1-z/2)`$ to relative error less than one. By Rouché's theorem the bracket has exactly one zero inside, accounted for by the Perron eigenvalue. Thus $`r_2(K_2)\le R^{-1}`$.

For the actual eigenvalues let $`z=2e^{s/L}`$. Uniformly on any fixed compact set of complex $`s`$, the prefix discrepancies and the whole tail of $`V(z)`$ are now $`O(1)`$. A Riemann sum gives
```math
       \frac{G_p(2e^{s/L})}{-L}
            =\frac{1}{L}\sum_{t\lt L}e^{st/L}+O(1/L)
            =\frac{e^s-1}{s}+O(1/L).
```
At each nonzero $`s_0=2\pi ij`$ the limiting function has a simple zero. On the circle $`|s-s_0|=A_j/L`$, a sufficiently large constant $`A_j`$ gives a main term larger than the error. Rouché supplies a zero $`s=s_0+O_j(1/L)`$. Since $`|2e^{s/L}|<4`$, (2) makes the reciprocal a punctured eigenvalue. This proves (3).
