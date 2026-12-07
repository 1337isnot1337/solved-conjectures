# What the number of spanning trees detects in the four-edge affine graph

For an odd prime $`p`$ and $`x\in\mathbb F_p^\times`$ of order $`q`$, draw one undirected edge from $`z`$ to each of $`xz,xz+1`$ for every $`z`$. Keep parallel edges and count each loop twice in the degree. The graph is four-regular and connected since the two permutations generate translation by one. Write $`\tau_x`$ for its number of spanning trees and $`S`$ for its symmetric random walk. Compare its normalized tree count with that of the formal affine group:

```math
 H_x=\frac{\log(p\tau_x)}{p-1},\qquad
 H_*=\log4-\sum_{k\ge1}\frac{b_k}{k}.
```

Here $`b_k`$ is the probability that a uniform word of length $`k`$ in $`z\mapsto Tz,Tz+1`$ and their inverses is the identity over $`\mathbb Z[T,T^{-1}]`$. Both its height (the exponent of $`T`$ in the linear part) and its Laurent translation polynomial must vanish. This is the random-walk formula for tree entropy applied to the formal Cayley graph. [Lyons, *Asymptotic enumeration of spanning trees*](https://rdlyons.pages.iu.edu/pdf/est-published.pdf).

Call a word an **extra relation** when its height is zero and its nonzero formal translation polynomial vanishes at $`x`$. Put $`g(M)=M^{1/3}\log^{2/3}(2M)`$ and $`e_{p,q}=(1+(\log p)/q)/p`$. With absolute constants,

```math
 \begin{aligned}
 H_x&\le H_*+O(e_{p,q}),
 \\ H_*-H_x&\le C e^{-c g(M)}
   &&\text{if }2\le M\lt q\text{ and no extra relation has length }\le M,
 \\ H_*-H_x&\ge 4^{-\ell}/\ell-O(e_{p,q})
   &&\text{if an extra relation has length }\ell\lt q .
 \end{aligned}                                                        \qquad (1)
```

In particular a fixed positive deficit picks out only a bounded number of multipliers at **every** prime. At each exact order most generators are much closer to the benchmark:

```math
 \frac1{\varphi(q)}\sum_{\mathop{\mathrm{ord}}_p(x)=q}|H_x-H_*|
       \ll\frac{\log(2q)}{\varphi(q)}.                                  \qquad (2)
```

## The signed trace and its tail

Write $`t_k=\mathop{\mathrm{Tr}}(S^k|_{\mathbf1^\perp})/(p-1)`$. The matrix-tree theorem gives $`H_x=\log4-\sum_{k\ge1}t_k/k`$ since the nonzero Laplacian eigenvalues are those of $`4(I-S)`$ on $`\mathbf1^\perp`$. The loop at zero and connectivity put their walk eigenvalues strictly between $`-1`$ and $`1`$. A permutation contributes its number of fixed points minus one to the unnormalized trace. The normalized contributions of the identity, a nonidentity translation, and an affine map with nonidentity linear part are $`1,-1/(p-1),0`$ respectively. For simple random-walk height $`s_k`$ this gives

```math
 t_k-b_k\ge-\frac{\Pr(s_k=0\bmod q)}{p-1},\qquad |t_k|\ll k^{-1/2}.      \qquad (3)
```

For the second bound use the nonzero Fourier basis. Each forward or backward orientation moves a frequency by $`x`$ or $`x^{-1}`$. Averaging its bit gives a weight of modulus $`|\cos(\pi c h/p)|`$ for some $`c\ne0`$ determined by the orientation path at that step. Only paths closed modulo $`q`$ contribute diagonal entries. For each such path, Hölder bounds the absolute mean of the product over $`h\ne0`$ by $`(p-1)^{-1}\sum_{h\ne0}|\cos(\pi h/p)|^k\ll k^{-1/2}`$. On the positive half interval the decreasing sum is bounded by its integral from zero, using $`\cos u\le e^{-u^2/2}`$. Also $`\Pr(s_k=0\bmod q)\ll k^{-1/2}+q^{-1}`$ by Fourier inversion on the height cycle and the same integral, allowing the peaks at both $`0`$ and $`\pi`$.

We have $`b_k\le \exp(-c g(k))`$ for $`k\ge2`$ by the formal translation return bound, which even allows arbitrary terminal height. In particular the tree series converges absolutely. Sum the lower bound in (3) divided by $`k`$ through $`p^4`$; the remaining absolute tail is $`O(p^{-2})`$. This proves the first line of (1). A specified extra word at length $`\ell`$ adds at least $`4^{-\ell}`$ to the lower bound on $`t_\ell-b_\ell`$, proving the third line. [Formal translation return estimate (2)](the-symmetric-affine-return-at-cubic-logarithmic-time.md#the-contribution-common-to-every-multiplier)

If there is no extra relation through $`M\lt q`$, a word of such length can specialize to the identity only at height zero, so $`t_k\le b_k`$ for $`k\le M`$. Take the largest even $`m\le M`$. For $`k\ge m`$ self-adjointness gives $`|t_k|\le t_m\le b_m`$. Combining with (3) gives an upper bound $`O(e^{-c' g(M)})`$ for $`\sum_{k>M}|t_k|/k`$: the sum of $`\min(B,C/\sqrt k)/k`$ is $`O(B\log(2/B))`$ for $`0<B\le1`$, by splitting at $`(C/B)^2`$. This proves (1).

For (2), average over the generators of order $`q`$. At $`k\lt q`$ a nonzero translation polynomial on a closed height path has coefficients smaller than $`p`$ in absolute value. After a monomial shift its degree is at most the height range. The expected range times the indicator of return to height zero is at most one: reflecting after the first visit to $`j>0`$ gives

```math
 \mathbb E[(\max_{i\le k}s_i-\min_{i\le k}s_i)\mathbf1_{s_k=0}]
                  =2\sum_{j\ge1}\Pr(s_k=2j)\le1
```

for even $`k`$, and the left side vanishes for odd $`k`$. Thus the mean of $`t_k-b_k`$ is at most $`1/\varphi(q)`$ by polynomial root counting. For large $`q`$ take even $`m\asymp(\log q)^3/(\log\log q)^2\lt q`$ with $`b_m\le q^{-2}`$. Through $`m`$ the mean signed deficit costs $`O(\log(2m)/\varphi(q))`$. Above $`m`$ the mean of $`|t_k|`$ is at most $`\min(q^{-2}+1/\varphi(q),C/\sqrt k)`$, by the even trace and (3). The same summation gives (2) for the signed deficit; the first line of (1) gives it for the absolute deficit since $`e_{p,q}\ll1/q`$. For bounded $`q`$ both entropies are absolutely bounded. The order dependence is sharp up to a logarithm along the orders of $`2\bmod p`$: the fixed polynomial $`T-2`$ gives a word of length six as described below, while those orders tend to infinity.

The tree count also determines a product over the individual frequency cycles. For $`q\ge3`$ and a nonzero orbit $`O`$ of multiplication by $`x`$ put $`w_h=(1+e_p(h))/2`$, $`a_h=|w_h|/2`$, and $`\epsilon_O=\prod_{h\in O}w_h/|w_h|`$, where $`e_p(h)=\exp(2\pi ih/p)`$. This sign is $`\pm1`$: $`e_p(-h/2)w_h`$ is real using the inverse of two modulo $`p`$, and $`\sum_{h\in O}h=0`$. Let $`J_O`$ be the real symmetric cycle with edge weights $`a_h`$. Define $`\gamma_O>0`$ by $`2(\cosh(q\gamma_O)-1)=\det(I-J_O)/\prod_{h\in O}a_h`$. The determinant is positive because each $`a_h\lt1/2`$. In the determinant expansion phases cancel on transpositions; only the two orientations of the full cycle retain a phase. Thus $`\gamma_O`$ is the unique nonnegative parameter $`s`$ at which the cycle with forward weights $`e^s a_h`$ and reverse weights $`e^{-s}a_h`$ has eigenvalue one. Restoring the physical phases instead gives $`\det(I-S|_O)=2(\cosh(q\gamma_O)-\epsilon_O)\prod_{h\in O}a_h`$. Since $`\prod_{h\ne0}4a_h=\prod_{h\ne0}|1+e_p(h)|=1`$ by evaluating the $`p`$th cyclotomic polynomial at $`-1`$, Kirchhoff gives the exact identity

```math
                   p\tau_x=\prod_O 2(\cosh(q\gamma_O)-\epsilon_O).
```

## Detecting a short polynomial and bounding a binary atom

On a height-zero path the edge $`\{e-1,e\}`$ is crossed $`m_e`$ times each way. Its signed bit total is any integer in $`[ -m_e,m_e ]`$ multiplying $`T^{-e}`$. Hence an extra word of length $`\ell`$ supplies an integer polynomial $`G\ne0`$ with $`G(x)=0`$, $`\deg G\lt\ell/2`$ and $`\lVert G\rVert_1\le\ell/2`$ after clearing a monomial. Conversely every nonzero $`G=\sum_{i=0}^d c_iT^i`$ with nonzero endpoints gives a height-zero word of length $`2\sum_{i=0}^d\max(1,|c_i|)`$ with translation $`G`$. On consecutive edges indexed by $`e=-i`$ take exactly $`\max(1,|c_i|)`$ copies in each direction. This connected balanced directed graph has an Euler tour from zero, and its bits can be chosen independently on each edge. Thus along any sequence with $`p,q\to\infty`$, convergence $`H_x\to H_*`$ is equivalent to eventual avoidance of the roots of each fixed nonzero integer polynomial. For a fixed positive deficit, (1) either bounds $`q`$ or picks a root of one of finitely many bounded-length words. Their reductions are nonzero at all sufficiently large primes.

For the binary application let $`n=\lceil C_0\log p\rceil`$, $`q\ge\kappa n`$ and let $`E`$ be the negative log of the largest atom of the fair bits on the first $`n`$ powers. A fixed positive tree deficit gives $`E\gg n`$, with the constant depending on the deficit, $`C_0`$ and $`\kappa`$. More generally for $`0<\Delta\le1/2`$ with $`H_*-H_x\ge\Delta`$ put

```math
 L=\log(2/\Delta),\qquad M=\left\lceil A\big(1+L^3/\log^2(2+L)\big)\right\rceil .
```

Choose $`A`$ absolute and sufficiently large that $`C e^{-c g(M)}\lt\Delta`$. Whenever $`M\le n`$ and $`M\lt q`$,

```math
 E\gg_{C_0,\kappa}n\left(\frac{\log\log(3M)}{\log(3M)}\right)^3.        \qquad (4)
```

Indeed (1) supplies $`G`$ of degree and one-norm at most $`M`$. If $`E/n`$ is small, the observed-atom lift gives a marked algebraic unit $`\alpha`$ of degree $`d\ll_{C_0}E/\log(2+n/E)`$, log measure $`H\ll_{C_0}E/n`$, and native atom exponent at most $`2E`$. A cyclotomic label gives $`E\gg\min(q,n)`$. If $`G(\alpha)=0`$ at a nontorsion label, then $`d\le M`$ and Dobrowolski's bound gives (4). Otherwise the determinant of multiplication by $`G(\alpha)`$ is a nonzero multiple of $`p`$, giving $`\log p\le d\log M+MH`$. For $`M\le n`$ this implies the stronger $`E/n\gg_{C_0}\log(2+\log M)/\log(2M)`$, by substituting the bounds for $`d,H`$. In particular a sequence with $`E=o(n)`$ and $`q\ge\kappa n`$ must have tree entropy tending to $`H_*`$. The same limit occurs at fast multipliers: (2) and the degree bound on signed word differences give a generator with $`H_x=H_*+o(1)`$ and exponentially many binary sums at every exact order $`q\ge p^{1/2}`$ for large $`p`$. Indeed the mean binary collision probability there is at most $`2^{-n}+(n-1)/\varphi(q)`$. [Observed-atom and determinant estimates (3)–(4)](binary-growth-from-the-order-or-a-moving-rational-return.md#separating-a-power-return). [Dobrowolski, *On a question of Lehmer*](https://doi.org/10.4064/aa-34-4-391-401).
