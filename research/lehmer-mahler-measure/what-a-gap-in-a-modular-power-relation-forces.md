# What a gap in a modular power relation forces

Fix $`C,\kappa,A>0`$, put $`n=\lceil C\ln p\rceil`$, and let $`x\in\mathbb F_p^\times`$ have order $`q\ge\kappa n`$. Let $`u=-(1/n)\ln\max_z\Pr(\sum_{i<n}\xi_i x^i=z)`$ for independent fair bits on the sites $`0,\ldots,n-1`$. A small value of $`u`$ restricts where a modular relation can have a large gap. Write the relation, after shifting its lowest exponent to zero, as

```math
 F(x)=0,\qquad F(T)=\sum_{i=1}^k c_i T^{a_i},\qquad
 0=a_1<\cdots\lt a_k\le An,\qquad w=\sum_i|c_i|,
```

with nonzero integer coefficients and $`k\ge2`$. A gap $`g=a_{i+1}-a_i`$ is considered if the partial sum through $`a_i`$ is nonzero modulo $`p`$. Every gap qualifies in a relation with no vanishing proper subsum. An end gap qualifies whenever its isolated coefficient is nonzero modulo $`p`$.

## Pointwise bounds at every prime

Put $`L(u)=\ln(2+1/u)`$. At every sufficiently large prime, if

```math
 u\left(1+\frac{\ln(2w)}{L(u)}\right)\le c_{C,\kappa,A},              \qquad (1)
```

there is a single nontorsion unit of degree $`d`$ and logarithmic Mahler measure $`H`$ such that every relation satisfying (1) lifts to this unit. Every qualifying gap and every end gap of such a relation satisfy, respectively,

```math
 gH\le d\ln w,\qquad
 \frac{g_{\mathrm{end}}}n\ll_C\frac{u^2\ln w}{L(u)}.                       \qquad (2)
```

In particular, for any fixed $`\theta>0`$, an end gap at least $`\theta n`$ and bounded $`w`$ force $`u\gg_{C,\kappa,A,\theta,w}1`$. Even a dense relation with $`w\le n^B`$ for fixed $`B>0`$ and that end gap forces $`u\gg_{C,\kappa,A,\theta,B}\ln\ln n/\ln n`$. The number of distinct endpoints at time $`n`$ of the directed walk $`y\mapsto xy,xy+1`$, from any starting point, is at least $`\exp(nu)`$.

Indeed the observed-atom lift, including its cyclotomic alternative, supplies a nontorsion algebraic unit $`\alpha`$ whose minimal polynomial vanishes at $`x`$, with

```math
                 H\ll_C u,\qquad d\ll_C un/L(u).
```

The alternative would give $`u\gg_{C,\kappa}1`$. If $`F(\alpha)\ne0`$, its absolute norm is divisible by $`p`$ and at most $`w^d e^{AnH}`$. Taking the constant in (1) sufficiently small excludes this for every qualifying polynomial simultaneously. [Observed-atom lift and norm inequality](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

For a gap between $`a_i`$ and $`a_{i+1}`$, divide the upper part of the relation by $`\alpha^{a_{i+1}}`$, obtaining an algebraic integer $`V`$. Its reduction is nonzero by the partial-sum test. At embeddings of modulus at most one, the upper part bounds $`|\sigma V|\le w`$. At all other embeddings the equal negative lower part gives $`|\sigma V|\le w|\sigma\alpha|^{-g}`$. The positive integer $`|N(V)|`$ is therefore at most $`w^d e^{-gH}`$. [Native gap splitting](ordinary-sums-of-a-fixed-number-of-powers-at-a-slow-multiplier.md)

At a top gap, evaluation at a conjugate of maximum modulus $`R`$ gives $`R^g\le w`$. At a bottom gap apply the same argument to the reciprocal polynomial and $`\alpha^{-1}`$, of the same degree and measure. The uniform native house estimate $`1\le (6+10d\ln R)H`$ gives $`g\le20dH\ln w`$ once $`6H\le1/2`$. This proves (2). For polynomial $`w`$, if $`u\le c\ln\ln n/\ln n`$ with sufficiently small fixed $`c`$, then (1) holds and $`u^2\ln w/L(u)=o(1)`$, contradicting a macroscopic end gap. The directed endpoint statement follows by composing the two affine maps: its law is a translate of the binary sum law. [House versus Mahler measure](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md) · [Coefficient-independent native end-gap estimate for a fixed number of terms](coefficient-independent-end-gaps-for-factors-of-sparse-polynomials.md)

A gap in the interior also gives a gain. Set $`D_n=(\ln\ln n/\ln n)^3`$ for large $`n`$. Dobrowolski's inequality gives $`H\gg D_n`$, uniformly for $`d\ll_C n`$, with bounded degrees covered by Northcott's theorem. For fixed $`w`$ any qualifying $`g\ge\theta n`$ then gives $`u\gg_{C,\kappa,A,\theta,w}D_n\ln(1/D_n)`$, since $`u/L(u)\gg D_n`$ in (1). Conversely, if $`u=O(D_n)`$, every relation of bounded cost without a vanishing proper subsum has total span $`O(n/\ln\ln n)`$: there are at most $`w-1`$ gaps and (2) bounds each of them. Thus the restriction concerns all positions of every such relation in the original logarithmic window. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401)

## How often a bounded number of terms can occur near square-root order

Fix $`k,B,M`$ with $`k\ge2`$ and $`B,M\ge0`$. Among primes $`X<p\le2X`$, the proportion having **any** multiplier of order $`q\le\sqrt p(\ln p)^M`$, with $`\varphi(q)>An`$ and some relation as above with at most $`k`$ terms and $`|c_i|\le n^B`$, is

```math
 \ll_{C,A,k,B,M}
 \frac{1}{(\ln X)^\nu(\ln\ln X)^{3/2-\nu}},\qquad
 \nu=1-\frac{1+\ln\ln2}{\ln2}.                                      \qquad (3)
```

This includes the original cutoff $`q\ge(\log_2p)^2`$ for sufficiently large $`p`$. The same estimate holds under $`q\ge\kappa n`$ if $`w`$ is fixed and $`u`$ is bounded by a sufficiently small fixed positive constant depending on $`C,\kappa,A,w`$.

On the dyad there are only $`(\ln X)^{O_{C,A,k,B}(1)}`$ possible polynomials and irreducible factors. For large $`X`$ the reduction of the content is nonzero. Some primitive irreducible factor $`P`$ vanishes at $`x`$. A cyclotomic factor $`\Phi_j`$ would give $`q\mid j`$, hence $`\varphi(q)\le\varphi(j)\le An`$. In the bounded-cost slow alternative use the marked minimal polynomial from (1), which divides the specified relation. These choices give a nontorsion factor, of degree at most $`An`$ and $`\ln M(P)\le\ln w`$, in either case. No monicity assumption is needed in the first case.

For each factor and $`j\ge1`$, the nonzero integer $`|\mathrm{Res}(P,T^j-1)|`$ is at most $`2^{\deg P}M(P)^j`$. At $`j=q`$ it is divisible by $`p`$. For $`Y=\sqrt X/(\ln X)^K`$, summing these log bounds through $`Y`$ over the full list costs at most $`(\ln X)^{O_{C,A,k,B}(1)}(Y\ln X+Y^2)`$. Choose fixed $`K>M+2`$ large enough that this is $`O(X/(\ln X)^2)`$. Each counted prime contributes at least $`\ln X`$, making its dyadic proportion $`O((\ln X)^{-2})`$.

If $`Y<q\le\sqrt p(\ln p)^M`$, the smaller of $`q`$ and $`(p-1)/q`$ is a divisor of $`p-1`$ in $`(Y/2,\sqrt{2X}]`$ for all large $`X`$. Write $`y=Y/2`$, $`z=\sqrt{2X}`$ and $`v=\ln(z/y)/\ln y\asymp_K\ln\ln X/\ln X`$. Here $`2y\le z\le y^2`$, and Ford's shifted-prime upper bound and divisor-interval estimate give a dyadic proportion $`\ll v^\nu/\ln^{3/2}(2/v)`$. This is (3). All witnesses are counted together, so the exceptional proportion is for primes having even one such multiplier. [Ford, Theorems 1(v) and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12)
