# A uniform Mahler gap for arbitrarily spaced residue classes

Write $`h`$ for logarithmic Mahler measure. Let $`P`$ be a primitive irreducible integral polynomial with nonzero constant coefficient and a nontorsion root. Suppose the gcd of the differences of the exponents in its support is one. For any cyclotomic product $`C`$, including the empty product, let $`K`$ be the number of nonzero terms of $`PC`$. If its exponents occupy at most $`k\ge2`$ residue classes modulo $`m\ge2`$, in any positions, then
```math
 h(P)\ge c_k-C_k K m^{-1/(k-1)}\log(2Km).                         \tag{AR1}
```
The constants $`c_k,C_k>0`$ are effective and depend only on $`k`$. In particular, if $`k`$ is bounded and $`K\log(2Km)=o(m^{1/(k-1)})`$, a period bounded by a constant times $`\deg P`$ has cyclic resultant at least $`e^{\deg P}`$. This follows from (DA1) with its interval beginning at a sufficiently large multiple of $`\deg P(1+1/h(P))`$. [Degree-uniform cyclic resultant bound](degree-uniform-average-of-cyclic-resultants.md#the-period-of-the-first-exponential-count).

For a finite exponent set $`E`$ of size $`K>k`$, partition $`E`$ into at most $`k`$ nonempty sets and take the gcd of all differences within parts. Let $`G_k(E)`$ be the largest such gcd. This equals the largest modulus for which $`E`$ has at most $`k`$ residues: every admissible modulus divides the gcd of its residue-class partition, and every gcd witnesses an admissible modulus. For $`K\le k`$ set $`G_k(E)=\infty`$. In particular, if $`h(P)<c_k/2`$, then on the support of **every** cyclotomic multiple one has
```math
 K>k,\qquad G_k(E)\le C'_k\big(K\log(2K)\big)^{k-1}.               \tag{AR2}
```
For $`K\le k`$ take arbitrarily large moduli in (AR1). For $`K>k`$ and $`G=G_k(E)\ge2`$, apply (AR1) with $`m=G`$. Writing $`y=G^{1/(k-1)}/K`$, it gives $`y\le C_k(\log(2K)+\log^+ y)`$. Absorbing the logarithm for sufficiently large $`y`$ gives (AR2). Checking this invariant for a fixed polynomial needs only the divisors of its nonzero exponent differences.

The torus argument below bounds the number of layers in one direction while allowing arbitrarily many monomials on each layer. Dobrowolski and Smyth bound the total number of monomials. Smyth's theorem on monomial substitutions holds for a fixed Laurent polynomial. Here the coefficients of all the layers may vary with the exponents. [Dobrowolski and Smyth, *Mahler measures of polynomials that are sums of a bounded number of monomials*](https://arxiv.org/abs/1606.04376) and [Smyth, *Closed sets of Mahler measures*](https://arxiv.org/abs/1606.04338).

## A finite family of tori for the vertical exponents

First let
```math
 Q(X,Y)=\sum_{j=1}^s A_j(X)Y^{e_j}
```
have $`s\ge2`$ nonzero integral Laurent coefficient polynomials and distinct integer exponents. Suppose that $`Q(T^a,T^b)=PC`$ up to a sign and a Laurent monomial, where $`a\ge2`$ and $`P,C`$ satisfy the hypotheses above. We prove $`h(Q)\ge c_s>0`$, independently of all exponents and coefficients. Translate the powers of $`Y`$ to make $`e_1=0`$. Write $`t=s-1`$, $`e=(e_2,\ldots,e_s)`$, and let $`B_e`$ be the image of the circle under $`z\mapsto(z^{e_2},\ldots,z^{e_s})`$.

For a saturated lattice $`L\subseteq\{v\in\mathbb Z^t:v\cdot e=0\}`$, let $`H_L`$ be its annihilator in the compact torus $`\mathbb T^t`$. This is a connected subtorus containing $`B_e`$. Express the quotient $`\mathbb Z^t/L`$ in a fixed computable integral basis. The coordinate characters of $`H_L`$ then have exponent vectors $`v_2,\ldots,v_s`$, the images of the standard basis vectors. Set $`v_1=0`$. Define $`W_L`$ as the largest coordinate width of these $`s`$ vectors. They are distinct, because their restrictions to $`B_e`$ were distinct. In particular $`W_L\ge1`$.

The polynomial $`Q_L(X,Z)=\sum A_j(X)Z^{v_j}`$, evaluated on the parameter torus for $`H_L`$, specializes back to $`Q`$. In fact $`u\mapsto u\cdot e`$ descends to the quotient lattice, so each $`Z`$ coordinate specializes to an integral power of $`Y`$. After further specialization to $`PC`$, some rationally irreducible integral Laurent factor $`V`$ of $`Q_L`$ supplies a nontorsion root. This factor must depend on a $`Z`$ coordinate. Otherwise it would be an irreducible horizontal factor $`S(X)`$ with a nonzero nontorsion root. All roots of $`S(T^a)`$ are then nonzero and nontorsion after removal of monomial factors. Its divisibility into $`PC`$ would give $`P(T)=S(T^a)`$ up to a scalar and a monomial, contrary to the gcd normalization. Coordinate widths add in products, so the width of $`V`$ in the chosen $`Z`$ coordinate is at most $`W_L`$.

With the remaining coordinates treated as parameters, the cleared Newton-sum proof of (RS1) gives
```math
 h(Q_L)\ \ge\ h(V)\ \ge\ d_L,\qquad d_L=\frac{\log2}{W_L(8W_L+1)}.  \tag{AR3}
```
For clarity, that proof works over the integral Laurent polynomial ring in any number of parameters: after multiplying each vertical root by the leading coefficient, its power sums are integral, and the same congruence holds modulo $`p`$ for coordinatewise $`p`$th powering. If all the first $`r`$ cleared differences vanish, an irreducible factor of vertical width $`r`$ divides its own coordinatewise $`p`$th-power pullback. Its nonzero specialization carrying $`P`$ would then have a finite root set closed under powering, contrary to its nontorsion root. In the other case the same pointwise root bound integrates by Haar invariance under powering, and a nonzero integral Laurent polynomial has nonnegative measure by successive one-variable Jensen inequalities. This gives (AR3) and justifies discarding the other factors. [Proof of the Newton-sum certificate](short-periods-for-polynomials-in-residue-strips.md#an-elementary-arithmetic-certificate-for-the-torus-measure).

## A uniform comparison for all horizontal coefficients

At a fixed $`x`$ with some $`A_j(x)\ne0`$, divide all coefficients by $`\max_j|A_j(x)|`$, obtaining $`c_j`$. The average of the removed log is the same for $`Q`$ and $`Q_L`$. Its isolated logarithmic singularities are integrable. We must compare the log of
```math
 F_c(z)=\left|c_1+\sum_{j=2}^s c_jz_{j-1}\right|,\qquad
 \max_j |c_j|=1,
```
on $`B_e`$ and $`H_L`$. For $`0<u<1`$, either Haar measure gives
```math
 \Pr(F_c\le u)\le 6s\,u^\gamma,\qquad \gamma=\frac1{2(s-1)}.       \tag{AR4}
```
Indeed on every translate of $`B_e`$, the distinct exponents remain distinct and coefficient moduli are unchanged. The one-variable sparse small-value estimate applies uniformly. If only one coefficient is nonzero the modulus is identically one. Averaging over translates in $`H_L`$ proves the other claim. [Brunault, Guilloux, Mehrabdollahei and Pengo, Theorem 4.6](https://arxiv.org/pdf/2203.12259).

Replacing $`\log F_c`$ by $`g_c=\log\max(\epsilon,F_c)`$ therefore costs at most $`6s\epsilon^\gamma/\gamma`$ on each torus. Uniformly in $`c`$, $`g_c`$ has Lipschitz constant at most $`2\pi/\epsilon`$ for the sum of the coordinate distances on $`(\mathbb R/\mathbb Z)^t`$. Convolve it on the ambient torus with the product of the Fejér kernels of order $`N`$. The resulting polynomial has frequencies $`\|v\|_\infty<N`$ and differs pointwise by at most $`C t\log(2N)/(\epsilon N)`$. This follows by integrating the coordinate distances against the kernel bound $`\min(N,1/(4N\|u\|^2))`$. If no such frequency belongs to the annihilator of $`B_e`$ outside $`L`$, the polynomial has exactly equal averages on the two tori by Fourier orthogonality.

Start with $`L=0`$. At each lattice choose $`\epsilon\in(0,1)`$ and then $`N`$ effectively so that the sum of all four truncation and approximation errors is below $`d_L/2`$. If the short frequencies agree, the comparison holds at each $`x`$ with the same bound. Integrating and using (AR3) yields $`h(Q)\ge d_L/2`$. Otherwise adjoin a missing relation $`v`$ and take the saturation of $`L+\mathbb Zv`$. This lattice still annihilates $`B_e`$ and has strictly larger rank. Each node in the resulting tree has only finitely many children since $`\|v\|_\infty<N`$; both its threshold and its coordinate-width bound are computed from that node alone. In constructing the tree independently of $`e`$, discard nodes where two labelled characters coincide. The rank never exceeds $`t-1`$, since the circle has positive dimension. At rank $`t-1`$ the containing connected subtorus equals $`B_e`$, so the process stops. The minimum of $`d_L/2`$ on this finite tree is an effective positive $`c_s`$. Taking the minimum over $`2\le s\le k`$ gives a common $`c_k`$.

## Compressing residue classes at any modulus

Let $`m\ge2`$, and take distinct occupied residues $`s_1,\ldots,s_\ell`$ for $`PC`$, with $`\ell\le k`$. For any $`A\ge2`$, the support of $`PC`$ cannot lie in a single residue class modulo $`A`$: otherwise $`PC=T^j B(T^A)`$ as a Laurent polynomial, and an irreducible nontorsion factor of $`B`$ gives the same contradiction to the gcd condition as above. Thus $`\ell\ge2`$.

By simultaneous Dirichlet approximation there is an integer $`1\le u\le\lfloor m/2\rfloor`$ such that
```math
 \max_{2\le j\le\ell}
 \left\|\frac{u(s_j-s_1)}m\right\|_{\mathbb R/\mathbb Z}
 \le C_k m^{-1/(k-1)}.                                              \tag{AR5}
```
For example, place the multiples from zero through $`\lfloor m/2\rfloor`$ into equal boxes of side $`1/\lfloor\lfloor m/2\rfloor^{1/(\ell-1)}\rfloor`$ in the unit $`(\ell-1)`$-cube. Put $`g=\gcd(u,m)`$, $`A=m/g`$ and $`u'=u/g`$. Then $`A\ge2`$ and $`u'`$ is invertible modulo $`A`$. Translation by $`-s_1`$ followed by multiplication by $`u'`$ modulo $`A`$ puts the residues in an interval of centered representatives of width $`r\le C_k A m^{-1/(k-1)}`$. Their width is always less than $`A`$ by taking one representative per residue from a half-open interval, and is positive by the exclusion of total collapse.

Choose $`b`$ inverse to $`u'`$ modulo $`A`$. Every exponent $`d`$ can now be written $`s_1+Aj+bi`$, where $`i`$ is its chosen centered representative, and $`j`$ is an integer. Group by $`i`$ and translate by monomials to obtain a polynomial $`Q`$ with at most $`k`$ vertical layers of width $`r`$ and specialization $`PC`$. Its total monomial count is $`K`$, since $`r<A`$. Its two-dimensional measure is at least $`c_k`$ by (AR3) and the finite comparison.

The distribution estimate in (RS1) for specialization on $`(T^A,T^b)`$ costs at most $`C K(r/A)\log(2KA/r)`$. It uses the $`K`$ terms of the multiple and the absence of exponent collisions. Since $`x\mapsto x\log(2K/x)`$ increases on $`(0,1]`$, substituting the bound on $`r/A`$ from (AR5) gives the error in (AR1), after increasing $`C_k`$ for small $`m`$. Finally $`h(PC)=h(P)`$. [Logarithmic distribution comparison](short-periods-for-polynomials-in-residue-strips.md#comparing-the-closed-circle-with-the-two-torus).

## Four residues that cannot fit in a fixed strip

Let $`L=2^t`$ with $`t\ge2`$, $`m=L^2+1`$ and $`n=L^4`$. For every $`S\subseteq\{1,\ldots,\lfloor\sqrt L\rfloor\}`$ containing one, take the reciprocal polynomial
```math
 P_S(T)=T^n+1+2\sum_{j\in S}
 \left(T^{mj}+T^{mj+L}+T^{n-mj}+T^{n-mj-L}\right).
```
Its support-difference gcd is one because $`0,m,n`$ occur and $`\gcd(m,n)=1`$. Translation by one makes it Eisenstein at two, since $`n`$ is a power of two and $`P_S(1)=2+8|S|\equiv2\bmod4`$. This even value exceeds two, so it is not a cyclotomic polynomial. The four occupied residues are $`0,1,L,1-L`$ and $`K=2+4|S|\le 2+4\sqrt L`$. Therefore (AR1) gives one positive lower bound across all these polynomials as $`L`$ grows. It also gives a uniform linear horizon for an exponential cyclic resultant.

For every divisor $`A\ge2`$ of $`m`$, any arithmetic progression of width $`W`$ containing these residues modulo $`A`$ must satisfy $`2W^2\ge A`$. Indeed its step $`b`$ is invertible modulo $`A`$ since it contains both zero and one. There are differences of progression indices $`i,j`$ with $`|i|,|j|\le W`$, $`bi\equiv 1`$ and $`bj\equiv L\bmod A`$. Now $`i^2+j^2\equiv0\bmod A`$ since $`L^2\equiv-1\bmod A`$, and $`i\ne0`$. In particular no progression of fixed width works under any reindexing of any sequence of growing divisors of these moduli.

This gives an intrinsic restriction on hypothetical measures tending to one. A proof of the unrestricted conjecture would still need to force a support with a sufficiently large modulus and few residues, or bound the measures when every cyclotomic multiple satisfies (AR2).
