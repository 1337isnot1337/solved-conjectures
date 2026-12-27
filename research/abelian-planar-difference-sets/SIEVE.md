# A logarithmic power saving for orders of abelian planar difference sets

OpenAI Codex and Cinna Davis · 26 December 2026

Put $`V(n)=n^2+n+1`$. An integer $`n\ge2`$ occurs if some abelian group of order $`V(n)`$ has a set of $`n+1`$ elements whose ordered differences represent each nonzero element exactly once. Count each such order once, regardless of the number of groups or sets realizing it.

**Theorem.** The number of composite orders $`n\le X`$ that occur is

```math
O\left(\frac{X}{(\log X)^{3/2}}\right).
```

Consequently the number of all orders that occur through $`X`$ is $`\pi(X)+O(X/(\log X)^{3/2})`$, since Singer's construction supplies every prime order. The bound includes composite prime powers. It leaves open whether any other composite order occurs.

In Theorem 1.2 and §§4–6, Peluse proves an asymptotic with an iterated-logarithmic saving in the relative error for cyclic point groups. When $`V(n)`$ is prime and one modulo four, she uses quartic reciprocity to restrict points on a quadric. We sieve the disallowed local points directly on that quadric for all small primes, using Theorem 2.1 of Browning and Gorodnik. For composite $`V(n)`$ the scalar orbit theorem provides a small divisor $`V(r)`$ on which we can use Gordon's multiplier restriction (Theorem 5).

## Sieve bound

We give the form of the upper-bound sieve used below. Consider objects with local bad events indexed by primes $`l>l_0`$, for a fixed sufficiently large $`l_0`$. Suppose for squarefree $`d`$ the number for which all events at $`l\mid d`$ hold is

```math
M g(d)+O(d^C E)
```

with $`g`$ multiplicative, $`g(1)=1`$, $`0\le g(l)\le C_0/l\lt 1/2`$, and $`C\ge0`$ fixed. We only need this for $`d\le D^2`$. The number avoiding the events for $`l\le z=D^\eta`$, with $`\eta>0`$ a sufficiently small constant depending on $`C_0`$, is

```math
\ll M\prod_{l_0\lt l\le z}(1-g(l))+D^{2C+4}E.
```

Here and below a prime with no bad classes may be omitted.

For completeness, sum the square of the divisor weight over the objects, using weights $`\lambda_d`$ supported on squarefree $`d\le D`$ composed of sieve primes with positive density, with $`\lambda_1=1`$. The main quadratic form divided by $`M`$ is

```math
\sum_{a,b}\lambda_a\lambda_b g([a,b])
=\sum_j h(j)^{-1}\left(\sum_{j\mid d} g(d)\lambda_d\right)^2,\qquad
h(j)=\prod_{l\mid j}\frac{g(l)}{1-g(l)}.
```

The outer index runs over the same support. Set the inner sum to $`\mu(j)h(j)/L`$, where $`L=\sum_{j\le D}h(j)`$ on this support. Inversion over multiples gives $`\lambda_1=1`$ and

```math
|\lambda_d|\le \frac{h(d)}{g(d)L}\sum_{\substack{k\le D/d\\(k,d)=1}}h(k)
\le\prod_{l\mid d}(1-g(l))^{-1}\le d.
```

The main form is $`1/L`$, and the error has the asserted bound by summing absolute values. Without the size restriction the sum of $`h`$ is $`\prod(1-g(l))^{-1}`$. Under its normalized weights, the mean of $`\log j`$ is $`\sum_{l\le z}g(l)\log l\ll C_0\log z`$ by the elementary prime sum estimate. Choose $`\eta`$ so this is at most $`(\log D)/2`$. At least half the mass has $`j\le D`$, proving the bound.

## Composite values of the group order

Consider composite orders $`X/2\lt n\le X`$ with $`X`$ large. We may omit squares at cost $`O(\sqrt X)`$. Apply the scalar orbit theorem with $`0\lt\varepsilon\lt 1/30`$. Apart from $`O_\varepsilon(X^{29/30+\varepsilon})`$ orders, a composite value has the form

```math
V(n)=Aq,\qquad A=V(r),\qquad 1\le r\le X^{1/30},\quad A\le X^{1/15},\quad q>2X\text{ prime}.
```

Choose a prime $`s\mid A`$. For any prime $`l\mid n`$, Gordon's Theorem 5 gives $`(l/s)=1`$ in Legendre symbols, because $`n`$ is not square. We have $`s\ne 2`$ and $`s\nmid n`$.

Fix $`r`$ and a root of $`V`$ modulo $`A`$ and count $`n`$ in this class. For $`l>l_0`$ coprime to $`A`$ discard roots of $`V`$ modulo $`l`$ and, if $`(l/s)=-1`$, also the class zero. These are disjoint. No order under consideration is lost when $`l\le z\lt X`$, since $`q>2X`$ and $`l\nmid A`$. On the progression the local densities are

```math
g(l)=\frac{2\mathbf{1}_{l\equiv1\bmod 3}+\mathbf{1}_{(l/s)=-1}}l.
```

The Chinese remainder theorem gives the sieve hypothesis with $`M=X/(2A)`$, $`E=1`$, $`C=2`$, since each local class contributes an interval rounding error at most one.

We record the uniform bound

```math
\sum_{\substack{l\le z\\ (l/s)=-1}}\frac1l
\ge \tfrac12\log\log z-O(1+\log\log(3s)).
```

Indeed let $`\chi`$ be the Legendre character modulo $`s`$ and $`u=1+1/\log z`$. Periodicity and zero sum over each period give $`0\lt L(u,\chi)\ll 1+\log s`$ by splitting the series at $`s`$ and using partial summation. The Euler product yields $`\sum_l\chi(l)l^{-u}\le \log\log(3s)+O(1)`$. Replacing this sum by $`\sum_{l\le z}\chi(l)/l`$ costs $`O(1)`$, since $`\sum_{l\le z}(\log l)/l\ll\log z`$ and the tail is bounded using $`\pi(w)\ll w/\log w`$. Apply Mertens' theorem and remove the one prime $`s`$.

By Mertens' theorem in the fixed progression $`1\bmod3`$, the first term in $`g`$ contributes $`\log\log z+O(1)`$ before omitting primes dividing $`A`$. Removing all omitted primes costs $`O(1+\log\log(3A))`$. Consequently

```math
\prod_{l_0\lt l\le z,\ l\nmid A}(1-g(l))\ll\frac{(\log(3A))^{O(1)}}{(\log z)^{3/2}}.
```

Take $`D=X^{1/100}`$ in the sieve. Summing the main term over all roots and $`r`$ gives the desired bound because

```math
\sum_{r\ge1}\frac{\tau(V(r))(\log(3V(r)))^{O(1)}}{V(r)}\lt \infty.
```

The total rounding error is at most $`X^{1/30+8/100+o(1)}`$.

## A prime value congruent to three modulo four

If $`q=V(n)`$ is prime, the point group is cyclic of prime order. Every odd prime $`l\mid n`$ has odd order modulo $`q`$. By Gordon's Theorems 2 and 3, multiplication by $`l`$ preserves the normalized difference set. Even order would give the multiplier $`-1`$. Choose two distinct points $`u,v`$ with $`u+v\ne0`$, possible since there are at least three points. Then $`(u,v)`$ and $`(-v,-u)`$ would represent the same nonzero difference. For $`q\equiv3\bmod4`$, quadratic reciprocity and $`q\equiv1\bmod l`$ imply $`l\equiv1\bmod4`$. The same one-dimensional sieve, with bad densities $`(2\mathbf{1}_{l\equiv1\bmod 3}+\mathbf{1}_{l\equiv3\bmod4})/l`$, gives the result. This is Peluse's Lemma 6.2.

## A prime value congruent to one modulo four

For $`q=V(n)\equiv1\bmod4`$ prime, write $`q=a^2+b^2`$ with $`b`$ even. Then the triple

```math
(x,y,z)=(2a,2b,2n+1)
```

lies on the integral quadric $`Y`$ defined by $`x^2+y^2-z^2=3`$, in the box of height $`3X`$. Each $`n`$ gives at least one point and can be recovered from $`z`$. We count on the whole quadric, splitting the points representing these orders into the two cases $`q\equiv1,5\bmod8`$.

For each odd prime $`l\mid n`$ the multiplier argument gives that $`l`$ has odd order modulo $`q`$, so it is a fourth power modulo $`q`$. In particular the quartic symbol $`(l/q)_4`$ is one. Since $`q\equiv1\bmod l`$, take the square root $`1`$ of $`q`$ modulo $`l`$. For $`a\not\equiv0\bmod l`$, Theorem 6.3 of Peluse and her proof of Lemma 6.5 give

```math
\left(\frac{1+b}{l}\right)
=\left(\frac{(-1)^{(l-1)/2}l}{q}\right)_4
=(-1)^{((l-1)/2)((q-1)/4)}=:\epsilon_l.
```

The sign depends just on $`l`$ and the chosen class modulo eight. The restriction on $`a`$ avoids a zero Legendre symbol, since $`a^2+b^2\equiv1\bmod l`$ and $`1+b\equiv0\bmod l`$ would force $`a\equiv0\bmod l`$. For $`l>l_0`$ define the two disjoint bad conditions on $`Y(\mathbb F_l)`$ as follows.

1. $`z^2+3=0`$.
2. $`z=1`$, $`x\ne0`$, and $`(\frac{1+y/2}{l})=-\epsilon_l`$.

For $`l\lt X`$ the first is impossible at a point arising from such an order since $`z^2+3=4q`$ and $`q>X`$. The second is impossible by quartic reciprocity, since $`z=1`$ modulo $`l`$ means $`l\mid n`$. Neither argument requires sieving the parity of the ambient points.

### Local counts

For $`l>3`$ let $`\chi`$ denote the Legendre symbol modulo $`l`$. The number of solutions to $`x^2+y^2=w`$ is $`l-\chi(-1)`$ when $`w\ne0`$, and $`l+(l-1)\chi(-1)`$ when $`w=0`$, by the usual quadratic character sum or the split and nonsplit norm maps. Thus $`|Y(\mathbb F_l)|=l^2+O(l)`$. The first condition contributes $`4l\mathbf{1}_{l\equiv1\bmod12}+O(1)`$, since there are two roots for $`z`$ precisely when $`l\equiv1\bmod3`$, and the zero-norm fiber has size $`2l-1`$ if $`l\equiv1\bmod4`$ and one otherwise.

For the second condition put $`u=x/2`$, $`v=y/2`$. The equation becomes $`u^2+v^2=1`$. Points with $`u\ne0`$ correspond bijectively to $`w\in\mathbb F_l`$ with $`w\ne0`$ and $`1+w^2\ne0`$, by

```math
u=\frac{2w}{1+w^2},\qquad v=\frac{1-w^2}{1+w^2},\qquad w=\frac{u}{1+v}.
```

The sign $`\chi(1+v)=\chi(2)\chi(1+w^2)`$ is balanced up to $`O(1)`$ because $`\sum_w\chi(1+w^2)=-1`$. This last identity follows by counting solutions of $`(u-w)(u+w)=1`$. Hence the second condition contributes $`l/2+O(1)`$, uniformly in the sign. The combined density is

```math
g(l)=\frac{4\mathbf{1}_{l\equiv1\bmod12}+1/2}{l}+O(l^{-2}).
```

The sum of the densities through $`z_0`$ is $`(3/2)\log\log z_0+O(1)`$ by Mertens' theorem in fixed progressions.

### Uniform count on the quadric

For squarefree $`d`$ coprime to six and any subset $`B\subseteq Y(\mathbb Z/d\mathbb Z)`$, the number of integral points of $`Y`$ in the box of height $`H`$ reducing into $`B`$ equals

```math
\frac{|B|}{|Y(\mathbb Z/d\mathbb Z)|} M(H)+O(d^{13} H^{1-\rho})
```

for some constant $`0\lt \rho\lt 1`$, where $`M(H)\ll H`$ counts all integral points in that box.

To prove this, identify $`(x,y,z)`$ with the trace-zero matrix

```math
\begin{pmatrix}x&y+z\\y-z&-x\end{pmatrix}.
```

The quadratic form is minus the determinant. The action of $`\mathrm{SL}_2`$ by conjugation gives the spin representation on this three-dimensional space (equivalently the adjoint action with kernel the center). Take $`\Gamma`$ to be the group of rational matrices of determinant one whose conjugation preserves the integral lattice in the displayed coordinates. Let $`\Gamma_d`$ be the kernel of this integral action modulo $`d`$.

We check the hypotheses of Browning and Gorodnik (Remark 1.3 and Theorem 2.1). The form has signature $`(2,1)`$ and $`-3\det Q=3`$ is nonsquare. The stabilizer is the norm-one torus of $`\mathbb Q(\sqrt3)`$, with no rational characters. Conjugation by the trace-zero base matrix, whose square is $`3I`$, gives the defining involution. The group $`\mathrm{SL}_2`$ is simple over $`\mathbb Q`$ up to its center. Its real points form a connected group without compact factors. We use $`(2,0,1)`$ as an integral base point. There is one real orbit, as trace-zero matrices with determinant $`-3`$ have distinct real eigenvalues and the determinant of a conjugator can be adjusted using a centralizing matrix. The invariant measure of the box is $`\asymp H`$. Indeed the measure given by the level-set form is proportional to $`dz\,d\theta`$ in polar coordinates in the first two variables, since the radius is $`\sqrt{z^2+3}`$.

By the finiteness theorem used in §1 of Browning and Gorodnik, the integral points form finitely many $`\Gamma`$-orbits. Each decomposes into at most $`[\Gamma:\Gamma_d]\le d^9`$ orbits of $`\Gamma_d`$, each contained in one residue class. Theorem 2.1 counts each such orbit with error $`O(d^4 H^{1-\rho})`$, uniformly in the base point, since the stabilizer has dimension one and the group has dimension three. Within one $`\Gamma`$-orbit, the main term is identical for all its $`\Gamma_d`$-orbits. Indeed $`\Gamma_d`$ is normal and conjugation identifies the stabilizer quotients with their compatible measures. The same theorem at level one gives $`M(H)\ll H`$.

Finally $`\Gamma`$ acts transitively on $`Y(\mathbb Z/d\mathbb Z)`$. It contains the matrices in $`\mathrm{SL}_2(\mathbb Z)`$ congruent to the identity modulo two, since those matrices preserve the condition that the off-diagonal entries have equal parity. At odd squarefree level they realize all of $`\prod_{l\mid d}\mathrm{SL}_2(\mathbb F_l)`$ by lifting elementary matrices with even coefficients using the Chinese remainder theorem. Over each field the trace-zero matrices with determinant $`-3`$ have separable characteristic polynomial $`T^2-3`$. They form one general linear conjugacy class, and the centralizer has surjective determinant, by the split product or the finite field norm. Hence they form one special linear conjugacy class. This proves transitivity. Each $`\Gamma`$-orbit therefore contributes the same number of $`\Gamma_d`$-orbits over each residue class. For each $`\Gamma`$-orbit, the main term for the classes in $`B`$ is therefore $`|B|/|Y(\mathbb Z/d\mathbb Z)|`$ times the main term for the whole orbit. Subtract this fraction of the full count. The main terms cancel and the errors sum to $`O(d^{9+4}H^{1-\rho})`$ over all suborbits. This proves the distribution statement uniformly in $`B`$.

For the product of the bad local sets at primes dividing $`d`$ the density is precisely $`g(d)`$ by the Chinese remainder theorem. Apply the sieve bound with $`H=3X`$, $`C=13`$, $`E=H^{1-\rho}`$ and $`D=X^{\rho/60}`$. The error is $`O(X^{1-\rho/2})`$. The main term is $`O(X/(\log X)^{3/2})`$, by the density calculation. This bound holds for either choice of sign pattern. Add the bounds for the three cases. Orders up to $`\sqrt X`$ contribute at most $`\sqrt X`$. On the remaining dyadic intervals the logarithms are comparable to $`\log X`$ and the lengths sum to at most $`X`$. This proves the theorem.

## Sources

* The scalar orbit theorem supplies the large prime factor for composite group orders. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/abelian-planar-difference-sets/ORBITS.md>
* James Singer, *A theorem in finite projective geometry and some applications to number theory* (1938). <https://doi.org/10.1090/S0002-9947-1938-1501951-4>
* Daniel M. Gordon (1994), Theorems 2, 3 and 5, p. 2. <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v1i1r6/pdf/#page=2>
* Sarah Peluse, *An asymptotic version of the prime power conjecture for perfect difference sets*, Theorem 1.2 and §§4–6, especially Lemma 6.2, Theorem 6.3 and Lemma 6.5. <https://arxiv.org/pdf/2003.04929v2>
* T. D. Browning and A. Gorodnik, *Power-free values of polynomials on symmetric varieties*, §1, Remark 1.3 and Theorem 2.1. <https://arxiv.org/pdf/1606.06342v2#page=11>
* Mohammad Bardestani and Tristan Freiberg, *Mertens's theorem for splitting primes and more*, Theorem 3.3, equation (3.6). Only fixed progressions are needed. <https://arxiv.org/pdf/1309.7482v1#page=5>
