# Subexponential-degree correlation certificates away from the unit circle

Let $`P`$ be a monic squarefree reciprocal polynomial in $`\mathbb Z[X]`$ of degree $`d\ge2`$, with constant coefficient of absolute value one. Write $`c`$ for its number of roots on the unit circle, $`h=\log M(P)`$, and

```math
       \Lambda=\log\frac{d\,M(P)^{\,2-2/d}}{|\mathrm{disc}(P)|^{1/d}}.
```

For every $`\varepsilon>0`$ the polynomial $`P`$ has a nonzero integral multiple $`Q`$ with coefficient-correlation cost at most $`2+\varepsilon`$ and

```math
          \log(2+\deg Q)
            \ll_\varepsilon c+\log(2d)+\sqrt{d\Lambda}.                 \tag{1}
```

The cost is $`\ell(QQ^\dagger)/[X^0](QQ^\dagger)`$, where $`\ell`$ is coefficient length and $`Q^\dagger(X)=\overline{Q(1/\bar X)}`$. In particular every sequence with $`h=O(1)`$ and $`c=o(d)`$ admits a certificate in subexponential degree. With no circle roots the degree bound at bounded measure is $`\exp(O_\varepsilon(\sqrt{d\log(2d)}))`$. More generally $`h=o(d)`$ suffices when $`c=o(d)`$, since integrality gives $`0\le\Lambda\le\log d+2h`$. For an irreducible unit this weaker height hypothesis means precisely that its absolute logarithmic Weil height tends to zero.

This estimate applies in particular to unrestricted small-measure candidates with a sublinear number of compact conjugates. A family of Salem polynomials has $`c=d-2`$, for which (1) retains an exponential term. A linear degree bound at fixed cost for all inputs with $`h\to0`$ would imply Lehmer's gap. [Coefficient-correlation lower bound](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

## Count of small nonzero radial displacements

Write $`u(z)=|\log|z||`$. The noncompact roots are partitioned into pairs $`(z,1/\bar z)`$, in each case taking $`|z|>1`$. Both are roots because $`P`$ is real and reciprocal. Their distance is $`2\sinh u(z)`$. If $`k`$ of these pairs satisfy $`0<u(z)\le e^{-s}`$ and $`s>\log(3d)`$, then

```math
                     k\big(s-\log(3d)\big)\le\frac{d\Lambda}{2}.       \tag{2}
```

In the Vandermonde matrix with rows $`(1,z,\ldots,z^{d-1})`$, subtract the interior row from its paired exterior row in each of the $`k`$ disjoint pairs. Divide this new row by $`z-1/\bar z`$. Its column of exponent $`j`$ has magnitude at most $`j\max(1,|z|)^{j-1}`$ by the difference-of-powers identity. The Euclidean row norm is at most $`d\sqrt d\,\max(1,|z|)^{d-1}`$. For each unaffected row it is at most $`\sqrt d\,\max(1,|z|)^{d-1}`$. Hadamard's inequality, followed by $`2\sinh u\le3u`$ for $`0\le u\le1`$, gives
```math
       |\mathrm{disc}(P)|^{1/2}
             \le d^{d/2}M(P)^{d-1}(3d e^{-s})^k .
```
This also gives $`\Lambda\ge0`$ by taking no divided differences. The estimate controls the total number of positive displacements below the cutoff and counts exact circle roots separately.

## Imposing the two groups of roots

We use the local interpolation lemma for prescribed complex zeros near one. For each tolerance $`\delta>0`$ a disk $`|w-1|\le r_\delta`$ admits the following construction: any list of $`j`$ points there is annihilated by a Laurent polynomial of width $`O_\delta(j)`$ at distance at most $`\delta`$ from $`1-X`$ in coefficient length. The constants are independent of the point separation. [Interpolation lemma and its proof](the-degree-needed-for-a-bounded-correlation-multiple.md#interpolation-at-an-arbitrary-cluster-including-multiple-points).

Fix small $`\delta`$ in terms of $`\varepsilon`$. Simultaneous pigeonholing places the angular projections of any $`j`$ roots inside $`|w-1|<r_\delta/3`$ after one power $`1\le m\le A_\delta^j`$. Choose
```math
        s=C_\delta\big(c+\log(2d)+\sqrt{d\Lambda}\big)
```
with $`C_\delta`$ sufficiently large. There are at most $`j=c+d\Lambda/(s-\log(3d))`$ roots with $`u\le e^{-s}`$ by (2), including those with $`u=0`$. Our choice ensures $`s\ge 2\log(3d)`$ and $`j\log A_\delta\le s/2`$. Apply the simultaneous power only to these labels. Since $`m e^{-s}\le e^{-s/2}`$, increasing $`C_\delta`$ if necessary puts their actual $`m`$-th powers inside the interpolation disk. Substituting $`X^m`$ in the interpolant gives the required zeros and stays within $`\delta`$ in coefficient length of $`1-X^m`$. An empty list can use $`1-X`$.

For each remaining zero $`z`$, with $`u(z)>e^{-s}`$, take the Laurent binomial $`1-(X/z)^k`$ when $`|z|>1`$, or $`1-z^kX^{-k}`$ otherwise, using $`k=\lceil\log(10d/\delta)/u(z)\rceil`$. Each differs from one in length by at most $`\delta/(10d)`$ and has width at most $`1+e^s\log(10d/\delta)`$. Their product differs from one by at most $`e^{\delta/10}-1`$. Thus the final Laurent polynomial is $`O(\delta)`$-close to the binomial in coefficient length. Its autocorrelation cost is at most $`2+\varepsilon/2`$ when $`\delta`$ is small enough, because the reference binomial has squared coefficient norm two and autocorrelation length four. The total width is
```math
          O_\delta(dm)+d\big(1+e^s\log(10d/\delta)\big),
```
which proves (1) after removing negative exponents. The construction respects complex conjugation. Approximating its real cofactor by rational coefficients and clearing denominators yields an integral multiple with cost at most $`2+\varepsilon`$.

## What happens below cost two

If every member of a common-multiple pool of degree at most $`E`$ vanishes at $`z=e^{u+i\theta}`$, and its cost is $`B`$, then
```math
                         B\ge1+\frac1{\cosh(Eu)} .                     \tag{3}
```
Here $`u`$ may have either sign. Indeed write its Hermitian autocorrelation $`T=\sum_{k=-E}^E g_kX^k`$, so $`g_{-k}=\bar g_k`$. The real part of $`T(z)=0`$ reads
```math
              g_0=-2\sum_{k=1}^E \cosh(ku)\,
                                  \Re(g_k e^{ik\theta}).
```
Now use $`2\sum_{k=1}^E|g_k|=(B-1)g_0`$. For one prescribed root (3) is sharp: the binomial $`1-(X/z)^E`$ has exactly the claimed cost.

Consequently, when $`P`$ has no unit-circle root and $`1<B<2`$ is fixed, the least degree $`E_B`$ admitting such a pool satisfies
```math
 \frac{\mathrm{arcosh}(1/(B-1))}{u_{\min}}
   \ \le\ E_B\ \ll_B\ d+\log(2d)\sum_{P(z)=0}\frac1{u(z)},
       \qquad u_{\min}=\min_{P(z)=0}u(z).
```
For the upper bound use only the radial binomials above with $`k=\lceil\log(10d/\delta)/u(z)\rceil`$. The resulting product is close to a monomial, which yields cost less than $`B`$ for sufficiently small $`\delta(B)`$; rational approximation preserves the strict margin. Very small individual displacements therefore govern near-unit cost below two. The count (2) allows the construction above two to interpolate those exceptional labels together.

## Changing the element in a totally real trace extension

The fraction of circle roots in (1) cannot be lowered merely by replacing a small unit by a different small unit in the same Salem field. More generally let $`E/F`$ be quadratic with $`F`$ totally real, and suppose at least one real place of $`F`$ extends to a complex place of $`E`$. For every nontorsion unit $`\beta\in E`$ of absolute logarithmic height strictly less than $`\tfrac18\log(3\sqrt3/2)`$, the proportion of conjugates of $`\beta`$ on the unit circle equals the proportion of real places of $`F`$ which extend to complex places.

Indeed for $`w=N_{E/F}\beta`$, one has $`h_{\mathrm{abs}}(w)\le2h_{\mathrm{abs}}(\beta)`$. A totally real unit $`w\ne\pm1`$ satisfies $`h_{\mathrm{abs}}(w)\ge\tfrac14\log(3\sqrt3/2)`$. Multiply the elementary inequality
```math
      |x|\cdot|1-x^2|\le \frac{2}{3\sqrt3}\max(1,|x|)^4
                    \qquad(x\in\mathbb R)
```
over its conjugates and use that both $`w`$ and $`1-w^2`$ have nonzero integral norm. It follows that $`w=\pm1`$, and a complex place above a real one forces the sign to be positive, since the norm there is $`|\beta|^2`$. Hence the complex embeddings of $`E`$ all give modulus one for $`\beta`$. At real embeddings its value cannot be $`\pm1`$, as that would make $`\beta`$ torsion. Counting the embeddings of $`E`$ proves the equality of fractions, because each embedding of $`\mathbb Q(\beta)`$ extends equally often even if $`\beta`$ lies in a proper subfield.

## A superpolynomial obstruction near cost two at bounded Salem measure

There is a fixed $`B_*>2`$ and an infinite sequence of irreducible Salem polynomials with measure below the plastic number such that the least degree of a pooled certificate of cost $`B`$ grows faster than any fixed power of the Salem degree for each $`2<B<B_*`$. Nevertheless a certificate of cost six exists in degree just one greater than the native degree. Thus increasing the allowed cost can change the polynomial-degree existence question even on a fixed bounded-measure family.

Use $`f=X^3-X-1`$, $`f^*=X^3f(1/X)`$, $`q=H+1`$ and $`P_H=(X^H f-f^*)/(X-1)`$ for sufficiently large $`H`$ divisible by thirty. Its degree is $`H+2`$. The published irreducibility and Salem assertion, the cost-six certificate and the following angular parametrization are given in the linked sources. Write $`f(e^{i\theta})/f^*(e^{i\theta})=\exp(i(\theta+\psi(\theta)))`$, where $`\psi`$ is real analytic, periodic and $`\psi(0)=0`$. The function is nonconstant, since $`f/f^*`$ is not a monomial. Adjoin the site one to the compact conjugates. The resulting $`q`$ angles are $`\Theta_q(2\pi j/q)`$, $`0\le j<q`$, where $`\Theta_q`$ is the inverse lift of $`\theta\mapsto\theta+\psi(\theta)/q`$. The power means with or without the added site differ by $`O(1/q)`$ at every frequency. [Gross, Hironaka and McMullen, Theorem 1.1 and Corollary 1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf) · [Angular parametrization and cost six](wiener-interpolation-on-perturbed-root-grids-and-one-step-salem-padding.md#the-exact-cost-of-adding-one-degree-in-a-salem-family).

For each fixed $`A\ge1`$, the limsup of the maximum modulus of the compact power means over $`1\le m\le q^A`$ is at most
```math
 \rho=\sup_{\substack{k\ge0,\ e\in\mathbb Z\\(k,e)\ne(0,0)}}
 \left|\frac1{2\pi}\int_0^{2\pi}\exp\big(i(er-k\psi(r))\big)\,dr\right|
 <1 .                                                                  \tag{4}
```
Indeed implicit differentiation, or Taylor expansion in the parameter $`1/q`$ of the smooth inverse, gives $`\Theta_q(r)=r-\psi(r)/q+O_{C^j}(q^{-2})`$ for each fixed $`j`$. Suppose first that $`m/q\to\infty`$. Take an integer $`j\ge3`$ with $`j>A`$. The analytic function $`\psi^{(j)}`$ is not identically zero because a nonconstant periodic function cannot be a polynomial. Exclude arbitrarily small intervals about its finitely many zeros in a period. On each remaining interval the phase $`m\Theta_q(2\pi x/q)/(2\pi)`$ has $`j`$-th derivative of constant sign and absolute value between positive fixed multiples of $`\lambda=m/q^{j+1}`$. The interval in $`x`$ has length comparable to $`q`$. The normalized exponential sum tends to zero since $`\lambda\to0`$ and $`q^j\lambda=m/q\to\infty`$. This is the direct qualitative consequence of the cited derivative estimate with bounded upper-to-lower derivative ratio. Reinserting the excluded intervals and then shrinking them proves convergence to zero on the full grid. [Arias de Reyna, explicit higher derivative estimate](https://arxiv.org/abs/2407.02094).

If $`m/q`$ stays bounded, pass to a subsequence with fixed nearest integer $`k\ge0`$ and write $`m=kq+e`$, $`|e|\le q/2`$. The grid summands equal $`e^{ier_j}a_q(r_j)`$ for $`r_j=2\pi j/q`$ and $`a_q(r)=\exp(im(\Theta_q(r)-r))`$. This amplitude is periodic with bounded first derivative uniformly on the subsequence. If $`|e|\to\infty`$, discrete summation by parts gives $`O(1/|e|)`$ for the normalized sum, using $`|1-e^{2\pi i e/q}|\gg|e|/q`$. Otherwise take $`e`$ fixed as well. The limit is the corresponding coefficient in (4), with $`(k,e)\ne(0,0)`$ since $`m>0`$. This treats every sequence of maximizing frequencies.

For each fixed nontrivial pair the modulus in (4) is strictly less than one: equality would make $`er-k\psi(r)`$ constant modulo $`2\pi`$, hence constant by continuity. It is impossible by periodicity and nonconstancy. At bounded $`k`$ the coefficients tend to zero as $`|e|\to\infty`$. At $`k\to\infty`$ this decay is uniform in $`e`$: exclude small neighborhoods of the finitely many zeros of $`\psi''`$ and apply the second derivative bound for oscillatory integrals to the remaining intervals. The second derivative is $`-k\psi''`$ independently of $`e`$. Sending the removed lengths to zero proves strictness of the supremum. Also $`\rho>0`$ by Parseval at $`k=1`$. [Second derivative bound, Stein, Chapter VIII](https://press.princeton.edu/books/paperback/9780691032160/harmonic-analysis).

Finally average any positive common autocorrelation over the compact conjugates. Its vanishing implies $`(B-1)\max_{1\le m\le E}|\widehat\nu(m)|\ge1`$ for their empirical probability measure $`\nu`$. By (4) every polynomial degree horizon eventually fails when $`B<B_*=1+1/\rho`$. In particular simultaneously aligning all compact conjugates inside a fixed sufficiently short arc also requires superpolynomial time on this family. Its measures approach the plastic number, so this example does not establish a degree obstruction at measures tending to one.
