# Linear-dimensional power progressions after arbitrary conjugate erasures

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$, with conjugates $`z`$ and total logarithmic measure $`h=\log M(\alpha)`$. Choose integers $`a\ge0,m\ge1,H\ge1,E\ge a+mH`$. The power $`\alpha^m`$ has degree $`b`$, possibly smaller than $`d`$. For any subset $`S`$ of at least $`\delta d`$ conjugates, form the matrix
```math
       A_{z,j}=\frac{z^{a+mj}}{\sqrt d\,\max(1,|z|)^E},
       \qquad z\in S,\quad 0\le j\le H.
```
Fix $`0<\delta\le1`$, $`0<\epsilon\le1/2`$ and $`A_0\ge1`$. There are absolute constants $`c,C>0`$ such that along any sequence $`h\to0`$, once $`h`$ is sufficiently small in terms of the three fixed parameters,
```math
 E\le A_0d,\qquad H\le(1-\epsilon)\delta b
 \quad\Longrightarrow\quad
 \lambda_{\min}(A^*A)\ \ge\ \epsilon\delta(c\delta)^{CH/\epsilon}.
 \tag{1}
```
This is simultaneous in the progression, its step and shift, the complex coefficient vector and the retained set. In particular $`mH\le(1-\epsilon)\delta d`$ ensures the rank condition because $`d\le mb`$. For a degree-preserving power the result reaches any fixed fraction below the number of retained rows. The near-one condition improves the dependence on $`\delta`$; a finite bound for every measure follows below. The norm estimate decays exponentially in $`H`$. A lower bound uniform in dimension would require an additional argument.

The dependence on $`b`$ is necessary for arbitrary erasures. Every powered conjugate has $`d/b`$ labeled lifts. Keeping the fibers above just $`\lceil\delta b\rceil`$ such values retains at least $`\delta d`$ sites, and taking their monic vanishing polynomial makes the matrix singular as soon as $`H\ge\lceil\delta b\rceil`$, whenever those columns are allowed. The lower bound in (1) approaches this exact dimension limit in relative terms. [Small singular directions on the full sampling space](arbitrarily-many-small-singular-values-on-the-roots-near-mahler-measure-one.md) · [Arbitrary sparse columns of smaller cardinality](a-linear-degree-multiple-from-the-roots-on-one-short-arc.md).

## A finite inequality for the distinct powered roots

Write $`y_1,\ldots,y_b`$ for the distinct conjugates of $`\alpha^m`$, and put $`x=mh/d`$. Then $`\sum_i\log^+|y_i|=bx`$ and $`\sum_i|\log|y_i||=2bx`$. Let $`D_m`$ denote the supremum over arcs of the absolute difference between normalized arc length and the fraction of their angular projections in the arc. Define
```math
 B_*=\min\left\{\frac1\delta,\,
            \left(1+\frac{D_m}{\delta}\right)\log(2/\delta)\right\}
             +\frac{x+\log(2b)/b}{\delta^2}.
```
For every $`h`$ and all parameters as in the rank condition in (1), absolute $`C`$ sufficiently large gives
```math
 \lambda_{\min}(A^*A)\ \ge
 \frac{\epsilon\delta}{4(H+1)}
 \exp\left(-\frac{CH}{\epsilon}B_*
           -\frac{16E h}{\epsilon\delta d}\right).
 \tag{2}
```
The first alternative in the minimum requires no angular information.

To prove (2), choose any nonzero complex polynomial $`R`$ of degree at most $`H`$ and normalize its coefficient length $`\ell(R)=\sum_j|[X^j]R|`$ to one. Take $`|\xi|=1`$ maximizing $`|R(\xi)|`$. Parseval gives $`|R(\xi)|\ge1/\sqrt{H+1}`$. Put $`M=\lceil(1-\epsilon/2)\delta b\rceil`$. In particular $`H/M\le1-\epsilon/2`$, and $`M\le b`$.

Suppose that for $`M`$ of the distinct powered conjugates, indexed by $`T`$, we have $`|R(y_i)|\le t\max(1,|y_i|)^H`$. Evaluate on these sites the following basis of all polynomials of degree at most $`M-1`$:
```math
 F_j(Y)=(Y-\xi)^jR(Y)^{u_j},\qquad
 u_j=\left\lfloor\frac{M-1-j}{H}\right\rfloor,\qquad 0\le j\lt M.
```
In the Taylor basis at $`\xi`$ the coefficient matrix is triangular with diagonal entries $`R(\xi)^{u_j}`$. Translation of the monomial basis has determinant one. Hence the evaluation determinant is the ordinary Vandermonde times $`R(\xi)^U`$, where
```math
 U=\sum_{j\lt M}u_j
   =\frac{M(M-H)+r(H-r)}{2H}
   \ \ge\ \frac{\epsilon M^2}{4H},\qquad r=M\bmod H .
```
Divide each evaluation row by $`\max(1,|y_i|)^{M-1}`$. Column $`j`$ then has length at most $`\sqrt M\,2^j t^{u_j}`$, since $`|y_i-\xi|\le2\max(1,|y_i|)`$ and $`j+Hu_j\le M-1`$. Writing $`V(T)=\prod_{i<j,\ i,j\in T}|y_i-y_j|`$, Hadamard gives
```math
 V(T)\ \le\ M^{M/2}2^{M(M-1)/2}
        \left(\prod_{i\in T}\max(1,|y_i|)^{M-1}\right)
        \left(\frac{t}{|R(\xi)|}\right)^U.
 \tag{3}
```
This uses no normalization by a leading or constant coefficient of $`R`$, which may be arbitrarily small or zero.

Apply ordinary Vandermonde Hadamard to the complement, of size $`b-M`$, taking its determinant as one if empty. For the cross pairs use
$`|y_i-y_j|\le2\max(1,|y_i|)\max(1,|y_j|)`$. Over all three products the radial exponent at each root is exactly $`b-1`$. The Vandermonde on all $`b`$ sites has magnitude at least one, since its square is the absolute discriminant of a monic separable integral polynomial. Consequently
```math
 U\log\frac{|R(\xi)|}{t}
 \ \le\ \tfrac12 b\log(2b)+b(b-1)x+
             \left[\tfrac12M(M-1)+M(b-M)\right]\log2 .
 \tag{4}
```
This already proves the first alternative in $`B_*`$ at the powered sites, using $`M\ge3\delta b/4`$.

## Bounding the cross terms by the angular discrepancy

On the unit circle put $`f_\delta(v)=\log\max(\delta,|1-v|)`$. Its total variation is $`O(\log(2/\delta))`$ and its Haar integral is $`O(\delta)`$. For the integral, $`\log|1-v|`$ has mean zero, and integrating the clipped negative logarithm on the short arc $`|1-v|<\delta`$ costs $`O(\delta)`$. Reflect each powered conjugate into the unit disk by $`w_j=y_j/\max(1,|y_j|)^2`$ and set $`u_j'=y_j/|y_j|`$. For $`|z|=1`$,
```math
 \log\frac{|z-y_j|}{\max(1,|y_j|)}
   =\log|z-w_j|
   \le f_\delta(\bar z u_j')+(1-|w_j|)/\delta .
```
Uniformly in $`z`$, summation by parts bounds the full average of the first term by $`O(\delta+D_m\log(2/\delta))`$. The average of the second is at most $`2x/\delta`$. Removing the $`M`$ terms of $`f_\delta`$ indexed by $`T`$ costs at most $`M\log(1/\delta)`$ in the unnormalized sum. Therefore
```math
 \log\sup_{|z|=1}\prod_{j\notin T}\frac{|z-y_j|}{\max(1,|y_j|)}
   \ \le\ C b\bigl(\delta+D_m\log(2/\delta)+x/\delta\bigr)
                    +M\log(1/\delta).
```
For any polynomial $`W`$ of degree $`b-M`$, the maximum principle applied in the disk to $`W`$ and its reversed polynomial bounds $`|W(y)|`$ by $`\max(1,|y|)^{b-M}\sup_{|z|=1}|W(z)|`$. Apply this to $`W(z)=\prod_{j\notin T}(z-y_j)`$ at each selected root. In (4) the cross term $`M(b-M)\log2`$ may therefore be replaced by
```math
 C M b\bigl(\delta+D_m\log(2/\delta)+x/\delta\bigr)
                   +M^2\log(1/\delta).
```
After division by $`U`$ this proves the second alternative in $`B_*`$. Both estimates together, with a strictly larger absolute constant in the exponent, show that fewer than $`M`$ distinct powered roots can be tiny at threshold
```math
       t=(H+1)^{-1/2}\exp(-C H B_*/\epsilon).
 \tag{5}
```

## Returning to the erased rows

Fewer than $`M`$ tiny powered roots account for strictly fewer than $`(1-\epsilon/2)\delta d`$ original rows, by equal fiber size. Also at most $`\epsilon\delta d/4`$ original rows have $`E|\log|z||>8Eh/(\epsilon\delta d)`$, since their total absolute log radius is $`2h`$. The damping left after pulling out the powered-row normalization is
```math
 \frac{|z|^a\max(1,|z|^m)^H}{\max(1,|z|)^E}
             \ \ge\ \exp(-E|\log|z||).
```
Thus at least $`\epsilon\delta d/4`$ retained original rows give normalized absolute values at least $`t\exp(-8Eh/(\epsilon\delta d))`$. Every coefficient vector of Euclidean length one has $`\ell(R)\ge1`$. Squaring and summing over these rows proves (2) after an absolute change of $`C`$. Since rank depends on the distinct values, the fiber count is made only once even when several retained rows have the same power.

Finally, when $`h\to0`$ and $`E\le A_0d`$, we have $`x\le A_0 h`$. Uniformly for all powers $`m`$, the degree $`b`$ tends to infinity: the relative norm of $`\alpha`$ to $`\mathbb Q(\alpha^m)`$ is a nontorsion unit of degree at most $`b`$ and total logarithmic measure at most $`h`$. Northcott's finiteness theorem already suffices here. Also $`D_m=o(1)`$ uniformly in the allowed steps. For each fixed integer $`k>0`$, the $`k`$-th angular Fourier coefficient of the powered sites is the $`km`$-th coefficient of the original sites. The powered-height bound gives $`O(\sqrt{kA_0 h}+kA_0 h)+o(1)`$ for each fixed $`k`$, uniformly in $`m`$. Finite trigonometric approximation or the Erdős–Turán inequality now gives the asserted discrepancy. It follows that for fixed $`\delta`$ the second alternative in $`B_*`$ is at most $`C\log(2/\delta)`$ for sufficiently small $`h`$. Absorbing $`H+1\le2^H`$ and the remaining radial cost into (2) proves (1). [Powered degree, radial smoothing and Fourier estimates](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md#one-angular-coefficient-at-the-degree-of-the-actual-power).

The [exact regression](verify_taylor_vandermonde_for_powered_conjugates.gp) checks the determinant with complex coefficients, shifts, missing extreme coefficients and eight irreducible examples with repeated powered fibers.
