# How high lattice slopes force erasures at one prime

Fix a finite list $`a_1,\ldots,a_n\in\mathbb F_p`$ and independent uniform signs $`\sigma_i\in\{-1,1\}`$. Let $`R(\sigma)`$ be the fewest sites one must erase to make the sum of the remaining signed terms zero. A quotient of the integer relation lattice gives a lower bound on this physical number at each prime. For geometric lists with a large binary atom, a typical signing requires at least one erasure per degree of the algebraic unit supplied by the observed-atom lift, up to a factor tending to one. [Sign-compatible erasures and binary endpoints](how-many-prescribed-signs-can-belong-to-one-zero-sum.md)

## Distance from a random sign vector to the projected lattice

Let $`L=\{v\in\mathbb Z^n:\sum_i v_i a_i=0\bmod p\}`$. For a real threshold $`w`$ choose a primitive sublattice $`M\subseteq L`$ minimizing $`\ln\det M-w\,\mathrm{rank}(M)`$, choosing largest rank in case of ties and allowing the zero lattice with determinant one. Let $`\Pi`$ be orthogonal projection off its real span, $`b=\mathrm{rank}(\Pi)`$ and $`\Gamma=\Pi L`$. Every rank-$`j`$ sublattice of $`\Gamma`$ has determinant at least $`e^{wj}`$. Indeed its preimage contains $`M`$ and has determinant equal to the product of the two determinants in their orthogonal metrics. Saturating that preimage can only lower its determinant, so minimality proves the claim. A minimizer exists since its squared determinant is a positive integer at any given rank. [The lattice construction](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

For any successful erasure set $`J`$ write $`\sigma_J`$ for the vector of its original signs on $`J`$ and zeros elsewhere. The retained signed vector $`\sigma-\sigma_J`$ belongs to $`L`$. Hence, for every individual signing,
```math
 R(\sigma)\ \ge\ \mathrm{dist}(\Pi\sigma,\Gamma)^2 .                     \tag{1}
```
The squared norm of the erased vector is just the number of erased sites. No parity condition or choice of lifts of binary digits is needed in (1). The same proof applies to the common relation lattice of several finite lists when a single erased set must succeed in every list.

For $`a>0`$ put $`q_w(a)=-\ln(1-\exp[-a e^{2w}/(2\pi\mathrm e)])`$. Then for $`0<\delta<1`$,
```math
 \begin{aligned}
 \mathbb E R&\ge b[1-4q_w(1/8)],
 \\ \Pr(R\lt (1-\delta)b)
    &\le e^{-\delta^2 b/256}+
             \exp\!\big(b[q_w(1/8)-\delta/8]\big).
 \end{aligned}                                                          \tag{2}
```
To see this, put $`B=\max_{v\in\Gamma}(2\langle\sigma,v\rangle-\|v\|^2)`$, so the right side of (1) is $`\|\Pi\sigma\|^2-B`$. The sign moment bound $`\mathbb E e^{\langle\sigma,u\rangle}\le e^{\|u\|^2/2}`$ gives $`\mathbb E e^{B/4}\le\sum_{v\in\Gamma} e^{-\|v\|^2/8}`$. The weakly stable lattice $`e^{-w}\Gamma`$ in its $`b`$-dimensional span satisfies $`\sum_{v\in\Gamma}e^{-a\|v\|^2}\le e^{bq_w(a)}`$. Jensen's inequality now gives the first bound in (2), since $`\mathbb E\|\Pi\sigma\|^2=b`$. Markov's inequality bounds $`\Pr(B>\delta b/2)`$ by the second exponential. [Letwin, Reis and Rothvoss, Corollary 4.4, equation (4.6)](https://arxiv.org/pdf/2610.29238#page=19)

For the other exponential write $`Q=\|\Pi\sigma\|^2-b=\sum_{i\ne j}\Pi_{ij}\sigma_i\sigma_j`$. Take an independent fair random subset $`I`$ of the indices. Each ordered off-diagonal pair belongs to $`I\times I^c`$ with probability a quarter. By Jensen, $`\mathbb E e^{-sQ}`$ is bounded by the mean over $`I`$ of the exponential moment of $`-4s\,\sigma_I^{\mathsf T}D\sigma_{I^c}`$, here using the restricted vectors and $`D=\Pi_{I,I^c}`$. Conditioning on the first group of signs gives a bound $`\mathbb E e^{8s^2\|D^{\mathsf T}\sigma_I\|^2}`$. Introduce a standard Gaussian vector $`g`$ on the other group and write this as $`\mathbb E e^{4s\langle\sigma_I,Dg\rangle}`$. Averaging signs first bounds it by $`\det(I_{\!0}-16s^2D^{\mathsf T}D)^{-1/2}`$, where $`I_{\!0}`$ is the identity matrix. The operator norm of $`D`$ is at most one and its squared Frobenius norm is at most $`b`$. Thus the log determinant bound is at most $`16s^2 b`$ when $`16s^2\le1/2`$. Take $`s=\delta/64`$ to obtain $`\Pr(Q<-\delta b/2)\le e^{-\delta^2b/256}`$.

## The degree at the original multiplier

Take the powers $`1,x,\ldots,x^{n-1}`$ at $`n=\lceil C\ln p\rceil`$ with fixed $`C,\kappa>0`$ and $`\mathrm{ord}_p(x)\ge\kappa n`$. Let $`E`$ be the negative log largest ordinary fair binary atom and take $`w=(\ln2)(\ln p)/(8E)`$. Along every sequence of such marks with $`E/n\to0`$, the observed-atom construction supplies a marked nontorsion unit $`\alpha`$ of degree $`d`$ and log Mahler measure $`O_C(E/n)`$. At exactly the original width the rank $`b`$ above is at least $`d`$. Indeed the construction with this same threshold embeds the low subspace at width $`n`$ by zero padding into the low subspace at a width $`t\ge n`$ where all its polynomials vanish at $`\alpha`$. The rational kernel of evaluation at $`\alpha`$ on the original width has codimension $`d`$, since $`d\le n`$. The degrees tend to infinity: bounded degree and bounded measure allow only finitely many monic integral minimal polynomials, and a nontorsion unit has positive log measure. Consequently $`w,b\to\infty`$, and (2) yields
```math
  \mathbb E R\ge(1-o(1))b,\qquad
  \Pr(R\ge(1-o(1))b)\longrightarrow 1,\qquad b\ge d.                   \tag{3}
```
For example take $`\delta=b^{-1/4}+16\sqrt{q_w(1/8)}`$ in (2) for large $`p`$. The sign test and its erasures throughout (3) are evaluated in the prime field. [Observed-atom lift and cyclotomic exclusion](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) · [Order condition for a nontorsion label](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#the-projection-supplied-by-the-lift)

## When the projection is spread over many sites

Suppose $`b>0`$ and $`w\ge6`$. Let $`\ell=\max_i\Pi_{ii}`$ be the largest coordinate leverage, and set
```math
 D_0=\sqrt{4\ell\ln(8/\sqrt\ell)},\qquad
 t=\sqrt{16\pi\mathrm e(1+w)}\,e^{-w},\qquad
                    \mathbb E R\ge \frac{b}{2(D_0+2t)}.                 \tag{4}
```
In particular, if $`b\to\infty`$, $`w\to\infty`$ and $`\ell\to0`$, then with probability tending to one the lower bound improves to $`(1-o(1))b/(D_0+2t)`$. For $`\ell=O(b/n)`$ the first denominator term is $`O(\sqrt{(b/n)\ln(2+n/b)})`$.

For a minimum erasure set let $`v=\Pi(\sigma-\sigma_J)`$ and $`X_i=(\Pi\sigma)_i`$. Then $`\|\Pi\sigma\|^2=\sum_{i\in J}\sigma_i X_i+\langle\sigma,v\rangle`$. Clip the first term at $`D_0`$ to bound it by $`D_0R+U`$, where $`U=\sum_i(|X_i|-D_0)_+`$. Integrating the subgaussian tail with variance parameter $`\Pi_{ii}`$ gives
```math
        \mathbb E U\le\frac{2b}{D_0}
               \exp\!\left(-\frac{D_0^2}{2\ell}\right)\le b/8 .         \tag{5}
```
For the second term write $`B_t=\max_{\gamma\in\Gamma}(\langle\sigma,\gamma\rangle-t\|\gamma\|^2)`$. As above, $`\mathbb E e^{t B_t}\le e^{bq_w(t^2/2)}`$. Since $`t^2 e^{2w}/(4\pi\mathrm e)=4(1+w)`$, we have $`\mathbb E B_t\le bq_w(t^2/2)/t\le b/8`$ for $`w\ge6`$. Also $`t\le1/8`$ and $`\|v\|^2\le 2\|\Pi\sigma\|^2+2R`$. Altogether,
```math
          (D_0+2t)R\ge(1-2t)\|\Pi\sigma\|^2-U-B_t.                     \tag{6}
```
Taking expectations proves (4). In the stated limit, (5) gives $`\mathbb E U=o(b)`$ and the explicit bound on $`\mathbb E B_t`$ is also $`o(b)`$. Markov's inequality and $`\mathrm{Var}(\|\Pi\sigma\|^2)\le2b`$ then give the high-probability assertion.

## Using just the neutral conjugates in the modular estimate

The full projection need not have small leverage. Let $`Q`$ project orthogonally onto any complex subspace of the complexification of $`\mathrm{im}(\Pi)`$. Write $`r>0`$ for its rank, $`l=\max_i Q_{ii}`$, and $`D_Q=\sqrt{4l\ln(8/\sqrt l)}`$. With $`w\ge6`$ and $`t`$ as in (4),
```math
           \mathbb E R\ge\frac{r}{2(D_Q+7t)}.                           \tag{7}
```
There is no condition on the ratio of the two ranks. Indeed $`\|Q\sigma\|^2=\mathrm{Re}\langle Q\sigma,\sigma_J\rangle+\mathrm{Re}\langle Q\sigma,v\rangle`$ for the same $`v=\Pi(\sigma-\sigma_J)`$ as before. Since the erased vector is real, clip the real part of each coordinate of $`Q\sigma`$. Its variance parameter is at most $`Q_{ii}`$. Inequality (5) gives an expected excess at most $`r/8`$. For $`B_t^Q=\max_{\gamma\in\Gamma}(\mathrm{Re}\langle Q\sigma,\gamma\rangle-t\|\gamma\|^2)`$, the variance parameter of the linear form is at most $`\|Q\gamma\|^2\le\|\gamma\|^2`$. Thus $`\mathbb E B_t^Q\le bq_w(t^2/2)/t\le tb/8`$. The first inequality of (2) gives $`b\le2\mathbb E R`$ at $`w\ge6`$. Inserting these estimates and $`\|v\|^2\le2\|\Pi\sigma\|^2+2R`$ yields $`7r/8\le(D_Q+7t)\mathbb E R`$, proving (7).

In the observed-atom application, take any $`r`$ marked-unit conjugates on the unit circle whose arguments in turns are separated by at least $`10/n`$. The conjugates of their evaluation rows belong to $`\mathrm{im}(\Pi)\otimes\mathbb C`$ because each row annihilates the original low space. Their projection has $`l\ll r/n`$ by the finite Gram estimate for separated frequencies. Consequently the actual prime-field erasures satisfy
```math
 \mathbb E R\gg\max\!\left\{b,\,
   \frac{r}{\sqrt{(r/n)\ln(2+n/r)}+\sqrt{1+w}\,e^{-w}}\right\},
 \qquad w\ge6.                                                         \tag{8}
```
For $`u`$ unit-circle conjugates, the discriminant bound supplies such a sublist with $`r\gg u^2/[u+d(\ln(2d)+H)/\ln(2n/d)]`$ when $`u>0`$, where $`H=\ln M(\alpha)`$ and $`n\ge d`$. Formula (8) applies directly to a modularly successful mask using its vector in $`\Gamma`$. [Neutral conjugate selection](erasures-for-neutral-conjugates-and-moving-multinacci-powers.md#selecting-neutral-conjugates-at-the-actual-width) · [Gram and coordinate estimates](erasures-for-neutral-conjugates-and-moving-multinacci-powers.md#a-lower-bound-for-the-number-erased)

For every nontorsion unit supplied by this observed-atom construction, apply (7) to the annular conjugates at the effective width $`m=\min(n,\max(d,\lfloor d/(1000H)\rfloor))`$. For $`m>d`$ the same bound (8) holds with $`r/n`$ replaced by $`r/m`$ and $`n/r`$ by $`m/r`$, for $`r\gg d\min(1,\ln(2m/d)/\ln(2d))`$. Their evaluation rows still annihilate the low space at every original site. [Annular conjugate selection and leverage](erasures-for-neutral-conjugates-and-moving-multinacci-powers.md#every-unit-on-a-shorter-effective-window)

## A certificate from additive Fourier modes at the same mark

For any nonzero frequencies $`h_1,\ldots,h_k`$ at the given prime, form the real matrix $`A_{ji}=[h_j x^{i-1}]_p/p`$, using centered representatives. Assume its rows are independent and $`\|A\|_{\mathrm{op}}\le e^{-w}`$. Then (1), (2) and (4) hold using the projection $`\Pi=A^{\mathsf T}(AA^{\mathsf T})^{-1}A`$, with $`b=k`$ and the stated thresholds on $`w`$. Indeed $`AL\subseteq\mathbb Z^k`$. The isometry from the row space to $`\mathbb R^k`$ given by $`(AA^{\mathsf T})^{-1/2}A`$ sends $`\Gamma=\Pi L`$ into $`(AA^{\mathsf T})^{-1/2}\mathbb Z^k`$. Every singular value of the matrix multiplying this integer lattice is at least $`e^w`$, giving the required determinant bound at every subrank. For the symmetric power Cayley graph let $`\lambda(h)=n^{-1}\sum_{i=1}^n[1-\cos(2\pi h x^{i-1}/p)]`$. Since $`1-\cos(2\pi z)\ge8z^2`$ on $`[-1/2,1/2]`$, the sufficient condition $`n\sum_j\lambda(h_j)\le8e^{-2w}`$ bounds even the squared Frobenius norm of $`A`$ by $`e^{-2w}`$.

One real row $`a`$ gives a direct estimate. If $`s=\|a\|_2\le1/8`$, then $`\mathbb E R\ge s/(16\|a\|_\infty)`$. A successful mask forces $`R\|a\|_\infty\ge\mathrm{dist}(\langle a,\sigma\rangle,\mathbb Z)`$. The sign sum has variance $`s^2`$ and fourth moment at most $`3s^4`$, so its absolute value is at least $`s/2`$ with probability at least $`3/16`$ by the second-moment inequality. It exceeds $`1/2`$ with probability at most $`4s^2\le1/16`$. On the remaining event its distance to the nearest integer equals its absolute value, giving the bound.
