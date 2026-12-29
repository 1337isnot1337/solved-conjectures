# What classical sector bounds see in the punctured affine graph

The affine difference walk on $`\mathbb F_p`$ takes $`z`$ to $`xz+B-B'`$, with $`B,B'`$ independent fair bits. Delete zero and count the eigenvalues, with algebraic multiplicity, in the sector
```math
 \mathcal S_r=\{\lambda:|1-\lambda|\lt r,\quad
           1-\mathrm{Re}\,\lambda\lt\mathrm{Im}\,\lambda
                              \lt2(1-\mathrm{Re}\,\lambda)\}.
```
One formulation of Lehmer's conjecture asks for some $`r>0`$ for which this count is at most $`(\ln p)/(4\pi)`$ on a density-one set of primes, at all multipliers of order $`>\sqrt p`$ passing the ordinary binary prefix test. We construct a related walk whose count on the even functions alone grows linearly in $`p`$ for every sufficiently small fixed $`r`$. The construction keeps the state space, convolution by $`B-B'`$, sign symmetry, the puncture and the permutation cycle structure of a multiplier of order $`(p-1)/2`$. It changes how that permutation acts on the additive group. [The affine sector criterion](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#a-test-using-one-angular-sector)

For primes $`p\equiv3\bmod4`$ put $`n=(p-1)/2`$ and let $`b`$ be the largest power of two at most $`\ln\ln p`$, for sufficiently large $`p`$. Write the nonzero residues as $`\pm j`$, $`1\le j\le n`$. Let $`U(0)=0`$, let $`U`$ rotate the positive representatives forward by $`b`$ places in their cyclic order, and put $`U(-j)=-U(j)`$. The new walk takes $`z`$ to $`U(z)+B-B'`$. Write $`K`$ for its puncture on the even functions. Let $`\Phi,\Omega`$ be independent uniform angles on $`[0,2\pi)`$ and let $`\mu`$ be the law of
```math
                    e^{i\Omega}\cos^2(\Phi/2).
```
The eigenvalue measure of $`K`$, divided by $`n`$, converges weakly on the full complex plane to $`\mu`$. In particular for each fixed $`0<r<.01`$,
```math
 \#\{\lambda\in\mathop{\mathrm{spec}}K:\lambda\in\mathcal S_r\}
                         =n\mu(\mathcal S_r)+o_r(n),\qquad
 \mu(\mathcal S_r)\sim
   \frac{r^{3/2}}{3\pi^2}\int_1^2(1+t^2)^{-3/4}\,dt
                    \quad(r\downarrow0).                                \tag{1}
```
Thus the logarithmic count fails for every fixed radius along this single family.

## The order, symmetry and prefix

Since $`n`$ is odd, $`b`$ is coprime to $`n`$. The two nonzero cycles of $`U`$ each have length $`n`$ and negation interchanges them. Any multiplier of order $`n`$ on $`\mathbb F_p^\times`$ has exactly this structure since its subgroup omits $`-1`$. Mapping each point on the positive cycle to the corresponding power of the multiplier and extending oddly gives a conjugacy of the permutations which also respects negation. The full walk is doubly stochastic, as a mixture of three permutations, and irreducible. Its moves include $`U`$ and $`VU`$ for the translation $`V(z)=z+1`$, and these permutations generate a group containing $`V`$. The holding probability at zero gives aperiodicity.

Let $`L=\lfloor\sqrt{\ln p}\rfloor`$. For binary updates $`z\mapsto U(z)+B`$ starting at zero the endpoint has at most $`1+(b+1)L`$ possible values. After the first one, the walk stays on positive representatives and moves by $`b`$ or $`b+1`$ as long as $`(b+1)L<n`$, which holds eventually. Thus it passes the same endpoint-count cutoff $`e^{L/2}`$. For genuine multiplication the identity $`x(z+1)=xz+x`$ also makes the difference of two binary trajectories with independent bits evolve by the stated difference walk. Our permutation lacks that identity. For example $`U(1)=b+1`$ and $`U(2)=b+2`$ at large primes.

## The two boundary rows after deletion

Use coordinates $`1,\ldots,n`$ for even functions, with value zero at the removed state. Let $`S`$ be forward cyclic shift on functions of these $`n`$ sites and set $`B_0=(2I+S+S^{-1})/4`$. The convolution on representatives has the Dirichlet boundary at one and the reflecting boundary at $`n`$ because $`n+1=-n`$ in $`\mathbb F_p`$. If $`J`$ denotes inclusion of the two endpoint coordinates in order $`1,n`$, this gives
```math
 K=S^b(B_0+JEJ^*),\qquad
 E=\frac14\begin{pmatrix}0&-1\\-1&1\end{pmatrix},\qquad C=S^b B_0.      \tag{2}
```
The normal matrix $`C`$ has eigenvalues $`c(\phi)e^{ib\phi}`$ at $`\phi=2\pi j/n`$, with $`c(\phi)=\cos^2(\phi/2)`$. The pairs $`(\phi,b\phi)`$ equidistribute on the two-torus. Indeed for fixed integers $`h,k`$, the average of $`e^{i(h+kb)\phi}`$ vanishes unless $`n`$ divides $`h+kb`$, and this eventually happens only for $`h=k=0`$ since $`b\to\infty`$ and $`b=o(n)`$. Thus the eigenvalue measure of $`C`$ divided by $`n`$ converges to $`\mu`$.

For $`z`$ outside the finite spectrum of $`C`$, the determinant lemma gives
```math
 \frac{\det(zI-K)}{\det(zI-C)}=\det(I-A_n(z)E),\qquad
 A_n(z)=J^*(zI-C)^{-1}S^bJ .                                           \tag{3}
```
Its four matrix entries are sums of the following form, with $`k=0`$ for the diagonal and $`k=\pm1`$ for the two off-diagonal entries:
```math
 \frac1n\sum_{\phi=2\pi j/n,\ 0\le j\lt n}
             \frac{e^{i(b+k)\phi}}{z-c(\phi)e^{ib\phi}}.
```
They are Cauchy transforms of complex measures of total variation at most one, all supported on the closed unit disk. Equidistribution gives weak convergence of each of these measures to the pushforward of $`e^{i(\Omega+k\Phi)}`$ times the joint uniform probability under $`(\Phi,\Omega)\mapsto c(\Phi)e^{i\Omega}`$.

The transforms converge in planar $`L^1_{\mathrm{loc}}`$. To see this, cut off the Cauchy kernel continuously within distance $`\varepsilon`$ of its pole. The discarded planar $`L^1`$ norm on any compact set is $`O(\varepsilon)`$ uniformly in the position of the pole, by integrating $`1/|z|`$ on $`|z|\le\varepsilon`$. Integrate this bound against the total variation of each measure, then apply weak convergence and bounded convergence to the cut-off kernel. For almost every $`z`$, integrating the limit first in $`\Omega`$ gives the corresponding entry of $`A(z)`$ as
```math
 -\int_{c(\phi)>|z|}\frac{e^{ik\phi}}{c(\phi)}\,\frac{d\phi}{2\pi}.
```
Indeed the angular average of $`e^{i\omega}/(z-c e^{i\omega})`$ is $`-1/c`$ for $`|z|<c`$ and zero for $`|z|>c`$. Outside the unit disk the limiting matrix is zero. At radii $`R=|z|`$ with $`0<R<1`$, the symmetry in $`\phi`$ makes the off-diagonal entries equal. Write
```math
 A(z)=-\begin{pmatrix} a&d\\d&a\end{pmatrix},\qquad
 s=a+d=\int_{c(\phi)>R}\frac{1+\cos\phi}{c(\phi)}\frac{d\phi}{2\pi}
     =2\Pr(c(\Phi)>R),\qquad t=a-d\ge0.
```
Here $`t`$ has the same integral with numerator $`1-\cos\phi`$. Direct multiplication in (2) gives
```math
                    \det(I-A(z)E)=1-\frac{s}{8}+\frac{(6-s)t}{16}
                                   \ge\frac{3}{4}                           \tag{4}
```
since $`0\le s\le2`$. Thus the determinant ratio in (3) converges locally in planar measure to a finite nonzero function almost everywhere. Its logarithmic modulus divided by $`n`$ tends to zero in measure. All eigenvalues of $`C`$ and $`K`$ lie in the closed unit disk, by normality for $`C`$ and substochasticity for $`K`$. Along any subsequence on which the eigenvalue measures of $`K`$ divided by $`n`$ converge weakly, their logarithmic potentials converge in $`L^1_{\mathrm{loc}}`$ to the potential of the limit. The cutoff argument above applies with $`\ln|z|`$, whose integral in absolute value over $`|z|\le\varepsilon`$ is $`O(\varepsilon^2(1+|\ln\varepsilon|))`$. The difference between the potentials of $`K`$ and $`C`$ is the normalized log ratio in (3). Thus every subsequential potential agrees almost everywhere on the plane with that of $`\mu`$. Taking the distributional Laplacian identifies every subsequential measure with $`\mu`$, proving weak convergence. This calculation checks the effect of both boundary rows, which can matter for a nonnormal matrix.

The limiting radius $`a=\cos^2(\Phi/2)`$ has density $`da/(\pi\sqrt{a(1-a)})`$ and the argument is independently uniform. The boundary of $`\mathcal S_r`$ has zero $`\mu`$-mass, so convergence gives the first assertion of (1). For its small-radius coefficient set $`1-a=ru`$ and $`\Omega=rv`$ using the angular coordinate about zero. The disk condition bounds $`u`$ and $`|v|`$ by absolute constants. After division by $`r`$ the deficits $`1-\mathrm{Re}\,\lambda`$ and $`\mathrm{Im}\,\lambda`$ converge to $`u`$ and $`v`$, respectively. The limiting region is $`u<v<2u`$, $`u^2+v^2<1`$, and the measure divided by $`r^{3/2}`$ has limiting density $`du\,dv/(2\pi^2\sqrt u)`$. Dominated convergence applies by integrability at $`u=0`$. Substitution $`v=tu`$ on the limiting region gives the integral in (1).

## What the classical theorems control

Karpelevič's theorem describes which individual complex numbers occur as eigenvalues of stochastic matrices of a given size. A substochastic matrix embeds in a stochastic matrix by appending an absorbing state. The example above obeys this location theorem throughout. [Karpelevič’s original theorem](https://www.mathnet.ru/eng/im3317) · [A modern proof for the boundary arcs](https://arxiv.org/abs/2309.03849)

For a killed Markov kernel $`K`$ the matrix $`I-K`$ is an $`M`$-matrix. The coefficients of $`\det(tI+I-K)`$ are sums of nonnegative principal minors, with directed rooted-forest interpretations on adjoining the cemetery state. Brändén and Huh proved that the homogenized multivariate characteristic polynomial of an $`M`$-matrix is Lorentzian, strengthening ultra log-concavity of the characteristic coefficients. These properties all hold for (2), including in the presence of the linear sector count. [Directed Laplacian forest minors](https://arxiv.org/abs/math/0508178) · [Brändén and Huh, *Lorentzian polynomials*](https://annals.math.princeton.edu/2020/192-3/p04)

Obrechkoff's inequality bounds the number of zeros of a degree-$`n`$ polynomial with nonnegative coefficients in $`|\arg t|\le\theta`$, $`0<\theta\le\pi/2`$, by $`2\theta n/\pi`$. For the forest polynomial the roots are $`t=\lambda-1`$. The sector in (1) points into the upper left half-plane in this variable. Reversing its sign moves the sector to the right and alternates the coefficient signs. Even its scale concerns the degree $`n`$, whereas the affine test asks for a count logarithmic in $`p`$. In our example failure comes with the true nearest-neighbor convolution and a multiplier cycle of the required length. Recovering the affine bound would have to use further information, such as how multiplication conjugates translations. [Eremenko and Fryntov, *Remarks on the Obrechkoff inequality*](https://arxiv.org/abs/1409.4849)
