# What an almost invariant vector costs in degree and Mahler measure

In the additive group of $`\mathbb F_p`$ give the jumps $`\pm x^i`$, $`0\le i\lt n=\lceil C\ln p\rceil`$, equal weight, where $`C>0`$ and $`x\ne0`$. Write $`P`$ for this transition matrix. Suppose a unit vector $`f`$ has Shannon entropy $`H(|f|^2)\le s`$ in counting measure and Dirichlet energy $`\langle f,(1-P)f\rangle\le\lambda`$. It may have full support. Fix $`0<\epsilon<1`$ and assume $`0<s\le(1-\epsilon)\ln p`$, $`\lambda>0`$. Put $`\rho=s/(n\lambda)`$. For all sufficiently large $`p`$ and $`\rho`$, there is a primitive irreducible integer polynomial $`F`$ with $`F(x)=0\bmod p`$, degree $`d\ge1`$, and

```math
 n\ln M(F)+\tfrac12 d\ln\rho
 \le s+O_{C,\epsilon}\!\left(s\frac{\ln\ln\rho}{\ln\rho}\right).        \tag{1}
```

The degree, the polynomial and the rate at which $`\lambda`$ decreases may all vary. At the original binary width $`C=1/\ln2`$, $`F`$ is a unit polynomial for large $`\rho`$. It is nontorsion whenever $`\varphi(\mathrm{ord}_p x)\gg n`$, or when $`s=o(n)`$ and $`\mathrm{ord}_p x\gg n`$. In particular these conclusions hold at the high orders of the published binary formulation. [Finite-field formulation, Theorem 4(c)](https://arxiv.org/pdf/1810.13363#page=3)

## Testing almost invariance with ordinary digits

For any list of $`n`$ jumps in a finite abelian group, put $`h=H(\sum_i B_i a_i)`$ for independent fair bits. The following variational bound uses the ordinary binary endpoints and counts every direction once:

```math
 h\le\inf_{\|f\|_2=1}\{H(|f|^2)+n\langle f,(1-P)f\rangle\}
       \le (1+1/\ln2)h.                                                \tag{2}
```

Write $`e_i=1-\langle |f|,\tau_{a_i}|f|\rangle`$. Their sum is at most $`n\lambda`$ for a vector as above. The entropy gained by adding a fair bit to an independent variable of law $`\mu=|f|^2`$ is the Jensen–Shannon divergence between $`\mu`$ and its translate. It lies between $`(\ln2)e_i`$ and $`e_i`$. Indeed put $`v=|u-u'|/(u+u')`$ at a pair of masses. With weight $`(u+u')/2`$, the divergence integrand is $`j(v)=((1+v)\ln(1+v)+(1-v)\ln(1-v))/2`$ and the affinity deficit integrand is $`g(v)=1-\sqrt{1-v^2}`$. For $`v=\tanh t`$ the derivative ratio $`j'(v)/g'(v)=t/\sinh t`$ decreases, so $`j/g`$ decreases from one to $`\ln2`$. Zero mass pairs contribute zero.

Adding independent noise decreases the information that the output reveals about a given bit. Adding the bits successively therefore gains at most $`\sum_i e_i`$ above $`H(\mu)`$, and conditioning on the starting point gives output entropy at least $`h`$. For the reverse bound in (2) take $`\mu`$ to be the binary endpoint law. The gain from adding one further bit in direction $`i`$ is at most $`h-h_{-i}`$, where $`h_{-i}`$ omits the first copy of that bit. By the same decrease under independent noise, $`\sum_i(h-h_{-i})\le h`$, comparing each increment to the one in any ordering of the bits. This proves (2). Uniform independent digits from zero to $`Q-1`$, with $`Q`$ dyadic, can be written in binary planes. Telescoping a translation shows $`\|\tau_{ma} |f|-|f|\|_2\le m\|\tau_a|f|-|f|\|_2`$ for integer $`m\ge1`$. Thus the entropy of the width-$`n`$ digit sum satisfies

```math
                        h_{n,Q}\le s+\tfrac{Q^2-1}{3}n\lambda .         \tag{3}
```

## A quotient lattice at the scale of the energy

Let $`L_t`$ be the lattice of integer polynomials of degree below $`t`$ vanishing at $`x`$ modulo $`p`$, in Euclidean coefficient norm. Use $`e^w=c_{C,\epsilon}/\sqrt\lambda`$ for a sufficiently small positive constant. As $`\rho\to\infty`$, $`w\to\infty`$ uniformly. We recall the lattice argument to specify why the scale is available. At each $`t`$ minimize $`\ln\det M-w\,\mathrm{rank}(M)`$ among primitive sublattices of $`L_t`$, taking a minimizer of largest rank, and write $`V_t=\mathrm{span}_{\mathbb Q} M`$. The projected lattice off $`V_t`$ has every rank-$`j`$ determinant at least $`e^{wj}`$. Its rank is at most $`b=\lfloor\ln p/w\rfloor=o(n)`$, since $`\det L_t=p`$. The two maps that pad a polynomial or multiply it by $`T`$ take $`V_t`$ into $`V_{t+1}`$. These determinant and inclusion assertions follow by comparing the minimizer first with a kernel and then with a saturated inverse image. [Slope construction and the two inclusions](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

If some $`V_t`$ has codimension zero for $`n\le t\le n+b+1`$, the lattice covering theorem gives a representative of every modular coset of one-norm at most $`A e^w t`$, for absolute $`A`$. Translating the unit cells of a largest uniform $`Q`$-digit fiber by these representatives bounds its mass by $`p^{-1}\exp(2t\sqrt{2Ae^w/Q})`$, by adding a one-norm ball to the digit cube. Take the least dyadic $`Q\ge K_{C,\epsilon} e^w`$, with $`K_{C,\epsilon}`$ large enough that $`h_{t,Q}\ge(1-\epsilon/4)\ln p`$. On the other hand $`h_{t,Q}\le(t/n)h_{n,Q}`$: successive increments decrease because powers shift by an invertible scalar and adding independent noise decreases the information about the first digit. Formula (3) now gives $`h_{t,Q}\le(1-\epsilon/2)\ln p`$ when $`c_{C,\epsilon}`$ is small enough, since $`t/n=1+o(1)`$. This excludes codimension zero. [Covering theorem](https://arxiv.org/pdf/2610.29238#page=4) · [Digit-cube volume calculation](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

The positive codimensions cannot increase because $`\dim(V_t+TV_t)\ge1+\dim V_t`$. Two consecutive ones agree at some $`n\le t\le n+b`$. At equality, $`V_t`$ consists of the rational multiples of one primitive polynomial $`D`$ in that window. Every integer vector in $`V_t`$ evaluates to zero modulo $`p`$. Otherwise the evaluation kernel would have index $`p`$ there and determinant at least $`p`$, incompatible with positive projected rank. Hence $`D(x)=0`$. Choose a primitive irreducible factor $`F`$ with $`F(x)=0`$. Its degree is at most $`b`$. We use the orthogonal projection $`\Pi`$ off $`V_t`$ and $`\Gamma=\Pi L_t`$. [Polynomial at equality of the codimensions](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

## A Gaussian digit test retaining both degree and measure

For $`\sigma\ge1`$ put $`Z_\sigma=\sum_{j\in\mathbb Z}e^{-j^2/(2\sigma^2)}`$. Use independent integer digits with masses $`e^{-j^2/(2\sigma^2)}/Z_\sigma`$ and write $`R_\sigma`$ for their probability of zero sum modulo $`p`$. At phase $`|\theta|\le\pi`$ their characteristic function is positive and at least $`e^{-\sigma^2\theta^2/2}`$. In the Poisson sum pair the terms at $`2\pi m+\theta`$ and $`-2\pi m+\theta`$ and use $`\cosh(2\pi m\theta\sigma^2)\ge1`$. Since $`\theta^2\le(\pi^2/2)(1-\cos\theta)`$, the product $`G(h)`$ of these characteristic functions at a group character $`h`$ satisfies $`-\ln G(h)\le(\pi^2/4)\sigma^2 n\lambda_h`$, with $`\lambda_h`$ the Laplacian eigenvalue. Its character mean is $`R_\sigma`$.

Use the Fourier transform normalized to be unitary. Entropic Fourier uncertainty gives $`H(|\widehat f|^2)\ge\ln p-s`$. It follows, for example, by differentiating the finite Hausdorff–Young inequality at exponent two, with endpoint operator norms $`p^{-1/2}`$ from one to infinity and one from two to two. Nonnegativity of the relative entropy of $`|\widehat f|^2`$ with respect to $`G/\sum G`$ then gives

```math
                       -\ln R_\sigma\le s+(\pi^2/4)\sigma^2 n\lambda .    \tag{4}
```

Pad vectors of $`L_n`$ with zeros to length $`t`$ and partition them by $`\gamma=\Pi v\in\Gamma`$. Orthogonal decomposition gives a factor at most $`e^{-\|\gamma\|^2/(2\sigma^2)}`$ times the centered Gaussian sum of $`L_n\cap V_t`$ in each nonempty class. This uses the fact that shifting a lattice Gaussian cannot increase its mass, by Poisson summation in its span, with any perpendicular shift contributing a factor at most one. The kernel lies in the lattice of width-$`n`$ integer multiples of $`F`$. For that lattice the Gaussian sum is at most $`Z_{\sigma/M(F)}^{n-d}`$. Indeed write each multiple as $`FA`$ with $`A`$ integral by Gauss's lemma. Reflect each root inside the unit disk to replace its factor $`T-z`$ by $`1-\bar z T`$. Parseval preserves the coefficient norm of the product, and the new constant coefficient has modulus $`M(F)`$. Retain the first $`n-d`$ output coordinates. Sum the integer cofactor variables from last to first in the triangular system, using the centered one-dimensional Gaussian sum in each coordinate, also for complex shifts. [Reflection and the Gaussian sum over multiples](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md#erasing-sites-for-an-arbitrary-digit-alphabet)

Finally the determinant bound on $`\Gamma`$ gives its Gaussian sum at most $`(1-e^{-c e^{2w}/\sigma^2})^{-b}`$ for an absolute $`c>0`$. Combining with (4) gives the finite inequality

```math
 d\ln Z_\sigma+(n-d)\ln\frac{Z_\sigma}{Z_{\sigma/M(F)}}
 \le s+\frac{\pi^2}{4}\sigma^2n\lambda-b\ln(1-e^{-c e^{2w}/\sigma^2}).      \tag{5}
```

[Gaussian mass bound for lattices with all subdeterminants bounded below](https://arxiv.org/pdf/2610.29238#page=19)

Choose $`\sigma^2=\rho/\ln\rho`$. The energy cost is $`O(s/\ln\rho)`$. Since $`b\le n`$ for large $`\rho`$ and $`e^{2w}/\sigma^2=c_{C,\epsilon}^2(n/s)\ln\rho`$, the last term is also $`O_{C,\epsilon}(s/\ln\rho)`$, uniformly even when $`s/n\to0`$. The second term on the left is nonnegative, giving $`d\ll s/\ln\rho=o(n)`$. From Poisson summation $`Z_v\asymp1+v`$. If $`M(F)\ge\sqrt\sigma`$, the logarithmic ratio on the left would grow without bound, contradicting $`s/n=O_C(1)`$. For $`v\ge\sqrt\sigma`$, Poisson summation also gives $`d\ln Z_v/d\ln v=1+O(e^{-c'\sigma})`$. Integrating this between $`\sigma/M(F)`$ and $`\sigma`$ bounds the log ratio below by $`(1-O(e^{-c'\sigma}))\ln M(F)`$. Thus $`n\ln M(F)=O_C(s)`$. Since $`s/n=O_C(1)`$, replacing $`n-d`$ by $`n`$ in its measure term costs $`O_C(d)`$. Since $`\ln Z_\sigma=\tfrac12\ln\rho-\tfrac12\ln\ln\rho+O(1)`$, this proves (1).

At binary width (1) gives $`\ln M(F)\le(1-\epsilon+o(1))\ln2`$. Leading and constant coefficients of a primitive marked factor are nonzero integers of absolute value at most $`M(F)`$, so both have magnitude one. The same holds at any fixed $`C`$ when $`s=o(n)`$. A marked cyclotomic polynomial would have degree at least $`\varphi(\mathrm{ord}_p x)`$, which excludes it when this quantity is $`\gg n`$. Under the alternative assumptions $`s=o(n)`$ and $`\mathrm{ord}_p x\gg n`$, apply the same Gaussian projection comparison to the fair bits. More explicitly the projected entropy conditional on a modular endpoint is $`O(b\exp(-c e^{2w}))`$ by the subgaussian translation overlap of a fair word. Their modular entropy is at most $`s+n\lambda=o(n)`$ by (2). In fact the native entropy is at most $`(1+o(1))s`$, since $`b\le n`$, $`e^{2w}=c_{C,\epsilon}^2 n\rho/s`$ and $`n\lambda=s/\rho`$. A root of unity of order at least $`\mathrm{ord}_p x`$ has prefix entropy $`\gg\min(n,\mathrm{ord}_p x)`$. Thus when $`s=o(n)`$ the same exclusion holds as soon as $`\mathrm{ord}_p x>Ks`$ for a sufficiently large absolute $`K`$. [Binary decoding in the projected lattice](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#decoding-the-native-value-of-an-ordinary-word) · [Uniform cyclotomic prefix bound](near-full-binary-entropy-for-prefixes-of-high-order-roots-of-unity.md)

## Which binary collisions lift to the same source

The lattice also measures the cost of a spurious modular equality in the original window. Let $`G`$ be any integral polynomial of width at most $`n`$ with $`G(x)=0`$ and $`F\nmid G`$. Its padded coefficient vector belongs to $`L_t`$ and has nonzero projection in $`\Gamma`$. Hence

```math
                      \|G\|_2^2 \ge e^{2w}=c_{C,\epsilon}^2/\lambda .
```

In particular two binary words with the same modular endpoint and different native endpoints must differ at this many positions. When $`n\lambda<c_{C,\epsilon}^2`$, **every** binary equality, on every subset of the positions, agrees with evaluation at one root of $`F`$. A native equality reduces back to the modular one by Gauss's lemma. This applies at any allowed entropy fraction $`s/\ln p\le1-\epsilon`$.

There is a stronger typical-word conclusion at larger energies. For any independent binary biases, including deterministic masks, the fraction of colliding word pairs whose native endpoints differ is at most

```math
                    1-(1-\exp(-c'_{C,\epsilon}/\lambda))^b .
```

Indeed the centered projected mass of a difference at any $`v\in\Gamma`$ is at most the mass at zero times $`e^{-\|v\|^2/2}`$. Summing this on the lattice gives the conditional estimate, since a zero projection gives a native collision. Equivalently one can apply the biased-word comparison using exactly this $`V_t`$ and $`\Gamma`$. Thus $`\lambda\ln n\to0`$ suffices for the fraction to vanish uniformly, including when the equality partition of exceptional words is unknown. [Projection and collision probability for arbitrary biases](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#bounding-each-projected-atom-relative-to-the-zero-atom)

## How few multipliers can admit such a vector

At binary width suppose $`s=o(n)`$ and $`\mathrm{ord}_p x>Ks`$ with $`K`$ as above. The number of multipliers admitting any vector under the entropy and energy thresholds is at most

```math
                    \exp\!\left(O_C\!\left(1+\frac{s^2}{n\ln\rho}\right)\right).  \tag{6}
```

Indeed (1) bounds $`d\ll s/\ln\rho`$ and $`\ln M(F)\ll s/n`$. Dubickas and Konyagin bound the log count in bounded degree $`D`$ and bounded log measure $`H_0`$ by $`O(1+DH_0)`$ when counting nontorsion irreducibles, also after counting their reduction roots. In their bound at each contributing degree $`d`$, the additional $`O(\sqrt d)`$ and degree-counting terms are absorbed by $`d H_0`$ using Dobrowolski's lower bound. [Polynomial count, equation (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4) · [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401)

In fact if such vectors exist along a sequence with $`s/n\to0`$ and $`\rho\to\infty`$, their nontorsion source degrees must tend to infinity by Northcott's theorem. Inverting Dobrowolski's bound in (1) gives

```math
          \ln\rho\ll_C s\exp\!\left(-c_C(n/s)^{1/3}\ln(2+n/s)\right).   \tag{7}
```

To see the inversion, $`\ln d/\ln\ln d\gg_C(n/s)^{1/3}`$ implies $`\ln d\gg_C(n/s)^{1/3}\ln(2+n/s)`$. Substitute into $`d\ln\rho\ll s`$. In particular $`s^2/(n\ln\rho)`$ must tend to infinity. This constrains how close a concentrated vector can be to invariance at a high-order multiplier. Establishing a uniform positive binary entropy rate still requires ruling out a sequence for which $`H(|f|^2)+n\langle f,(1-P)f\rangle=o(n)`$ in (2).

There is a converse construction from an actual slow binary sumset. If $`Y`$ is its size, take independent digits with probabilities proportional to $`\sin^2(\pi(j+1)/(Q+1))`$ on $`0\le j\lt Q=2^m`$. Let $`f`$ be the square root of their endpoint law. Its entropy is at most $`m\ln Y`$, since the support is contained in the sum of $`m`$ dilates of the binary sumset. At each jump its Hellinger affinity with its translate is at least $`\cos(\pi/(Q+1))`$. This is the affinity for shifting just that coordinate of the product digit law, by the first sine eigenvector on the path, and pushing the two laws forward increases affinity by Cauchy–Schwarz. Thus

```math
           H(f^2)\le m\ln Y,\qquad
           \langle f,(1-P)f\rangle\le \frac{\pi^2}{2(2^m+1)^2} .        \tag{8}
```

If $`u=\ln Y/n\to0`$, the choice $`m=\lceil u^{-1/2}\rceil`$ gives entropy budget $`s=(1+o(1))n\sqrt u`$ and $`\ln\rho\ge(2\ln2-o(1))/\sqrt u`$. Thus a subexponential binary sumset always produces vectors to which (1) applies. With this construction $`s^2/(n\ln\rho)`$ can still grow, leaving room for the nontorsion degrees in (6).
