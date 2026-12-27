# Two different logarithms in the comass of Züst's form

For the specific form (1.1) of Roger Züst, <https://arxiv.org/pdf/2104.04498v2#page=3>, we determine the sharp orders on the two sides of Theorem 1.1. The form can have comass above one by order $`h^2\log^2(1/h)`$. Below one the largest possible deficit has order $`h^2\log(1/h)`$. Thus exponent two fails for that comass estimate, even away from the equator. The separate projection argument gives exponent two for the **mass** estimate of Theorem 1.2 with a fixed collar.

These are local estimates in the circle problem at <https://github.com/1337isnot1337/solved-conjectures/issues/3035>.

## Notation and statement

Use the centered profile $`f(t)`$, with $`f(t+\pi)=-f(t)`$ and Lipschitz constant at most one. The uncentered profile in Züst is $`\pi/2-f`$. Set $`x=\sin f`$, $`d_t=1-x(t)^2`$ and, for $`b=t-s`$, set

```math
 R_b(x)=\frac{x_s^2+x_t^2-2\cos b\,x_s x_t}{\sin^2 b},
 \qquad p_x(s,t)=\frac{1-R_b(x)}{d_s d_t}.
```

The comass $`N(f)`$ under discussion is the supremum, over measurable complex $`\gamma`$ with $`|\gamma|\le1`$, of

```math
 Q_x(\gamma)=\frac1\pi\int_{0\lt s\lt t\lt\pi}
   p_x(s,t)\,\mathop{\mathrm{Im}}\big(\overline{\gamma_s}\gamma_t\big)\,ds\,dt.
```

Indeed a complex value represents the two real row entries of a contraction from the Euclidean plane to the profile space with the supremum norm. Conversely one can choose an oriented basis for the maximal inscribed ellipse in any normed two-plane to realize this normalization. Complex conjugation reverses the sign, so there is no need to insert an absolute value.

The hemispherical profiles are $`f_0=\arcsin x_0`$ with $`x_0(t)=a\cos(t-\beta)`$ and $`0\le a\le1`$. Let $`h`$ be the supremum-norm distance of $`f`$ to this family. For every fixed $`0\lt r\lt\pi/2`$, uniformly on $`\|f\|_\infty\le\pi/2-r`$ and for sufficiently small $`h>0`$, we have

```math
 -C_r h^2\log(1/h)\ \le\ N(f)-1\
 \le\ C_r h^2\log^2(1/h). \qquad (1)
```

Both orders occur under that same restriction. We use only Fourier series on the circle and a gap between the first and higher odd modes.

## 1. The unperturbed operator

Fix an interior base profile $`f_0`$ and let $`z=\sqrt{1-a^2}`$. Use superscript zero for the associated $`d_t^0`$. We have $`1-R_b(x_0)=z^2`$. Write $`\phi(t)`$ for the continuous increasing argument of

```math
 z\cos(t-\beta)+i\sin(t-\beta).
```

Then $`\phi'=\lambda_t=z/d_t^0`$, $`\phi(t+\pi)=\phi(t)+\pi`$, and

```math
 p_{x_0}(s,t)=\lambda_s\lambda_t,\qquad
 \sin(\phi_t-\phi_s)=\frac{z\sin b}{\sqrt{d_s^0d_t^0}}.
```

Use the Hilbert norm from $`d\phi/\pi`$ on any half-period, extending functions antiperiodically. In the expansion $`\gamma=\sum_{j\ \mathrm{odd}} c_j e^{ij\phi}`$ one has

```math
 Q_{x_0}(\gamma)=\sum_{j\ {\rm odd}}\frac{|c_j|^2}{j}. \qquad (2)
```

To check this, the operator is $`\gamma\mapsto(-i/2)\int_{\phi}^{\phi+\pi}\gamma(\alpha)\,d\alpha`$. Splitting at the end of the original half-period and using antiperiodicity gives the quadratic form. Its multiplier is $`1/j`$. Thus $`e(t)=e^{i\phi(t)}`$ has value one, while on its orthogonal complement the largest eigenvalue is $`1/3`$.

In what follows the base stays away from the rim. All constants can be taken uniform for $`\|f_0\|_\infty\le\pi/2-r/2`$. Put $`u=x-x_0`$ and let $`0\lt\epsilon\ll_r1`$ bound $`\|u\|_\infty`$. The perturbation $`u`$ is antiperiodic and has Lipschitz constant at most two.

## 2. Kernel estimates and cancellation of the linear term

Let $`B=x_0'`$. Expanding the numerator gives the exact identity

```math
 1-R_b(x)=z^2+L(s,t)-R_b(u),\qquad
 L(s,t)=2\,\frac{B_t u_s-B_s u_t}{\sin b}. \qquad (3)
```

This follows by writing $`x_0(t)=x_0(s)\cos b+B_s\sin b`$ and using the corresponding expression in reverse. With $`\rho=\min(b,\pi-b)`$ for $`0\lt b\lt\pi`$ we have

```math
 |L|\le C\min(1,\epsilon/\rho),\qquad
 0\le R_b(u)\le C\min(1,\epsilon^2/\rho^2). \qquad (4)
```

Near zero use the Lipschitz bound and the numerator $`(u_s-u_t)^2+2(1-\cos b)u_su_t`$ for the second estimate. Near $`\pi`$ shift one variable by $`\pi`$ and use antiperiodicity. In particular the integral of $`|p_x-p_{x_0}|`$ in either variable with the other fixed is $`O_r(\epsilon\log(1/\epsilon))`$. The symmetric kernel bound, or Cauchy–Schwarz with this absolute kernel, gives operator norm

```math
 \eta=O_r(\epsilon\log(1/\epsilon))
```

for the Hermitian difference of the two forms in the Hilbert norm of Section 1.

The linear part of the ratio $`p_x/p_{x_0}`$ is

```math
 \frac{L(s,t)}{z^2}+\frac{2x_0(s)u_s}{d_s^0}+
                            \frac{2x_0(t)u_t}{d_t^0}.
```

Its contribution at $`e`$ vanishes. To see this, collect the coefficient of $`u_s`$ by combining the two parts of the triangle. The integration over the other label becomes an integral from $`s`$ to $`s+\pi`$ by shifting the earlier labels by $`\pi`$. After taking out the common weight $`\lambda_s`$ the coefficient is

```math
 \int_s^{s+\pi}\lambda_t\sin(\phi_t-\phi_s)
 \left(\frac{2 B_t}{z^2\sin(t-s)}+\frac{2x_0(s)}{d_s^0}\right)dt .
```

The second term contributes $`4x_0(s)/d_s^0`$. The first is

```math
 \frac{2}{\sqrt{d_s^0}}\int_s^{s+\pi}
        \frac{B_t}{(d_t^0)^{3/2}}\,dt
 =\frac{2}{\sqrt{d_s^0}}
    \left[\frac{x_0(t)}{\sqrt{d_t^0}}\right]_s^{s+\pi}
 =-\frac{4x_0(s)}{d_s^0}.
```

Keeping the quadratic numerator gives

```math
 Q_x(e)=1-\frac1\pi\int_{0\lt s\lt t\lt\pi}
       \frac{R_b(u)\sin(\phi_t-\phi_s)}{d_s d_t}\,ds\,dt
       +O_r(\epsilon^2). \qquad (5)
```

Indeed, in the other terms the reciprocal denominator has a uniform Taylor remainder $`O_r(\epsilon^2)`$ and the mixed term is bounded after multiplication by $`\sin(\phi_t-\phi_s)`$ by $`C_r\epsilon |L|\rho\le C_r\epsilon^2`$. The integral in (5) is nonnegative and is $`O_r(\epsilon^2\log(1/\epsilon))`$ by (4).

By (2), for all sufficiently small $`\eta`$ the supremum is at most $`Q_x(e)+O(\eta^2)`$. For a direct verification, enlarge to the Hilbert unit ball and write $`\gamma=ce+w`$ with $`w\perp e`$. The value is at most

```math
 |c|^2Q_x(e)+2\eta|c|\|w\|+(1/3+\eta)\|w\|^2 .
```

Use $`|c|^2\le1-\|w\|^2`$ and $`Q_x(e)\to1`$, then complete the square. Since $`e`$ itself is admissible, (5) proves (1) by taking a nearest profile and $`\epsilon=h`$.

## 3. A deficit of order one logarithm

Take $`a=0`$, let $`N`$ tend to infinity through odd integers at least three, and put $`x(t)=\epsilon\cos Nt`$ with $`\epsilon=1/(2N)`$. The profile $`\arcsin x`$ is admissible, since $`x^2+(x')^2\le1`$. In this section the symbol $`N`$ without an argument denotes the frequency. The distance $`h`$ is comparable to $`\epsilon`$. Taking sines is 1-Lipschitz and the perturbation is orthogonal to the first harmonics, which gives $`h\ge\epsilon/\sqrt2`$. The reverse bound follows by comparison to the pole.

Now $`L=0`$, so (4) gives the stronger operator bound $`\eta=O(\epsilon)`$. Thus the difference between the comass and (5) is $`O(\epsilon^2)`$. We may replace $`d_s d_t`$ by one in that integral with an error $`O(\epsilon^2)`$. Using the half-period symmetry and averaging in $`s`$ gives exactly

```math
 \frac1\pi\int_{s\lt t} R_b(x)\sin b\,ds\,dt
 =\frac{\epsilon^2}2\int_0^\pi
         \frac{1-\cos b\cos(Nb)}{\sin b}\,db .
```

Here and below the triangle lies in $`(0,\pi)^2`$. In the equality, one extends to $`s\lt t\lt s+\pi`$ and divides by two. Write $`N=2m+1`$. The identity

```math
 \int_0^\pi\frac{1-\cos(2j b)}{\sin b}\,db
   =4\sum_{\ell=1}^j\frac{1}{2\ell-1}
```

follows by subtracting successive integrands. Applying it to the two even frequencies in the product of cosines gives

```math
 N(f)=1-\epsilon^2\log N+O(\epsilon^2).
```

## 4. An excess of order two logarithms

Fix $`0\lt a\lt\cos r`$ and $`x_0(t)=a\cos t`$. Again take odd $`N`$, but now put $`\epsilon=(1-a)/(2N)`$ and $`u(t)=\epsilon\cos Nt`$. Since $`\sqrt{x^2+(x')^2}\le a+N\epsilon\lt1`$, the profile is admissible. For large $`N`$ it satisfies the required rim separation. The same Fourier comparison gives $`h\asymp_r\epsilon`$, with $`a`$ fixed as a function of $`r`$.

Write $`l=\log N`$ and use the test function

```math
 \gamma=e\,\exp(i\psi),\qquad
 \psi(s)=-\alpha l B_s u_s
```

for a small positive constant $`\alpha`$, independent of $`N`$. It has modulus one. By (2) the unperturbed loss from this change is at most $`2\|\gamma-e\|^2\le C\alpha^2\epsilon^2 l^2`$. For the change in the perturbation form, Taylor expansion of the sine gives a linear phase term with an error at most $`C_r\alpha^2\epsilon^3 l^3`$ by the absolute kernel integral in Section 2. In this linear term one may replace $`p_x-p_{x_0}`$ by $`L/(d_s^0 d_t^0)`$ with error $`O_r(\alpha\epsilon^2 l)`$. In fact the other terms have absolute integral $`O_r(\epsilon)`$ by (3)–(4) and the denominator expansion.

Consequently the leading gain is $`(2\alpha l/\pi)I`$ where

```math
 I=\int_{s\lt t}\frac{\cos(\phi_t-\phi_s)}{d_s^0 d_t^0}
   \frac{(B_tu_s-B_su_t)(B_su_s-B_tu_t)}{\sin(t-s)}\,ds\,dt .
```

We claim $`I\ge c_r\epsilon^2 l-O_r(\epsilon^2)`$ with $`c_r>0`$. For $`b=t-s\ge b_0`$, where $`b_0>0`$ is a sufficiently small fixed number, the absolute integral is $`O_r(\epsilon^2)`$. Even near $`\pi`$ the factor $`1/\sin b`$ is integrable over the triangle there because the available $`s`$-interval has length $`\pi-b`$. For $`b\lt b_0`$ the cosine is at least one half. The numerator product equals

```math
 B_s^2(u_s-u_t)^2+O(b\epsilon^2)
```

uniformly, since $`B`$ is Lipschitz. The error integrates to $`O_r(\epsilon^2)`$. Restrict the nonnegative main term to a fixed interval of $`s`$ away from both endpoints where $`|B_s|`$ is bounded below, with $`s+b_0\lt\pi`$. The integral of $`(u_s-u_{s+b})^2`$ over that interval is bounded below by $`c\epsilon^2\sin^2(Nb/2)`$ for all large $`N`$, by integrating the squared sine of $`Ns+Nb/2`$. Finally

```math
 \int_{1/N}^{b_0}\frac{\sin^2(Nb/2)}b\,db
 =\tfrac12\log N+O_{b_0}(1)
```

by integration by parts on the oscillatory term. This proves the claim.

Combining with (5), the coefficient of $`\epsilon^2 l^2`$ in the lower estimate is at least $`c'_r\alpha-C_r\alpha^2-o(1)`$. Choose $`\alpha`$ small and positive and then $`N`$ sufficiently large. This proves the asserted positive order and completes the sharpness argument.

OpenAI Codex developed this argument for Cinna Davis. An independent written check on 27 December 2026 covered (1) and both examples. The review is recorded with the fixed-cap proof.
