# How many nearby roots force a small central value?

OpenAI Codex and Cinna Davis

**Yes, the combined count suffices if it holds at every scale.** In Lemma 2 Erdős required more than $`(1+c_1)t/\pi`$ roots on **each** side of a point. Just after (24) he asked whether the same conclusion follows from more than $`(1+c_1)2t/\pi`$ roots in the whole interval. If scales are dropped near an endpoint, a Chebyshev polynomial gives a counterexample even when the remaining test interval has positive length.

## Statement

Fix $`t_1>0`$, $`d=1+c_1>1`$ and $`0\lt\eta\lt 1`$. Choose any real $`R=t_2`$ satisfying

```math
R>\frac{d t_1+(\pi/2)\log(1/\eta)}{d-1}.
```

Let $`n\ge 1`$ be an integer, $`P`$ a nonzero polynomial of degree at most $`n`$ with real or complex coefficients, and $`x_0=\cos\theta_0`$ with $`0\lt\theta_0\lt\pi`$. Write $`M=\max_{-1\le x\le 1}|P(x)|`$. Denote by $`N_n(-t/n,t/n)`$ the number of real roots of $`P`$, counted with multiplicity, in the closed interval between the two numbers

```math
\cos(\theta_0-t/n),\qquad \cos(\theta_0+t/n).
```

If

```math
N_n(-t/n,t/n)>\frac{2dt}{\pi}
\qquad\text{for every real } t_1\lt t\lt R,
```

then $`|P(x_0)|\lt\eta M`$. The choice $`\eta=1/2`$ gives (13). No lower bound on $`n`$ beyond $`n\ge 1`$ is needed.

**Which scales count?** The statement uses the cosine endpoints literally, in either order, throughout the range. One may instead require the entire angular window to fit by assuming $`R\le n\min(\theta_0,\pi-\theta_0)`$. One may also intersect each angular window with $`[0,\pi]`$ before taking its cosine image, keeping the same lower bound $`2dt/\pi`$. All three conventions test every scale. Omitting tests is a different hypothesis, treated below.

## Proof

The function $`F(z)=P(\cos(\theta_0+z/n))/M`$ is entire and satisfies

```math
|F(z)|\le e^{|\mathop{\mathrm{Im}} z|}.
```

Indeed, $`w^nP((w+w^{-1})/2)/M`$ extends to a polynomial in $`w`$ with modulus at most one on the unit circle. Apply the maximum principle at $`w=\exp(\pm i(\theta_0+z/n))`$, choosing the sign so that $`|w|=\exp(-|\mathop{\mathrm{Im}} z|/n)`$.

Every counted root has a preimage in $`[-t,t]`$ under $`s\mapsto\cos(\theta_0+s/n)`$, by continuity. This remains true if the cosine turns around within the window, or if the angular window was clipped. Distinct roots have distinct preimages, and composition preserves or increases multiplicity. Thus the number $`C(t)`$ of zeros of $`F`$ in $`|z|\le t`$, with multiplicity, is at least the required count at each scale.

Suppose $`F(0)\ne 0`$. For $`t_1\lt r\lt R`$ with no zero on $`|z|=r`$, Jensen's formula gives

```math
\begin{aligned}
\log|F(0)|
&=\frac{1}{2\pi}\int_0^{2\pi}\log|F(re^{iu})|\,du
  -\int_0^r C(t)\,\frac{dt}{t}
\\ &\le \frac{2r}{\pi}-\frac{2d}{\pi}(r-t_1).
\end{aligned}
```

For the identity, divide out all zeros $`a`$ in the disk, repeated according to multiplicity, and apply the mean value property to the logarithm of the modulus of the zero-free quotient. Each factor $`z-a`$ has mean log modulus $`\log r`$ on the circle, since $`\log|1-(a/r)e^{-iu}|`$ has mean zero. The contribution $`\log(r/|a|)`$ is $`\int_{|a|}^r dt/t`$. The inequality uses the mean $`2/\pi`$ of $`|\sin u|`$.

Letting $`r`$ increase to $`R`$ gives

```math
\frac{|P(x_0)|}{M}\le
\exp\!\left(\frac{2}{\pi}\bigl(d t_1-(d-1)R\bigr)\right)\lt\eta.
```

The conclusion also holds if $`F(0)=0`$. Counting only distinct roots or only roots strictly inside the interval makes the hypothesis stronger. If $`t_1=0`$, the count on arbitrarily small windows forces a root at the center.

## What fails if some scales are skipped?

The remark on page 140 concerns (12) and prints only $`0\le\theta_0+t/n\le\pi`$. The question on page 142 asks for every $`t_1\lt t\lt t_2`$. Suppose one tests the combined count only when the printed positive endpoint lies in range, or only when both endpoints do. Neither rule gives a bound uniform in the center.

In both cases take

```math
P=T_n,\qquad T_n(\cos\theta)=\cos(n\theta),\qquad
\theta_0=\pi-\frac{3\pi}{10n},\qquad
t_1=\frac{\pi}{4},\qquad d=\frac65 .
```

For every $`R>t_1`$ the surviving radii form an interval of positive length, with $`t\le 3\pi/10`$. Each window contains the root at angle $`\pi-\pi/(2n)`$, whose scaled distance is $`\pi/5\lt t_1`$. The required threshold is at most $`18/25\lt 1`$. But

```math
\frac{|T_n(x_0)|}{\|T_n\|_{[-1,1]}}
=\cos(3\pi/10)>\frac12 .
```

This works for every $`n`$, and rescaling to a monic polynomial changes nothing. For a fixed interior center all scales eventually fit, with a sufficient degree $`n\ge R/\min(\theta_0,\pi-\theta_0)`$ that depends on that center.

## Source and method

P. Erdős, *On the boundedness and unboundedness of polynomials*, Journal d’Analyse Mathématique **19** (1967), 135–148. <https://doi.org/10.1007/BF02788712>

The notation and Lemma 2 start on p. 139, <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=5>. For (12), (13) and the endpoint remark see p. 140, <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=6>. The question follows (24) on p. 142, <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=8>.

For a related application of Jensen’s formula to an integrated zero count, see N. Levinson, *Gap and Density Theorems* (1940), Chapter I, Theorem III, p. 7, <https://doi.org/10.1090/coll/026>. See also T. Tao, *Local Bernstein theory, and lower bounds for Lebesgue constants*, Theorem 1.4(iv), <https://arxiv.org/pdf/2603.21453#page=3>. Here the exact angular mean and the term $`\log|F(0)|`$ give a uniform bound at the specified center.
