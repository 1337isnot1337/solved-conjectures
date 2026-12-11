# The Gaussian lower bound

This is the input from [Teng Zhang, *A solution to Chollet's permanent conjecture*, v1, Lemmas 1.4 and 3.1 and Appendix A](https://arxiv.org/pdf/2612.07595v1). We give the reasoning here to make clear which balance equation is required. The remaining scalar comparison in the [packet proof](scalar.md) is different.

Let $A$ be a Gram matrix of unit vectors $w_a$, each interacting with at least one other vector. Let $x=x(r)>0$ solve $r=x^2/(1+x)$ and set $u(r)=x/(1+r)$. This is increasing, since $u=1-1/(1+x+x^2)$. We need

```math
r_a u(r_a)=\sum_{b\ne a} |A_{ab}|^2 u(r_b).
```

Start every $r_a$ at the smallest off-diagonal row sum of $(|A_{ab}|^2)$, which is positive. Recompute the right sides and solve for the left parameters, then repeat. The iterates increase weakly and are bounded above by the largest such row sum, by monotonicity. Their limits solve the equations.

Let $z$ have independent standard circular complex Gaussian coordinates. For $x>0$ define

```math
F_x(t)=\frac{1}{1+x}
\begin{cases}
\exp(xt/(1+x)), &0\le t\le 1/x,
\\ xt\exp(1/(1+x)),&t\ge1/x.
\end{cases}
```

Direct integration gives $\int_0^\infty F_x(t)e^{-t}dt=1$. The ratio $F_x(t)/t$ is nonincreasing and $\log F_x(|z_1|^2)$ is subharmonic. For the latter, the slope of $\log F_x(t)$ as a function of $\log t$ increases up to the join and jumps up to one there. The logarithm is bounded near zero.

Put $x_a=x(r_a)$ and $u_a=u(r_a)$. Then

```math
\mathop{\mathrm{per}} A=\mathbb E\prod_a |w_a^*z|^2
\ge \mathbb E\prod_a F_{x_a}(|w_a^*z|^2).
```

The equality is the complex Gaussian moment identity, also obtained by integrating the monomials of the Fischer inner product. For one replacement, use unitary invariance to put the chosen linear form in the first coordinate. Fix the others. The remaining product is a nonnegative subharmonic function of this coordinate, as its logarithm is subharmonic or it vanishes identically. Its circular average is nondecreasing in the radius. Since $t-F_x(t)$ changes from negative to positive and has mean zero for the exponential probability density, its integral against this circular average is nonnegative. Repeat one replacement at a time.

Change the Gaussian covariance to $I+T$ with $`T=\sum_a u_a w_aw_a^*`$. The balance gives $`w_a^*Tw_a=x_a`$. Under this law $`|w_a^*z|^2`$ has distribution $(1+x_a)Y$ for a mean-one exponential $Y$. Jensen's inequality applied after the change of density gives

```math
\log\mathop{\mathrm{per}} A
\ge \sum_a\Phi(x_a) -\mathop{\mathrm{tr}} T + \log\det(I+T),
\qquad
\Phi(x)=\mathbb E\log F_x((1+x)Y).
```

Indeed, the mean log density ratio of the new law to the old is $\mathop{\mathrm{tr}}T-\log\det(I+T)$. Integrating the derivative of $\log\det(I+sT)$ from zero to one, and using $`w_a^*(I+sT)^{-1}w_a\ge1/(1+sx_a)`$ by Cauchy–Schwarz, gives

```math
\log\det(I+T)\ge\sum_a \frac{u_a}{x_a}\log(1+x_a).
```

Finally set $D(x)=x-\log(1+x)$ and $z_0=1/(x(1+x))$. The two branches in $F_x$ give

```math
D(x)-\Phi(x)
=\int_{z_0}^\infty\big[x(t-z_0)-\log(t/z_0)\big]e^{-t}\,dt .
```

The right side tends to zero at $x=0$ and has derivative $e^{-z_0}(1-xz_0'+z_0'/z_0)=e^{-z_0}x^2/(1+x)^2$. As $u_a/x_a=1/(1+r_a)$, substitution gives exactly $\log\mathop{\mathrm{per}} A\ge\frac12\sum_a g(r_a)$ with the function in the [proof](README.md).
