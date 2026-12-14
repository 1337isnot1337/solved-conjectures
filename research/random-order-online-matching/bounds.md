# Certifying the three-pool bound

[Problem, construction and limit equations](README.md) · [Integer certificate](certificate.py)

Run `python3 -I -B -O research/random-order-online-matching/certificate.py`. It uses only integers and rational arithmetic. This note proves why the finite inequalities checked suffice. The endpoint computation uses one-sided bounds throughout.

## Offline deficit

Write the function inside the maximum defining $\delta$ as $J(x,y)$. Use the same grid $x_i=1-(i/N)^2$ in both variables, with $N=160$. At grid points the certificate rounds each monomial of $F,G$ **up** in units of $1/R$ with $R=10^{14}$, and bounds $\Psi$ from below, rounding down in the same units.

For this last step, if $x<1$ then $\Psi(x)=x-(1-x)\log(1/(1-x))$. Divide the log argument by two repeatedly until it lies in $[1,2]$, accounting for each removed $\log 2$. On this interval use the following upper bound with $u=(v-1)/(v+1)$.

```math
 \log v \le 2\left(\sum_{j=0}^{11}\frac{u^{2j+1}}{2j+1}
                +\frac{u^{25}}{25(1-u^2)}\right).
```

This follows by summing the positive series and bounding every denominator of the tail below by 25. At $x=1$ take $\Psi(1)=1$.

The positive polynomial terms of $J$ are convex, so bilinear interpolation of their vertex values dominates their values inside a grid rectangle. We only need to pay for interpolation errors of the two $\Psi$ terms. On a grid interval with $1-x$ between $i^2/N^2$ and $(i+1)^2/N^2$, $i\ge1$, the maximum second derivative is at most $N^2/i^2$. The chord error is bounded by this times the squared interval length divided by eight, at most $9/(8N^2)$. On the last interval adjacent to one, rescaling $1-x$ gives the error $-v\log v/N^2$ with $0\le v\le1$, at most $1/(eN^2)$. Consequently adding $9\ell/(8N^2)$ to the largest grid upper bound suffices. The result of the integer comparisons is

```math
 \delta\le\frac{25184275423}{500000000000000}.
```

## Online trajectory

Write $\Delta=1/12000$. The verifier stores upper bounds on $y,w,z$ multiplied by $R$, starting at zero. It stores $M,U$ in units of $1/(100R)$ since the stratum sizes in the code are percentages. In this explanation all formulas refer to unscaled real values.

At a step $[t,t+\Delta]$, use the following **lower** bounds, constant over that step.

* For $\exp(-dt')$ and $\exp(-e_0t')$, use powers of $1-d\Delta$ and $1-e_0\Delta$ through the right endpoint.
* For $\exp(e_0t')$, use powers of $1+e_0\Delta$ through the left endpoint.

Here $t'$ ranges over the step. Each base and each product are rounded down in units of $1/R$. The bounds follow from $1+x\le\exp(x)$, with all bases positive. They give lower bounds $M_-,U_-$ on $M,U$. Denote the last positive-exponent bound by $P_-$.

Let $Y,W,Z$ be the incoming upper bounds. First bound $w$ at the right endpoint by $W+\Delta p/U_-$. For $y$ use

```math
 Y^+=Y+\Delta\left[
 \frac{p}{M_-+cP_-}+
 \frac{G(1)-G(1-M_-(1-Y)/\ell)}{M_-}\right].
```

To see this, the second rate is a positive combination of terms of the form

```math
 \frac{1-(1-Mv)^j}{M}=v\sum_{r=0}^{j-1}(1-Mv)^r,
 \qquad v=(1-y)/\ell.
```

On the indicated domain it decreases with $M$ and decreases with $y$ (the latter follows from the quotient on the left). Thus at the **true** incoming $y$ the step bounds its increase from above, by monotonicity of the trajectory. The whole update is nondecreasing in its incoming argument because its derivative is at least $1-\Delta G'(1)/\ell>0$. Hence we may use $Y$. Initially one may stop the solution at its first $y=1$. The successive computed upper bounds below one exclude any such crossing, since the same comparison over a shorter step uses no larger increment. The code rounds the subtracted polynomial down and both rates and increments up.

Finally, writing $W^+$ for the new upper bound on $w$, use

```math
 Z^+=Z+\Delta\left[
 1-F\left(\frac{Z-bY^+-cW^+}{a}\right)
 -G\left(\frac{Z-cW^+}{\ell}\right)\right],
```

clipping polynomial inputs to $[0,1]$. At the true incoming $z$ this bounds the increase on the step because $z$ is nondecreasing and the new bounds dominate $y,w$ throughout. The entire update is nondecreasing in its incoming argument since $\Delta(d+e_0)<1$. Use $Z$ and round subtracted monomials down and the increment up. The certificate checks that the iterates stay in range. The three final upper bounds multiplied by $R$ are

```math
 (55818978712882,\ 50924419080037,\ 81680389742114).
```

Dividing the last bound in original units by the lower bound on $1-\delta$ gives the [claimed ratio](README.md#conclusion). The certificate is part of the argument for the explicit constant. Neither the [policy theorem](policy.md) nor the limit formulas depend on a numerical optimization.
