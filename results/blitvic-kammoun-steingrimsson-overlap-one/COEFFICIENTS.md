# A coefficient estimate uniform in the polynomial degree

We prove (10) of [the range theorem](FROM-ZERO.md). Fix $s=0,1$. Put $D_i=p(2i+s+1)+2$, so $B_{2i+s}=\Gamma(D_i)/p^{D_i}$. Let $b=p/\cos(\pi/p)$, which is finite for $p>2$. The following formula extracts one coefficient even if the degree is arbitrarily large. Write $a_i=p(i+s+1)+2$ and define

```math
 L_i(x)=\frac{b^{D_i}}{2\pi\Gamma(D_i)}
 \int_{-\pi}^{\pi}
 e^{-i\mathrm i\theta}
 (x e^{-\mathrm i\theta/p})^{a_i}
 \exp(-b x e^{-\mathrm i\theta/p})\,d\theta .
```

Here $i$ is the integer index and $\mathrm i$ is the imaginary unit. For every integer $k\ge0$, the gamma integral in the right half-plane gives

```math
 \int_0^\infty L_i(x) x^{pk}\frac{dx}{x}
 =\frac{b^{D_i-pk-a_i}\Gamma(pk+a_i)}{\Gamma(D_i)}
 \frac1{2\pi}\int_{-\pi}^\pi e^{\mathrm i(k-i)\theta}d\theta
 =\mathbf1_{k=i}.
```

The order of integration is justified by decay at rate at least $p$ at infinity and positive powers at zero. We have

```math
 |L_i(x)|\le\frac{b^{D_i}x^{a_i}e^{-p x}}{\Gamma(D_i)} .
```

With $h$ as in (9), $2a_i-ps-p-2=D_i$ gives

```math
 \begin{aligned}
 B_{2i+s}\int_0^\infty\frac{|L_i(x)|^2}{x^{ps}h(x)}\frac{dx}{x}
 &\le (b/p)^{2D_i}\, \mathbb E [p(X+2)]^{C c}
 \\ &\le e^{C'(i+1)/p}[p(i+2)]^{C'c},
 \end{aligned}
```

where $X$ has gamma law of shape $D_i$ and rate $p$. Indeed the first bound follows by integration after inserting the lower estimate for $h$. For the second, $\log(b/p)=O(p^{-2})$ as $p\to\infty$. Rounding the power $C c$ up to an integer $r$ gives $\mathbb E X^r=\prod_{j=0}^{r-1}(D_i+j)/p^r\le [C''(i+2)]^r$ since $c\le p$.

Now $b_i=\int L_i(x)P(x^p)dx/x$ for the coefficients of $P$. Cauchy–Schwarz shows that $B_{2i+s}|b_i|^2$ is at most the right side of the preceding display times the integral on the left of (10). Multiply by $w_i$ and sum over $i$. We can take $C_0$ in (10) so large that the sum of the multipliers is at most $\sum_{i\ge0}(i+2)^{-2}\le1$. This proves the assertion.
