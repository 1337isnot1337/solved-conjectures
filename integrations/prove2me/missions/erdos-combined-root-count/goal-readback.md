# A root count that forces a value below half the interval norm

For every pair of positive real numbers $`t_1,c_1`$, there exists a real $`t_2>t_1`$ for which there exists an integer $`n_0\ge0`$ with the following property.

For every integer $`n>n_0`$, every polynomial $`P\in\mathbb C[X]`$ of degree exactly $`n`$ and every real angle $`0<\theta<\pi`$, put

```math
a_t=\cos(\theta-t/n),\qquad b_t=\cos(\theta+t/n),
\qquad I_t=[\min\{a_t,b_t\},\max\{a_t,b_t\}].
```

Let $`N(t)`$ be the number of real roots of $`P`$ in $`I_t`$, counted with multiplicity. More precisely, sum the multiplicities of the distinct complex roots $`z`$ with $`\mathop{\mathrm{Im}}z=0`$ and $`\mathop{\mathrm{Re}}z\in I_t`$. The count is zero if there are none. Both endpoints are included in either order. When they coincide, a root at the common value contributes its multiplicity once.

Suppose that

```math
N(t)>\frac{2(1+c_1)t}{\pi}
\qquad\text{for every real }t\text{ with }t_1\lt t\lt t_2.
```

Then

```math
|P(\cos\theta)|<\frac{1}{2}\,\|P\|_{[-1,1]},
\qquad
\|P\|_{[-1,1]}=\sup_{x\in[-1,1]}|P(x)|,
```

where $`x`$ is real and the absolute values are complex moduli.

The same $`t_2`$ and $`n_0`$ work for all such $`n,P,\theta`$. In particular, $`n\ge1`$, so zero and constant polynomials are excluded. The count hypothesis imposes no test at $`t_1`$ or $`t_2`$, and requires no separate count on either side of $`\cos\theta`$.
