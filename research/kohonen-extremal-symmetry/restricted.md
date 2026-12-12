# Separation from every restricted basis

The [end discrepancy obstruction](README.md) excludes nearly symmetric extremizers. What if a basis is asymmetric but restricted, so its largest element is half its range? We can dispense with symmetry by controlling the imaginary part of the Fourier transform.

**Theorem.** Let $`A`$ be a set of $`K\ge100000`$ nonnegative integers whose sumset contains every integer from zero through $`N\ge0.403K^2`$. Then

```math
 \#\{x\in A:x\gt0.500001N\}\gt0.000004K .
```

In particular the maximum restricted range is strictly below $`0.403K^2`$ at each such size. By the [ordinary lower construction](https://github.com/1337isnot1337/solved-conjectures/tree/25a329bbc126b2b5b9ad210ad30cc033fa3ab6f4/research/rohrbach-finite-bases) the ordinary and restricted range coefficients are strictly separated. **Every sufficiently long ordinary extremizer is nonrestricted**, with the displayed proportion beyond the displayed cutoff. As on the [main page](README.md), the numerical size threshold above concerns only the upper obstruction.

## A finite convolution with a small deficit

Assume the conclusion fails. Put $`b=0.403`$ and $`m=\lfloor0.500001N\rfloor`$, so $`2m\ge N`$ and $`m\ge2\cdot10^9`$. Replace each $`x\in A`$ by $`\min(x,m)`$, keeping multiplicities. Let $`\mu`$ be the empirical probability measure on the resulting numbers divided by $`m`$ and translated by $`-1/2`$. It has support in $`[-1/2,1/2]`$.

Let $`\Delta`$ assign equal weight $`2/(2m+1)`$ to each $`j/m-1`$ for $`0\le j\le2m`$. It is symmetric and has mass two. Write

```math
 \mu*\mu=b\Delta+\nu-\lambda
```

with $`\nu,\lambda`$ the positive and negative parts of the excess over $`b\Delta`$. The deficit $`\lambda`$ has mass less than $`\theta=0.00002`$. Indeed each required grid point costs at most $`2/K^2`$ in $`b\Delta`$, since $`2m+1\ge N\ge bK^2`$. Count the possible shortfalls.

* Each $`0\le j\le N`$ has at least two ordered representations before clipping except possibly for $`K`$ diagonal sums, costing at most $`1/K`$ in total.
* At most $`2\cdot0.000004K^2`$ ordered pairs involve a clipped element. Each loses at most $`1/K^2`$ in the required distribution.
* The unrequired tail $`N\lt j\le2m`$ has mass at most $`2b(2m-N)/(2m+1)\le4b\cdot10^{-6}`$ in $`b\Delta`$.

The sum is less than $`\theta`$. In particular $`\xi=\nu+\lambda`$ has mass below $`1-2b+2\theta\lt0.195`$. Since $`\Delta`$ is centered, $`2|\int x\,d\mu|\le\int |x|\,d\xi\lt0.195`$ and $`|\int x\,d\mu|\lt0.098`$.

For any Lipschitz function $`p`$ we have

```math
 \left|\int p\,d\Delta-\int_{-1}^1p(x)\,dx\right|
 \le 2\,\mathop{\mathrm{Lip}}(p)/m .
```

Here and below $`\mathop{\mathrm{Lip}}(p)`$ is a Lipschitz constant. Partition the interval into $`2m+1`$ equal cells from the left. The point $`j/m-1`$ belongs to cell $`j`$ with endpoints included. Every point in that cell is within $`1/m`$ of it.

## Controlling the imaginary part

Write

```math
 u(t)+i v(t)=\int e^{itx}\,d\mu(x),\qquad
 g_t(x)=1-\cos(tx),\qquad a=4.5 .
```

For $`6\le t\le13.5`$ put $`H_t=g_a-(a/t)^2g_t`$ as in the [sign proof](README.md). We will show

```math
 v(a)^2\le u(a)^2+\int H_t\,d\xi .
```

The imaginary part of the transformed convolution identity is

```math
 2u(s)v(s)=\int\sin(sx)\,d(\nu-\lambda)(x).
```

Take its derivative at $`a`$ and subtract its value there divided by $`a`$. These measures are finite with bounded support. Defining

```math
 f(x)=x\cos(ax)-\sin(ax)/a,\qquad
 L=u(a)/a-u'(a),
```

we obtain

```math
 L v(a)=u(a)v'(a)-\tfrac12\int f\,d(\nu-\lambda).
```

Two elementary [kernel bounds](kernels.md) are used here. On $`[-1,1]`$ we have $`f^2\le0.56H_t`$. On $`[-1/2,1/2]`$ we have

```math
 A(x)=x\sin(ax)+\cos(ax)/a
 \ge \sqrt{0.029+V(x)^2},
 \qquad V(x)=0.34\cdot0.098+|x(\cos(ax)+0.34)|.
```

In particular $`|v'(a)|=|\int x\cos(ax)\,d\mu|\le\int V\,d\mu`$ by the bound on the first moment. Also $`L=\int A\,d\mu`$. Convexity of $`z\mapsto\sqrt{0.029+z^2}`$ therefore gives $`L\ge\sqrt{0.029+v'(a)^2}`$.

By Cauchy–Schwarz,

```math
 \frac12\left|\int f\,d(\nu-\lambda)\right|
 \le\frac12\sqrt{0.195\cdot0.56\int H_t\,d\xi}
 \le\sqrt{0.029\int H_t\,d\xi}.
```

Use this in the identity for $`Lv(a)`$, then apply the two-dimensional Cauchy–Schwarz inequality to get

```math
 L|v(a)|\le
 \sqrt{v'(a)^2+0.029}\,
 \sqrt{u(a)^2+\int H_t\,d\xi}.
```

Division by $`L\gt0`$ proves the asserted control.

## Returning to the sign argument

Let $`R(s)=1-2b+2b\sin(s)/s`$ and $`R_\Delta(s)=1-b\int g_s\,d\Delta`$. The mesh estimate gives $`|R_\Delta(s)-R(s)|\le2bs/m`$ for $`s\gt0`$. The real part of the convolution identity reads

```math
 u(s)^2-v(s)^2
 =R_\Delta(s)-\int g_s\,d\xi+2\int g_s\,d\lambda .
```

At $`s=a`$ the bound for $`v(a)^2`$ implies

```math
 (a/t)^2\int g_t\,d\xi
 =\int(g_a-H_t)\,d\xi
 \le R_\Delta(a)+4\theta .
```

At $`s=t`$ drop the two nonnegative terms $`v(t)^2`$ and $`2\int g_t\,d\lambda`$ on the right after solving for $`u(t)^2`$. Thus

```math
 u(t)^2\ge R(t)-(t/a)^2
 \left(R(a)+4\theta+\frac{2b}{m}(a+a^2/t)\right)
 \ge F(t)
```

for $`6\le t\le13.5`$, with the same $`F(t)=R(t)-0.019(t/a)^2`$ as in the [elementary bounds](bounds.md). Indeed the extra terms inside the parentheses are below $`0.000086`$ and $`R(a)+0.000086\lt0.019`$.

For $`s=3,9`$ we have $`\sin(s)\gt0`$. Taking absolute values of the transformed identity, now with the complex modulus, gives

```math
 u(s)^2\le |(u(s)+iv(s))^2|
 \le b\left|\int\cos(sx)\,d\Delta(x)\right|+\xi([-1,1])
 \le R(s)+2bs/m+2\theta\lt R(s)+0.00008 .
```

The [same three-frequency contradiction](README.md) applies. Indeed $`u(3)\lt1/2`$ gives $`u(6)\lt0`$ by the double angle and the support. Since $`u(t)^2\ge F(t)\gt0`$ on the whole interval, $`u(6)\lt-0.350`$ and $`u(13.5)\lt-0.266`$. Also $`u(9)\gt-0.481`$. These make the integral of $`G`$ against $`\mu`$ strictly smaller than its pointwise lower bound. This proves the theorem.
