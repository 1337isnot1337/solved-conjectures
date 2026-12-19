# The geometric mean from density five eighths

**Theorem.** In the finite and infinite versions of [Bulinski’s rectangular density questions](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=28), the proposed geometric mean holds whenever the starting rectangular density is at least $`5/8`$. Use $`0\in B`$ in the finite version. In the infinite case any nonempty $`B`$ suffices.

The [path-cut argument](LAYERS.md) proves a simpler cutoff of $`17/25`$. We lower it here by estimating the deficit on a tableau in terms of the **area of the whole test box**. This allows an additive loss. The sharp comparison of the two densities alone controls the deficit relative to the tableau’s own area.

## 1. An estimate on a fixed box

Write $`Q=[0,1)^2`$ and use Lebesgue measure. Let $`0\le a\le1`$ be a measurable function with average at least $`\alpha\ge5/8`$ on each anchored rectangle in $`Q`$. If $`D`$ is a finite union of anchored rectangles with area $`d`$ then

```math
 \frac1\alpha\int_D a\ \ge\ c d-e,\qquad
 c=\frac{16}{25},\qquad e=\frac{132}{25000}.             \qquad (1)
```

This also holds for a finite grid normalized to a unit square. Use a function constant on each cell. The integral over a rectangle and its area both interpolate bilinearly between rectangles with corners at grid vertices.

Scale $`a`$ by $`5/(8\alpha)`$, so it suffices to prove (1) at $`\alpha=5/8`$. Write $`X(y)`$ for the width of row $`y`$ in $`D`$. Take the following widths $`x_i=b_i/1000`$ for $`1\le i\le15`$, with $`x_i=0`$ for $`i\le0`$.

```math
 (b_i)=(15,27,41,73,109,153,218,298,388,504,628,763,879,1000,1000).
```

For $`0\le j\le13`$ one has

```math
 3\sum_{i=1}^{j+2} b_i-8\sum_{i=j-2}^{j} b_i\le132,        \qquad (2)
```

where again nonpositive indices contribute zero. In order the left sides are
$`126,129,132,131,126,124,122,126,126,130,131,128,128,128`$.

For each row put $`j=\max\{i:0\le i\le13,\ x_i\le X(y)\}`$. Include that row in the test rectangles of widths $`x_1,\ldots,x_{j+2}`$. These are anchored rectangles since $`j`$ is nonincreasing in $`y`$. Give each test weight $`1/5`$ and denote by $`p`$ the resulting function counting coverage with these weights. The hypothesis gives

```math
 \int_Q p(1-a)\le\frac38\int_Q p.
```

On $`D`$ one has $`a\ge \min(1,p)-p(1-a)`$. In a row of width $`X=X(y)`$, the integral of $`\min(1,p)`$ over $`[0,X)`$ is

```math
 \frac15\sum_{i=j-2}^{j+2}\min(x_i,X)
 =\frac15\left(2X+\sum_{i=j-2}^{j}x_i\right).
```

Indeed, the five widest participating rectangles give the capped coverage, padding with zero widths as needed. Subtracting $`\tfrac38`$ of the integral of $`p`$ over the *whole* row costs $`\tfrac3{40}\sum_{i=1}^{j+2}x_i`$. By (2) the difference is at least $`2X/5-132/40000`$. Integrate over $`y`$ and divide by $`5/8`$ to obtain (1).

## 2. Applying the estimate to cuts

Use the [notation of the path proof](LAYERS.md). We may assume

```math
 \frac58\le\alpha\lt\beta\le1,\qquad
 q=\frac rk,\qquad \delta\lt\eta=\alpha^{1-q}\beta^q .
```

We will derive a contradiction. Put $`w=\beta/\alpha`$ and $`W=\beta/\eta=w^{1-q}`$. Thus $`1\lt W\le w\le8/5`$.

For $`W\le8/7`$ use Section 3 of the path proof. The inverse comparison function satisfies $`H^{-1}(v)\ge 8v/15`$ on $`[5/8,1]`$ by convexity and $`H(1/3)=1-2/(3\sqrt3)\lt5/8`$. Hence

```math
 \frac{H^{-1}(\alpha)}{\alpha}+\frac{H^{-1}(\eta)}{\beta}
 \ \ge\ \frac8{15}\left(1+\frac1W\right)\ \ge\ 1.
```

For the rest assume $`8/7\le W\le8/5`$. Set

```math
 X=W/c-1,\qquad x=w^q X,\qquad
 G(v)=\frac{v-v^q}{v^q-1},\quad G(1)=\frac{1-q}{q}.
```

Here $`0\lt x\lt w`$ since $`c=16/25\gt W/(W+1)`$ throughout this interval. We use $`x`$ as the cut parameter in (1) of the path proof. For clarity we give the modified cut bound.

In a finite minimizing box normalize all counts by the volume. Write $`\mu_A`$ and $`\mu_S`$ for normalized counts of $`A`$ and $`S=A+rB`$. For each cut, let $`U`$ be its upper set and $`D`$ the complementary tableau of normalized area $`d`$, as in [Section 2](LAYERS.md#2-endpoint-cuts-in-a-rectangle). The normalized cut costs at least

```math
 x\mu_A(D)+\beta(1-d)-\mu_S(U).                         \qquad (3)
```

We have $`\mu_A(D)\ge\alpha(cd-e)`$. To bound $`\mu_S(U)`$ from above, increase the indicator of $`S`$ off $`S`$ to the constant $`(\eta-\delta)/(1-\delta)`$. The resulting function has average $`\eta`$ on the box and at least $`\eta`$ on each anchored rectangle. Estimate (1) gives mass at least $`\eta(cd-e)`$ on $`D`$, hence $`\mu_S(U)\le\eta(1-cd+e)`$.

The same two estimates hold with uniform $`o(1)`$ errors on growing boxes realizing the lower limit $`\delta`$. For any fixed $`\epsilon\gt0`$, fill the strips where either coordinate is below a fixed threshold so the averages on all anchored subrectangles are at least $`\alpha-\epsilon`$ for $`A`$ and $`\delta-\epsilon`$ for $`S`$. The strips cost $`o(1)`$ in normalized total mass. Mix these two functions with the constant one in proportions $`\epsilon/(1-\alpha+\epsilon)`$ and $`(\eta-\delta+\epsilon)/(1-\delta+\epsilon)`$ respectively. The lower bounds on averages become $`\alpha`$ and $`\eta`$. The increase for $`A`$ is $`O_\alpha(\epsilon)+o(1)`$ and the new total average for $`S`$ is $`\eta+O_\delta(\epsilon)+o(1)`$. Apply (1), then send $`\epsilon`$ to zero. Formula (3) also holds up to $`o(1)`$ by the same strip and translation estimates as in the path proof, including when the increments were translated to contain zero.

Since $`c(x\alpha+\eta)=\beta`$, the terms in $`d`$ cancel in (3). Using the path inequality with $`G(x)=1/f(x)`$ now gives

```math
 (\delta-\alpha)G(x)
 \ \ge\ \beta-\eta-e(x\alpha+\eta).
```

But $`(\eta-\alpha)G(w)=\beta-\eta`$. Since $`\delta\lt\eta`$, we would have

```math
 (\eta-\alpha)(G(w)-G(x))\lt e(x\alpha+\eta).             \qquad (4)
```

## 3. The scalar comparison

The function $`G`$ is concave on $`(0,\infty)`$. Indeed

```math
 \frac1{1+G(v)}=q\int_0^1 (1-u+uv)^{q-1}\,du.
```

For $`L=1-u+uv`$ and $`a=1-q`$ put $`I(v)=\int_0^1L^{-a}\,du`$. Cauchy–Schwarz gives

```math
 (I')^2
 = a^2\left(\int_0^1 u L^{-a-1}\,du\right)^2
 \le a^2 I\int_0^1 u^2 L^{-a-2}\,du
 =\frac{a}{a+1}I I''\le\frac12 I I''.
```

Thus $`(1/I)''\le0`$, proving concavity. Differentiating at $`w`$ gives

```math
 (w^q-1)G'(w)
 =1-\frac{q(w-1)}{W(w^q-1)}
 \ \ge\ 1-\left(\frac{1+w}{2w}\right)^{1-q}
 \ \ge\ \frac{(1-q)(w-1)}{2w}
 \ \ge\ \frac{W-1}{2w}.
```

The first inequality uses Jensen’s inequality for the average of $`v^{q-1}`$ on $`[1,w]`$. The next two use the tangent at one to $`v^{1-q}`$. We obtain

```math
 \frac{(\eta-\alpha)(G(w)-G(x))}{x\alpha+\eta}
 \ \ge\ \frac{w-x}{x+w^q}\frac{W-1}{2w}
 \ \ge\ \frac5{16}\left(c\left(1+\frac1W\right)-1\right)(W-1).
```

The right side is concave in $`W`$ and takes values $`1/112`$ and $`3/400`$ at $`8/7`$ and $`8/5`$ respectively. Both exceed $`132/25000`$. This contradicts (4), proving the theorem.

[Sources and checks](REVIEW.md) · [Exact tests](check_layers.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
