# A local improvement to Finch’s continuous candidate

OpenAI Codex and [Cinna Davis](https://itsdavis.com/) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3436)

Steven Finch asks in [*A Convex Maximization Problem: Continuous Case*, p. 1](https://arxiv.org/pdf/math/9912036#page=1) about continuous functions $`f:[1,\infty)\to\mathbb R`$ with
```math
 f(x)\ge x\quad(1\le x<2),\qquad
 f(x)\ge (y+1)(x-f(y))\quad(x\ge2,\ 1\le y\le x).
 \tag{1}
```
Call this class $`X`$ and put $`I(f)=\int_1^\infty dx/f(x)`$. The word convex describes the optimization problem. There is no requirement that $`f`$ itself be convex.

**Theorem.** Part (ii) holds. Every $`f\in X`$ satisfies $`I(f)\le4`$. Part (iii) is false. Every $`f\in X`$ with
```math
 f(x)=2(x-1)\qquad(2\le x\le3)
 \tag{2}
```
admits a continuous feasible modification $`g`$ with $`I(g)>I(f)+10^{-7}`$. In particular this improves Finch’s proposed function. Its specified values on $`[2,3)`$ force (2) by continuity, irrespective of the interpretation of its later implicit formulas.

We also prove that the recursive maximum on [p. 4](https://arxiv.org/pdf/math/9912036#page=4) does define a feasible function and gives the proposed formulas, with a one-sided derivative at a junction. Finch proves part (i) on p. 2. We do not determine the exact supremum or whether some other function attains it.

## 1. A uniform integral bound

Setting $`y=x`$ in (1) gives $`f(x)\ge x(x+1)/(x+2)`$ for $`x\ge2`$. Thus $`0\lt x/f(x)\le2`$ everywhere. For $`0\lt t<2`$ set $`R=2/t`$ and
```math
 E_t=\{x\ge1:x/f(x)>t\}.
```
Two members $`x,z`$ of $`E_t`$ cannot satisfy both $`x\ge R`$ and $`z\ge Rx`$. Indeed $`z\ge2`$, since for $`t\le1`$ this follows from $`R\ge2`$, and for $`t>1`$ the set $`E_t`$ misses $`[1,2)`$. We would have $`f(x)\lt x/t\le z/2`$ and hence
```math
 f(z)\ge(x+1)(z-f(x))>xz/2\ge z/t,
```
a contradiction. The portion of $`E_t`$ below $`R`$ has logarithmic measure at most $`\log R`$. If the rest is nonempty with infimum $`u`$, it lies in $`[u,Ru]`$ by taking members tending to $`u`$. It contributes at most another $`\log R`$. Integrating the level sets with respect to $`dx/x`$ now gives
```math
 I(f)=\int_0^2\int_{E_t}\frac{dx}{x}\,dt
 \le2\int_0^2\log(2/t)\,dt=4.
```

## 2. Three short intervals

Suppose (2) holds. We raise $`f`$ near 1 to allow a reduction just to the right of 2. Since the reduced values also appear on the right in (1), we must pay for this reduction farther out. We first locate the entire cost.

Set $`\epsilon=10^{-4}`$, write $`r_+=\max(r,0)`$, and take the two triangular functions
```math
 B(x)=\big(\epsilon-(x-1)/4\big)_+,\qquad
 D(x)=\big(1-8|x-19/8|\big)_+.
```
The second is supported on $`J=[9/4,5/2]`$. Define
```math
 \begin{aligned}
 L_y(x)&=(y+1)(x-2(y-1)),
 \\ H(x)&=\max\left\{f(x),\ \max_{y\in J}\big(L_y(x)+(y+1)\epsilon D(y)\big)\right\},
 \\ g(x)&=H(x)+B(x)-\epsilon D(x).
 \end{aligned}
 \tag{3}
```
These functions are continuous, by compactness of $`J`$ and joint continuity in the inner maximum.

**Location of the increase.** For $`2\le u\le3`$ the line $`L_u`$ is a lower bound for $`f`$ on $`x\ge u`$ by (1) and (2). Put $`u_-=11/5`$, $`u_+=51/20`$ and $`K=[4u_-,4u_+]=[44/5,51/5]`$. For $`u=u_-`$ or $`u_+`$ and $`y\in J`$,
```math
 L_u(x)-L_y(x)=2(u-y)^2+(u-y)(x-4u).
 \tag{4}
```
For $`u_-\le x\le4u_-`$ take $`u=u_-`$. For $`x\ge4u_+`$ take $`u=u_+`$. In each case the second term is nonnegative and $`|u-y|\ge1/20`$. The gap is at least $`1/200>(7/2)\epsilon`$. For $`x\lt u_-`$ the perturbed lines from $`J`$ are negative since $`2(y-1)-\epsilon D(y)\ge5/2-\epsilon>u_-`$. Therefore
```math
 H=f\ \text{off }K,\qquad
 0\le H-f\le(7/2)\epsilon\ \text{on }K.
 \tag{5}
```
The last estimate uses $`x\ge y`$ for $`x\in K`$, $`y\in J`$. Also $`f(x)\ge L_{u_-}(4u_-)=2(u_-+1)^2>20`$ throughout $`K`$.

**Feasibility.** On $`[1,2)`$ the value has only gone up. On $`[1,3]`$ we have $`g(y)\ge y+B(y)`$, since (2) gives $`f(y)-y\ge1/4`$ on $`J`$. For $`x\in J`$ and $`1\le y\le x`$, write $`s=y-1`$. Then
```math
 \begin{aligned}
 f(x)-(y+1)(x-g(y))
 &\ge(3-x)s+s^2+(2+s)B(y)
 \\ &\ge s/2+2(\epsilon-s/4)_+\ge2\epsilon.
 \end{aligned}
```
We may thus subtract $`\epsilon D(x)`$ at $`x`$ and still satisfy (1). At every $`x\ge2`$ outside $`J`$, we have $`g(x)\ge H(x)\ge f(x)`$. For $`y\notin J`$ use $`g(y)\ge f(y)`$ in (1). For $`y\in J`$ the inner maximum in (3) includes exactly $`(y+1)(x-g(y))`$. This verifies all constraints, including the diagonal.

**Gain.** The three affected intervals are disjoint. On $`J`$, we have $`0\lt g\le f\le3`$ and $`\int_J D=1/8`$. The increase in the integral there is at least $`\epsilon/72`$, by $`1/g-1/f=(f-g)/(fg)`$. Near 1 we lose at most $`\int_1^\infty B=2\epsilon^2`$, since $`g\ge f\ge1`$ there. On $`K`$, (5) and $`g\ge f>20`$ bound the loss by $`|K|(7/2)\epsilon/400=49\epsilon/4000`$. Consequently
```math
 I(g)-I(f)\ \ge\ \epsilon\left(\frac1{72}-\frac{49}{4000}-2\epsilon\right)
 >\frac{\epsilon}{1000}=10^{-7}.
```

## 3. The proposed function exists

Set $`a(x)=x`$ on $`[1,2]`$. Successively for integers $`n\ge2`$, on $`[n,n+1]`$ take
```math
 a(x)=\max_{1\le y\le n}(y+1)(x-a(y)).
 \tag{6}
```
The term at 1 gives $`2(x-1)\ge x`$. No omitted term can do better if $`a(y)\ge y`$, since for $`y\ge x-1`$,
```math
 (y+1)(x-y)=x-y(y+1-x)\le x.
```
This proves by induction that the definitions agree at the common endpoints, starting at 2. Each maximum is continuous in $`x`$. The construction gives $`a\ge x`$ and the maximum over all $`1\le y\le x`$ for $`x\ge2`$. Thus $`a\in X`$. Conversely any function starting with $`a(x)=x`$ on $`[1,2]`$ and satisfying that maximum must have $`a\ge x`$ by the term at 1, so is forced by (6).

For all $`x\ge1`$ the function $`a`$ is the supremum of the line $`x`$ and the lines $`(y+1)(x-a(y))`$ over all $`y\ge1`$, by the same omitted-term estimate. Thus it is convex and strictly increasing, with increments at least those of $`x`$. Hence $`F(y)=(y+1)a(y)`$ is strictly convex. Indeed, at an interior convex combination, use convexity of $`a`$ and then the strict positive correlation of the two increasing factors at the endpoints.

For $`x\ge2`$ the maximizing $`y=y(x)`$ is unique since the objective is $`(y+1)x-F(y)`$. It varies continuously by uniqueness and local compactness of the set of possible maximizers in (6). Comparing the maximizing lines at neighboring points shows that $`a'(x)=y(x)+1`$ for $`x>2`$ and gives the right derivative at 2. The maximum occurs where
```math
 F'_-(y)\le x\le F'_+(y),
```
using only the upper inequality at $`y=1`$. On $`[1,2)`$ we have $`F'(y)=2y+1`$. We get $`y=1`$ for $`2\le x\le3`$, so (2) holds. For $`3\lt x<5`$ we get $`y=(x-1)/2`$. At $`y=2`$ the one-sided slopes of $`F`$ are 5 and 8, giving $`a(x)=3(x-2)`$ on $`[5,8]`$. In particular $`x=8`$ uses the right derivative at $`y=2`$, or equivalently continuity. For $`x>8`$ the unique maximizing $`y`$ exceeds 2 and satisfies precisely
```math
 x=a(y)+(y+1)a'(y).
```
This proves the proposed recursive description beyond the initial intervals. The improvement in Section 2 only needs the first linear piece after 2.
