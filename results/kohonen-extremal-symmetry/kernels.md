# Two bounds for the nonsymmetric case

These bounds supply the [imaginary-part estimate](restricted.md). Write $`a=4.5`$, $`z=0.34`$, $`g_s(x)=1-\cos(sx)`$. We use the [rational Taylor enclosures and interpolation rule](bounds.md) and the same [verification script](verify.py). All decimals in these calculations are exact.

## First inequality, on the support of each summand

For $`|x|\le1/2`$ put

```math
 A(x)=x\sin(ax)+\cos(ax)/a,\qquad
 V(x)=0.098z+|x(\cos(ax)+z)|.
```

Then $`A(x)\ge\sqrt{0.029+V(x)^2}`$.

It suffices to consider $`0\le x\le1/2`$. Use the smooth functions

```math
 U_\pm(x)=0.098z\pm x(\cos(ax)+z),\qquad
 P_\pm(x)=A(x)^2-U_\pm(x)^2 .
```

The maximum of the absolute values of $`U_\pm`$ equals $`V`$. At the 51 points $`x=j/100`$, $`0\le j\le50`$, write $`c_-,c_+`$ for the two degree-60 Taylor enclosures for $`\cos(ax)`$ and $`s_-,s_+`$ for those for $`\sin(ax)`$. The rational checks are

```math
 A_-=x s_-+c_-/a\gt0,\qquad
 A_-^2-\left(0.098z+x\max(|c_-+z|,|c_++z|)\right)^2
 \gt0.0305 .
```

Thus both $`P_\pm`$ exceed $`0.0305`$ at the nodes. For interpolation, $`A'(x)=ax\cos(ax)`$. By direct differentiation the absolute values of the functions and their first and second derivatives are bounded respectively by $`1,3,15`$ for $`A`$, and $`1,4,20`$ for each $`U_\pm`$. Hence

```math
 |P_\pm''|\le2(3^2+15+4^2+20)=120 .
```

Each function $`P_\pm`$ exceeds $`0.0305-120/(8\cdot100^2)=0.029`$ throughout. Since $`A(0)\gt0`$ and $`A`$ cannot vanish, this proves the claim.

## Second inequality, on the support of the sums

For $`|x|\le1`$ and $`6\le t\le13.5`$ put

```math
 f(x)=x\cos(ax)-\sin(ax)/a,\qquad
 H_t(x)=g_a(x)-(a/t)^2g_t(x).
```

Then $`f(x)^2\le0.56H_t(x)`$.

Both sides are even. The [sinc estimate](README.md) shows that for $`0\le x\le3/4`$ we have $`g_t(x)/t^2\le g_6(x)/36`$. Indeed $`6x/2\le9/4`$. For larger $`x`$ use $`g_t(x)\le2`$ and $`t\ge6`$. Consequently $`H_t(x)\ge h(x)`$ on each of the following two intervals, taking the indicated formula on each closed interval separately.

```math
 \begin{aligned}
 h(x)&=g_a(x)-(a/6)^2g_6(x) &&(0\le x\le3/4),
 \\ h(x)&=g_a(x)-2(a/6)^2 &&(3/4\le x\le1).
 \end{aligned}
```

At the shared endpoint either lower bound is valid. First suppose $`0\le x\le1/4`$. By the alternating cosine series through degrees four and six, respectively,

```math
 h(x)\ge x^4\left(\frac{a^2(36-a^2)}{24}
             -\frac{a^2\,6^4x^2}{720}\right)\ge10x^4 .
```

The terms decrease in the relevant tails since $`6x\le1.5`$. As $`f(0)=0`$ and $`f'(x)=-ax\sin(ax)`$, we have $`|f(x)|\le a^2x^3/3`$, so $`f(x)^2\le3x^4`$, which suffices.

For $`x=j/100`$ in the ranges $`25\le j\le75`$ and $`75\le j\le100`$, respectively, use the two formulas for $`h`$. With the same Taylor notation let

```math
 W=\max(|xc_- -s_+/a|,|xc_+ -s_-/a|).
```

In each range the rational checks give

```math
 0.56\left(1-c_+-(a/6)^2 B\right)-W^2\gt0.014 ,
```

where $`B`$ is one minus the lower Taylor enclosure for $`\cos(6x)`$ in the first range, and two in the second. This bounds $`0.56h-f^2`$ from below at the nodes. On either piece $`|h''|\le2a^2`$, $`|f|\le1+1/a`$, $`|f'|\le a`$ and $`|f''|\le a+a^2`$, so

```math
 |(0.56h-f^2)''|
 \le 0.56\cdot 2a^2+2\big(a^2+(1+1/a)(a+a^2)\big)
 \lt130 .
```

The lower bound between nodes is $`0.014-130/(8\cdot100^2)\gt0`$. Together with the small-argument estimate this proves the second inequality.
