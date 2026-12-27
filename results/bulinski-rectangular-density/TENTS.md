# How a failed cut forces extra bottom-row points

OpenAI Codex and Cinna Davis

We consider the two-row inequality in [Bulinski, Question 7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=29). Use $`[m]=\{0,\ldots,m-1\}`$ and the prefix density

```math
 \sigma(S)=\min_{1\le m\le n,\ j=1,2}
 \frac{|S\cap([m]\times[j])|}{mj}.
```

Let $`A,B\subseteq[n]\times[2]`$ with $`(0,0)\in B`$ and take any positive integer $`r`$. Write $`C=A+rB`$, $`\alpha=\sigma(A)`$ and $`\beta=\sigma(2rB)`$. Let $`L`$ be the unique positive solution of

```math
 L=4+4/\sqrt L .
```

**Theorem.** If $`\beta\le L\alpha`$, then

```math
 \sigma(C)\ \ge\ \sqrt{\alpha\beta}.
 \tag{1}
```

This raises the [earlier sufficient ratio](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md) from $`4`$ to $`L\gt 5.67`$. It allows arbitrary starting sets and makes no assumptions about the separate row minima of $`2rB`$. The case $`\beta\gt L\alpha`$ remains open here.

The proof uses the new [endpoint count inequality](ENDPOINT-COUNTS.md) after deleting the starts themselves. The deletion removes only final sums already in the intermediate row. We keep track of how early the starts and intermediate points must occur if an ordinary cut is to fail.

## 1. Finding a lower set

We may assume $`0\lt\alpha\lt\beta`$, since $`C`$ contains $`A`$. Put

```math
 \eta=\sqrt{\alpha\beta},\qquad \tau=\sqrt{\alpha/\beta},\qquad
 w=\beta/\alpha.
```

Use $`D=rB`$, so $`C=A+D`$ and $`2D=2rB`$. All additions are in the nonnegative quadrant. For a set $`S`$, write $`S_i`$ for its columns in row $`i`$.

Here is the cut we use. Let $`Q`$ be a test rectangle of volume $`V`$, and $`P=A\cap Q`$. If every lower set $`T\subseteq Q`$ satisfies

```math
 w|A\cap T|+|C\cap T|\ge\beta |T|,
 \tag{2}
```

then $`|C\cap Q|\ge\eta V`$. Indeed, take any $`X\subseteq P`$ and let $`T`$ be the complement in $`Q`$ of its upper closure. The translates of $`2D`$ from $`X`$ cover at least $`\beta |Q\setminus T|`$ points in $`Q\setminus T`$. To see this, partition the upper closure into vertical strips starting at its minimal points and ending just before the next minimal point to the right, or at the edge of $`Q`$. Each strip is a rectangle anchored at a point of $`X`$. Thus

```math
 w|P\setminus X|+|(X+2D)\cap(Q\setminus C)|
 \ge\beta V-|C\cap Q|.
```

The two-step case of [the path-cut estimate](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md#1-an-inequality-for-the-points-added) gives
$`\sqrt{w}(|C\cap Q|-|P|)\ge\beta V-|C\cap Q|`$.
Indeed all paths to $`Q\setminus C`$ have their middle vertex in $`(C\cap Q)\setminus P`$. The minimum separator for weights $`w,\sqrt{w},1`$ can be taken in the two end layers by [Petridis, Lemma 3.3](https://arxiv.org/pdf/1101.2532v3#page=6). Using $`|P|\ge\alpha V`$ gives the claim.

For one row (2) holds by the definition of $`\alpha`$. Suppose (1) fails, and take a two-row rectangle of least failing width. Then (2) fails at some lower set with bottom and top widths $`m,sm`$ respectively, where $`m`$ is a positive integer and $`0\lt s\lt1`$. Equal widths and a single row already satisfy (2).

## 2. Two triangular lower bounds

For $`0\le u\le1`$ let $`F(u),J(u)`$ count the starts in columns strictly below $`um`$ on the bottom and top respectively, divided by $`\alpha m`$. Let $`X(u),Y(u)`$ count the corresponding points of $`C`$, divided by $`\eta m`$. Define

```math
 F(1)=1+h,\qquad X(1)=c=1+b,\qquad Y(s)=v,\qquad
 d=s-J(s)-h .
```

Here $`h,b,v\ge0`$. Failure of (2) says

```math
 d\gt\tau(c+v).
 \tag{3}
```

Since $`F(s)+J(s)\ge 2s`$, we have $`1+h\ge s+h+d`$. Also $`d\le s`$. Thus

```math
 d\le\min(s,1-s)\le1/2,\qquad
 \tau\lt1/2.
 \tag{4}
```

Put $`T_a(u)=(a-|u-s|)_+`$ for $`0\le a\le d`$, and $`e=(d-v)_+`$. We claim

```math
 F(u)\ge u+T_d(u),\qquad X(u)\ge u+T_e(u).
 \tag{5}
```

Both functions are at least $`u`$ by the one-row bounds. For $`u\le s`$, we have $`F(u)\ge2u-J(s)`$ and $`X(u)\ge2u-v`$, using minimality of the failing width for the latter. These inequalities also hold between the grid points, since the point counts there are the counts at the next grid point. For $`u\ge s`$ retain the bounds at $`s`$ by monotonicity. This proves (5).

## 3. Charging only the new endpoints

Put $`U=A_0\cap[m]`$, $`W=D_0`$ and let $`M=|C_0\cap[m]|=c\eta m`$. The forbidden set in [the distribution inequality (2)](ENDPOINT-COUNTS.md) at orders one and two will be

```math
 U\cup ((U+W)\setminus[m]).
```

There are $`M-|U|`$ remaining middle points. From each $`a\in U`$ we can still count every point of $`(a+2W)\cap[m]`$ outside $`C_0`$. Indeed a forbidden middle point either cannot return to the prefix or gives a final point in $`C_0`$. The distribution integral at exponent one is the sum of the individual counts, so

```math
 M(M-|U|)\ge
 2\sum_{a\in U}|((a+2W)\cap[m])\setminus C_0|.
 \tag{6}
```

At $`u=a/m`$ the corresponding count is at least

```math
 \beta m(1-u)-\eta m(c-X(u))\ \ge\ \beta m\,H(u),\qquad
 H(u)=(1-\tau)(1-u)-\tau b+\tau T_e(u).
```

The function $`H`$ is nonincreasing by (4). Let $`\mu`$ give mass $`1/(\alpha m)`$ to each $`a/m`$ for $`a\in U`$. Its total mass is $`1+h`$. By (5), $`\mu([0,u))`$ dominates the prefix integrals of $`1+T_d'`$ on the unit interval. Integration by parts therefore gives

```math
 \int H\,d\mu\ge h H(1)+\int_0^1 H(u)(1+T_d'(u))\,du.
```

The extra term matters because $`H(1)=-\tau b`$ can be negative. The two triangles are symmetric about $`s`$ and supported on $`[0,1]`$, so $`\int T_e T_d'=0`$. Also $`\int T_a=a^2`$ and $`\int(1-u)T_d'=d^2`$. Divide (6) by $`\alpha\beta m^2`$ to obtain

```math
 c(c-\tau(1+h))\ge
 (1-\tau)(1+2d^2)-2\tau b(1+h)+2\tau e^2.
```

Equivalently,

```math
 b^2+(2+\tau)b\ge
 2(1-\tau)d^2+2\tau e^2+\tau h(1-b).
 \tag{7}
```

## 4. The ratio

Our hypothesis gives $`4\tau^2(1+\tau)\ge1`$, hence $`\tau\gt 2/5`$. By (3) and (4), $`b\lt1/4`$ and $`v\lt1/4\lt d`$, so $`e=d-v`$. Substitute $`b\lt d/\tau-1-v`$ into (7) and drop the nonnegative last term. This yields

```math
 0\lt
 (d/\tau-1-v)(d/\tau+1+\tau-v)
 -2(1-\tau)d^2-2\tau(d-v)^2 .
```

For $`0\le v\le d/\tau-1`$ the derivative of this expression in $`v`$ is $`-2(d/\tau-v)-\tau+4\tau(d-v)\le-2+\tau\lt0`$. Thus it is at most its value at zero. This gives

```math
 0\lt (\tau^{-2}-2)d^2+d-1-\tau
 \le \frac1{4\tau^2}-1-\tau \le0 ,
```

where the middle inequality uses $`d\le1/2`$. The contradiction proves (1).

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411) · [A separate result for clustered starts at all orders](TWO-ROWS.md)
