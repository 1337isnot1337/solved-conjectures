# The first positive Turán density is a non-jump for 4-graphs

[Issue 1383](https://github.com/1337isnot1337/solved-conjectures/issues/1383) · [Source comparison and audit](FOUR-AUDIT.md) · [Exact checks](four_check.py)

**Theorem.** For each $`\gamma>4^{-4}`$ there is an $`\varepsilon>0`$ such that for all sufficiently large $`N`$ some simple 4-graph on $`N`$ vertices has at least $`(1+\varepsilon)(N/4)^4`$ edges, yet every nonempty set of $`m`$ vertices spans fewer than $`\gamma m^4`$ edges. In particular $`3/32`$ is a non-jump for 4-graphs.

This answers the fixed $`r=4`$ case of [Erdős's conjecture, pp. 79–80](https://users.renyi.hu/~p_erdos/1974-10.pdf#page=6) in the negative. [Gu](https://zenodo.org/records/22667633) settled all $`r\ge5`$. The argument below builds on his cyclic construction and the method of cutting a cycle. It leaves $`r=3`$ open.

For an $`r`$-graph $`G`$ let $`P_G`$ be the sum of the products of the vertex weights over the edges, and let $`L(G)`$ be its maximum at nonnegative weights of total $`r`$. Thus a single edge has maximum one. We construct explicit 4-graphs with $`L(G)>1`$ tending to one. The proof is elementary. The supplementary computations are optional.

## The construction

Use distinct vertices of weights $`u,v,c,x,y`$ and two lists $`a_i,b_i`$ of length $`n`$. We name vertices by the same letters as their weights. Put

```math
A=\sum_i a_i,\qquad B=\sum_i b_i,\qquad d=x+y .
```

Let $`T_i`$ be a set of indices, and write $`t_i=\sum_{j\in T_i}a_j`$. Define

```math
\begin{aligned}
P_1&=\sum_i a_i(b_i+c+x)(B-b_i+y),\\[2pt]
P_2&=\sum_i b_i(c+t_i)(A-t_i+d),\\[2pt]
P&=u(P_1-Axy)+vP_2+uvxy.
\end{aligned}
```

In the first cubic each monomial has exactly one vertex in the first list, and in the second cubic exactly one vertex in the second list. Thus the pivot determines the index, and the two parenthesized sums have disjoint supports. The subtraction deletes precisely the triples $`a_i x y`$ from the first cubic. The resulting $`P`$ is the polynomial of a simple 4-graph. Only the last edge contains both $`u`$ and $`v`$, and **each other edge meets this edge in at most two vertices**.

In the **cycle** $`G_n`$, take $`T_i=\{i+1,i+2\}`$ with indices modulo $`n`$, for $`n\ge4`$. For the **ordered case**, allow arbitrary $`T_i\subseteq\{i+1,\ldots,n\}`$, including the empty set. We will prove $`L\le1`$ in every ordered case.

The asymmetric choice of the two cubics is important. Before rescaling, the added edge and the deleted edges together give a factor $`u(v-A)xy`$. In the cyclic example $`v-A`$ is small and positive. In an ordered graph the last sufficiently large $`b_i`$ forces a loss that covers any such gain.

### Square identities

Whenever $`A+B+c+d=3`$, set

```math
h=1-A,\qquad k=B-1,\qquad
\alpha=d-h,\qquad \beta=y-h/2 .
```

Completing the squares gives

```math
\begin{aligned}
1-P_1&=\frac{3+h}{4}h^2+
   \sum_i a_i(b_i-\beta-k)^2,\\[2pt]
1-P_2&=\frac{3-k}{4}k^2+
   \sum_i b_i(t_i-\alpha-k/2)^2.
\end{aligned}
```

Indeed the two factors after each pivot sum to $`3-A`$ or $`3-B`$, respectively. For example the first unconstrained product contributes $`A(3-A)^2/4`$, and half the difference of the factors is $`b_i-\beta-k`$.

### Strict gain on the cycle

Take $`h=1/(2n^2)`$ and use the following weights.

```math
\begin{aligned}
a_i&=(1-h)/n,\qquad b_i=1/n,\qquad u=h/4,\qquad v=1-u,\\[2pt]
x&=1/n+h(1/2-2/n),\qquad y=1/n+h/2,\qquad c=1-2(1-h)/n.
\end{aligned}
```

They are nonnegative with total four. We have $`k=0`$, $`b_i=\beta`$ and $`t_i=2(1-h)/n=\alpha`$. Thus

```math
P-1=u\left((h-u)xy-\frac{3+h}{4}h^2\right)
   \ge \frac{h^3}{8}=\frac1{64n^6},
```

using $`xy\ge1/n^2=2h`$ and $`h\le1`$.

## Localization in the ordered case

Suppose an ordered graph has maximum $`V>1`$. In this section only, use capital letters $`U,V_0,X,Y`$ for the actual weights at the four vertices of the distinguished edge at a maximum. The other vertices will be rescaled shortly.

The distinguished edge must have positive weight. Without it the square identities and homogeneity bound the polynomial by

```math
(U+V_0)\left(\frac{4-U-V_0}{3}\right)^3\le1.
```

Set $`z=UV_0XY/V`$. At a maximum, regard the edges as a probability space by giving each edge its product of weights divided by $`V`$. The probability that the edge contains a given vertex is its weight. In fact, the partial derivatives at positive weights are all equal by transfers of mass, and Euler's identity makes the common derivative $`V`$. Vertices of weight zero have inclusion probability zero as well.

Every edge except the distinguished one uses exactly one of the two selectors $`u,v`$ and at most one of $`x,y`$. Therefore

```math
U+V_0=1+z,\qquad X+Y\le1+z,\qquad
z\lt UV_0XY\le ((1+z)/2)^4.
```

Convexity and $`((1+9/100)/2)^4\lt9/100`$ imply $`0\lt z\lt9/100`$, since on $`[9/100,1]`$ the fourth power lies below or on the chord, which itself lies below or on the diagonal.

### Normalizing the two groups of vertices

Put $`q=1+z`$, $`\ell=1-z/3`$, $`s=U/q`$ and $`t=q/\ell`$. Divide all weights except the selectors by $`\ell`$ and use the lower-case notation above for these rescaled weights, so $`A+B+c+d=3`$. In particular $`x=X/\ell`$ and $`y=Y/\ell`$. Put $`m=xy`$. Then

```math
0\lt d\le t\lt 9/8,\qquad 0\lt m\le d^2/4\le81/256,\qquad 0\lt s\lt1 .
```

Dividing the strict inequality $`V>1`$ by $`q\ell^3`$ and using $`\ell=4/(3+t)`$ gives

```math
s(1-P_1)+(1-s)(1-P_2)+K(t)
 \lt s\big(h-s+(1-s)(t-1)\big)m,
```

where

```math
K(t)=\frac{(3+t)^4}{256t}-1
 =\frac{(t-1)^2(t^2+14t+81)}{256t}
 \ge\frac{(t-1)^2}{3}
\qquad (1\le t\le9/8).
```

For the last bound, $`t+14+81/t`$ is decreasing on this interval. Divide the preceding strict inequality by $`s`$ and apply the following bound, obtained by completing the square in $`t-1`$.

```math
\frac{K(t)}s-(1-s)(t-1)m\ge -\frac34s(1-s)^2m^2.
```

Since $`1-3m/4\ge3/4`$, we obtain the necessary inequality

```math
(1-P_1)+\frac{1-s}{s}(1-P_2)-hm+\frac34 s m\lt0. \qquad (1)
```

In particular $`h>0`$. The first square identity gives $`3h^2/4\lt hm`$ and $`hm-3h^2/4\le m^2/3`$. Consequently

```math
p:=h/m\in(0,4/3),\qquad b:=s/m\in(0,4/9),\qquad
s\lt9/64\lt1/7 .
```

Also $`(3-k)/4\ge1/4`$ since $`B\le3`$. Thus $`(1-s)k^2/(4s)\lt m^2/3`$ gives $`|k|\lt1/6`$.

## How the last large weight forces a loss

Use the two energies

```math
E_1=\sum_i a_i(b_i-\beta)^2,\qquad
E_2=\sum_i b_i(t_i-\alpha)^2,\qquad W=1+3s.
```

We first remove the shifts involving $`k`$ in (1). Since $`(1-s)(3-k)/4\ge 7/12`$, its $`k^2`$ term pays for both $`k^2/(3s)`$ and $`k^2/(4s)`$. The weighted square inequality

```math
\sum_i w_i(r_i-\lambda)^2+L\lambda^2
\ge\frac{L}{L+\sum_i w_i}\sum_i w_i r_i^2
\qquad (L>0,\ w_i\ge0)
```

follows by minimizing over $`\lambda`$ and applying Cauchy–Schwarz. Use it first with weights $`a_i`$, shift $`k`$ and $`L=1/(3s)`$. Since $`A\le1`$, we get at least $`E_1/W`$. For the other sum, use weights $`(1-s)b_i`$, shift $`k/2`$, $`L=1`$ and then divide by $`s`$. This gives at least $`3E_2/(7s)`$, because

```math
\frac{1-s}{1+(1-s)B}\ge\frac{6/7}{1+(6/7)(7/6)}=\frac37 .
```

Thus (1) implies

```math
\frac{3+h}{4}h^2-hm+\frac34 s m+\frac{E_1}{W}+\frac{3E_2}{7s}\lt0. \qquad (2)
```

Set $`f=y/d`$, $`j=f(1-f)`$, and choose the cutoff

```math
L=\frac{df^2}{3},\qquad Z=\beta-L=y Z_0,\qquad
Z_0=1-\frac{p d(1-f)}2-\frac f3 .
```

Here $`0\lt f\lt1`$, $`m=d^2 j`$, $`0\lt L\le3/8\lt B`$ and $`0\lt Z_0\le1`$, since $`pd/2\le3/4`$.

If there is an index with $`b_i\ge L`$, take the **last** such $`i`$. Then $`b_r\lt L`$ at every index $`r\in T_i`$. Consequently $`E_1\ge t_i Z^2`$ and $`E_2\ge L(t_i-\alpha)^2`$. If there is no such index, then $`E_1\ge A Z^2`$. In this case choose $`i`$ minimizing $`(t_i-\alpha)^2`$. We still have both bounds, since $`t_i\le A`$ and $`B\ge L`$. Completing the square in $`t_i`$ gives

```math
\frac{E_1}{W}+\frac{3E_2}{7s}
 \ge\frac{\alpha Z^2}{W}-\frac{7s Z^4}{12L W^2}. \qquad (3)
```

This is the only step that uses the order of the indices.

## The scalar contradiction

We give the details of the remaining inequality to keep the proof independent of computer algebra. Put

```math
R=\frac{Z_0}{1-f}=1-\frac{pd}{2}+\frac{2f}{3(1-f)} .
```

Divide (2) by $`m^2`$ and use (3). Since $`\alpha=d(1-pdj)`$ and $`Z^2/(Ld)=3Z_0^2`$, the following expression would have to be negative.

```math
\frac{3+h}{4}p^2-p+\frac34 b
 +\frac{R^2}{dW}
   \left(1-pdj-\frac{7sZ_0^2}{4W}\right). \qquad (4)
```

### A sharper upper bound on the small mass

The distinguished edge satisfies $`z=s(1-s)q^2\ell^2 m/V`$. Therefore

```math
d-1\le t-1=\frac{4z}{3-z}
\le\frac{4(109/100)^2}{3-9/100}s m
\le\frac74 b d^4 j^2\le3b j^2,
```

using $`d\le9/8`$ in the last step. Since $`j\le1/4`$, this gives $`d\le13/12`$. In particular

```math
s=bd^2j\le\frac65 b j,\qquad
dW=d+3b d^3j\le1+5b j .
```

Write

```math
w=1-p/2,\qquad X_*=\frac{f}{1-f},\qquad C=\frac98 p+\frac94 b.
```

We have $`1/3\le w\le1`$ and $`C\le5/2`$. The parenthesis in (4) is at least $`1-Cj>0`$. Also

```math
R=w+\frac23 X_*-\frac{p(d-1)}{2}
\ge w+\frac23 X_*-\frac89 j^2
\ge w+\frac12 X_* ,
```

since $`j^2/X_*=f(1-f)^3\le27/256`$.

### A quartic with nonnegative coefficients

It follows that (4) is at least

```math
-g+\frac{1-Cj}{1+5bj}(w+X_*/2)^2,\qquad
g=p-\frac34 p^2-\frac34 b .
```

Use $`j=X_*/(1+X_*)^2`$ and clear the positive denominator. It suffices to show that for $`r\ge0`$,

```math
\big((1+r)^2-Cr\big)(w+r/2)^2
   -g\big((1+r)^2+5br\big)\ge0 .
```

The constant coefficient is $`w^2-g=(1-p)^2+3b/4`$.

The linear coefficient is

```math
\begin{aligned}
(2-C)w^2+w-(2+5b)g
={}&2(1-p)^2+w-\frac98 p w^2\\[2pt]
&+b\left(-\frac34-\frac{11}4p+\frac{51}{16}p^2\right)+\frac{15}4 b^2.
\end{aligned}
```

Since $`pw\le1/2`$, the two terms $`w-(9/8)pw^2`$ give at least $`7/48`$. The quadratic in parentheses is at least $`-11/8`$ by completing the square. The whole coefficient is at least $`7/48-121/960>0`$.

The quadratic coefficient is $`w^2-g+(2-C)w+1/4`$. If $`C\le2`$ it is positive. Otherwise $`b>2/9`$ because $`9p/8\le3/2`$. Use $`2-C\ge-1/2`$ and $`(1-p)^2-w/2+1/4=(p-1)^2+(p-1)/4\ge-1/64`$. The term $`3b/4`$ more than covers this.

The cubic coefficient is $`w+(2-C)/4\ge1/3-1/8>0`$. The leading coefficient is $`1/4`$.

This contradicts (4), so every ordered graph has maximum at most one.

## Cutting the cycle and taking blow-ups

At a maximizing weighting of $`G_n`$ there are two adjacent indices whose combined $`a`$- and $`b`$-weights sum to at most $`8/n`$, by averaging. Delete both pairs of vertices. Reading from just after the gap, every surviving successor set is now forward, since a step of length one or two cannot cross the gap. The remaining polynomial is at most one by the ordered bound and homogeneity. Removing a vertex of weight $`t`$ loses at most $`t\cdot 4^3/6`$, by bounding its link by all triples. Hence

```math
1+\frac1{64n^6}\le L(G_n)\le1+\frac{256}{3n}.
```

Fix $`\gamma>4^{-4}`$. Choose $`n`$ with $`L(G_n)/4^4\lt\gamma`$. Form a blow-up on $`N`$ vertices whose class sizes divided by $`N`$ approach the maximizing weights divided by four. The edge count divided by $`N^4`$ tends to $`L(G_n)/4^4`$. For large $`N`$ this gives the required lower bound with $`\varepsilon=(L(G_n)-1)/2`$. For any nonempty set of $`m`$ vertices, using its class proportions multiplied by four in $`P`$ bounds its edge count by $`L(G_n)(m/4)^4\lt\gamma m^4`$.

Finally, the ordinary density threshold is $`4!/4^4=3/32`$. For a proposed jump size $`\delta>0`$, choose $`\gamma>4^{-4}`$ with $`4!\gamma\lt3/32+\delta`$ and take $`m`$ large enough that $`\gamma m^4/\binom m4\lt3/32+\delta`$. The arbitrarily large blow-ups above exceed the threshold by a fixed positive amount and have no such $`m`$-vertex subgraph at the proposed density. This proves the non-jump assertion. $`\square`$
