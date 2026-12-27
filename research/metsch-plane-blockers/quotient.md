# Counting lines through a quotient of projective five-space

OpenAI Codex and Cinna Davis

Let $`f(5,q)`$ be the minimum number of lines of $`\mathrm{PG}(5,q)`$ such that every plane contains a chosen line. Write

```math
 F=q^6+2q^4+2q^3+2q^2+q.
```

[Remark 3.30](https://arxiv.org/pdf/2410.07937#page=14) records Metsch's construction with $`F`$ lines and the conjecture that it is smallest. The [discussion after Theorem 1.6](https://arxiv.org/pdf/2410.07937#page=2) reports an unpublished proof of equality for sufficiently large fields. The published recursive lower bound from Theorems 1.6 and 1.7 there gives $`F-q^3-q+2`$, by multiplying the minimum in a hyperplane by $`q^2+1/(q^2+1)`$ and rounding up.

**Theorem.** For every prime power $`q\ge8`$,

```math
 f(5,q)\ge F-4q+1.
```

We use a line to project the problem into a coloring of projective three-space. The colors may have unequal sizes, and a few points may carry more than one color. The proof also identifies the extremal coloring when all the points on the original line lie on exactly $`q^2+1`$ chosen lines.

This is a partial result for https://github.com/1337isnot1337/solved-conjectures/issues/3157 . It does not prove the asserted equality, even for large fields.

## Choosing a line

Put $`D=q^2+1`$, $`Q=q^2+q+1`$ and $`N=(q+1)D`$. Write $`\theta_j=1+q+\cdots+q^j`$, so $`\theta_2=Q`$ and $`\theta_3=N`$. Take a family of $`B\le F`$ lines covering all planes in the specified sense. For each point $`x`$ let $`d_x`$ be its number of chosen lines and $`h_x=d_x-D`$. Then

```math
 E=\sum_x h_x=(q+1)B-D\theta_5\le 2q^4+2q^3+q^2-1 .
```

If $`l`$ is an unchosen line, the sum $`s_l=\sum_{x\in l}h_x`$ is nonnegative. Indeed, the $`N`$ planes through $`l`$ require distinct chosen lines meeting $`l`$, and $`N=(q+1)D`$.

Choose a minimum-degree point $`x`$, with $`h_x=-\delta`$. The bound on $`E`$ gives $`\delta\ge0`$. Sum $`s_l`$ over the unchosen lines through $`x`$. Each chosen line omitted from the sum has point excess at least $`-(q+1)\delta`$, so

```math
 0\le\sum_{\substack{l\ni x\\l\ \mathrm{unchosen}}}s_l
 \le E-(\theta_4-1)\delta+(q+1)(D-\delta)\delta
 =E-(q^4-1)\delta-(q+1)\delta^2.
```

This forces $`\delta\le2`$. For each $`\delta=0,1,2`$ the right side is strictly less than $`(3-\delta)(\theta_4-D+\delta)`$. Thus there is an unchosen $`l`$ with

```math
 s=s_l\le 2-\delta,\qquad P=\sum_{x\in l}(h_x)_+\le q\delta+s,
 \qquad (a)_+=\max(a,0).
 \tag{1}
```

The last bound uses the fact that at most $`q`$ summands can be negative if any is positive.

## The colored quotient

In the projective quotient by $`l`$, isomorphic to $`\mathrm{PG}(3,q)`$, a point $`v`$ represents a plane through $`l`$. Give $`v`$ one mark of color $`i\in l`$ for each chosen line of that plane meeting $`l`$ at $`i`$. There are $`N`$ points, each with at least one mark, and $`s`$ extra marks. The totals of the colors are $`D+h_i`$.

Call a quotient line complete if all $`q+1`$ colors occur on it. Let $`R`$ count these lines. The solid (projective three-space) represented by a quotient line contains at least $`q^2-q`$ chosen lines skew to $`l`$, or at least $`q^2`$ if the quotient line is incomplete. Indeed, some color occurs at most once, since the total is at most $`q+3`$. Take a point $`i\in l`$ of such a color, using a missing color if possible. Of the $`q^2`$ planes in the solid through $`i`$ but not through $`l`$, at most $`q`$ are covered by the one possible chosen line through $`i`$. The remaining planes need distinct chosen lines skew to $`l`$. Every such line belongs to just one of these solids.

There are $`DQ`$ quotient lines. Counting the chosen lines meeting $`l`$ separately gives

```math
 B\ge N+s+q^2DQ-qR.
 \tag{2}
```

In particular $`R\le q^4+4`$ suffices for the theorem.

## A plane inequality

Consider one quotient plane. It has $`f\le2`$ extra marks. Let $`n_i`$ be the color totals in it, $`r`$ its number of complete lines, and define

```math
 m=1+f,\qquad c=\frac{q+1}{qD},\qquad
 C_f=q^3+(q+m)^2,\qquad u=(\max_i n_i-D)_+ .
```

We claim that

```math
 r+c\left(\sum_i n_i^2-C_f\right)\le q^2+2cD u .
 \tag{3}
```

First suppose a color is missing. Then $`r=0`$. Subject to the cap $`D+u`$ on each total and their sum $`Q+f`$, the sum of squares is at most $`(D+u)^2+(q+f-u)^2`$. This follows by moving marks from smaller positive entries to larger ones up to the cap. Since $`u\le q+f`$, this is at most $`D^2+(q+f)^2+2D u`$. Now

```math
 c(D^2+(q+f)^2-C_f)
 \le c(D^2+q^2-C_0)=q^2-\frac{2}{D}.
```

Suppose all colors occur. Let $`a`$ be the smallest total. If $`a=q`$, the sum of squares is at most $`C_f`$. At least $`q+1-m`$ colors have exactly $`q`$ marks. Any one of these shares a point with at most $`f`$ other colors, so two such colors have disjoint supports. Each complete line uses one point from each, giving $`r\le q^2`$.

Otherwise $`1\le a\le q-1`$. Fix a color of total $`a`$. Among the other colors at least $`q-f`$ have support disjoint from it. Let $`b`$ be the smallest total among those with disjoint support. A complete line is determined by two of its points of these two colors, so $`r\le ab`$.

If $`a=b=1`$, positivity and the cap give

```math
 \sum_i n_i^2\le (D+u)^2+(1+f-u)^2+q-1
 \le D^2+(1+f)^2+q-1+2D u .
```

Here $`u\le f`$. Subtract $`C_f`$, use $`c(D^2+q-C_0)=q^2-1`$ and note that the additional contribution inside the parentheses is $`-2qf`$. This proves (3) in this case.

In all remaining cases put $`t=q-a`$, $`w=b-a`$, $`L=(q+1)t+m`$. After allocating $`a`$ marks per color, there are $`L`$ marks left. At least $`q-f`$ colors require at least $`w`$ more marks. Thus $`0\le w\le L/(q-f)`$. Maximizing the sum of squares by placing all uncommitted marks on one of these colors gives

```math
 \sum_i n_i^2-C_f
 \le q(q+1)t^2+2qmt-(q-f-1)w\big(2L-(q-f)w\big)=Y(w).
```

It suffices to show $`a(a+w)+cY(w)\le q^2`$. This expression is convex in $`w`$. Check the upper endpoint $`L/(q-f)`$ and the lower endpoint, which is zero for $`a\ge2`$ and one for $`a=1`$.

* At zero the expression minus $`q^2`$ is $`2t((q^2+q+1)(t-q+1)+f(q+1))/D`$. This is negative when $`a\ge2`$. For $`a=1`$ it is less than four. Moving then to $`w=1`$ adds one to the first term but subtracts at least $`c(q-3)(2q^2-q)\gt5`$ from the second.
* At the upper endpoint $`b=q+m(t+1)/(q-f)`$. Thus $`q^2-ab\ge t(q-6(q-1)/(q-2))\ge t`$. At this endpoint $`Y=mt^2+m^2(t+1)^2/(q-f)-m^2`$. Since $`(t+1)^2\le(q+2)t`$, we get $`Y\le(3q+12)t`$ and $`cY\lt t`$ for $`q\ge8`$.

This proves (3).

## Summing over the planes

There are $`N`$ quotient planes. A point is in $`Q`$ of them, and two distinct points are together in $`q+1`$. Writing $`a_{iv}`$ for the number of marks of color $`i`$ on $`v`$, we obtain

```math
 \sum_{\pi}\sum_i n_i(\pi)^2
 =q^2\sum_{v,i}a_{iv}^2+(q+1)\sum_i(D+h_i)^2
 \ge q^2(N+s)+(q+1)\sum_i(D+h_i)^2 .
```

Also $`\sum_\pi f(\pi)=Qs`$ and $`C_f=C_0+(2q+1)f+f(f+1)\le C_0+(2q+4)f`$. For each color there is at most one plane containing more than $`D`$ of its marks. Two such planes share at most $`q+1+s`$ marks on their intersection, whereas the total for one color is at most $`D+2q`$. Hence $`\sum_\pi u(\pi)\le P`$.

Sum (3) and count each complete line $`q+1`$ times. Substituting the preceding estimates and $`N=(q+1)D`$ gives

```math
 R\le q^4+1+
 \frac{(q-1+3Q)s+2D P-(q+1)\sum_{i\in l}h_i^2}{qD}.
 \tag{4}
```

If $`\delta=2`$ then $`s=0`$, $`P\le2q`$ and the negative term makes the fraction strictly less than four. If $`\delta\le1`$ then $`P\le q+1`$, $`s\le2`$ and the fraction is at most

```math
 \frac{2(q-1+3Q)}{qD}+\frac{2(q+1)}q\lt4.
```

Thus $`R\le q^4+4`$. Substitution in (2) proves the theorem.

## The balanced case

If any unchosen line has $`d_i=D`$ at every point, use that line instead. Now $`s=P=0`$, so $`R\le q^4+1`$ and $`B\ge F-q+1`$.

If $`B\lt F`$, equality must hold in the bound on $`R`$. All plane inequalities must therefore be equalities. With $`f=0`$, the only possibilities from the proof of (3) are the totals $`q+1,q,\ldots,q`$ with $`q^2`$ complete lines, or $`D,1,\ldots,1`$ with one complete line. Since $`\sum_\pi r(\pi)=(q+1)(q^4+1)`$, there are exactly $`q+1`$ planes of the second kind. Their dominant colors are distinct, since each uses the entire color class. Two such planes intersect in a complete line, as each color occurs at most once in one or the other plane. Each of the planes has just one complete line, so they form the pencil through a common line. All points off that line in each plane have its dominant color.

Thus in this case a smaller example would have a prescribed coloring and at most $`q-2`$ chosen lines beyond the separate lower bounds for the solids in (2). The argument leaves open whether those local choices can cover all the planes not meeting the starting line.
