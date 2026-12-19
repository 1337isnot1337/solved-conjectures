# Small nondivisors between one quarter and one third

Let $F(N,t)$ be the maximum size of a subset of $[1,N]$ with no subset summing to $t$, and let $q(t)$ be the first positive integer not dividing $t$.

**Theorem.** Suppose $t/N\to x\in[3,4]$ as $N\to\infty$. Set

```math
r_5(x)=\frac{2-x/4}{5},\qquad
r_7(x)=\max\left(1-\frac x4,\ \frac{2-x/6}{7},\ \frac{x}{20}\right).
```

Then

```math
\begin{array}{ll}
F(N,t)/N=1/q(t)+o(1) & q(t)\le4,
\\ F(N,t)/N=r_5(x)+o(1) & q(t)=5,
\\ F(N,t)/N=r_7(x)+o(1) & q(t)=7,
\\ F(N,t)/N\le r_7(x)+o(1) & q(t)\ge8 .
\end{array}
\tag{1}
```

The last upper bound is attained up to $o(1)$ if $x\le60/19$ or $x\ge120/31$. In particular $F(\lfloor ct\rfloor,t)/t$ has an explicit finite list of limits on both $[1/4,31/120]$ and $[19/60,1/3]$. Just multiply the values in (1) at $x=1/c$ by $c$ and let $t$ range over residues modulo 420. Each residue recurs infinitely often. [The complementary identity of ChanTinPing](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) adds the corresponding reflected intervals.

This extends [the outer quarters](FOUR.md) in [Matijasevick, Problem 9.3](https://arxiv.org/pdf/2611.17205v1#page=15). The theorem also answers the corresponding convergence questions of Problem 9.1 for least nondivisors five and seven throughout this band. We make no general convergence assertion here for higher least nondivisors in the intervening range.

## 1. Reduction

The first line is [Section 1 of the gap argument](GAPS.md). For the next two lines the terms are attained by the same constructions as in [the fourth band](FOUR.md). For $p=5,7$ use the multiples of $p$ and the class $-t$ modulo $p$ strictly above $t/(p-1)$. For the terms $1-x/4$ and $x/20$ use $(t/4,t/3)$ and $(t/5,t/4)$ respectively, cut at $N$. Those interval bounds are unconditional, giving the last assertion too.

For the upper bounds use two cases. Take $q=5$ if $q(t)=5$ and $q=7$ for all $q(t)\ge7$. Thus $t$ is a multiple of 12 or 60, respectively. Set $r=r_q(x)$ and $Q=1/r$. In both cases

```math
4\le Q\le31/6,\quad
r\ge1-x/4,\qquad r\ge(2-x/6)/7,\qquad r\ge x/20 .
```

For $q=5$ also $Q\le5$. Suppose there is a fixed positive limiting excess. Use [the transfer](PROOF.md) to get an additive monoid $S$ of nonnegative integers containing zero and missing $t$. Pass to subsequences as in [Section 1 of the fourth band](FOUR.md). All positions and counts use $N$ as unit throughout this proof. Write $f(y)$ for the limiting count through $y$, zero for $y\le0$, and $a$ for the limiting least positive member. We have $\rho=f(1)>r$.

We use (2)–(5) of that section with target $x$. In particular the full gcd is one. It is below $Q$, so divides $t$, and a gcd of two or more would give $\rho\le\phi_x(1)/2\le1/8$ by the prefix estimate there. In the residue support $A$ modulo a bounded integer $d\nmid t$, write $m=|A|$, $M$ for the sum of class minima, $z$ for their maximum and $\lambda$ for $d$ times the missing mass of multiples. Then $M+\lambda<m-dr$. If $\lambda<1/2$, a word of classes giving the target residue must cost at least $x-2\lambda$, where each letter costs its minimum.

## 2. Large minimum

Suppose $a\ge1/2$. Use $b,D,g,v,\kappa,C,j$ of [Section 5 of the range proof](RANGE.md), where $b$ is the maximum and $g$ the difference gcd. We have $\kappa<v\le Q/(2g)$, so $g\le2$ and $\kappa\le2$. For $\kappa=1$, $2a+C\le2$. For $\kappa=2$ we have $g=1$ and $4a+C<4-6r<x$. Hence $j$, the largest admissible multiple of $g$, exists with $j\ge2\kappa$. As there

```math
jb-C\le x\le(j+g)a+C,\qquad C=\kappa(2D-(\kappa+1)g\rho).
\tag{2}
```

For $v<2$ we have $\kappa=1$ and $(x-C)/a>3$ by $a<1$ and $C\le2(1-a)$. For $g=2$ the ratio exceeds four by $C\le2(1-a-2\rho)$ and $a\le1-2\rho$. Thus if $j<4$, then $g=1,j=3$. Here $x\le4a+C\le2a+2-2\rho$. But [the repeated-sum endpoint inequality, Lemma 4.4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) at four terms gives $\rho\le\max(x/4-a,1-x/4)$, so $a\le x/4-\rho$. Together these imply $x/4+2\rho\le1$, impossible. If $j\ge4$, (10) in the range proof applies unchanged and contradicts $\rho>\max(1-x/4,x/20)$.

For $v\ge2$ we have $g=1$. If $\kappa=1$, the length comparison after (9) in the range proof with $C/D\le2-2/v$ gives

```math
x\le(Q-4)/v+3-2(v-1)/Q\le(Q-4)/2+3-2/Q .
```

This is below $16/5$ at $Q=31/6$, and below three at $Q=105/22$, which suffices since $x\le16/5$ implies $Q\le105/22$.

For $\kappa=2$ we have $D\ge2\rho$. If $j\ge5$ then $x\ge5a+D+6\rho>4$. If $j=4$ then (2) gives

```math
2+6r\lt4a+6\rho\le x\le5a+C\lt a+4-6r\lt (x-6r)/4+4-6r .
```

Using $r\ge(2-x/6)/7$ at each end gives $x>13/4$ and $x<13/4$. This proves $a<1/2$.

## 3. Three summands

In every fixed order $d\nmid t$ the sum $3A$ reaches the target residue. We prove this in steps. We will also need one stronger exclusion at seven.

### Small supports

Generation gives $m\ge2$. For $m=2$ the sole nonzero letter $u$ generates and $\alpha_u\ge1/2$. Thus $d<3Q/2$ and $\lambda<1/2$, so the only possibilities are five for $q=5$, and seven for either $q$. Write the target as $ju$ with $1\le j<d$. If $j=1$ then $x\le1+2\lambda$, impossible. Otherwise

```math
x\le j\alpha_u+2\lambda\lt (d-1)(2-dr)\le x
```

by the definition of $r$. This excludes two classes.

If $m=3$, then $M\ge1$. The two nonzero letters add outside the support unless they are opposite. In that case each doubles outside by generation. At $d=7$ we have $3A$ full by Kneser. If $\lambda<1/2$, (3) of [the fourth band](FOUR.md) gives

```math
x\le3z+2\lambda\le2M+2\lambda\lt 6-14r\le x.
```

Thus $\lambda\ge1/2$. For this three-class support modulo seven, use $W_i$ equal to one minus seven times the occupied mass of class $i$, with $W_0$ reset to zero. Write $H_i=W_i-\alpha_i$ on $A$, $U=\sum_{i\in A}W_i$, $H=U-M$. As in [Section 2 of the fourth band](FOUR.md), subadditivity gives $W_i\le 2U/3$ on $A$. Now

```math
U\lt 3-7r-\lambda\le71/62,\qquad H\lt9/62.
```

If a nonzero class $i$ occupied at most half its lifts through the cutoff modulo any fixed multiple of seven, we would have $W_i\ge(1+\alpha_i)/2$, so $1-W_i\le H_i<9/62$. This contradicts $W_i\le2U/3$.

We claim further that if $r\ge1/5$ and $A$ omits the target, then $m=3$ at seven is impossible. Indeed $U<8/5-\lambda\le11/10$ and $H<1/10$. After scaling the nonzero letters to $1,v$, every missing class is given by some $j=3$ or $4$ of these letters, as checked in [`groups`](three.py). For that word the interval

```math
\left(\sum W_i,\ j-\sum H_i\right)
```

starts below $x$, since $8U/3<3$. Its width is at least $j(1-2U/3-H)\ge6-5U>5\lambda-2\ge\lambda$. Split the word as evenly as possible. Each part has available length at least $\lfloor j/2\rfloor(1-2M/3)>jH$ since $1-2M/3-3H=1-3U+7M/3>0$. Thus all elements of the target residue in the interval with fixed positive margins are represented. In detail each part misses at most the sum of its $H_i$ between its sum of minima and its sum of cutoffs by the integer sumset bound. The first interval and the reflected second overlap by more than the total holes, as in [Section 2 of the fifth band](FIVE.md). Subtracting copies of the first positive multiple of seven in $S$, of size at most $\lambda$ in the limit, puts $t$ in this interval with positive margins. This proves the claim.

### Reduction to short lists

Suppose $3A$ misses. Divide out the period of $3A$ and keep the notation $d,A$. Take the two prefix supports $B,C$ at complementary heights used in [Section 3 of the fourth band](FOUR.md), with $|B|+|C|>2d/Q$ and $B+C\subseteq A$. Let $h$ be the order of the period of $3(B+C)$, $D=d/h$, and put $s=|\bar B|+|\bar C|-2$ after projection to order $D$. We have $D\nmid t$, and Kneser gives

```math
3s+2\le D\lt(s+2)Q/2 .
\tag{3}
```

For $s=0$ this would imply $D<Q$, impossible since $D\nmid t$. Hence $1\le s\le7$. Checking (3) with $D\nmid12$ or $D\nmid60$ as appropriate gives $2D\ge(s+1)Q$. Thus the two supports together omit fewer than $h$ points from their occupied cosets. Every occupied pair of cosets sums onto a full coset, and $A$ contains at least $s+1$ full cosets.

If there is an additional point, then $d\ge3(s+1)h+2$ by aperiodicity of $3A$. The only pair in (3) with $D>3(s+1)$ is $(1,7)$. In this case $\bar B+\bar C+2\bar A$ still misses the target since $B+C$ consists of full cosets. It follows that $|\bar A|=3$ by Kneser. If the third coset contains $e$ points, then $3(2h+e-1)+2\le7h$, giving $e\le(h+1)/3\le h/2$ since $h\ge2$. This contradicts the lift bound at seven. Therefore $A$ consists of precisely $s+1$ full cosets and $h=1$ by aperiodicity.

The possible $(d,m)$ are

```math
(5,2),(7,2),(8,3),(9,3),(11,4),(14,5),(17,6),(18,6),(23,8).
```

These reductions are checked by [`groups`](three.py). For $d=8,9,11,14,18$ it also checks the next list. It enumerates all choices of the nonzero letters up to multiplication by a unit, testing generation, aperiodicity of $3A$ and each nonzero target divisible by $\gcd(d,12)$, or by $\gcd(d,60)$ at eighteen which requires $q=7$.

### Words for the missing residues

In each of the following cases, except those excluded by projection modulo seven, the bound on $M$ gives $\lambda<1/2$ by $M+\lambda<m-dr$. We exhibit a word of cost below $x-2\lambda$.

- At eight only $1,5$ and $1,7$ occur, both with target four. Four copies of the cheaper letter cost at most $2M$. At nine there are no cases.
- At eleven $M\ge3/2$ by primality. For $1,2,3$ use three threes and a one for ten at cost at most $2M-1/2$, since $2\alpha_3\le M$ and $\alpha_2\ge1/2$. For $1,2,-1$ use four negative ones for seven at cost at most $4(M-1)$ since $\alpha_1+\alpha_2\ge1$.
- At fourteen the options $1,4,7,11$ and $1,6,7,13$ project to three classes modulo seven with a nonzero class occupying only half its lifts. This leaves $1,2,3,-1$ with target ten. Pair one with three and double two and negative one to get $M\ge2$. As $\alpha_3\le\alpha_1+\alpha_2$, the three threes and a one now cost at most $2M-3/2$.
- At eighteen the letters are $1,5,9,13,14$ with target twelve. All but nine double outside. Pair nine with one or thirteen to get $M\ge5/2$ and both $\alpha_1,\alpha_9\le M-2$. A nine and three ones cost at most $4(M-2)$.

For these comparisons, adding $2\lambda$ to the cost bounds gives strictly less than $6-16r$, $15/2-22r$, $12-44r$, $17/2-28r$ or $16-72r$, respectively. Each is at most $x$ by $x\ge3$ and $r\ge(2-x/6)/7$.

At seventeen and twenty-three, $4A$ is full by Kneser and $M\ge(m-1)/2$ by primality. Hence $0\le\lambda<\delta=(m+1)/2-dr<1/2$. But

```math
x\le4z+2\lambda\lt8(m-dr-\lambda)/m+2\lambda\le12-42r\le x .
```

The penultimate inequality is affine and [`groups`](three.py) checks it at $r=6/31,(m+1)/(2d)$ with $\lambda=0,\delta$. This completes the proof of threefold coverage.

## 4. Counting prefixes

Set $u=x-3$. At a prefix of length $z\le1$, in any bounded modulus $d\nmid t$, the missing multiples in class units have mass at least $\min(z,u)/2$ if $z>0$. Otherwise the dense multiples argument gives all multiples starting strictly above twice that missing mass. Three full representatives for the target residue from Section 3 leave at least $u$, which is too much. If $z>a$, there are also at least $a$ units missing at the start.

For a positive-mass prefix the gcd is bounded. If it divides $t$, apply the prefix estimate of [Section 1 of the fourth band](FOUR.md). Otherwise it is at least $q$ and the preceding bound applies. Thus for $a<z\le1$

```math
f(z)\le\min\left(z-a,\ \max\left(\phi_x(z),
  \ \frac{\min(z-a,\max(z/2,z-u/2))}{q}\right)\right).
\tag{4}
```

We may decrease this bound using $f(z)\le\max(z-x/j,x/j-a)$ at any integer $j\ge3$ by [the endpoint inequality](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf). For $z\le a$ we have $f(z)=0$.

Let $b$ be a positive limiting position of actual members of $S$, with $b<1$. Set

```math
y=1-b,\quad w=f(y),\quad v=f(y-b),\quad
D_b(z)=f(z)-f(z-b),\quad R=\rho-w,\quad T=w-v.
```

Thus $R=D_b(1)$ and $T=D_b(y)$. Recall (4) of [the fourth band](FOUR.md). The sum of the $D_b$ at nonnegative heights of total at most $x+b$ is at most $b$ if the corresponding sum of prefix supports reaches the target in every bounded quotient. At equality trim positive extra thresholds by $o(N)$ if needed, keeping the full copies intact. With three full copies the budget has room since $b>0$ and coverage holds even after adding more thresholds within budget. Thus $3R\le b$ and $w>r-b/3$.

For $m=1,2$ take $m-1$ further copies through $y$ and one through

```math
s=\min(y,u+b-(m-1)y)
```

when $s\ge0$. The Lipschitz bound gives $D_b(s)\ge w-L$, with

```math
L=y-s+\min(v,f(u-(m-1)y)).
```

Consequently

```math
3r\lt 3\rho\le b+(3-m)w+(m-1)v+L .
\tag{5}
```

In particular for $m=1$ we also have $w>(3r-b-L)/2$.

We use three other choices of thresholds, consisting of $j$ full copies and $l$ copies through $y$, for

```math
(j,l)=(2,2),(1,3),(1,4).
```

Given $j+ly\le x+b$ and a strict positive lower bound $w>w_0$, if the support test below succeeds we get

```math
b\ge jR+lT\gt jr+(l-j)w_0-lv .
\tag{6}
```

### The support test for (6)

Here $q=7$ and $r\ge1/5$. Suppose an obstruction exists. After quotienting by the period it has order $d\nmid t$ and hence $d\nmid60$, with supports $A,Y$ through heights $1,y$ and $jA+lY$ aperiodic and omitting the target. Thus each support is aperiodic and omits the target. Let $p=|A|-1$ and $p'=|Y|-1$. Necessarily

```math
p\ge p',\qquad jp+lp'+2\le d .
\tag{7}
```

We have $p\ge3$ except at eight and nine where $p\ge2$. Indeed two classes were excluded in Section 3, and three require $d<2Q\le10$ with the order-seven case also excluded. At eight, $p'\ge1$ rules out an obstruction since any nonzero letter repeated at most four times gives four, the target residue.

Consider either active support $C$, writing $P=|C|-1$, with a strict positive lower bound $\mu$ on its prefix mass. Let $z$ be its height and $Z\ge z$ an upper bound, with $a_0\le a$. We may use

```math
P\ge\left\lfloor\frac{d\mu}{Z-a_0}\right\rfloor
\tag{8}
```

by capacity. The test uses $\mu=r$ for the full cutoff and $\mu=w_0$ for the shorter prefix. For a second bound take two supports at complementary heights through this prefix with total size greater than $2d\mu/Z$, as in Section 3. Their sum lies in $C$. If this sum is aperiodic, Kneser gives $P\ge\lfloor2d\mu/Z\rfloor-1$. If it has period of index $D<d$, then $D\nmid60$ since the sum contains the period and omits the target. It has at least $\lfloor2D\mu/Z\rfloor$ full cosets and cannot equal the aperiodic $C$. Therefore

```math
P\ge\min\left(\left\lfloor2d\mu/Z\right\rfloor-1,
 \ \min_{\substack{D\mid d,\ D\lt d\\ D\nmid60}}
 \frac dD\left\lfloor2D\mu/Z\right\rfloor\right)
\tag{9}
```

with an empty inner minimum ignored.

For $j=2$ and $7w_0\ge Z_Y-a_0$, with $Z_Y$ the upper bound for $y$, we may exclude $D=7$ in (9) for $C=A$. Otherwise replace one full copy by this pair sum. It consists of at least two full cosets and the projected sum in order seven still misses the target. There the remaining $A$ occupies at least four classes by Section 3, and $Y$ at least two by density. This gives a sum of size at least $2+3+2=7$, impossible.

Finally, if there is no $h$ satisfying

```math
3\le h\le P,\qquad h\mid d,\qquad d/h\nmid60,\qquad
h\left\lfloor\frac{P+2}h\right\rfloor\le P ,
\tag{10}
```

then the nonzero minima sum to at least $Pz/2$ by the argument for (14) of [the fourth band](FOUR.md). Counting also the holes for multiples gives

```math
(P+2)Z\gt2d\mu+2\max(a_0,\min(Z,u)/2).
\tag{11}
```

Here increasing $z$ to $Z$ is valid since the difference of the sides is nondecreasing.

[`bounds`](three.py) uses (8) and (9) for $d<100$, increasing the proposed $P$ whenever both (10) and (11) fail. For all $d\ge100$ it uses $P\ge d\sigma-1$, where

```math
\sigma=\max\left\{\frac{\mu}{Z-a_0},
\min\left(2\mu/Z-1/50,
\ \min_{\substack{7\le D\lt50\\D\nmid60}}
\frac{\lfloor2D\mu/Z\rfloor}D\right)\right\}.
```

Indeed $D\ge50$ loses at most $1/50$ to the floor in the ratio, and the aperiodic bound in (9) suffices too. The same exclusion at seven applies. Write $\sigma_A,\sigma_Y$ for these two slopes. Thus

```math
j\max(\sigma_A,\sigma_Y)+l\sigma_Y\gt 1+(j+l-2)/100
```

suffices to exclude (7) throughout the tail. [`mixed`](three.py) requires this and excludes (7) individually for all smaller orders before permitting (6).

## 5. Checking the inequalities

The program [three.py](three.py) runs with Python 3 and assertions enabled. It uses fractions and integer arithmetic. We detail its enclosures so the certificate is reproducible.

Each call to `check` has bounds $x_0\le x\le X$, $a\ge a_0$, $b_0\le b\le B$. The intervals for $x$ are split where $r$ changes expression, so its minimum is at an endpoint. Use that minimum in place of $r$, $x_0$ in place of $x$ in the budget and (11), and $Z_Y=1-b_0$. The function `upper` bounds $f(z)$ at an upper bound for $z$ by (4), decreasing $x$ to $x_0$ and $a$ to $a_0$. The function $\phi$ is nondecreasing in the height and nonincreasing in $x$ by its maximum formula. For the optional endpoint bounds use $Z-x_0/j$ and $X/j-a_0$ inside the maximum. The integer $j$ is chosen close to where the two expressions agree.

First apply $3R\le b$, bounding $w,v$ above at $Z_Y$ and $Z_Y-b_0$. Then for (5) require $x_0-3+b_0-(m-1)Z_Y\ge0$. Use

```math
L\le\max(0,mZ_Y-x_0+3-b_0)+\min(v,f(X-3-(m-1)(1-B)))
```

with the same upper bounds on the counts. Use $B$ on the right of (5) and for the lower bounds on $w$. If needed, try (6) with the resulting lower bound on $w$, the upper bound on $v$ and $B$ on the left. A contradiction to any tested strict inequality discharges the whole rectangle.

In the first pass take $a_0=0$ and rule out any element tending to a position in the indicated closed interval for $b$.

| Case | Interval |
| --- | --- |
| $q=5$ | $[1/5,3/10]$ |
| $q=7$ and $x\le10/3$ | $[21/50,23/50]$ |
| $q=7$ and $x\ge10/3$ | $[9/25,21/50]$ |

This forces $a$ to exceed the interval length, since otherwise multiples of the least positive member would have a limit in the interval. This also holds when $a=0$, by taking the first multiple at least the left endpoint in the current units. In the second pass let $a$ range from that length to $1/2$. Try $b=ka$ with $1\le k\le16$ when the resulting upper bound for $b$ is below $7/10$. These are again positions of actual members by closure.

The function `cover` bisects until all rectangles pass, asserting a depth bound. It uses 158 terminal rectangles at five and 2,019 at seven. This exhausts the possible minima by Section 2, giving the upper bounds and completing (1).
