# Three residue classes in the fifth band of forbidden subset sums

Let $F(N,t)$ be the largest size of a subset of $[1,N]$ with no subset summing to $t$, and $q(t)$ the least positive integer not dividing $t$. Write $V_d(x)=(2-x/(d-1))/d$.

**Theorem.** Suppose $t/N\to x\in[5,6]$ as $N\to\infty$. Then

```math
\frac{F(N,t)}N=
\max\left\{1-\frac x6,\ \frac{x}{42},\ \frac1{q(t)},
\ \max_{\substack{d\in\{7,11\}\\d\nmid t}}V_d(x),
\ \frac{3-x/4}{13}\ \text{if }13\nmid t\right\}
+o(1).
\tag{1}
```

Omit inapplicable terms. Thus all limit points at $N=\lfloor ct\rfloor$, $1/6\le c\le1/5$, are given by setting $x=1/c$, running over the residue classes of $t$ modulo $\mathrm{lcm}(1,\ldots,13)$, and multiplying the resulting maxima by $c$. Indeed $q(t)>8$ can be ignored since the maximum of the first two terms is at least $1/8$. Together with [the sixth band](SIX.md) and the complementary identity of ChanTinPing this determines all the limits for $`0<c\le1/5`$ and $`4/5\le c<1`$ in [Matijasevick, Problem 9.3](https://arxiv.org/pdf/2611.17205v1#page=15).

[The fourth-band argument](FOUR.md) extends this description to $0<c\le1/4$ and $3/4\le c<1$.

At $x=21/4$, for example, take $t$ a multiple of $840\cdot11$ but not of $13$. The last term is $27/208>1/8$. A new feature is a third class that contributes positive density.

The first four bounds come from the intervals $(t/6,t/5)$ and $(t/7,t/6)$ cut off at $N$, the multiples of $q(t)$, and the two-class constructions in [the range proof](RANGE.md). For the last term let $u=-t\bmod 13$. Take multiples of $13$ and, for $i=1,2$, all members of residue $iu$ strictly above $it/12$. A sum with residue $t$ has total index at least twelve, hence exceeds $t$. This gives the stated bound after counting.

We prove the upper bound below. [The certificate](five.py) implements the finite checks using integers and rational arithmetic.

## 1. Reduction

We use the tools of [the two-window proof](GAPS.md) and [the sixth-band proof](SIX.md), including the [transfer](PROOF.md) to a monoid $S$ of nonnegative integers missing $t$ after deleting $o(N)$ points. We can use this same monoid even if we change the cutoff. Pass to subsequences to take limits, fix bounded discrete data and arrange a positive limiting excess over (1). As usual a letter for an endpoint can also denote its limiting ratio to the current cutoff. Let $f(z)$ be the limiting count in $S$ through height $z$ divided by this cutoff, with $f(z)=0$ for $z\le0$. This is a continuous function by the unit Lipschitz bound. Write $\rho=f(1)$ and $a$ for the limiting least positive element in these units.

For $z,s>0$ put $\phi_s(z)=\max_{j\ge1}(2jz-s)/(j(j+1))$, extended to zero at $z=0$. For a positive-mass prefix through $z$ of gcd $g\mid t$, [the prefix estimate](RANGE.md) gives $gf(z)\le\phi_x(z)$, where the maximum occurs at $j=\lceil x/z\rceil$.

For $q(t)\le6$ the argument in Section 1 of the two-window proof applies. Otherwise consider two situations.

- **I.** For $q(t)=7$ use the actual cutoff, $x\in[5,6]$ and $Q=\min(7,1/(1-x/6))$, with $Q=7$ at $x=6$.
- **II.** For $q(t)\ge8$ use $N_0=\lfloor4t/21\rfloor$, $x=21/4$, $Q=8$. In this case we will classify the possible supports through $N_0$ and then return to the actual cutoff. Indeed $|S\cap[1,N]|$ exceeds $\max(N-t/6,t/42)$ by a positive linear margin. Monotonicity for $N\le N_0$ and unit cost of extending the cutoff for $N\ge N_0$ give the same margin over $N_0/8$ at $N_0$, up to rounding.

In either case $\rho>1/Q$, every positive integer strictly below $Q$ divides $t$, and the gcd through the cutoff is one. Indeed it is smaller than $Q$, and if at least two the prefix estimate gives $\rho\le\phi_5(1)/2=1/12$.

### The large-minimum case

We exclude $a\ge1/2$. Retain $b,D,g,v,\kappa,C,j$ of [Section 5 of the range proof](RANGE.md), so $g$ here is the difference gcd, $b$ the maximum and $D=b-a$. As in [Section 2 of the two-window proof](GAPS.md), we have $\kappa<v\le Q/(2g)$. For $g=1$,

```math
2\kappa a+C\le 2\kappa-\kappa(\kappa+1)/Q\le 9/2
```

since $\kappa\le3$. For $g\ge2$ the bound $3Q/(4g)-1/2$ with round-up cost at most $Q/4$ suffices. Thus the fold count $j\ge2\kappa$ exists and (9) there gives

```math
jb-C\le x\le(j+g)a+C.
```

For $v<2$, $j\ge4$ as required for (10) there. Indeed $(x-C)/a>5$ since $C\le2D\le2(1-a)$ and $a<1$. For $g=3$ it exceeds six since $a\le1-3/8$. Thus (10) and its conclusion apply unchanged.

For $v\ge2$ in I the bound $L(v)$ in Section 2 of the two-window proof suffices. Its endpoint values are at most $7/2+5/4-9/28$ and $21/4-5/16$, both below five.

When $v\ge2$ in II we have $g=1$. For $\kappa=1,2$ the same estimate with the exact $\kappa$ gives

```math
x\le Q/v-1+(2-v/Q)\kappa(2-(\kappa+1)/v).
```

On $2\le v\le Q/2$ this is at most $4/v+13/4-v/4$ for $\kappa=1$, hence at most $19/4$. For $\kappa=2$ it is at most $31/4-4/v-v/2<5$ by AM–GM. For $\kappa=3$ use $C<6D-3/2$. If $j=6$ then $6a+3/2<x<a+9/2$, impossible at $x=21/4$. If $j\ge7$ then $x>6a+b+3/2>21/4$ since $D>3/8$. This completes the exclusion.

## 2. Five summands

Fix a bounded modulus $d\nmid t$. Let $A$ be the projection of $S$ through the full cutoff, including zero. It generates the cyclic group. Write $m=|A|$ and, for each nonzero class $i$ in $A$, let $\alpha_i$ be its limiting minimum. Put $M=\sum\alpha_i$ and let $\lambda$ be $d$ times the normalized number of missing positive multiples of $d$ through the cutoff. Counting class capacities gives

```math
M+\lambda\le m-d\rho\lt m-d/Q.
\tag{2}
```

The cost of a word in the classes is the sum of its minima, taking $\alpha_0=0$. A word of cost below one yields a member of $A$ by closure. A word giving a class in $A$ costs at least that class's minimum. When $\lambda<1/2$, the dense multiples argument of the range proof supplies every multiple above $2\lambda$ with a positive limiting margin. Hence any word giving the target residue must cost at least $x-2\lambda$.

### Two and three classes

If $m=2$ write $`A=\{0,u\}`$ and $t=ju$ modulo $d$, $1\le j<d$. We have $\alpha_u\ge1/2$, so $\lambda<1/2$ and $d<3Q/2$. Consequently $x<j(2-d/Q)$, as in the range proof. In I the possible orders are $7,8,9$. The last two have $j\le4,6$ respectively by divisibility and give a contradiction. Order seven gives $\rho\le V_7(x)$, also impossible. In II the orders are $8,9,11$. At order nine the bound is strict even at $6(2-9/8)=21/4$. Only the following possibility remains.

- **Type 1.** In II, $d=11$, $`A=\{0,u\}`$ and $t=ju$ modulo eleven for $j=9,10$.

Suppose $m=3$, say $`A=\{0,u,v\}`$. Then $M\ge1$, by using $u+v$ outside $A$ or, if $u+v=0$, doubling both classes. For odd $d$ each minimum is at least half the other, since a double either lies in the other nonzero class or goes outside $A$. Thus the larger minimum $z$ satisfies $z\le2M/3$.

In II, for $d\ge13$ only thirteen is possible by (2). There $M+\lambda<11/8$. If $5A$ contains the target then $5z+2\lambda<21/4$, impossible. Otherwise the order-thirteen enumeration in [`supports`](five.py) gives, up to multiplying by a unit, only the following pairs and targets.

- For $1,-1$ and target six or seven, use six copies in the shorter direction. The cost is at most $6(M-1/2)$, which even with $2\lambda$ added is below $21/4$.
- For $1,2$ and target eleven use five twos and one one. The cost is at most $11M/3$.
- For $1,2$ and target twelve retain the following possibility.

**Type 2.** In II, $d=13$, $`A=\{0,u,2u\}`$ and $t=12u$ modulo thirteen.

### Three classes modulo eleven in II

Here $M+\lambda<13/8$, and $5A$ fills the group by Kneser. For $\lambda<1/2$ we get $5z+2\lambda<2z+13/4\le21/4$, a contradiction.

If $\lambda\ge1/2$, write $H_i$ for the missing mass in class $i=u,v$ from its minimum to the cutoff, in units of $d$. Put $W_i=\alpha_i+H_i$, so $1-W_i$ is the occupied mass. Extend this last definition to all classes. Then

```math
W_u+W_v<9/8,\qquad H_u+H_v<1/8,\qquad\lambda<5/8.
```

We have $W_{i+j}\le W_i+W_j$. Indeed integer sumsets have size at least the sum of the sizes minus one when both are nonempty, and the part above the cutoff holds at most one unit of mass in this residue. Empty classes have $W_i=1$. Thus, by considering doubles, both $W_u,W_v$ are below $3/4$.

The certificate checks after scaling to $u=1$ that every target is given by a word of length $5\le j\le7$ using only $u,v$, except target four with $v=2$ and its rescaling. There use four ones, with $W_1<5/8$ since $W_2\ge1/2$.

For each such word the normalized interval

```math
\left(\sum W_i,\ j-\sum H_i\right)
```

has lower endpoint below $21/4$ and width greater than $5/8$, counting repeated letters. All integers in the specified residue strictly inside with a positive margin are sums with these letters. Indeed split the word in two as evenly as possible. The sumset of each part misses at most the sum of its $H_i$ from its interval between the sum of the minima and the sum of the cutoffs, by the integer sumset bound. Each part's interval has width greater than the total holes of both parts, since $\lfloor j/2\rfloor/4\ge\lceil j/2\rceil/8$. The first interval and the reflected second therefore overlap by more than these total holes. Subtracting copies of the least positive multiple of eleven in $S$, of size at most $\lambda$ in the limit, puts the target inside with a positive margin. This contradiction excludes three classes modulo eleven.

### The paired prefixes

Henceforth exclude Types 1 and 2 in II. We show that $5A$ reaches the target in every bounded modulus. If it fails, reduce by the period so that the sum is aperiodic. The [paired-prefix argument, Section 3](RANGE.md) with $h=5$ gives

```math
5s+2\le D<(s+2)Q/2,\qquad D\nmid t,\qquad s\ge1,
```

where $D$ is the index of the period of the fivefold sum of the chosen pair. Thus $s\le5$, and $2D/Q\ge s+1$. As there, $A$ contains $s+1$ full cosets. Since $D\le5(s+1)$, any additional point makes $5A$ too large, with just one possible exception. In II at $s=1,D=11$, two full cosets plus four copies of the projected support must still miss the target. This would give at most three classes modulo eleven by Kneser, already excluded. Thus we have $m=s+1$, $d=D$.

In I, after the two-class case only $m=3,d=13$ and $m=4,d=17$ remain. In both prime orders six terms reach the target by Kneser. Write $0=\alpha_0\le\cdots\le\alpha_{m-1}=z$ here for the ordered minima. Taking the first $i+1$ and the first $m-i$ classes, their sum has size at least $m$. Hence $\alpha_i+\alpha_{m-1-i}\ge z$, so $mz\le2M$. Similarly $\alpha_i+\alpha_{m-i}\ge1$ for $1\le i<m$ and $M\ge(m-1)/2$. It follows from (2) that $\lambda<1/2$ and $6z+2\lambda<5$ in both cases.

In II it remains to consider $m=4$ at $17,18,19$, $m=5$ at $22,23$ and $m=6$ at $27$. The enumeration in `supports` uses [the same unit and divisibility reductions](GAPS.md). For these orders $\lfloor2d/(m+1)\rfloor\le7$, as required for that enumeration. The list below gives all its remaining cases. We give words for the target and bounds on their costs. In each case $M\ge(m-1)/2$ by the indicated pair or doubling constraints, so $\lambda<1/2$ by (2). Substitution of $M+\lambda<m-d/8$ gives cost plus $2\lambda$ below $21/4$.

- At seventeen the letters $1,2,3$ miss sixteen. Here $\alpha_1+\alpha_3\ge1$, $\alpha_2\ge1/2$ and $\alpha_3\le M/2$. Five threes and one one cost at most $3M-1/2$. At nineteen the same letters miss $16,17,18$. Use at most six terms, each costing at most $M/2$ by the prime-order bound above.
- With $1,2,-1$ the targets are eleven at seventeen, twelve at eighteen, and $11,12,13$ at nineteen. The first two minima sum to at least one and the last is at least $1/2$. Use $d-t'$ negative ones for the target representative $t'$, each costing at most $M-1$.
- At eighteen the letters $1,7,13$ miss six and twelve. All three double outside the set, so each costs at most $M-1$. Take six ones or five ones and one seven.
- At twenty-two the sets of letters $1,6,11,17$ and $1,10,11,21$ both project to only three classes including zero modulo eleven. Here $11\nmid t$ since $2\mid t$, so both are excluded.
- With $1,2,3,-1$ use six negative ones at twenty-two for target sixteen, and seven or six at twenty-three for targets sixteen or seventeen. Each costs at most $M-3/2$ as follows by pairing one with three and doubling two.
- At twenty-three the letters $1,2,3,4$ miss twenty-one and twenty-two. Pair one with four and two with three for $M\ge2$. Use five fours and one extra term, of total cost at most $2M+1$ since $5\alpha_4\le2M$. The letters $\pm1,\pm2$ miss eleven and twelve. Use at most six terms of cost at most $2M/5$ each, again by the prime-order bound.
- At twenty-seven the letters $1,2,3,4,-1$ miss twenty-one. Use six negative ones, each costing at most $M-2$.

This proves fivefold coverage in both situations.

## 3. A stronger bound on small projections

We record a consequence for II. For every $16\le d\le29$ for which $A$ omits the target residue we have

```math
|A|-1\ge\lfloor d/4\rfloor.
\tag{3}
```

Suppose $|A|\le m=\lfloor d/4\rfloor$. The projection $A$ cannot be periodic. Indeed any nontrivial period would have index $D\mid d$ with $D\nmid t$, hence $D=8,9,11$ or $13$. Its image would have at most $\lfloor D/4\rfloor$ classes, fewer than allowed by Section 2. The index restriction also holds for a nontrivial period of any sum lying in $A$ and containing zero, since the period subgroup then lies in $A$.

Pair the full prefixes at $s$ and $1-s$, choosing a pair with total size greater than $d/4$ by integration as in the range proof. Their sum lies in $A$. If aperiodic it has size at least $m$. For a period of order $h>1$ we have $h\mid m$ in the orders just listed, except at $d=22,h=2$. Hence Kneser gives at least $h\lfloor m/h\rfloor=m$ points in the sum. In the exception the sum has at least four points in full cosets of order two, leaving at most one additional point in $A$. This gives at most three classes modulo eleven, already excluded. It follows that $|A|=m$.

The same calculation applies to any pair of subsets of $A$ containing zero of total size at least $m+1$, whenever their sum lies in $A$. Their sum must then equal $A$ and hence be aperiodic. Therefore the ordered minima argument for primes in Section 2 applies here too. In particular $M\ge(m-1)/2$ and the largest minimum satisfies $z\le2M/m$. Thus $0\le\lambda<(m+1)/2-d/8\le1/2$. Fivefold coverage is now impossible because

```math
5z+2\lambda<10(m-d/8-\lambda)/m+2\lambda\le21/4.
```

[The function `small_orders`](five.py) checks the divisors and this last affine inequality at the endpoints for each order.

## 4. Prefix inequalities

For $b$ a positive member of $S$ of positive limiting size through the cutoff let $D_b(v)=f(v)-f(v-b)$. As in [Section 4 of the two-window proof](GAPS.md), this is the normalized number of residues represented through $v$ modulo the actual member. For thresholds $v_i$ of total at most $x+b$ we will use

```math
\sum_i D_b(v_i)\le b.
\tag{4}
```

A strict failure gives a bounded quotient in which the sum of the corresponding prefix supports is aperiodic and misses $t$, by Kneser. At a budget equality trim a positive threshold by $o(N)$ to make the budget strict at integer level. When necessary use the trimmed prefix for every copy of that threshold, retaining the same limiting counts. In particular (4) holds with five full copies and any extra thresholds within budget, by Section 2. Here trim an extra threshold if necessary.

### Completion of I

Take the last element $b$ through half the cutoff, so $1/4\le b\le1/2$. Put $y=1-b$, $w=f(y)$. As in Sections 4–5 of the two-window proof, $w>1/Q-b/5$. If the gcd $g$ through $y$ does not divide $t$ then $g<5Q/(10-Q)\le35/3$ and the holes for multiples through $y$ in units of $g$ are less than $(Q/5-1)/2\le1/5$. Thus all larger multiples are present. Four terms cannot reach the target modulo $g$ since the remainder would be at least one in normalized units. Quotienting by the period gives an order $d\le g$ with $4(|A|-1)+2\le d$. We excluded two classes, so we need three classes with $10\le d\le11$. Ten divides $t$, hence $g=d=11$. The two nonzero minima are at least $y\ge1/2$. By (2) their maximum $z$ satisfies $z+\lambda<3-11/7-1/2=13/14$. This contradicts fivefold coverage since $5z+2\lambda<5$.

Thus $w\le\phi_x(y)$. The remaining hypotheses of the two-window proof hold with $k=5,q=7$, including its bound for a nondividing gcd through $b$. [The same exact rectangle check](five.py) verifies the conclusion on the two ranges separated by $36/7$, using seven terminal rectangles. This proves I.

### Prefixes in II

From now on $x=21/4$. As in [Section 3 of the sixth-band proof](SIX.md), for $0\le z\le1$,

```math
f(z)\le U(z)=\max\big(\phi_x(z),\ \phi_{5/4}(z)/8,\ \phi_{1/4}(z)/16\big).
\tag{5}
```

Indeed if the prefix gcd $g$ fails to divide $t$, then $g\ge8$. For $g<16$ four terms reach the target modulo $g$, since otherwise reducing by the period gives $4(|A|-1)+2\le d<16$. This is impossible for $d=8,9$ where $|A|\ge3$, or $d=11,13$ where $|A|\ge4$. For $g\ge16$ use five terms. Subtract their representatives and apply the prefix estimate to the remaining positive target divisible by $g$.

Put $L=7/24$, $H=7/16$. For $L\le b\le1/2$ write

```math
y=1-b,\qquad w=f(y),\qquad R=D_b(1),\quad T=D_b(y).
```

We have $w>1/8-b/5$ and for $b\ge3/8$ also $4w>5/8-b-U(1-2b)$ from (4) with five full copies and one through $y$. These imply $w>\beta y$ for the following choices. Each row asserts a further inequality $jR+lT\le b$ whenever $j+ly\le x+b$ and $b$ is in the indicated range.

| $(j,l)$ | Range | $\beta$ | Upper bound $Y$ on $y$ |
| --- | --- | --- | --- |
| $(3,3)$ | $L$ to $7/20$ | $11/130$ | $3/4$ |
| $(4,2)$ | $7/20$ to $11/28$ | $2/25$ | $13/20$ |
| $(3,4)$ | $7/20$ to $11/28$ | $2/25$ | $13/20$ |
| $(2,6)$ | $11/28$ to $H$ | $13/160$ | $61/100$ |
| $(4,3)$ | $H$ to $1/2$ | $1/16$ | $9/16$ |

The initial density bounds follow by convexity of $U$ and checking endpoints, splitting also at $3/8$. The prefix through $y$ has gcd one. Indeed the maximum of $\phi_x(Y)/2$ and the last two terms of (5) at $Y$ is at most $\beta Y$, which suffices by convexity and vanishing at zero. The functions `windows` and `mixed` in [the certificate](five.py) check these comparisons.

### Proof of the rows

Let $A,B$ denote the supports through $1,y$ respectively. We show that $jA+lB$ reaches the target in every bounded quotient. Thus (4) applies even with extra thresholds within budget. If the sum misses, reduce by its period to an order $d\nmid t$. Write $p=|A|-1$, $q'=|B|-1$. Then

```math
jp+lq'+2\le d.
\tag{6}
```

Whenever $A$ omits the target residue modulo $d$ we have the following preliminary lower bounds $p\ge p_0(d)$ and $q'\ge q_0(d)$.

- For $p_0$ take the maximum of $\lfloor d/8\rfloor$, two at $d=8,9$ or three above, and $\lfloor d/4\rfloor$ through order 29, by (2), (3) and Section 2.
- For $q_0$ start with $\max(1,\lfloor\beta d\rfloor)$ by generation and density. If a value $i=1,2$ is under consideration, exclude it if
  $Y(1+i/2-d\beta)\le1/8$.
  Indeed when $q'=i$ the nonzero minima sum to at least $iy/2$, by doubling or pairing as before. The holes for multiples through $y$ in units of $d$ would be less than $y(1+i/2-d\beta)\le1/8$. As this is below $y/2$, all later multiples are present. Five summands leave at least $1/4$ for multiples, giving a contradiction.

To sharpen the bounds pair the sublevels of either support, through $z=1$ or $y$, at $s,z-s$. Put $\eta=1/8$ or $\beta$ respectively. Choose the pair with sum of sizes greater than $2d\eta$ using $f(z)>\eta z$. Their sum $P$ lies in the chosen support and contains zero. If aperiodic, it gives the lower bound $\lfloor2d\eta\rfloor-1$ for $p$ or $q'$.

Otherwise let the index of its period be $D$. Replace one copy of the chosen support in $jA+lB$ by $P$. This smaller sum still misses $t$. Quotient by its period to order $E\mid D$, $E\nmid t$. The projected $P$ is aperiodic and has at least $\lfloor2E\eta\rfloor$ elements by Kneser, since the projected pair has total size greater than $2E\eta$. In every listed row $j\ge2$, so at least one full copy of $A$ still occurs after replacement. Its image in order $E$ therefore omits the target and (3) applies there too. It gives respectively

```math
\begin{aligned}
(j-1)p_0(E)+lq_0(E)+1+\lfloor E/4\rfloor&\le E,
\\ jp_0(E)+(l-1)q_0(E)+1+\lfloor2E\beta\rfloor&\le E .
\end{aligned}
```

Checking these inequalities for $E<13$ in the first case and $E<31$ in the second gives no possibility. Thus $D\ge13,31$ respectively.

In order $D$ the paired sum itself is aperiodic. Hence $|P|\ge(d/D)\lfloor2D\eta\rfloor$. The original support is aperiodic as a summand of the sum in (6), so it contains at least one more point than $P$. Since $\lfloor D/4\rfloor/D\ge4/19$ for $D\ge13$ with $D\nmid t$, we obtain

```math
p\ge\min(\lfloor d/4\rfloor-1,\lceil4d/19\rceil),
\quad
q'\ge\min(\lfloor2d\beta\rfloor-1,\lceil(2\beta-1/31)d\rceil).
```

For $d\ge62$ these give slopes at least $4/19$ and $2\beta-1/31$, contradicting (6) for each row. For $8\le d<62$ the function `mixed` checks these bounds together with the preliminary bounds and $d\nmid420$. All 215 order and row combinations contradict (6). This proves the rows.

## 5. An interval with no elements

Pass to a Hausdorff limit of the normalized elements of $S$ through the cutoff. Every argument about a point uses a sequence of actual members converging to it. Put $P=U(L)<1/64$ and abbreviate $v=f(1-2b)$, $u=f(1-3b)$. We claim that there is no point in $[L,H]$.

In the table a row $(j,l,h)$ means (4) with $j,l,h$ copies through $1,1-b,1-2b$ respectively. We omit trailing zeros. The budget is $j+l+h-x\le(1+l+2h)b$. The previous section supplies each row including the extra copies. Substitution of $R=\rho-w$, $T=w-v$, $D_b(1-2b)=v-u$ gives the indicated upper bounds on $\rho$.

| Range of $b$ | Rows | Bound on $\rho$ |
| --- | --- | --- |
| $L$ to $1/3$ | $(3,3,1)$ | $(b+2v+u)/3$ |
| $1/3$ to $11/32$ | $(3,3,1)$ | $(b+2P)/3$ |
| $11/32$ to $7/20$ | $(3,3,2)$ | $(b+v)/3$ |
| $7/20$ to $3/8$ | $(4,2),(3,4)$ | $3b/10+v$ |
| $3/8$ to $11/28$ | $(5,1),(3,4)$ | $5b/17+v$ |
| $11/28$ to $21/50$ | $(5,1),(2,6)$ | $2b/7+v$ |

In the second line $v\le P$ because the first line has already excluded the interval $[L,1/3]$. The last three lines use weights $(1/10,1/5)$, $(1/17,4/17)$ and $(1/7,1/7)$ respectively. Each bound is at most $1/8$ using (5) and convexity on its own interval, as checked at the endpoints by `windows`.

Suppose now that $b$ is the first point from $21/50$ through $H$. Any positive point $s\le1-2b$ lies in $[b/3,L/2]$. Indeed $2s<b$ and there are no points from $L$ up to $b$, so $2s<L$. Also $s<L/2$ implies $3s<3L/2=H$. If $3s<b$ we get $3s<L$. This is impossible because $s<L/3<b-L$ and multiples of $s$ cannot cross the empty interval. Hence $v\le L/2-b/3$. The argument also precludes limiting least element zero, by using multiples of the actual least element converging to an interior point of the gap. Thus $u=0$. Add the two rows $(5,1)$ and $(2,6,1)$, feasible since $b\ge21/50>5/12$. They give

```math
\rho\le2b/7+6v/7\le 2b/7+6(L/2-b/3)/7=1/8 .
```

This contradiction completes the claim.

## 6. Completion at the crossing

The gap implies either $H/2<a<L$ or $H<a\le1/2$. Indeed $H-L=L/2$ excludes smaller least elements by their multiples, and the second multiple excludes the rest up to $H/2$.

We use a consequence of concentration. A prefix occupying more than $d/4$ classes in **every** bounded modulus $d\nmid t$ reaches the target with five copies. Otherwise reduce by the period and use $5\lfloor d/4\rfloor+2>d$ for $d\ge8$. Such concentration holds if the prefix contains more than a quarter of the length of a fixed union of intervals in normalized mass there, since each class contributes at most the length divided by $d$. Endpoints and $o(1)$ adjustments do not affect this argument.

Suppose first there is no point from $H$ through $1/2$. Let $b$ be the last member through half the cutoff and $b'$ its successor. By (4) at $b'$ with five full copies and one through $1-b'$ we have

```math
a+b\ge b'\ge h=5/8-4P
```

since $f(1-b')\le P$. Thus $a\ge h-L>1/4$. The prefix through $1-a$ is supported on $[a,L]\cup[h,1-a]$ and has mass greater than $1/8-L/5$, by five full copies at $a$. The second interval must be present since the first contributes at most $P$. The total length is at most $1+L-2(h-L)-h$, less than four times the mass by `windows`. Hence this prefix has the stated concentration.

Otherwise let $e$ be the first point between $H$ and $1/2$. We have $1-2e<a$ since $a>H/2$. By five full copies and one through $1-e$ at $e$, the mass between $e$ and $1-e$ exceeds

```math
(5/8-e)/4-P>(1-2e)/4,
```

using $e\ge H$ and $P<1/64$. In particular $e<1/2$. Every prefix through at least $1-e$ has the stated concentration. This includes the prefix through $1-a$.

### Small least element

Suppose $H/2<a<L$. Use (4) at $a$, with successive thresholds $1,1-a,1-2a,1-3a$. If $a>1/4$ use the row $(3,2,2)$, within budget and valid by the concentration of the first two prefixes, which supply five summands. The three residue counts are nonincreasing by nesting and sum to $\rho$ since $1-3a<a$. Hence $\rho\le3a/7\le1/8$.

For $a\le1/4$ first use $(3,3)$, valid by the same concentration, to get $f(1-2a)>1/8-a/3\ge1/24$. The gcd through $1-2a$ is one by (5) and the prefix estimate, since at $1-H$ even the largest bound for a gcd at least two is below $1/24$. Now use $(2,2,2,2)$. Its budget holds because $8-13a\le x$. In an aperiodic obstruction of order $d$, each of the first four summands has more than $d/4$ classes and each of the next two has at least two. But $4\lfloor d/4\rfloor+4>d$. Thus (4) applies. The counts telescope since $1-4a<a$ and give $\rho\le a/2\le1/8$.

### Remaining least elements

Suppose $H<a\le1/2$, so $e=a$. We use the adjustable modulus idea of [ChanTinPing, supplement S2](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=6). There can be no point $b$ with $(x-6a)/5\le b\le3/4$. Indeed put $T_0=(x+b)/6\le1$. Then $T_0-b\le a$ and $T_0>1-e$. Six prefixes through $T_0$ are within budget and have the required concentration, so (4) gives $6f(T_0)\le b$. But $f(T_0)\ge\rho-(1-T_0)>b/6$.

Using $b=a$ gives $a<x/11$. All points through $1-a$ therefore lie between $a$ and $(x-6a)/5$. With $w=f(1-a)$, the repeated-sum endpoint bound [ChanTinPing, Lemma 4.4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) on eleven summands gives $w\le(6/5)(x/11-a)$. With $(4,3)$ at $a$ we have

```math
4\rho\le a+w\le a+(6/5)(x/11-a)<1/2
```

by $a\ge H$. This finishes II at the crossing.

## 7. Restoring the original cutoff

In II we are left with Type 1 or Type 2 through $N_0$. Use units of $N_0$ and let $s$ be the limiting ratio $N/N_0\in[7/8,21/20]$ for the actual cutoff. Write $x_0=21/4$ and return to $x=x_0/s$.

**Type 1.** Let $\alpha$ be the minimum in class $u$. We have

```math
\alpha\ge1/2,\quad \alpha+\lambda<5/8,\quad
j\alpha+2\lambda\ge x_0,\quad j=9\text{ or }10.
```

Thus $\lambda<1/8$ and all missing multiples through the crossing cutoff occur below $s$ in the limit. Any additional class $vu$ at the actual cutoff would reach the target too cheaply, except possibly $v=2$ for $j=10$. Indeed take $\lfloor j/v\rfloor$ copies and $j\bmod v$ ones, or two copies for $v=10,j=9$. The comparison even at $s=21/20$ is checked in `supports`. In the exceptional class with minimum $\beta$ we have $5\beta+2\lambda\ge x_0$, so it contributes at most $2\lambda/5$ in units of eleven. The total count divided by $N_0$ and multiplied by eleven is at most

```math
2s-\alpha-\lambda+2\lambda/5\le2s-x_0/10 .
```

This gives $V_{11}(x)$ after rescaling.

**Type 2.** Write $\alpha,\beta$ for the minima in $u,2u$ respectively. Then

```math
M+\lambda<11/8,\qquad
12\alpha+2\lambda\ge x_0,\qquad
6\beta+2\lambda\ge x_0.
```

Thus $M+\lambda/2\ge21/16$, giving $\lambda<1/8$ and $\alpha<1/2$. Once more `supports` checks that no class $vu$ for $3\le v\le12$ can occur through the actual cutoff. If $s\ge\beta$, the count in units of thirteen is at most $3s-M-\lambda\le3s-x_0/4$. For $s<\beta$ use $2s-\alpha-\lambda\le2s-x_0/12\le3s-x_0/4$, since $s\ge7/8$. This proves (1).
