# A whole-cube construction from nearest-center ties

The [three-layer density gain](middle-three-layers.md) cannot be inserted into the alternating construction with a repair confined to the next edge layer. A nearest-center rule gives a way to use the same exchange rectangles across the whole cube. It reduces the density question for this construction to the geometry of nearest-center ties.

Let $C$ be a nonempty set of even vertices of $Q_n$, let $f(x)=d(x,C)$, and let $M(x)$ be the set of centers at that distance. For an even vertex $y$, define $b(y)=d(c,d)$ if $`M(y)=\{c,d\}`$ and $d(c,d)\ge8$. Put $b(y)=0$ otherwise. There is a square-free spanning subgraph of $Q_n$ of density at least
```math
\frac{\mathbb E_{y\text{ even}}f(y)}{n}
+\frac{2}{81e}\frac{\mathbb E_{y\text{ even}}b(y)}n.
```

## Construction

At an even vertex the unmodified rule retains the directions toward one of its nearest centers. Here a direction is toward a center when its bit differs from the center's bit. This rule retains $f(y)$ directions. Every retained edge at $y$ has other endpoint of distance $f(y)-1$ from $C$, by the triangle inequality and the chosen center.

Partition the eligible tie vertices by their two nearest centers $c,d$ and their fixed bits outside the difference set $D$ of those centers. Write $\lvert D\rvert=2k$. The even vertex in each part is indexed by the $k$-subset $X$ of $D$ on which it differs from $c$. On these coordinates it differs from $d$ exactly on $D\setminus X$. The consistent bits outside $D$ are fixed in that part.

On the full Johnson slice of $k$-subsets of $D$, repeat the random-ball selection in the three-layer proof with radius $s=\lfloor k/4\rfloor$. The same estimates hold because $s/(k-s+1)\le1/3$ and $(k-s)/(s+1)\le3$. Each $X$ is good with probability at least $8/(81e)$. At an eligible vertex with a good $X$ and auxiliary Johnson center $Z$, retain the directions in $X\cap Z$ and in $D\setminus(X\cup Z)$, together with the coordinates outside $D$ which differ from both nearest centers. Use the unmodified rule at all other vertices. The extra degree of a good vertex is $k-2s\ge\lvert D\rvert/4$. Averaging over the auxiliary selections proves the claimed density if the graph is square-free.

Suppose there were a full square. Its two even vertices $y,y'$ have the same value of $f$, since a shared odd neighbor has distance exactly one less than each of them. The two directions at an even corner cannot both be toward the same nearest center. Otherwise that center is two steps closer at the opposite even corner, contradicting equality of distances. Thus both even corners use the modified rule.

At $y$, the two directions must consist of one $i\in X\cap Z$ toward $c$ and one $j\in D\setminus(X\cup Z)$ toward $d$. Flipping these two bits leaves the distance to each of $c,d$ unchanged. Therefore both are also nearest centers at $y'$, and, since $y'$ uses the modified rule, it has exactly these two nearest centers. The fixed bits outside $D$ have not changed. Its Johnson vertex is $X-i+j$. That vertex is outside the auxiliary union of balls by the three-layer argument, so it cannot be good. This contradiction proves square avoidance.

Flagging exactly two nearest centers is what decouples the choices made in the different Johnson slices. The density bound originally suggested looking for a center family that would make its right-hand side uniformly greater than one half. The half-crossing estimate below rules this out for the chosen radius, including correlated center families. For comparison, a fixed list of centers already gives a direct obstruction. For any fixed pair with difference size $d$, an even uniform vertex ties their distances with probability $O(d^{-1/2})$ by the central binomial coefficient bound, with at most a factor two from parity conditioning. Summing the size-weighted contributions gives $\mathbb E b(y)=O(\lvert C\rvert^2\sqrt n)$. Also the nearest distance averages at most $n/2$ by comparison with any one center.

## The radius used above cannot give a fixed density gain

Let $g(y)$ be the number of downward crossing edges at $y$ from the [parity calculation](nearest-center-parity.md#crossing-edges-and-parity). The total number of directions toward one or more nearest centers is $f(y)+g(y)$. Write $I_e,I_o$ for the sums of $f$ over the even and odd vertices, and $B_e,B_o$ for the corresponding sums of $g$. With $E=n2^{n-1}$, the identities there give

```math
I_e+\frac{B_e}{2}-\frac E2
=\frac12\left(\frac{B_e-B_o}{n-1}-B_o\right)
\le \frac{E}{2(n-1)}.
```

In particular any rule with retained degree at each even vertex at most $f(y)+g(y)/2+C$ has density at most $1/2+1/(2(n-1))+C/n$, for $n\ge2$. This bound does not require square avoidance.

At an exactly-two tie with difference set of size $2k$, the crossing quantity is $g(y)=k$. The modified rule above adds $k-2\lfloor k/4\rfloor\le k/2+2$ edges at any good tie vertex and adds none elsewhere. Thus for every choice of centers and every auxiliary Johnson-ball configuration, the actual density is at most $1/2+1/(2(n-1))+2/n$. The lower expression with coefficient $2/(81e)$ also cannot exceed one half by a fixed amount, since $b(y)=2g(y)$ at eligible vertices and $4/(81e)<1/2$. Correlating the centers alone cannot remove this obstruction to the fixed-radius rule.

## The boundary needed for a different exactly-two rule

Consider any square-free rule retaining only directions toward nearest centers at the even vertices. At ineligible vertices restrict it to directions toward one center. At eligible vertices with exactly two nearest centers $c,d$, allow an arbitrary selection from their union. Let $D_e$ be the total of $g$ over the eligible vertices. As above, fix the two centers and the exterior bits, and let $T$ be the eligible vertices in this section of the Johnson graph on $k$-subsets of their difference set. Let $\partial T$ count the exchanges from $T$ to the rest of that Johnson graph.

At an eligible $X$, let $A\subseteq X$ and $B\subseteq D\setminus X$ be the respective retained directions within the difference set. Relative to the degree $f$, its gain is at most $|A|+|B|-k$. Each pair in $A\times B$ selects an outgoing exchange. Their number is at least $k(|A|+|B|-k)$, because $|A|,|B|\le k$. A Johnson edge inside $T$ can have at most one outgoing selection along it. Selecting both would retain the four cube edges of the exchange square at its two even vertices. On the boundary there can be one selection per edge. Since there are $|T|k^2$ exchanges out of all vertices in $T$ before testing eligibility of their neighbors, this gives

```math
\sum_{X\in T}\bigl(\deg_H(X)-f(X)\bigr)
\le \frac{k|T|}{2}+\frac{|\partial T|}{2k}.
```

Consequently

```math
e(H)\le I_e+\frac{D_e}{2}+\sum_T\frac{|\partial T|}{2k_T}
\le \frac E2+\frac{E}{2(n-1)}
   -\frac{B_o+B_e-D_e}{2}+\sum_T\frac{|\partial T|}{2k_T}.
```

This bound holds without choosing Johnson balls. An exchange from a section that uses all the exact nearest pairs of its eligible type can leave that section only by reaching a larger nearest list. Indeed, the distance to both specified centers is unchanged under the exchange. If a different center became strictly closer at the other even endpoint, it would be at least two closer by parity, so it already would have been nearest at the starting endpoint. Thus both specified centers are nearest at the other endpoint too. In a section with no such boundaries, the total gain is at most half of its crossing quantity. Any fixed excess by a different exactly-two rule would need the weighted boundaries to outweigh the crossing penalty in the displayed bound.

## Paying all boundaries for exactly-two rules

For any center family, a square-free rule of the preceding kind has density at most $1/2+O(1/n)$. There is no bound on the largest nearest list. We may restrict attention to eligible pairs at separation at least eight. At a pair of separation less than eight, deleting at most three edges at that even vertex restricts the rule to directions toward one center and keeps it square-free.

Consider a boundary exchange from an eligible vertex $y$ with pair $c,d$ to a vertex $y'$ with a larger nearest list. Write $2k=d(c,d)$ and $G=g(y')$. The two exchanged directions must be singleton mismatches for $c$ and $d$ at $y'$. No nearest center at $y'$ can mismatch both exchanged bits, since it would become closer at $y$. Every center mismatching exactly one stays nearest at $y$. The only such centers are $c,d$, one in each direction.

At $y'$ let $m_c$ be the number of singleton mismatch directions for each center $c$ of its list. Put $M=\sum_c m_c$. For a pair $c,d$ there can be at most $m_c m_d$ boundary records arriving at $y'$. Set

```math
\Lambda=\frac{M^2-\sum_c m_c^2}{G}
```

at vertices receiving boundary records. Both its numerator and denominator are positive there. For each record pay $\min(1/(2k),1/\Lambda)$ at $y'$. The total payment at that even vertex is at most $G/2$ by the bound on the number of records for each pair.

Let $H$ count the exterior directions that mismatch some nearest center at $y'$ but match both $c,d$. The union of the mismatches of $c,d$ has size $f(y')+k$, hence $G=k+H$. Write $x=m_c+m_d$. Inside the difference set there is exactly one mismatch from $c,d$ in each direction. Outside it, singleton mismatches from centers other than $c,d$ number at most $H$. Thus $x\le2k$ and $M\le x+H$.

Take any third center in the nearest list at $y'$. It is two farther at $y$ than $c,d$, since it matches both exchanged directions at $y'$. Its exterior mismatches number at most $f(y')-k+H$. Its mismatches inside the difference set at $y$ therefore number at least $k+2-H$. The exchange removes two, so at $y'$ there are at least $k-H$ such mismatches, none of which can be a singleton mismatch from $c$ or $d$. This proves $x\le k+H$. We have obtained

```math
\Lambda\le\frac{x^2/2+2xH+H^2}{k+H}.
```

Indeed, $M\le x+H$ and $m_c^2+m_d^2\ge x^2/2$. If $H=0$, the bound $x\le k+H$ gives $\Lambda\le2k$, so the whole record is paid at the even vertex.

For $H>0$, spread the unpaid part of the record equally among the $H$ exterior directions. In such a direction, pay it to the edge $yz$ where $z$ is obtained by the exterior flip. The distances to $c,d$ increase by one. At least one additional center that was nearest at $y'$ mismatches this exterior bit, and its distance from $y$ decreases from $f(y)+2$ to $f(y)+1$. No center can be closer at $z$. By parity it would be at most $f(y)-1$ away, and hence nearest at $y$, whose only nearest centers are $c,d$. Thus $z$ is odd, $f(z)=f(y)+1$, and its nearest list contains $c,d$ and at least one additional center. The edge $zy$ is downward and its smaller list consists of exactly $c,d$.

We bound the payments received by each such odd edge. Fix it and write $q=|M(z)|-2$. Its contribution to $g(z)/2$ is $q/[2(q+2)]$. Every boundary record paying this edge comes from one of the $k^2$ exchanges at its even endpoint $y$. With $t=H/k$, the payment from a single record is

```math
\frac{1}{k^2}\frac{(1-2k/\Lambda)_+}{2t}.
```

For $q\ge2$ it is enough to bound this by $1/(4k^2)$. Using $x\le k+H$ gives $\Lambda/k\le A(t)=1/2+5t/2+t^2/(1+t)$. For $t\ge2$ the factor after $1/k^2$ is at most $1/4$. For $0<t<2$ use $A(t)(1-t/2)\le2$. After clearing denominators this is equivalent to $6-3t-8t^2+7t^3\ge0$. With $u=t-1$, the left side is $2+2u+u^2(13+7u)$, which is nonnegative for $u\ge-1$. This gives the desired per-record bound, and the whole edge receives at most $1/4\le q/[2(q+2)]$.

When $q=1$, let $e$ be the unique third nearest center at $z$. Every record paying this edge has $e$ nearest at its $y'$, since it needs a center realizing the exterior mismatch. Let $a,b$ be the numbers of mismatches of $e$ at $y$ within the two groups of size $k$ in the difference set. There are at most $ab$ exchanges contributing to this edge, since they must flip two mismatches of $e$. If $a+b\le k+2$, their total payment is at most $(k+2)^2/(16k^2)\le9/64<1/6$, using the per-record bound and $k\ge4$. If $a+b>k+2$, then $x\le2k-a-b+2<k$, since $e$ still has $a+b-2$ mismatches on the difference set at $y'$. The bound on $\Lambda$ gives

```math
\Lambda/k\le\frac{1/2+2t+t^2}{1+t}<1+t.
```

The factor after $1/k^2$ is then at most $(t-1)_+/[2t(t+1)]\le1/8$. Since there are at most $k^2$ records, their total is at most $1/8<1/6$. The odd edge again receives no more than its contribution to $g(z)/2$.

We have distributed the full weighted boundary with load at most $g(y')/2$ on ineligible even vertices and at most $g(z)/2$ on odd vertices. Summing gives

```math
\sum_T\frac{|\partial T|}{2k_T}\le\frac{B_o+B_e-D_e}{2}.
```

The preceding degree bound now gives density at most $1/2+1/(2(n-1))$ for the eligible separations of at least eight. Restoring the options at the smaller separations costs at most $3/n$. This closes arbitrary exactly-two choices within the nearest-center approach. A different rule could still use multiple nearest centers at vertices with three or more nearest centers.

The unrestricted class of downhill subsets is as broad asymptotically as Erdős #86 itself. In dimensions $n=2^m$, use the [extended Hamming code](hamming-center-templates.md) as the even center family. If an even vertex $y$ is outside the code, its syndrome $h$ is nonzero. For every direction $i$, choose $j=i+h$. The even vertex $y+e_i+e_j$ belongs to the code and has distance two, which is the minimum distance to the code. Thus every direction is toward a nearest center at $y$. Only the $1/n$ fraction of edges incident to codewords is lost when treating an arbitrary graph as a downhill subset. Each noncenter even vertex in this example has $n/2$ nearest centers, leaving the many-center case essential.

## Pairwise-intersecting direction choices

At an even vertex $y$, associate to each retained direction the subset of its nearest centers toward which that direction moves. If these subsets intersect pairwise at every even vertex, the graph has at most two retained edges on every coordinate square. Indeed, any square with at least three retained edges has one even corner retaining both of its edges. A center in the intersection is two steps closer at the opposite even corner. The intervening odd vertices are one step closer than the first even corner, so both are above the opposite even corner in distance to the center set. Its two edges on the square cannot be selected, because selection at an even vertex goes only toward a nearest center. This contradicts having at least three edges. Averaging over all squares gives density at most one half.

In particular, choosing only directions toward strictly more than half the nearest centers cannot yield a counterexample, even if the nearest list is unbounded. More generally, in any square-free downhill rule a three-edge square requires two retained directions with disjoint nearest-center subsets at its two-edge even corner. This gives a necessary source of any density excess: the number of such pairs must be at least four times the density excess times the total number of squares.

## Independent random centers do not suffice for exactly-two modifications

Fix $0\lt\alpha\lt1/2$ and choose each even vertex as a center independently with probability $p_n=2^{-n h(\alpha)+o(n)}$, where $h$ is binary entropy. This center distribution cannot give a fixed excess by the rule above, even if every exactly-two tie vertex were allowed to keep the full union of its two sets of directions toward the nearest centers. The bound below concerns these degree capacities and needs no square-avoidance assumption.

Write $R$ for the nearest distance at an even root. The capacity at that root, divided by $n$, is
```math
U=\frac Rn+\frac{d(c,d)}{2n}\,\mathbf 1_{M=\{c,d\}}.
```
Set $U=1$ if there are no centers. This happens with vanishing probability. The standard binomial entropy estimate, applied separately to even radii, shows $R/n\to\alpha$ in probability, since the expected center count in the ball of radius $rn$ tends exponentially to zero for $r\lt\alpha$ and grows exponentially for $\alpha\lt r\lt1/2$.

For even $r$, let $N_r=\binom nr$ be the shell size and $B_r=N_r+N_{r-2}+\cdots$ the even ball size. Conditional on an exactly-two tie at radius $r$, its two centers are distinct uniform elements of that shell. Thus the conditional mean of $d(c,d)/(2n)$ is $(r/n)(1-r/n)N_r/(N_r-1)$, by counting expected intersections of two uniform $r$-subsets and conditioning away equality.

The probability of exactly two nearest centers at a particular radius $r$ is
```math
\binom{N_r}{2}p_n^2(1-p_n)^{B_r-2}.
```
Put $\Lambda_r=-B_r\log(1-p_n)$ and $\ell_r=\Lambda_r-\Lambda_{r-2}$. The displayed probability is at most $(1+o(1))\ell_r^2 e^{-\Lambda_r}/2$, uniformly in $r$. On the interval $[\Lambda_{r-2},\Lambda_r]$ the integral of $t e^{-t}$ is at least $e^{-\Lambda_r}\ell_r(\Lambda_r+\Lambda_{r-2})/2$. Hence the tie probability at radius $r$ is bounded by $(1+o(1))$ times that integral multiplied by $(B_r-B_{r-2})/(B_r+B_{r-2})$.

For any sequence with $r/n\to\alpha$, the ratio $B_{r-2}/B_r$ tends to $q=(\alpha/(1-\alpha))^2$. The ratios of successive binomial terms two steps down tend to $q$, and, in a fixed neighborhood of $\alpha$, they are bounded above by a fixed constant less than one. Summing the dominated geometric series proves the limit for ball sizes. The integration intervals for different radii are disjoint and $`\int_0^\infty t e^{-t}\,dt=1`$. Using concentration of $R/n$ and letting the neighborhood of $\alpha$ shrink gives
```math
\mathbb E U
\le \alpha+\alpha(1-\alpha)\frac{1-q}{1+q}+o(1)
=\frac12-\frac{8(1/2-\alpha)^3}{1+4(1/2-\alpha)^2}+o(1).
```

The spatial average of $U$ over even roots is concentrated. For completeness, truncate the observations at a radius $(\alpha+\eta)n$ for fixed small $\eta\gt0$ with $2h(\alpha+\eta)-h(\alpha)-1\lt0$. Set the truncated amount to one if its ball has no center. It bounds the true amount and agrees with it except on a vanishing-probability event at a fixed root. For two independent uniform even roots, the expected size of the intersection of their truncated balls is $B^2/2^{n-1}$, where $B$ is the ball size. The covariance of the truncated amounts at fixed roots is at most twice $p_n$ times the intersection size in absolute value. Indeed, resampling the indicators in that intersection separately for one root decouples the variables, and with probability at most this bound it changes at least one indicator. The resulting variance of the spatial average tends to zero by the chosen entropy inequality.

Thus with probability tending to one this independent center model has an upper capacity strictly below one half. Correlated center families or rules using three or more nearest centers are outside this estimate.
