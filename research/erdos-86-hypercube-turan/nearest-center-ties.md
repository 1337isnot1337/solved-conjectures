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

Flagging exactly two nearest centers is what decouples the choices made in the different Johnson slices. The density bound would give a counterexample to Erdős #86 if a center family made its right-hand side uniformly greater than one half. A fixed list of centers cannot do this. For any fixed pair with difference size $d$, an even uniform vertex ties their distances with probability $O(d^{-1/2})$ by the central binomial coefficient bound, with at most a factor two from parity conditioning. Summing the size-weighted contributions gives $\mathbb E b(y)=O(\lvert C\rvert^2\sqrt n)$. Also the nearest distance averages at most $n/2$ by comparison with any one center.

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
