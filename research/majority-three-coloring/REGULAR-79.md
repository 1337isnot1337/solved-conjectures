# Majority choice from lists for two pairs of consecutive degrees

**Theorem.** In a finite loopless digraph with at most one arc in each direction between two vertices, suppose one of the following holds.

* Every outdegree is 79 or 80 and every indegree is at most 80.
* Every outdegree is 81 or 82 and every indegree is at most 82.

Give each vertex a list of three distinct colors. It is possible to choose a listed color at each vertex so that no vertex agrees with more than half its outgoing neighbors.

The [Lean theorem](../../lean/Conjectures/MajorityRegular/ListGraph.lean) is `RegularMajority.ListBound.list_window`. Its parameter `Window` selects the first or second pair. The [independent checker](check_regular_79.py) uses exact rational arithmetic and integer tables. No output from the checker enters Lean.

## Two estimates for a pivotal event

Set $s=39$ or $40$ respectively and $M=2s$. Keep any $M+1$ outgoing neighbors at each vertex. Restoring the optional last neighbor raises the allowed number of matches from $s$ to $s+1$.

Draw one of three labels independently and uniformly at each vertex. Each list identifies the labels with actual colors. A test specifies a vertex and one color in its list. Its eligible trials are the retained successors listing that color. A violation occurs when the center and at least $s+1$ active trials have the prescribed color. Two tests that disagree at a common position disagree at **every** common position. This fact will let us erase trials while preserving an exact count.

A system $S$ includes some tests, each with an arbitrary subset of its eligible trials active. Write $Z(S)$ for its number of surviving draws. A pivotal event for an absent test forces its center and one additional eligible trial to hit, and requires exactly $s$ hits among $m$ other eligible trials. By induction on the number of included tests we bound its mass among survivors by $w_m Z(S)$.

```math
 X=12500/10^7,\qquad
 Y=\begin{cases}2770/10^7 & s=39,\\2700/10^7 & s=40,\end{cases}
 \qquad P=(1-X)^{-1},\quad Q=1+YP,\quad L=131/125,\quad \rho=173/200 .
```

Write $b(n,j)=\binom nj 2^{n-j}/3^n$ and $F(n,j)=\sum_{i=0}^j b(n,i)$. For a row with $d$ marks let $n=m-d$ and $r=s-d$. The weights on the unmarked trials are

```math
 g_0=0,\qquad
 (n-j)g_{j+1}=1+2jg_j\quad(0\le j\lt r),\qquad
 g_j=0\quad(j\gt r).
```

Equivalently $g_{j+1}=F(n,j)/((n-j)b(n,j))$ for $0\le j\lt r$. Put $w_m=0$ for $m\lt s$. For $s\le m\le M-2$, take $d=19$ and put $w_m$ equal to the next strictly larger multiple of $10^{-7}$ above

```math
 \frac{b(m,s)}{9F(m,s)}L^{21}\big(1+n g_r(L-1)\big).
```

In the final two rows take $d=0$ and use the following values. The penultimate column rounds the required bound up to multiples of $10^{-12}$.

| $s$ | $m$ | $K_m$ | Required bound at most | $w_m$ |
| ---: | ---: | ---: | ---: | ---: |
| 39 | 77 | 35 | 0.000223603304 | 0.000224 |
| 39 | 78 | 31 | 0.000276841709 | 0.000277 |
| 40 | 79 | 38 | 0.000206805939 | 0.000210 |
| 40 | 80 | 35 | 0.000261733146 | 0.000270 |

The sums of the $w_m$ are $0.0012479$ and $0.0011615$ respectively. [ListPrices](../../lean/Conjectures/MajorityRegular/ListPrices.lean) uses the denominator $80!$ for the shift, checks the recurrence and $0\le g_j\le g_r$, and proves for every $0\le m\le M$

```math
 w_m\le Y\rho^{M-m},\qquad
 \sum_{i=0}^m w_i\le X\rho^{M-m},\qquad
 P^2 Q^{2(M+2)}\le L.
```

Activating $q$ trials successively in an absent test bounds the total mass of its violation among survivors by $X\rho^{M+1-q}Z(S)$ for $q\ge1$. With no trials the mass is zero. Dropping an included test therefore costs at most a factor $P$ in survival. Deactivating one trial costs at most $Q$ since every new draw witnesses a pivotal event in the system with that test omitted. Both uses of the inductive bound are on strictly smaller systems.

To align a position to a primary prescription, deactivate all conflicting trial occurrences there and drop the tests with a conflicting center there. At most two tests centered there and at most two trials per incoming arc conflict. Thus one alignment costs at most $L$.

Use the [weighted crossing argument](REGULAR-PIVOTAL.md#weighted-crossing). For a uniform set of $d$ marked trials, align the marks and both forced sites. Let $j$ count unmarked hits and set $f(j)=1+2jg_j-(n-j)g_{j+1}$. If for each choice of marks the sum of $f$ over surviving draws of the aligned system is at most $R$ times their number, the crossing argument gives the required pivotal bound provided

```math
 \frac{b(m,s)}{9F(m,s)} L^{2+d} R\le w_m.
```

For $s\le m\le M-2$ the [ordinary cost estimate](REGULAR-PIVOTAL.md#cost-of-the-weight) gives $R=1+n g_r(L-1)$. We prove $R=1+K_m(L-1)$ for the final two rows.

## Transfer for a single conflicting occurrence

Now $m=M-1$ or $M$ and $n=m$. Write $T$ for the $m$ trials. At $v\in T$ let $`A=T\setminus\{v\}`$ and let $j(c)$ count hits of a draw $c$ in $A$. Fix the labels off $v$. The contribution of $v$ to $f-1$ is $2g_{j+1}$ on the hit and $-g_{j+1}$ on either miss. If the hit survives, every missing alternative survives after alignment at $v$, and the sum over surviving labels equals $g_{j+1}$ times the number of missing alternatives. If the hit fails, the sum is nonpositive.

Perform this alignment one conflicting occurrence at a time. For one step, let $S'$ be the system immediately before it with the triggering test omitted. Newly surviving draws belong to a secondary event $E$ that requires survival in $S'$ and either a whole violation of the triggering test, for a center, or a pivotal event for that test, for a trial. Write $W$ for the intersection of $A$ with its forced sites and active trials. We need

```math
 m\sum_{c\in E} g_{j(c)+1}\le K_m B. \tag{1}
```

With $q$ active trials for a whole event or $q$ previous trials for a pivotal event, the inductive budgets for $B$ are respectively $X\rho^{M+1-q} Z(S')$ and $Y\rho^{M-q} Z(S')$. The discounts are needed as we remove positions.

For each $x\in A$, remove $x$ from $A$ and $W$ to form the next comparison. Align $x$ in $S'$ and erase it from the secondary trials if present. A primary hit in $E$ can be redrawn at $x$ with any label in the new event $E_x$. Indeed, the hit contributes no secondary match because the tests disagree at $v$ and hence everywhere they overlap. Erasure preserves the exact secondary count on those draws. If $x$ is a secondary forced site, a primary hit is impossible and we can use the empty event. Outside $W$, every draw in $E$ also stays in $E_x$.

The new budget is $LB$ outside $W$ and $\rho LB$ inside it. This follows from the alignment cost and the discount for one fewer trial. The omitted test stays absent, so all recursive estimates use strictly smaller systems. [ListEvents](../../lean/Conjectures/MajorityRegular/ListEvents.lean) carries out this argument.

## Integer plans

Choose a row of this table by $m$ and the initial $w=|W|$. Let $h$ be the upper endpoint of its width interval. Keep that plan for the entire comparison. The three payments $a_d$ are in units of $10^{-4}$ and the five reserves $r_i$ are in thousandths. All other payments vanish.

| $m$ | Width | $a_0$ | $a_5$ | $a_{14}$ | $r_{s-6},\ldots,r_{s-2}$ |
| ---: | ---: | ---: | ---: | ---: | --- |
| 77 | 0–5 | 22100 | 72600 | 119000 | 0, 0, 14, 316, 624 |
| 77 | 6–16 | 28600 | 63000 | 145000 | 0, 0, 0, 0, 281 |
| 77 | 17–76 | 45000 | 38700 | 210200 | 0, 0, 0, 0, 0 |
| 78 | 0 | 20720 | 77100 | 98500 | 30, 137, 405, 989, 956 |
| 78 | 1–2 | 20920 | 75580 | 103200 | 0, 46, 242, 745, 850 |
| 78 | 3–5 | 21190 | 74150 | 110050 | 0, 0, 91, 469, 711 |
| 78 | 6–10 | 26200 | 67900 | 121400 | 0, 0, 0, 186, 519 |
| 78 | 11–20 | 34800 | 56900 | 142300 | 0, 0, 0, 0, 237 |
| 78 | 21–77 | 36900 | 49000 | 193300 | 0, 0, 0, 0, 0 |
| 79 | 0–6 | 28487 | 64457 | 132826 | 0, 0, 0, 228, 562 |
| 79 | 7–20 | 40449 | 48009 | 168281 | 0, 0, 0, 0, 188 |
| 79 | 21–78 | 61995 | 18381 | 232146 | 0, 0, 0, 0, 0 |
| 80 | 0–3 | 21588 | 73675 | 114218 | 38, 0, 116, 544, 758 |
| 80 | 4–10 | 26300 | 66759 | 131192 | 0, 0, 0, 155, 496 |
| 80 | 11–23 | 34192 | 55173 | 159624 | 0, 0, 0, 0, 164 |
| 80 | 24–79 | 48773 | 33767 | 212154 | 0, 0, 0, 0, 0 |

At depth $d$ there are $n=m-1-d$ sites left. Use $j$ for their number of primary hits and $w$ for their current intersection size. Start at $G_{14}(j)=C_{14}(w)=a_{14}$. For $d=13,\ldots,0$ first compute

```math
 M_d(j)=
 \begin{cases}
 G_{d+1}(j) & j+d\ge s-1,
 \\ \lfloor G_{d+1}(j)\,r_{j+d}/1000\rfloor & d=10,\quad s-6\le j+d\le s-2,
 \\ 0 & \text{otherwise}.
 \end{cases}
```

Put $H_d(j)=3G_{d+1}(j)-2M_d(j)$. Define

```math
 \begin{aligned}
 G_d(j)&=a_d+\left\lfloor
 \frac{jH_d(j-1)+(n-j-h)_+ M_d(j)}{n}\right\rfloor,
 \\ C_d(w)&=a_d+\left\lceil
 \frac{L\big((n-w)C_{d+1}(w)+w\rho C_{d+1}(w-1)\big)}{n}
 \right\rceil .
 \end{aligned}
```

Here $z_+=\max(z,0)$. Ignore terms of multiplicity zero. The lower bound uses the initial upper width $h$ throughout. The cost keeps track of each remaining intersection size $w$.

For the first recurrence fix all labels off one site $x$ and let $i$ be the number of primary hits off $x$. If the original hit is present, $E_x$ contains all three labels. Their total weight $3G_{d+1}(i)$ covers $H_d(i)$ for that hit and $M_d(i)$ for each of at most two original misses outside $W$. Without the hit, each eligible miss covers its own charge because $0\le M_d(i)\le G_{d+1}(i)$. On summing over choices of $x$, a draw with $j$ hits has $j$ hit positions and at least $(n-j-h)_+$ eligible misses.

For the second recurrence, $n-w$ choices retain width $w$ and cost $L$, while $w$ choices leave width $w-1$ and cost $\rho L$. Thus by backward induction

```math
 \sum_{c\in E}G_d(j(c))\le C_d(w) B .
```

The base uses $|E|\le B$. At each earlier depth apply the next bound to each $E_x$, average over the $n$ sites and add $a_d|E|\le a_d B$.

[ListPlans](../../lean/Conjectures/MajorityRegular/ListPlans.lean) checks $C_0(w)\le10000K_m$ for every initial width and $G_0(j)\ge10000m g_{j+1}$ for $0\le j\lt s$. For $j\ge s$ the required weight vanishes. This gives (1) in [ListTransfer](../../lean/Conjectures/MajorityRegular/ListTransfer.lean).

## Summing the costs

Write $Z_g(S)$ for the sum of $g_{j(c)+1}$ over survivors of the system $S$ at one fixed site $v$. For each relaxation $S\to R$ of price $p$,

```math
 Z(R)\le p Z(S),\qquad
 m\big(Z_g(R)-Z_g(S)\big)\le K_m(p-1)Z(S).
```

Indeed $Z(S')\le P Z(S)$. Apply (1) to the new survivors using $XP=P-1$ for a drop or $YP=Q-1$ for a deactivation. For successive prices $p,q$ the increments combine by $(p-1)+p(q-1)=pq-1$. Thus [ListFlux](../../lean/Conjectures/MajorityRegular/ListFlux.lean) bounds the complete alignment by the same two inequalities at price $L$.

Summing over the $m$ sites cancels the factor $m$ in (1). This proves the rate bound $1+K_m(L-1)$. Substitution gives the penultimate column of the first table,

```math
 \frac{b(m,s)L^2}{9F(m,s)}\big(1+K_m(L-1)\big)\le w_m.
```

This closes the [pivotal induction](../../lean/Conjectures/MajorityRegular/ListInduction.lean). Starting from the empty system, every addition of a test keeps at least a fraction $1-X\gt0$ of the surviving draws. Taking all tests with all eligible trials therefore gives the claimed coloring.

**Scope.** With arbitrary arc permutations two tests can disagree at $v$ but agree at another position $x$. Erasing $x$ after a primary hit could then reduce an exact secondary count. The [bound for arbitrary permutations](REGULAR-83.md) begins at degree 83.

**Reproduction.** Run `python3 check_regular_79.py` in this directory to check the integer plans, discounts, prices and row bounds. For the kernel proof see the [Lean verification guide](REGULAR-LEAN.md).
