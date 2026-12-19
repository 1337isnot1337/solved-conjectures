# A majority choice from three colors per vertex

**Theorem.** Every finite loopless $k$-regular digraph with $k\ge113$ is majority three-choosable. Give each vertex its own list of three distinct colors. There is a choice from each list such that no vertex has a strict majority of its outgoing neighbors of its color. Opposite arcs are allowed, with no repeated arcs.

The [regular digraph question](REGULAR.md) uses three common colors, which is a special case. Here are two sufficient conditions that also allow unequal degrees. Write $B$ for an upper bound on the indegrees and, for odd $k$, put

```math
p_k=\Pr\big[\mathrm{Bin}(k,1/3)\ge(k+1)/2\big].
```

1. If $`k\in\{113,115,117,119,121\}`$, every outdegree is $k$ or $k+1$ and $B\le k+1$, the conclusion holds.
2. Let $r\ge123$ be odd. If the minimum outdegree is at least $r$ and
   $`e\,p_r\big((r+2)B+3\big)\le3`$, the conclusion holds. For example $r=123$ permits $B=129$. This part needs only the unary estimate below and arithmetic at one endpoint.

We use the local lemma strategy of [Kreutzer et al.](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i2p25/pdf/), with one event per vertex and color. The main change is how much it costs to condition on avoiding an event. When the only overlap is one successor, we can bound that cost by $8/25$ of a full event. For the five smaller odd degrees we also use overlaps of sizes two and three. The finite computation for those sizes concerns numbers of independent trials and is independent of the graph order.

## Events and their supports

Delete one arbitrary outgoing arc at every vertex of even outdegree. A valid choice afterward is valid before deletion since both the allowance and the possible number of new matches increase by one. This leaves odd outdegrees and cannot increase $B$. An empty graph needs no argument.

Independently choose uniform colors from the lists. For a vertex $v$ of remaining outdegree $k$ and a color $a$ on its list, define an event $A=A(v,a)$. The center $v$ must choose $a$ and at least $(k+1)/2$ of the following $k$ trials must succeed.

* At each successor listing $a$, success means that its chosen color is $a$.
* At every other successor, use a fresh independent Bernoulli trial of parameter $1/3$, private to this event and position.

The probability of $A$ is $p_k/3$. Every actual violation triggers such an event, regardless of the private trials. It suffices to avoid all events. The support of $A$ consists of the center variable and its $k$ trial variables, including the private ones. All overlaps below refer to variables, so an unlisted color at a successor creates no shared position.

Let $S$ be any set of other events and $Z(S)$ the probability of avoiding all of them. For this target $A$, partition $S$ into the following groups.

* $G$ contains events of color $a$ and all events disjoint from the support of $A$.
* Among the rest, put in $R$ all events sharing the center variable.
* Each remaining event meeting just one successor variable forbids one of the two other colors there when its outside requirements are met. At each successor label these two alternatives 1 and 2 in either order. Put such events in $U_1$ or $U_2$ according to the local label of the event color. The labeling need not agree between successors.
* For $k\le121$, put the remaining events meeting two or three successor variables into $P$ or $Q$, respectively. All others go in $R$. For $k\ge123$ put every remaining event in $R$, leaving $P,Q$ empty.

Set $H_i=G\cup U_i$ for $i=1,2$, $S_2=G\cup U_1\cup U_2\cup P$ and $S_3=S_2\cup Q$. Write $C_k=101/100$ for $k\le121$ and $C_k=1$ otherwise.

**Overlap inequality.** We will prove

```math
\Pr[\text{avoid }S_3\mid A]
\le C_k\,Z(S_3)^{1/25} Z(S_2)^{8/25}
             Z(H_1)^{8/25} Z(H_2)^{8/25}.
\qquad (1)
```

This assigns a full cost to each event in $R$ because it is omitted from all four factors. The costs for $Q,P$ and a unary event are respectively $24/25,16/25,8/25$, the sums of the exponents on the factors omitting it.

## Why (1) suffices

At most $2(B+1)$ events outside $G$ use the target's center variable. Their centers can be $v$ or a predecessor, and each has at most two event colors different from $a$ at this variable. For a successor variable, at most $B$ other vertex rows use it, counting its own row and excluding the target row. Each contributes at most two opposing events there. Thus the number of successor incidences left to count is at most $2kB$. For the smaller degrees the cost per incidence is at most $8/25$, since four incidences pay for a full event. For larger degrees at most $1/2$ suffices, since every remaining event charged in full meets at least two successors. Hence an upper bound on total cost is

```math
D_k=2(B+1)+
\begin{cases}
16kB/25 & k\le121,
\\ kB & k\ge123.
\end{cases}
```

Suppose one $0\lt x\lt1$ satisfies $C_k p_k/3\le x(1-x)^{D_k}$ for all the outdegrees present. Induct on the size of $S$ to show $Z(S)\gt0$ and $\Pr[A\mid\text{avoid }S]\le x$ for every target outside $S$. The empty case follows from the bound. At each step, multiplying probabilities of avoiding successive events using smaller conditioning sets gives positivity and

```math
\frac{Z(T)}{Z(S)}\le(1-x)^{-\lvert S\setminus T\rvert}
\quad(T\subseteq S).
```

For the conditional event probability, drop $R$ from the numerator only. Apply (1) and divide by $Z(S)$. The four exponents sum to one, so the four ratios above cost at most $(1-x)^{-D_k}$ in total. This gives

```math
\Pr[A\mid\text{avoid }S]\le (C_k p_k/3)(1-x)^{-D_k}\le x.
```

In particular joint avoidance has positive probability.

**Numerical bounds.** For constant odd outdegree $k$ take $x=1/(D_k+1)$. Then $(1-x)^{D_k}\ge e^{-1}$. For $113\le k\le121$ use $B=k+1$. The exact tests in [the checker](check_regular_lists.py) give the following rounded-up bounds.

| $k$ | States checked for (1) | Upper bound on $(2719/1000)C_k(D_k+1)p_k/3$ |
| ---: | ---: | ---: |
| 113 | 4,902 | 0.993 |
| 115 | 5,075 | 0.906 |
| 117 | 5,251 | 0.827 |
| 119 | 5,430 | 0.755 |
| 121 | 5,612 | 0.688 |

For larger degrees, let $k=2s+1$ and write $q_k$ for the probability of exactly $s+1$ successes. Consecutive mass ratios in the upper tail are below $1/2$, so $p_k\le2q_k$. Adding two trials loses a mass $4q_k/9$ from $s+1$ successes and gains $2q_k/9$ from $s$ successes. Thus $p_{k+2}=p_k-2q_k/9\le8p_k/9$.

Under condition 2, choose $x=1/(D_r+1)$ for every vertex. The required inequality holds at $r$. On increasing $k$ by two, the ratio $p_k/(1-x)^{D_k}$ grows by a factor at most

```math
\frac89(1+1/D_r)^{2B}\le\frac89\exp(2/125)
\le\frac89\cdot\frac{125}{123}\lt1,
```

using $D_r\ge125B$ and $\exp(t)\le1/(1-t)$ for $0\le t\lt1$. This proves the test throughout the range. At $r=123$ the checker verifies it even with $B=129$ and $e$ replaced by $2719/1000$. In particular it holds with $B=r+1$. In this latter test, $(r+2)(r+1)+3$ grows by a factor at most $((r+2)/r)^2$ every two steps, and $(8/9)(125/123)^2\lt1$. This covers every larger regular degree, including the even degrees after deletion.

## Unary restrictions

Write $`A_*`$ for the threshold on the $k$ successor trials alone. Let $Y_i$ denote their success indicators, $M=\sum_iY_i$ and $`\rho=\Pr(Y_i=1\mid A_*)`$. The tail ratio above implies

```math
\Pr[M\ge s+1+j\mid A_*]\le 2^{-j},\qquad
\rho\le\frac{s+2}{k}\le\frac{58}{113}.
```

For any subset $I$ of positions,

```math
\mathbb E\left[\prod_{i\in I}Y_i\mid A_*\right]\le\rho^{\lvert I\rvert}.
```

Indeed, after specifying some successes, the other trials have the product law conditioned on a lower threshold for their sum. Specifying one more success can only lower the success probability at any other remaining position. To see this, compare specifying success and failure at that next position. Failure leaves a threshold one higher, and by symmetry the probability in question is the conditional mean of the remaining sum divided by the number of remaining trials. This mean is nondecreasing in the threshold. Averaging over that next position proves the assertion, with deterministic cases immediate. Iterate the comparison.

Fix the variables outside the target support. If a disjoint event occurs, the desired conditional avoidance bound is trivial. Otherwise avoiding $G$ is a decreasing event in the target-color indicators on the support. Replace the required center color $a$ by a fresh uniform choice from its original list. This can only help avoid $G$, and no other retained event involves the center. We may now condition on the value of this fresh choice, keep $`A_*`$ as the threshold, and denote avoidance of $G$ by $J$.

Avoiding $U_1,U_2$ now imposes unary restrictions $F_1,F_2$, unless avoidance is already impossible. Write $F=F_1\cap F_2$ and $f,f_1,f_2$ for their respective probabilities. Conditional on the indicators, the alternative colors are independent. At a position excluding zero, one or two alternatives, the compliance probability is $1$, $(1+Y_i)/2$ or $Y_i$. Expanding the product has nonnegative coefficients, so the moment bound shows that joint compliance under $`A_*`$ is at most the product of the separate conditional probabilities. The individual ratios to unconditional compliance are $1$, $3(1+\rho)/4$ and $3\rho$. The corresponding factors in $f_1f_2/f^2$ are $1,3/2,4$. Raising to the 25th power and using $\rho\le58/113$ verifies

```math
\frac{\Pr(F\mid A_*)}{f}\le(f_1f_2/f^2)^{8/25}.
\qquad (2)
```

For this fixed exterior and center write $h=\Pr(J\cap F)$, $g_i=\Pr(J\cap F_i)$ and $h_j$ for the probability of avoiding $S_j$ for $j=2,3$. Conditional on $F_1$ the indicators are still independent. The probability of $F_2$ given them is increasing in them, while $J$ is decreasing. Harris's inequality gives $h\le g_1 f/f_1$. Similarly $h\le g_2 f/f_2$. Applying (2) yields

```math
\frac{\Pr(F\mid A_*)}{f}\,h^{16/25}
\le (g_1g_2)^{8/25}.
\qquad (3)
```

Here and below the product-measure form of Harris's inequality follows by induction on the coordinates. Condition on the last trial and apply the induction hypothesis. The conditional expectations of an increasing and a decreasing function of the trials have opposite monotonicities as functions of the last trial, so their covariance is nonpositive.

## From unary restrictions to (1)

Conditional on $F$, the target indicators remain independent with probabilities $1/3,1/2$ or $1$. Remove forced successes. There are now $m$ trials of parameter $1/3$ and $n$ trials of parameter $1/2$. The threshold is $q=s+1-(k-m-n)$. Denote its probability by $`T(m,n,q)=\Pr(A_*\mid F)`$.

If $P,Q$ are empty, Harris's inequality under this product law gives $`\Pr(A_*\cap J\mid F)\le T(m,n,q)\Pr(J\mid F)`$. This proves the estimate below with $C_k=1$ and $h=h_2=h_3$. For nonempty $P,Q$ we need the following general form.

```math
\Pr[\text{avoid } S_3\mid A_*]
\le C_k\,\frac{\Pr(F\mid A_*)}{f}\,
       h^{16/25} h_2^{8/25}h_3^{1/25}.
\qquad (4)
```

To see how the branching lemma below gives (4), work under $F$. Choose in advance the alternative color each remaining position will use on failure, independently and uniformly among the permitted alternatives. These choices are independent of its success indicator. For a private trial no alternative color is needed. Now each opposing event in $P$ or $Q$ is decreasing in at most two or three indicators respectively. Avoiding it amounts to a conjunction of positive clauses, each requiring at least one success among at most that many positions. Indeed, for every set of failures sufficient to trigger the event, require a success in that set. An empty clause is impossible.

Apply the lemma with these fixed alternatives. Average over them using Hölder's inequality with exponents reciprocal to the weights $16/25,8/25,1/25$. The three avoidance probabilities in the lemma average to $h/f,h_2/f,h_3/f$. Thus

```math
\Pr[A_*,\text{avoid } S_3\mid F]
\le C_k\,T(m,n,q)\,(h/f)^{16/25}(h_2/f)^{8/25}(h_3/f)^{1/25}.
```

Multiplying by $`f/\Pr(A_*)`$ gives (4). If avoidance is impossible there is no division needed. Substitute (3) in (4) and average over the fresh center color and the exterior. The exterior has its original distribution under $A$. Hölder with weights $8/25,8/25,8/25,1/25$ gives exactly (1). This finishes the proof for all $k\ge123$ without needing the next lemma.

## Branching lemma for the five smaller odd degrees

Use the independent trials above. Let $J$ be any decreasing event and $D_2,D_3$ any conjunctions of positive clauses of widths at most two and three, respectively. An empty conjunction is always true. Put

```math
z_0=\Pr(J),\qquad z_2=\Pr(J\cap D_2),\qquad
z_3=\Pr(J\cap D_2\cap D_3).
```

For $`k\in\{113,115,117,119,121\}`$, $m+n\le k$ and $q=(k+1)/2-(k-m-n)$ the bound we need is

```math
\Pr[\text{at least }q\text{ successes},J,D_2,D_3]
\le \tfrac{101}{100}\,T(m,n,q)\,z_0^{16/25}z_2^{8/25}z_3^{1/25}.
\qquad (5)
```

**Recurrence.** For general $m,n,q$ we compute coefficients $L_2,L_3$. The width-two inequality is (5) with $(101/100)T$ replaced by $L_2$. The auxiliary width-three inequality omits $D_2$ and has right hand side $L_3 z_0^{24/25}z_3^{1/25}$. Put $\beta_2=16/25$ and $\beta_3=24/25$. Both coefficients are zero for $q\gt m+n$ and one for $q\le0$, as $z_3\le z_2\le z_0$.

For positive feasible thresholds compute width three first. The starting option for $L_3$ is $T$, valid when $D_3$ is empty by Harris's inequality. For $L_2$ the starting option is $L_3$, valid when $D_2$ is empty since then $z_2=z_0$.

For width $w$ with a clause in $D_w$, choose one such clause and pad its set of positions to size $d=\min(w,m+n)$ by additional trials. The padding only chooses which trials to expose. A success in a padding position does not discharge the original clause. In every branch drop satisfied clauses, delete exposed failures from the others and retain an impossible condition if a clause becomes empty. In an order of the $d$ positions with success probabilities $p_1,\ldots,p_d$, split into branches indexed by the first success $i$. Every satisfying assignment lies in exactly one branch because the original clause must hold. In branch $i$ remove the first $i$ trials, obtaining threshold $q-1$. Let $L_i'$ denote the same-width coefficient for these remaining trials. Set $\beta=\beta_w$ and compute

```math
R_{d+1}=0,\qquad
R_i=\max\big\{R_{i+1},\ p_i (L_i')^{1/\beta}+(1-p_i)R_{i+1}\big\}.
```

For each possible composition of the $d$ positions, take the minimum of $R_1^\beta$ over their orders. Define $L_w$ to be the maximum of the starting option and these minima. This allows the best order for each actual clause and padding.

**Justification.** On each branch the restricted $J$ is still decreasing and each restricted conjunction retains its width bound. Apply the inequality inductively to the remaining trials, then sum with branch probabilities $s_i=p_i\prod_{j\lt i}(1-p_j)$. Hölder's inequality combines the terms. The factors for the conjunctions use the sums of $s_i$ times the corresponding conditional probabilities, bounded by $z_2,z_3$ as applicable. The factor of weight $\beta$ for $J$ requires

```math
\sum_i s_i(L_i')^{1/\beta}\Pr(J\mid\text{branch }i)
\le R_1\Pr(J).
```

Induct backwards through a prefix of failures. At position $i$, let $g^+,g^-$ be the conditional probabilities of $J$ after a success or failure. We have $g^+\le g^-$. The remaining sum conditional on this prefix is bounded by

```math
p_i(L_i')^{1/\beta}g^++(1-p_i)R_{i+1}g^-
\le R_i\big(p_i g^++(1-p_i)g^-\big).
```

Indeed, the $g^+$ term after writing $g^-=g^++(g^--g^+)$ uses the second option in the maximum, and the nonnegative difference uses the first. This proves the inductive inequality. The recurrence is finite because every branch removes at least one trial and passing from width two to width three without removing a trial happens only in the starting option.

**Exact check.** Run `python3 check_regular_lists.py` with assertions enabled. The table stores upper bounds on $2^{48}L_w^{1/\beta_w}$, rounding upwards. Its starting option for width three raises the rounded tail to the power $25/24$. The starting option for width two raises the width-three bound to $3/2$. The integer checks on the powers determine validity independently of the floating-point initial guess for one root. All operations in the recurrence are monotone. For every required positive threshold the checker verifies that the sixteenth power of the scaled-back width-two bound is at most $((101/100)T)^{25}$. This gives (5). The maximum ratio bounding $L_2/T$ is below $1.00418$.

A separate contributor calculation expanded the maxima in each ordered clause over all subsets of positions used in the recurrence, with integer scale $10^{20}$ and binary search for roots. It reproduced the degree bounds and the maximizing trial counts. These are numerical checks of the stated estimates. The event reduction, induction and conditioning arguments are written proofs.
