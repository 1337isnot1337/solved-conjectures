# A majority assignment for every regular degree at least 85

Let $k=2s+1\ge85$. Suppose a finite loopless digraph with no repeated arcs has all outdegrees in $`\{k,k+1\}`$ and maximum indegree at most $B=k+1$. For each arc $v\to y$ prescribe a permutation $\pi_{vy}$ of three symbols. The permutations may be chosen independently, even on opposite arcs.

**Theorem.** One can give every vertex a symbol so that, at each $v$, at most half its successors $y$ have symbol $\pi_{vy}(c(v))$.

Taking identity permutations gives ordinary majority three-coloring. A list of three distinct colors at each vertex works as well. Index each list by the three symbols. The partial bijection matching equal colors on an arc extends to a permutation. Avoiding too many permutation matches also bounds actual color matches. The [Lean proof](REGULAR-LEAN.md) uses the same crossing argument and constants as this note.

Delete any one outgoing arc at every vertex of outdegree $k+1$. Its restoration increases both the allowance and the possible number of matches by one. On the reduced graph give each vertex an independent uniform symbol.

## Add one successor at a time

Each pair $(v,a)$ of center and symbol prescribes $a$ at $v$ and $\pi_{vy}(a)$ at each successor $y$. A constraint for this pair may use any active subset of these successors. It forbids the center prescription together with at least $s+1$ successful active prescriptions. A system $S$ has at most one constraint per pair. Write $Z(S)$ for its survival probability, the probability of avoiding every violation.

Activating a further successor $u$ when $m$ successors in $T$ are active adds exactly one type of violation. The **pivotal event** $A$ requires successful prescriptions at both $v,u$ and exactly $s$ successes in $T$. Put

```math
 b(m,i)=\binom mi 2^{m-i}/3^m,\qquad
 F(m,j)=\sum_{i\le j}b(m,i),
```

with out-of-range masses zero. Thus $\Pr(A)=b(m,s)/9$. Choose $L\ge1$, $0<X<1$, $Y>0$ and nonnegative weights $w_m$ for $0\le m\le2s$, zero for $m<s$. We need the inequalities

```math
 \sum_m w_m\le X,\qquad \max_m w_m\le Y,\qquad
 (1-X)^{-2}\left(1+\frac Y{1-X}\right)^{2B}\le L.
 \tag{1}
```

For each $s\le m\le2s$ choose a number $d$ of marks with $0\le d\le s$. Put $n=m-d$ and $r=s-d$. Use nonnegative numbers $g_j$ bounded by $H$ and defined by

```math
 g_0=0,\qquad
 (n-j)g_{j+1}=1+2jg_j\quad(0\le j\lt r),\qquad
 g_j=0\quad(j>r).
```

The remaining numerical condition is

```math
 w_m\ge\frac{b(m,s)}{9F(m,s)}\, L^{2+d}\bigl(1+nH(L-1)\bigr).
 \tag{2}
```

We claim $Z(S)>0$ for every system and, for a pair absent from $S$, each pivotal event has conditional probability at most $w_m$ given survival. The whole forbidden event for an absent pair then has conditional probability at most $X$. Indeed, order the active successors and partition a violation by the position of the $`(s+1)`$st success. These disjoint events have the stated pivotal form. Taking the full system with all successors active proves the theorem.

Induct on the number of constraints. Positivity is clear for the empty system and otherwise follows by removing one constraint and using the whole-event bound in the smaller system. To prove the pivotal estimate we use two ways to relax a constraint.

* Dropping a constraint multiplies survival by at most $1/(1-X)$.
* Deactivating a single successor costs at most $1+Y/(1-X)$. In the system omitting that constraint the additional surviving probability is at most $Y$ times its survival probability, while the original survival fraction is at least $1-X$.

Both calculations use the induction hypothesis only after omitting a constraint. Thus they can be applied successively to systems of size at most $|S|$, even though the pivotal estimate for size $|S|$ is still to be proved.

## A crossing of two random levels

Fix the absent pair and use its prescriptions as targets. For any set $W$ of its positions, let $S^W$ ignore **conflicting** prescriptions there. Drop a constraint if its center conflicts at a position of $W$, and otherwise deactivate only its conflicting trials in $W$. At each position at most two center prescriptions and at most $2B$ successor prescriptions conflict. Indeed for each incoming arc exactly one of the three symbols would prescribe the target at its head. By (1),

```math
 Z(S^W)\le L^{|W|} Z(S).
 \tag{3}
```

Take $m\ge s$, $`U=\{v,u\}`$ and a uniform $d$-subset $D$ of $T$, independent of the ordinary draws. Let $R\subseteq T$ be the set of successes in those draws. Write $j=|R\setminus D|$ and give each outcome weight

```math
 f(j)=1+2jg_j-(n-j)g_{j+1}.
```

This is zero below $r$, is $1+2rg_r$ at $r$, and is one above $r$.

### Cost of the weight

Fix $D$. Let $P$ denote survival in $S^{U\cup D}$. For a position $x\in T\setminus D$ let $Q_x$ denote survival after also relaxing $x$. We have $P\subseteq Q_x$ and $\Pr(Q_x)\le L\Pr(P)$ by one more use of (1).

The quantity $f(j)-1$ is a sum over the $n$ unmarked positions. A hit contributes $2g_j$ and a failure contributes $-g_{j+1}$. Fix the draws off $x$ and let $i$ be the number of other unmarked hits. Over the three choices at $x$ its contributions are $2g_{i+1},-g_{i+1},-g_{i+1}$. They cancel, so $\mathbb E[f(j)]=1$.

Consider just the choices surviving in $P$. The sum of the contributions at $x$ can be positive only if the target at $x$ survives. In that case **every** choice there survives in $Q_x$. All retained prescriptions there ask for the target and changing to a failure can only remove matches. Thus each missing alternative costs at most $H$ and belongs to $Q_x\setminus P$. Averaging and summing over $x$ gives

```math
 \mathbb E[f(j)\mathbf 1_P\mid D]
 \le (1+nH(L-1))\,Z(S^{U\cup D})
 \le (1+nH(L-1)) L^{2+d} Z(S).
 \tag{4}
```

### Weighted crossing

Put $R'=R\cup D$. Complete a uniform random order of $T$ by ordering $R$, $R'\setminus R$ and $T\setminus R'$ uniformly within their respective blocks. Conditional on the two sizes, the nested sets are uniform by symmetry. The resulting order is uniform independently of those sizes. Its prefix $I$ of size $s$ is therefore independent of both the event $|R|\le s\le |R'|$ and the weight, since $j=|R'|-d$.

The weighted probability of this crossing event is exactly $F(m,s)$. Indeed on $|R'|<s$ the weight vanishes, and on $|R|>s$ we have $j>r$, so the weight is one. Subtract these two excluded cases from the total weight one.

Use common exterior symbols and an independent uniform alternative to the target at each position of $T$. The first draw has the two forced symbols on $U$ and success set $I$ on $T$. This is the conditional law given $A$. The second draw uses ordinary symbols on $U$ and success set $R$ on $T$. At failures use the sampled alternatives in each draw.

On the crossing event, $R\subseteq I\subseteq R\cup D$. Outside $U\cup D$ the symbols agree. Inside it, every remaining prescription of the relaxed system asks for the target, and any success in the second draw was a success in the first. Consequently survival of the first draw for $S$ implies survival of the second for $S^{U\cup D}$. This implication holds even if one constraint agrees with the target at one position and conflicts at another.

The first draw is independent of the crossing and its weight. By (4),

```math
 F(m,s)\Pr[\text{survive }S\mid A]
 \le \mathbb E[f(j)\mathbf 1_P]
 \le (1+nH(L-1)) L^{2+d} Z(S).
```

Multiplying by $b(m,s)/(9F(m,s)Z(S))$ and using (2) proves the pivotal estimate and closes the induction.

For [the smaller list degrees](REGULAR-WEIGHTED.md), use actual list colors and include a successor only if it lists the target color $a$. After suppressing the other colors at $U$, keep the fresh draws on $U$, the exterior draws and the failure alternatives on $T$ fixed. Write $J(R)$ for survival of the constraints of color $a$, and $H(R)$ for survival of the other constraints under this suppression. Then $J$ is decreasing and $H$ increasing. Ignoring other colors also on $D$ gives the indicator $J(R)H(R\cup D)$. This factorization will only be used for lists.

## Exact constants

Take $L=259/250$, $X=7500/10^7$ and $Y=(1634/10^5)/B$. Write $p=1-X$. For $y\ge0$ the inequality

```math
 (p-ny)(1+y/p)^n\le p
```

follows by induction since $(p-(n+1)y)(1+y/p)\le p-ny$. This proves the price bound in (1) by squaring, as $(1-X-BY)^{-2}\le L$.

At $s=42$ take $d=19$ for every nonzero row. Thus $r=23$ and $23\le n\le65$. Use $H=g_{23}$. All $g_j$ up to $j=23$ have denominator dividing $65!$, because the factors in each product of divisors $n,n-1,\ldots,n-j+1$ are distinct positive integers at most 65. In units of $10^{-7}$, round the right side of (2) down and add one. For $42\le m\le62$ the resulting entry is one. For $m=63,\ldots,84$ in order the entries are

```text
2 2 3 4 6 9 12 18 27 39 56 81 116 165 231 322 443 604 815 1090 1442 1889
```

The sum is 7397 units and the largest entry is 1889, against allowances 7500 and 1900. The [Lean certificate](../../lean/Conjectures/MajorityRegular/Certificate.lean) checks the recurrence by multiplication, the bound on all $g_j$, the row comparisons after clearing denominators, the sum and the maximum using integer evaluation in the kernel.

## Increasing the degree

When increasing $s$ by one, send each row $(m,d,w_m)$ with $m\ge s$ to $(m+1,d+1,(2L/3)w_m)$, giving weight zero below the new $s$. The parameters $n,r$ stay fixed. The mass ratio is $(m+1)/(3(s+1))\le2/3$ and $F(m+1,s+1)\ge F(m,s)$. This proves (2) on those rows.

For the new last index $2s+2$, use the former last row with one more mark and weight $(8L/9)w_{2s}$. The mass ratio is below $8/9$ by the ratio of consecutive central binomial coefficients. Conditioning on the two new trials gives

```math
 F(2s+2,s+1)-F(2s,s)=\frac{4b(2s,s+1)-b(2s,s)}9\ge0.
```

Here $r$ stays fixed but $n$ increases by one. Write $`g'_j`$ for the new transfer. Then $`(n+1)g'_j\le ng_j`$ for every $j$. This holds at zero. For $j<r$ use $ng_{j+1}\ge1$ and the induction hypothesis to obtain

```math
 \begin{aligned}
 (n+1)(n+1-j)g'_{j+1}
 &\le n+1+2jng_j
 \\ &=1+n(n-j)g_{j+1}
 \\ &\le n(n+1-j)g_{j+1}.
 \end{aligned}
```

Beyond $r$ both sequences vanish. We can thus take $H'=nH/(n+1)$, so the extra factor in (2) stays unchanged. The sum of all new weights is at most $(2L/3)X+(8L/9)(1900/10^7)\le X$. The new maximum is at most $(8L/9)Y\le(1634/10^5)/(B+2)$ since $B\ge86$. This completes (1) and (2) at every larger odd parameter. The [Lean induction](../../lean/Conjectures/MajorityRegular/Advance.lean) proves this extension without any additional numerical table.
