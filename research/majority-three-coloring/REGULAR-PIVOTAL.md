# A majority assignment for every regular degree at least 87

Let $k=2s+1\ge87$. Suppose a finite loopless digraph with no repeated arcs has all outdegrees in $`\{k,k+1\}`$ and maximum indegree at most $B=k+1$. For each arc $v\to y$ prescribe a permutation $\pi_{vy}$ of three symbols. The permutations may be chosen independently, even on opposite arcs.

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

For each $s\le m\le2s$ we also need an integer $0\le d\le s$ with

```math
 h(m,s,d)=F(m,s)-F(m-d,s-d-1)>0,\qquad
 w_m\ge\frac{b(m,s)L^{d+2}}{9h(m,s,d)}.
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

Take $m\ge s$, $`U=\{v,u\}`$ and a uniform $d$-subset $D$ of $T$, independent of the ordinary draws. We show

```math
 h(m,s,d)\Pr[\text{survive }S\mid A]\le\mathbb E_D Z(S^{U\cup D}).
 \tag{4}
```

Draw the ordinary success set $R$ on $T$ with probability $1/3$ per position and put $R'=R\cup D$. Conditional on their two sizes, the nested sets are uniform by symmetry. One may take them as prefixes of an independent uniform permutation, completing the order uniformly within each of $R,R'\setminus R,T\setminus R'$. Its prefix $I$ of size $s$ is independent of the two sizes. The event $|R|\le s\le |R'|$ has probability $h(m,s,d)$ since $|R'|$ has law $`d+\mathop{\mathrm{Bin}}(m-d,1/3)`$ and $R\subseteq R'$.

Use common exterior symbols and sample an independent uniform alternative to the target at each position of $T$. The first draw has the two forced symbols on $U$ and success set $I$ on $T$. This is the conditional law given $A$. The second draw uses ordinary symbols on $U$ and success set $R$ on $T$. At failures use the sampled alternatives in each draw.

On the crossing event, $R\subseteq I\subseteq R\cup D$. Outside $U\cup D$ the symbols agree. Inside it, every surviving prescription of the relaxed system asks for the target, and any success in the second draw was a success in the first. Consequently survival of the first draw for $S$ implies survival of the second for $S^{U\cup D}$. This argument also handles a constraint agreeing with the target at one position and conflicting at another. The crossing event is independent of the first draw, proving (4).

Multiply (4) by $b(m,s)/(9Z(S))$ and use (2) and (3). This gives the required conditional estimate, completing the induction.

For [the smaller list degrees](REGULAR-WEIGHTED.md), use actual list colors and include a successor only if it lists the target color $a$. After suppressing the other colors at $U$, keep the fresh draws on $U$, the exterior draws and the failure alternatives on $T$ fixed. Write $J(R)$ for survival of the constraints of color $a$, and $H(R)$ for survival of the other constraints under this suppression. Then $J$ is decreasing and $H$ increasing. Ignoring other colors also on $D$ gives the indicator $J(R)H(R\cup D)$. This factorization will only be used for lists.

## Exact constants

Take $L=1033/1000$, $X=665/10^6$ and $Y=(77/5000)/B$. Write $p=1-X$. The inequality

```math
 (p-ny)(1+y/p)^n\le p\qquad(y\ge0)
```

follows by induction since $(p-(n+1)y)(1+y/p)\le p-ny$. With $n=B$, $y=Y$ we have $p-BY>0$ and $1/(p-BY)^2<L$. This proves the price inequality of (1).

At $s=43$, for $43\le m\le67$ use $d=43$ and $10^7w_m=1$. For $m=68,\ldots,86$ in order, the pairs $(d,10^7w_m)$ are

```text
(36,2)   (36,3)   (35,4)   (35,7)   (35,11)  (34,17)  (34,27)
(33,41)  (33,62)  (32,93)  (32,136) (31,197) (31,279) (31,392)
(30,541) (30,740) (29,997) (29,1327) (28,1747)
```

The total in these units is 6648 and the largest entry 1747. The [certificate](../../lean/Conjectures/MajorityRegular/Certificate.lean) checks (2) for each row by clearing denominators and evaluating integers in the kernel.

When increasing $s$ by one, send a row $(m,d,w_m)$ to $(m+1,d+1,(2L/3)w_m)$. The mass ratio is $(m+1)/(3(s+1))\le2/3$. The first cumulative probability in $h$ cannot decrease by adding one trial and increasing the allowed count by one. Its second term stays fixed.

For the new last index $2s+2$, use the former last row with one more mark and weight $(8L/9)w_{2s}$. The mass ratio is below $8/9$ by the ratio of consecutive central binomial coefficients. The new first cumulative probability minus the old one is

```math
 \frac{4b(2s,s+1)-b(2s,s)}9\ge0,
```

by conditioning on the two new trials. The second term in $h$ can only decrease. Thus (2) still holds. The new sum is bounded by $(2L/3)X+(8L/9)(175/10^6)\le X$. The new maximum is bounded by $(8L/9)Y\le (77/5000)/(B+2)$ since $B\ge88$. This completes (1) at all larger odd degrees and proves the theorem.
