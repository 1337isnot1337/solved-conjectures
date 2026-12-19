# Averaging a weighted crossing at degrees 83 and 84

**Theorem.** Suppose every outdegree of a finite loopless digraph without parallel arcs is 83 or 84, and every indegree is at most 84. Each arc may prescribe its own permutation of three labels. We can assign a label to each vertex so that at most half its outgoing arcs match. The two permutations on a digon may differ.

Use [the pivotal argument](REGULAR-PIVOTAL.md), including its notation and the reduction by deleting an arc at vertices of even degree. In this note $s=41$, $B=84$ and $d=18$. We improve the factor $1+nH(L-1)$ in that argument by averaging over the marks. At $m=82$ the old factor would require 2227 units for the last pivotal weight. The new factor requires only 2118. The [formal proof](REGULAR-LEAN.md) verifies the improvement for arbitrary arc permutations.

## What one conflicting occurrence costs

Use the following exact constants.

```math
\begin{gathered}
X=8350/10^7,\qquad Y=2118/10^7,\qquad
P=(1-X)^{-1},\qquad Q=1+Y/(1-X),
\\ L=1.038,\qquad K=1.058,\qquad \rho=0.791.
\end{gathered}
```

As before, dropping one constraint costs at most $P$ and deactivating one trial costs at most $Q$, as ratios of survival probabilities. The checks give $P^2Q^{168}\le L$ and $P^3Q^{252}\le K$. Thus relaxing the conflicting prescriptions at one site costs at most $L$. Removing *all* prescriptions there costs at most $K$, since at most three centers and $3B$ trials use that site.

Fix the tested positions $T$ of size $m$, the two forced sites $U$, and the uniform set $D$ of 18 marks from $T$. Write $A=T\setminus D$, $n=m-18$, $r=23$. Use the transfer $g$ from the pivotal argument with $H=g_{23}$. To estimate the weighted survival in the system relaxed at $U\cup D$, consider the further relaxation at $v\in A$. Put

```math
W=g_{1+\text{number of hits in } A\setminus\{v\}}.
```

This weight ignores $v$. The argument by cancellation at a single position bounds the contribution at $v$ by the gain in survival **weighted by $W$**. Indeed, fixing all draws except that at $v$, the three contributions before restricting to survivors are $2W,-W,-W$. If the target choice survives, every missing alternative becomes available upon relaxation. Otherwise the sum over survivors cannot be positive.

Relax the at most 168 conflicting trial occurrences first, then drop the at most two conflicting center constraints. For a trial occurrence in constraint $i$, consider the system just before deactivating it. Remove $i$ temporarily to obtain $S'$. Each new survivor satisfies the pivotal event of $i$ at $v$ and survives $S'$. The unweighted upper bound for this event is $YZ(S')$. Thus the weighted gain is at most $HYZ(S')$, at most $H(Q-1)$ times the survival probability just before deactivation.

We will multiply this bound by $\rho$ in two cases.

* If the active trial set of $i$ before deactivation has size below 83, its pivotal weight is at most $1617/10^7\le\rho Y$ by the table below.
* If at least nine positions of $`A\setminus\{v\}`$ lie outside the center and trial set of $i$, use the averaging argument below.

These bounds only use the inductive estimates for fewer constraints, since $i$ is absent throughout the comparison.

## Nine positions for averaging

Let $j$ count the hits in $`A\setminus\{v\}`$. In units of $H/10^5$ the following function $h_0(j)$ dominates $g_{j+1}$.

| $j$ | $0$–$`17`$ | $18$ | $19$ | $20$ | $21$ | $22$ | at least $23$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $h_0(j)$ | 41000 | 46401 | 54517 | 65243 | 79773 | 100000 | 0 |

Set $(a_0,\ldots,a_9)=(0,52937,9154,0,0,3654,1083,603,1804,1605)$. Write $z_+=\max(z,0)$ and for $0\le l<9$ put

```math
h_{l+1}(j)=
 \left\lceil\frac{2(h_l(j)-a_l)_+ +(h_l(j+1)-a_l)_+}{3}\right\rceil.
```

At step $l$ split off the constant $a_l$ from the current weight, retaining only the positive remainder. The constant term uses the pivotal bound $Y$ in the current system. On the remainder, remove all prescriptions at one of the nine positions still available. The pivotal event ignores this position, and survival in the new system ignores it too. Averaging the remainder over its two failures and one success therefore gives the displayed recurrence with $j$ now counting hits at the positions still retained. Each removal increases the survival bound by at most a factor $K$. The removed constraint $i$ remains absent. Since $h_9\le a_9$ and

```math
\frac1{10^5}\sum_{l=0}^9 a_l K^l\le \rho,
```

the weighted pivotal term is at most $H\rho Y Z(S')$, as claimed.

## Counting the exceptions

Use this refinement when $75\le m\le82$. Write $T_i$ for the entire trial set of $i$, and $C_i$ for those positions in $T\cap T_i$ where its prescription disagrees with the target. A conflicting occurrence at $v$ that cannot use either improvement must satisfy

```math
 |T\setminus T_i|\le28,\qquad D\cap C_i=\varnothing,\qquad v\in C_i.
```

Indeed if there were 29 positions of $T$ outside $T_i$, deleting the 18 marks, $v$ and the center of $i$ would leave at least nine. Also a conflict at a marked position would have removed a trial, so the constraint could no longer have all 83 trials.

Count all occurrences satisfying these three necessary conditions, including those that have already been removed. Denote this upper bound by $e(D)$. A contributing test has at least $m-28\ge47$ positions in common with $T$. With $a=|C_i|$ it contributes at most

```math
 a\frac{\binom{m-a}{18}}{\binom{m}{18}}\le\frac32
```

on average. The finite inequality is checked for every $75\le m\le82$ and $0\le a\le m$. The sum of the intersection sizes is at most $252m$. Consequently

```math
\mathbb E_D e(D)\le \frac{3\cdot252m}{2\cdot47}
 \le \frac{53}{5}(m-18).
```

This count allows any combination of agreements and disagreements on common trials.

## Completing the estimate

For a fixed $v$, sum the trial gains in order. The prices of earlier deactivations contribute consecutive powers of $Q$. Charging the improved rate for every occurrence and adding back the difference for exceptions gives the following bounds after factoring out $H$ and the survival probability at the start of the relaxation at $v$.

```math
\begin{aligned}
 \text{All trial gains at the improved rate, plus centers}
 &\le \rho(Q^{168}-1)+(P^2-1)Q^{168}\le0.03041,
 \\ \text{Extra for each exceptional occurrence}
 &\le (1-\rho)(Q-1)Q^{168}\le0.000046 .
\end{aligned}
```

The starting survival probability is at most $L^{20} Z(S)$, uniformly over $D$. Summing over $v$ and averaging over $D$ now costs at most $nH$ times $0.03041+(53/5)0.000046\le0.0309$ in these units. The weighted crossing requires only this average over marks. Thus use

```math
 w_m\ \ge\ \frac{b(m,41)}{9F(m,41)} L^{20}(1+nH\eta_m),\qquad
 \eta_m=\begin{cases}
 0.038&41\le m<75,
 \\ 0.0309&75\le m\le82 .
 \end{cases}
```

For $m<41$ take zero. Otherwise multiply the right side by $10^7$, round down and add one. The integer weights total 8349, the maximum is 2118 and the maximum below $m=82$ is 1617. This closes all the inductive estimates. The [standalone rational checker](check_regular_83.py) reproduces the finite calculations, and the Lean proof checks them in the kernel.
