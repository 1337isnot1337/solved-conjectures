# Completing the four-agent proof for three types of goods

**Theorem.** Four agents with nonnegative additive valuations on any finite inventory of at most three types of goods admit a complete EFX allocation. Two goods have the same type if they have the same value to each agent. The valuation matrix need not have rank two.

This is the four-agent existence case of Davidiuk et al., Open Question 1(b), https://arxiv.org/pdf/2601.03438#page=26 . It is a partial result for https://github.com/1337isnot1337/solved-conjectures/issues/2451 . The proof uses the reduction at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/THREE-TYPES.md and Yaqiao Li's four-agent offer theorem, https://arxiv.org/html/2612.36871v1 . No Pareto optimality conclusion is claimed.

## The remaining configuration

Suppose there is a counterexample. Use the reduction, including both perturbations and the removal of equal shares of the common top type. There are three copies of the common top type B. One is in the chooser's favorite offer $S$. The three remaining agents $e,n,t$ hold respectively

```math
E=U+\ell A,\qquad N=V+hA,\qquad T=2B .
```

Here addition is disjoint union and an integer coefficient denotes the number of copies. The only spare is one C. The sets $U,V$ contain only A and C. The assignment outside $S$ is Pareto maximal among partial EFX assignments on those goods. Indeed, a Pareto improvement would preserve all deletion comparisons toward $S$ and contradict the choice of extremal witness. We shall improve the assignment while preserving EFX, allowing some leftover A goods.

Until the last step use the type valuations before the common perturbation that separates copies. Normalize each row to give C value one, and use

```math
a_i=i(A),\qquad b_i=i(B),\qquad X_i=i(X)
```

for values of goods and bundles to $`i\in\{e,n,t\}`$. Use $X_A,X_C$ for the **counts** in a bundle $X$. The reduction gives

```math
0\lt a_t\lt 1/h\lt a_n\lt 1/\ell\lt a_e,\qquad b_i>\max\{1,a_i\}. \tag{1}
```

Only comparisons between identical count vectors can become equalities when the common perturbation is removed. In particular the following inequalities are valid at the type level.

```math
\begin{aligned}
E_e &> N_e+1,& \delta&=2b_e-E_e>0,& (h-\ell)a_e &>\delta,
\\ N_n &>2b_n,& E_n &\lt  N_n,& E_n+1-\ell a_n&\ge N_n,
\\ N_t &> E_t+(h-\ell)a_t,& \beta&=2b_t-N_t>0,& \beta&\lt 1-h a_t .
\end{aligned} \tag{2}
```

Here are the details of the transfer. Li's Lemma 5, (8), and EFX toward $S$ give $2e(E)>e(E+N+g)$ with the spare $g$ of type C. So $e(E)>e(N+g)$. Agent $n$ strictly prefers $N$ to $E$ in the perturbed witness, which precludes $E$ and $N+g$ having identical counts. Thus $E_e>N_e+1$ and also $E_n\lt N_n$ since $E,N$ differ in counts. The positive gaps at $T$ and the comparison of $N$ with $T$ at $n$ follow from the unique envy edge. Li's (17) says $e(U+hA)>e(T)$, giving the bound on $`\delta`$. The comparison $n(U+g)>n(N)$ gives the weak bound involving $E_n$. Finally $t(V+g)>t(T)>t(U+g)$ gives the bound on $`\beta`$ and $t(V)>t(U)$. The latter is strict even before the copy perturbation, since identical counts in $U,V$ would give $E_e\lt N_e$ by $h>\ell$. These yield the last row.

Write

```math
p=E_A-N_A,\qquad q=N_C-E_C .
```

Both are positive integers, since $pa_e-q>1$ and $pa_n-q\lt 0$ with $a_e>a_n$. From the middle row of (2),

```math
p\ge\ell+\frac{q-1}{a_n}. \tag{3}
```

## Splitting the two B goods

Give one B to $e$ and one B to $t$. Call their additional goods $P,Q$ respectively. We first choose C counts near half of those in $E,N$ and then restore the old utilities with as few A goods as possible. Take

```math
P_C=\lfloor E_C/2\rfloor,\qquad Q_C=\lfloor N_C/2\rfloor+1 .
```

Choose $P_A,Q_A$ separately as the least nonnegative integers satisfying

```math
b_e+P_e\ge E_e,\qquad Q_t\ge b_t . \tag{4}
```

We will verify the supply of A goods below. Both inequalities are strict by the initial generic choice of type values once feasibility is checked. The new holdings have one B each, unlike the old ones.

**Bounds on P.** For $i=n,t$ we have

```math
2P_i\le E_i+a_i . \tag{5}
```

If $E_C$ is even, $`\lceil E_A/2\rceil`$ A goods suffice in (4), since $2b_e>E_e$. If it is odd, $`\lceil(E_A+\ell)/2\rceil`$ suffice since $`\ell a_e>1`$. In the second case $`2P_i-E_i\le(\ell+1)a_i-1\lt a_i`$ by (1). This proves (5). In particular $t$ values $B+P$ below her old holding since $E_t+a_t\lt N_t\lt 2b_t$. Also $n$ values any deletion from $B+P$ below $N_n$, since every removed good is worth at least $a_n$ and $2b_n\lt N_n$.

**Bounds on Q.** Write $`s=2Q_C-N_C\in\{1,2\}`$ and $j=N_A-2Q_A$. If $s=1$, use $`\lceil(N_A-h)/2\rceil`$ A goods as a trial value. Twice the additional value to $t$ is at least $`N_t+1-ha_t>2b_t`$. If $s=2$, use $`\lfloor(N_A-h)/2\rfloor`$ instead. Twice the additional value is then at least $`N_t+2-(h+1)a_t>N_t+1-ha_t`$. Both trial counts are nonnegative since $N$ includes $h$ copies of A. Consequently

```math
j\ge h-1\quad(s=1),\qquad j\ge h\quad(s=2),\qquad
2Q_i=N_i+s-ja_i . \tag{6}
```

It follows that $e$ values $B+Q$ below $E_e$. Indeed $`s-ja_e\lt 1-\delta`$ in both cases. For $s=1$ use $`(h-1)a_e\ge(h-\ell)a_e>\delta`$. For $s=2$ use $`h a_e>\delta+\ell a_e>\delta+1`$. Hence $`2Q_e\lt N_e+1-\delta\lt E_e-\delta`$, as required.

For agent $n$, (6) gives

```math
2Q_n\lt N_n+1, \tag{7}
```

since $h a_n>1$. If $Q_A=0$, every deletion from $B+Q$ costs at least one in this row, so the deletion is worth less than $N_n$. When $Q_A>0$ we claim the stronger $`2Q_n\lt N_n+2a_n`$. For $s=1$ this follows from $`1-(h-1)a_n\lt a_n`$. For $s=2$, minimality of $Q_A$ gives

```math
2-ja_t=2Q_t-N_t\lt \beta+2a_t\lt 1-(h-2)a_t .
```

Thus $`j>h-2+1/a_t`$ and $`ja_n>2-2a_n`$, using $h a_n>1$ and $a_n>a_t$. This proves the claim. Again every deletion from $B+Q$ is worth less than $N_n$.

## The third holding

Give $n$ all remaining C goods. Their count is $Z_C=N_C-m$, where

```math
m=P_C+Q_C-E_C-1=\lfloor N_C/2\rfloor-\lceil E_C/2\rceil .
```

Since $q=N_C-E_C\ge1$, we have $0\le m\le q-1$. Restore her old utility with

```math
Z_A=N_A+\lceil m/a_n\rceil .
```

There are enough A goods. In fact, the formal remainder after reserving $P,Q$ has value to $n$ strictly above $N_n$ by (5), (7) and (2),

```math
2(E_n+N_n+1-P_n-Q_n)>E_n+N_n+1-a_n\ge2N_n .
```

With C count $N_C-m$, this forces the integer A count of the remainder to be at least $Z_A$. We may leave any surplus A unassigned.

Agent $t$ values $Z$ below $N_t+a_t$ since $a_t\lt a_n$ and $`\lceil m/a_n\rceil\lt m/a_n+1`$. Thus any deletion is worth less than her old utility. For $e$ we have

```math
E_A-Z_A=p-\lceil m/a_n\rceil
\ge\ell+\lfloor(q-1-m)/a_n\rfloor
\ge(q-m)\ell .
```

The first inequality uses (3) and integrality. The second uses $`1/a_n>\ell`$. Since $Z$ has $q-m$ more C goods than $E$ and $`\ell a_e>1`$, even the full $Z$ is worth less than $E_e$.

## Restoring the copy perturbation

The new holdings are $B+P,Z,B+Q$ in order. Every deletion comparison with another new holding was proved strictly below the old utility. The two B recipients strictly improve. Agent $n$ weakly improves, and if her counts are unchanged, give her exactly her original copies. This can be done first because the supply check used only counts. Otherwise her improvement is strict by distinct values for different feasible count vectors.

Thus upon restoring the common small perturbation all strict inequalities persist, and $n$ can keep any equality by retaining her old bundle. This gives a Pareto improvement preserving EFX outside $S$, a contradiction. Together with the reduction, this proves the theorem. In particular no bound on the numbers of copies of the two lower types is needed.

OpenAI Codex developed this proof for Cinna Davis's project.
