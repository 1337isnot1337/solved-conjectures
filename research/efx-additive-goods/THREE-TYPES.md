# Four agents and three types of goods

A reduction for the existence part of Davidiuk et al., Open Question 1(b), https://arxiv.org/pdf/2601.03438#page=26 , and https://github.com/1337isnot1337/solved-conjectures/issues/2451 . The companion proof at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/ROUNDING.md excludes the last remaining case.

**Theorem.** Suppose four agents have nonnegative additive valuations on a finite inventory with at most three types of goods. A type means that all its copies have the same vector of four values. Complete EFX exists unless there is a type that is weakly most valuable per copy to every agent and whose number of copies is congruent to three modulo four.

EFX compares the own bundle with every other bundle after deletion of any one good, even a good of value zero to the observer. The theorem concerns existence and allows arbitrary numbers of copies. It leaves a case open, described more precisely below.

## Two reductions

If a top type is common, we can put aside four copies and give one to each agent at the end. This preserves EFX. When the observed old bundle was nonempty its least valuable good to the observer is still a least valuable good, and the two sides of the comparison gain the same value. For an empty old bundle, deletion leaves nothing.

It suffices to prove the theorem for positive values with different type-count vectors having distinct values to each agent. Otherwise choose a small generic perturbation of the entries of the three type columns, common to all copies of each type. The inventory is finite, so this can be done retaining every original strict comparison. An allocation EFX after perturbation is EFX before. Any common top type after perturbation was at least weakly top before. We now work with such generic values on type counts.

Li's structural theorem requires distinct values even for different bundles with the same type counts. To apply it, give every agent a further, identical additive perturbation $`\varepsilon w`$, where individual copies have distinct powers of two as weights under $w$. Take $`\varepsilon>0`$ small enough to retain every strict comparison of count vectors. **Whenever two different bundles with identical counts are compared, all agents break the tie the same way.** Thus if two agents disagree strictly on a comparison after perturbation, the two count vectors must differ and the disagreement already held at the level of types.

## What each choice of a fourth agent forces

Suppose that we have a counterexample. It remains a counterexample after perturbation. Choose any agent as chooser. Use a favorite offer $S$ for this agent and the other three agents as offerers, in the sense of Yaqiao Li, https://arxiv.org/html/2612.36871v1 , Section 2. An offer permits mutually EFX partial holdings of the three agents outside $S$ with every deletion from $S$ worth at most the corresponding own utility. A complete witness for $S$ would yield complete EFX by Li's Theorem 4. Thus all witnesses are incomplete.

Use an extremal witness as in Li's Lemmas 4 and 5. In the notation of Appendix A, the offerers $e,n,t$ hold

```math
E=U\sqcup L,\qquad N=V\sqcup H,\qquad T
```

respectively. There is exactly one spare $g$. Put $`K=U\sqcup\{g\}`$ and write $`\rho_i(S)`$ for the maximum value to agent $i$ of a deletion from $S$. For the moment use the fully perturbed valuations, writing the agent letter for the valuation. The only envy edge among the offerers is $`e\to t`$. From Lemma 4, (16)–(18) and the paragraph following (17),

```math
\begin{gathered}
 e(H)>e(L)>e(g),\quad n(H)>n(g)>n(L),\quad
 t(g)>\max\{t(L),t(H)\},
\\  n(K)>n(N)>n(T),\quad t(T)>t(K),\quad e(T)>e(E)>e(K).
\end{gathered}
```

Also, for every $`x\in T`$,

```math
t(x)>t(g),\qquad e(x)> e(L).
```

Indeed Li's (5) for $t$ gives the first inequality by nondegeneracy, and (18) applied to the singleton gives the second. The sets $L,H,T$ are nonempty. For $T$ this also follows from ordinary envy. Lemma 5, (8), and the witness conditions give

```math
\begin{array}{ll}
\rho_i(S)>\max\{i(N),i(K)\} & (i=e,t),
\\ \rho_n(S)\le n(N)\lt n(K).&
\end{array} \tag{1}
```

These facts hold without a restriction on inventory size. We do not use the finite exclusions for ten goods.

Call the type of $g$ type C. Both $L$ and $H$ have different counts from the singleton $g$, by the disagreements above. Neither can contain C, since $t$ values both below $g$ and the type values are positive. Every type occurring in $L,H$ is worth less than C to $t$. Each good of $T$ is worth strictly more than C to $e$ even at the type level, since its perturbed value exceeds that of $L$ and the type value of $L$ exceeds that of C. Thus it is not of type C and is worth strictly more than C to $t$ as well.

There must be exactly three types. Both $L$ and $H$ use just one type A, and $T$ uses only the remaining type B. Write their counts as $`\ell,h,k`$, respectively. For both $e$ and $t$ the strict top type is B. In fact $e$ prefers one B to all of $L$, and $t$ prefers B to C and C to A. At the type level the ratios satisfy

```math
\frac{t(A)}{t(C)} \lt \frac1h \lt
\frac{n(A)}{n(C)} \lt \frac1\ell \lt
\frac{e(A)}{e(C)} . \tag{2}
```

In particular the third agent's ratio is strictly between those of the two agents with common top B. This betweenness also holds after interchanging the two lower type names, since taking reciprocals just reverses the order.

## All four agents have the same strict top type

In every triple, two agents have the same top type. If there are three different tops, one triple violates this fact. A split of three agents against one is impossible. Indeed, in each triple containing the exceptional agent and two from the majority, the exceptional agent must be strictly between those two in the ratio of the majority's two lower types. No number lies strictly between each pair of three numbers.

Suppose the split is two against two, with top types B and A and third type C. Each A-agent lies strictly between the two B-agents in the ratio A/C. Each B-agent lies strictly between the two A-agents in the ratio B/C. With $i$ the B-agent of largest A/C and $j$ the A-agent of largest B/C, we get

```math
\frac{i(B)}{i(C)} >
\frac{i(A)}{i(C)} >
\frac{j(A)}{j(C)} >
\frac{j(B)}{j(C)} >
\frac{i(B)}{i(C)},
```

a contradiction. Hence B is the same strict top type for the entire profile.

## Two missing equalities

Fix one chooser and let $R$ denote either $N$ or $K$. Then

```math
\#_B(S)\ne\#_B(R). \tag{3}
```

Here is the proof, including comparisons of identical count vectors. By (1), each of $e$ and $t$ strictly prefers some deletion of $S$ to $R$, whereas $n$ prefers no such deletion to $R$. For each selected deletion the two agents comparing it oppositely could not have been breaking a tie of type counts. Thus these comparisons are strict before breaking copy ties. More generally $n$ weakly prefers $R$ to every deletion at the type level.

If $S$ and $R$ had the same number of copies of B, then $S$ could not consist only of B. Deleting a least valuable good of $S$ removes an A or a C, as B is strictly top. Cancel the equal B counts and normalize each row so C has value one. Put $`x_i=i(A)/i(C)`$ and write $`d_A,d_C`$ for the differences in A and C counts of $S$ minus $R$.

For any allowed deletion of an A or a C the normalized difference from $R$ is a line in $x$, respectively

```math
(d_A-1)x+d_C,\qquad d_A x+d_C-1 .
```

Only include lines for types present in $S$. Their maximum is strictly positive at $`x_t,x_e`$ and nonpositive at $x_n$. This is impossible. As $d_A$ is an integer, both slopes are nonnegative or both are nonpositive. So even the maximum is monotone, and (2) puts $x_n$ between the two endpoints. This proves (3).

## Counting B

Remove equal shares of B as in the first reduction, so there are at most three copies left. A counterexample before removal would give one afterwards. We use the structure above anew on the smaller inventory with fresh copy perturbations. Its common top is still B if any copies remain. Fewer than three types have already been excluded.

Let $s,u,v$ be the B counts in $S,E,N$ respectively. The spare, $L$ and $H$ contain no B, so $K$ has B count $u$. We have

```math
s+u+v+k\le3,\qquad s\ne u,\quad s\ne v .
```

If $k=1$, the inequalities at $e$ force $u=v=0$. Indeed $e$ prefers $T$ to both $E$ and $N$, each containing A, so neither can contain a B. By (3) we then have $s\ge 1$. The offer cannot be a singleton, by (1). By EFX toward $S$, deleting a good of $S$ while leaving a B would force $e$ to value $E$ at least as much as a B. This is impossible even after the copy perturbation, because $E$ and $T$ have different type counts and $e$ strictly prefers $T$ at the type level.

If $k=3$ then $s=u=v=0$, again impossible by (3). For $k=2$, at most one copy remains, and (3) forces it to be in $S$. Therefore exactly three copies remain. This proves the theorem.


In the remaining case after removing equal shares, every chooser in this argument has a favorite offer with one B, the envied agent has two B and nothing else, and the other two offerers have only lower types. The companion proof splits these two goods and obtains a contradiction. The argument does not give Pareto optimality.

OpenAI Codex developed the reduction for Cinna Davis's project.
