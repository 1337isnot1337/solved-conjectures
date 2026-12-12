# A gap criterion for dissociated subsets

[Issue 1101](https://github.com/1337isnot1337/solved-conjectures/issues/1101) · [Screening](screening.md) · [Weighted trees](WEIGHTED-TREE.md) · [Exact checks](moving_median.py)

**Written partial result, 12 December 2026.** For a finite set $`P`$ of $`n\ge2`$ positive reals write $`M=\max P`$, $`D=M-\min P`$, and let $`G`$ be the largest gap between consecutive elements in increasing order. Write $`d(P)`$ for the largest size of a subset with all subset sums distinct.

**Consequence.** If $`n\ge512`$ and $`G\le 3D/(2(n-1))`$, then

```math
 |P|\le 2^{d(P)}-1 .
\tag{1}
```

For **odd positive integers**, under the same assumptions,

```math
 |P|\le 2^{d(P)-1}.
\tag{2}
```

Thus the largest gap may be half again as large as the average, with no upper bound on $`M/\min P`$. This treats a different range from the [bounded-ratio theorem](WEIGHTED-TREE.md). The finite thresholds below also apply for smaller $`n`$. The gap condition is sufficient. Its failure says nothing about whether $`P`$ satisfies the conclusion.

The target is the positive-set form (1) of [Erdős 963(ii)](https://www.erdosproblems.com/963), from [Erdős, 1965, p. 188](https://old.renyi.hu/~p_erdos/1965-02.pdf#page=8). As explained in the [reduction](screening.md), taking both signs and zero accounts for the strict bound in (1). A proof of (2) for all odd sets would imply (1) in general. In fact, list the nonempty valuation classes of a positive integer set by increasing exponent of two. The $`i`$-th class, divided by its common power of two, has dimension at most $`d(P)-i+1`$, since one element from each preceding class extends any dissociated subset. The least valuation cannot cancel. Summing the resulting bounds $`2^{d(P)-i}`$ gives at most $`2^{d(P)}-1`$. The gap assumption on an entire set need not hold in each of its classes.

## The finite statement and attribution

Let $`A_0=0`$, $`A_1=1`$, and define

```math
 A_{j+1}=2 A_j-A_{\lfloor(j-1)/2\rfloor}\quad(j\ge1),
 \qquad v_j=A_{j+1}-1\quad(j\ge0).
```

These are the classical [Atkinson–Negro–Santoro numbers](https://oeis.org/A005255). See M. D. Atkinson, A. Negro and N. Santoro, [*Sums of lexicographically ordered sets*](https://doi.org/10.1016/0012-365X%2890%2990112-U), Discrete Mathematics 80 (1990), 115–122, and the [technical report, section 3, p. 7](https://carleton.ca/scs/wp-content/uploads/sites/260/TR-100.pdf#page=8). Their integer construction with lexicographically ordered subset sums supplies the unit-gap sequence. Here we control arbitrary real overshoots when the choices must come from a prescribed set, and use a separate extra element in the odd case.

**Theorem.** For $`k\ge1`$ the following implications hold.

```math
\begin{aligned}
 D\gt v_{k-1}G,\quad M\gt v_kG
      &\quad\Longrightarrow\quad d(P)\ge k+1,
 \\ D\gt v_k G,\quad P\text{ odd}
      &\quad\Longrightarrow\quad d(P)\ge k+2 .
\end{aligned}
\tag{3}
```

In the second line it suffices that $`P`$ admit no ternary zero relation with coefficient sum one. The first line holds in particular for $`D\ge v_kG`$ since $`M\gt D`$ and $`v_k\gt v_{k-1}`$.

## The moving threshold

Write $`Y=\{M-p:p\in P\}`$. This set ranges from $`0`$ to $`D`$ and has the same gaps in reverse order. Starting with $`a_0=0`$ choose increasing members of $`Y`$. For a prefix $`a_0,\ldots,a_j`$ let $`W_j`$ be the sum of its largest $`\lfloor(j+1)/2\rfloor`$ members minus the sum of its smallest equally many. Put $`W_{-1}=W_0=0`$. Define $`U_j`$ to be the largest possible signed sum of the prefix with coefficients in $`\{-1,0,1\}`$ adding to one.

The largest term may be taken with positive sign, after which the other coefficients add to zero. One takes as many outer pairs as possible. Hence

```math
 U_j=a_j+W_{j-1}.
\tag{4}
```

Whenever $`U_j\lt D`$ take $`a_{j+1}`$ to be the least member of $`Y`$ strictly above $`U_j`$. Then

```math
 a_{j+1}=U_j+e_{j+1},\qquad 0\lt e_{j+1}\le G .
\tag{5}
```

There can be no nontrivial zero relation with coefficient sum zero on any such prefix. Orient one so its last used coefficient is $`-1`$. This would express the last term as a signed sum of its predecessors with coefficients adding to one, in contradiction to the selection rule. A relation using only $`a_0`$ cannot have coefficient sum zero unless it is trivial.

Write $`\Delta_i=a_i-a_{i-1}`$. Summing the gaps crossed by the outer pairs gives

```math
 W_j=\sum_{i=1}^j \min(i,j+1-i)\Delta_i,\qquad
 \Delta_i=W_{i-2}+e_i\quad(i\ge1).
\tag{6}
```

In particular $`U_j`$ is a linear function of the overshoots with **nonnegative coefficients**. Replacing all of them by $`G`$ can only increase the bound. For unit overshoots the resulting $`a_j`$ equal $`A_j`$. Indeed adding $`a_j`$ to the previous prefix increases its width by $`a_j-a_{\lfloor j/2\rfloor}`$ for $`j\ge1`$. Equivalently, for $`j\ge1`$,

```math
 U_j=2U_{j-1}+e_j-a_{\lfloor(j-1)/2\rfloor}.
\tag{7}
```

For (7), when $`j\ge2`$ subtract $`W_{j-2}`$ from $`W_{j-1}`$ and use (4). For $`j=1`$ the formula is direct. Substituting $`e_j=1`$ and $`a_j=U_{j-1}+1`$ gives the stated recurrence. It follows that

```math
 U_j\le v_jG .
\tag{8}
```

The positive gaps in (6) for unit overshoots show that the $`v_j`$ are strictly increasing.

## Returning to the original elements

For any prefix, a signed sum with coefficient sum $`s\ge1`$ is at most $`U_j+(s-1)a_j`$. Remove $`s-1`$ positive terms and use (4) on the remainder. Thus if $`U_j\lt M`$, the corresponding $`M-a_i`$ are dissociated. A zero relation of positive coefficient sum $`s`$ would require a signed sum of the $`a_i`$ equal to $`sM`$. Negating handles negative coefficient sum, and the balanced case has already been excluded.

The first line of (3) gives $`U_j\lt D`$ for $`j\lt k`$, so the construction reaches $`a_k`$. Then $`U_k\lt M`$, as required. For the second line we have $`U_k\lt D`$ and can append $`D`$ itself. The balanced case still fails by (4). If a relation on the original elements has positive coefficient sum, this sum is at least two by hypothesis, as is automatic for odd integers. In maximizing the signed sum with fixed coefficient sum $`s\ge2`$ we can always put a positive sign on the largest member $`D`$ by exchanging coefficients. Thus in all cases the maximum is at most

```math
 D+U_k+(s-2)a_k\lt sM.
```

This proves (3) without translating an unbalanced relation as though it were balanced.

## Gap thresholds

The first values of $`v_j`$, starting at $`j=0`$, are

```math
 0,\ 1,\ 3,\ 6,\ 12,\ 23,\ 45,\ 87,\ 171,\ 336,\ 666 .
```

For $`j\ge2`$, (7) with unit overshoots gives $`v_{j+1}\le2v_j`$. Therefore for $`k\ge9`$ we have $`v_k\le336\cdot2^{k-9}`$, and in particular $`(3/2)v_k\lt 2^k-1`$. Set $`k=\lfloor\log_2 n\rfloor`$ for (1). For (2) take the unique $`k`$ such that $`2^k\lt n\le2^{k+1}`$. When $`n\ge512`$ the only remaining case with $`k\lt9`$ is $`n=512`$ in (2), for which $`(3/2)v_8\lt511`$. This proves both consequences. The same calculation starting at $`v_{20}=664635`$ permits the factor $`157/100`$ for $`n\ge2^{20}+1`$.

One can also keep track of exceptional gaps. For $`j\le n-1`$ let $`B_j`$ be the scalar product of the $`j`$ largest consecutive gaps of $`P`$ and the $`j`$ coefficients of $`U_j`$ as a linear function of $`e_1,\ldots,e_j`$, each list in decreasing order. Take $`B_0=0`$. Each overshoot lies in a different input gap, since its right endpoint is selected and all later thresholds are at least that endpoint. Pairing the largest coefficients with the largest gaps bounds $`U_j`$ by $`B_j`$. The bounds $`B_j`$ are nondecreasing by (4)–(6), since all old coefficients can only increase. Thus (3) also holds with each $`v_jG`$ replaced by $`B_j`$ for $`k\le n-1`$.

## A limit of a fixed center

A related idea is to look for a point of a $`(2^k+1)`$-element set with $`k+1`$ distances to other points, each strictly greater than the sum of its predecessors. This fails for $`k=6`$ on the following set of 65 points, symmetric about 38.

```math
 X=\{0,1,3,6,7,8,11\}\ \cup\ \{13,\ldots,63\}
 \cup\ \{65,68,69,70,73,75,76\}.
```

For each center one may take the smallest distance larger than the running sum. This gives a longest such sequence, since induction shows its running sums never exceed those of any competing sequence at the same step. The [finite check](moving_median.py) gives maximum length six. The moving threshold on $`X`$ selects $`0,1,3,6,11,20,37,73`$, giving eight elements with no balanced ternary relation. This illustrates the difference between the two selection rules. It does not disprove any conjecture about dissociation.

No independent review or Lean verification is claimed. The general question remains open here.
