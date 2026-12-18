# A paired exact-count estimate with arbitrary intersections

This is the paired step in the [proof for degrees 77 and 78](REGULAR-77.md). It does not assume that any neighborhood intersections are small.

## Statement and use in the induction

Write $s=38$ and $m=76$. Each position of a set $T$ of $m$ vertices has a three-element list containing two designated colors $b,c$. Write $d$ for the third color at each position. This third color may vary across positions. The probability space consists of independent uniform list colors throughout the digraph.

A system of constraints forbids events in which a specified center has a specified color and sufficiently many of its active successors have the same color. **Suppressing** a listed color at a position ignores all occurrences of that position in constraints of this color. If the center is suppressed the constraint is dropped. Write $Z$ for the survival probability of a system $S'$ before any suppressions at $T$.

Assume $Z>0$. In the system $S'$ and after any previous suppressions at other positions of $T$, suppressing one color at a new position multiplies survival by at most $R=1.0263$, and suppressing two colors at once costs at most $L=1.05$. Also assume that suppressing all three costs at most $LR$ at each new position. These are exactly the price hypotheses used below.

Let $E_a$ denote the event that precisely 38 of the 76 positions of $T$ have color $a$. Then

```math
\boxed{\displaystyle
\frac{\Pr[\text{survive }S'\mid E_b]+\Pr[\text{survive }S'\mid E_c]}{2Z}<2.295.}\tag{1}
```

In the paired induction, the two absent constraints are at one center $v$, have colors $b,c$, and share a further eligible successor $u$. When both prior active sets have size 76, they must be the same set $`T=N^+(v)\setminus\{u\}`$. Suppress **all** colors at $v,u$ to obtain $S'$ at price at most $J$. The constraints at $v$ have then disappeared, which gives the assumed prices at $T$ from the induction. This initial relaxation also covers the strengthened pivotal events where the occurrences of $u$ have already been ignored in the survival test.

Both forced colors at $v,u$ are independent of survival in $S'$ and of the exact count on $T$. Thus (1) gives the following bound on the mean of the two strengthened pivotal probabilities, each expressed relative to survival before the relaxation:

```math
\frac{J}{9}\frac{\binom{76}{38}2^{38}}{3^{76}}\cdot 2.295.
```

The remaining cases, in which a prior active set has fewer than 76 positions, use the individual bounds.

## A fourth symbol

Use a symbol $`*`$ matching no color. Suppressing a set of colors at a position has the same effect as replacing any draw of one of these colors there by $`*`$. Index the labels at $T$ by $0,1,2$. First choose the order of $b,c$ uniformly, the same at every position, to define labels 0 and 1. Label 2 is always the local third color.

For $p=(i,j,k)$ with nonnegative coordinates and $|p|=i+j+k\le m$, use a uniformly random arrangement of $i$ zeros, $j$ ones, $k$ twos and $m-|p|$ stars at $T$. Draw all exterior colors normally. Let $u(p)$ be the resulting mean survival probability in $S'$ divided by $Z$. We have $u(i,j,k)=u(j,i,k)$. For all $p$,

```math
0\le u(p)\le (LR)^m. \tag{2}
```

Indeed, survival at any assignment implies survival when all positions of $T$ are stars, which is obtained by suppressing all three colors at each position.

For a label $a$ and the corresponding unit vector $e_a$, write

```math
\Delta_a u(p)=u(p)-u(p+e_a).
```

For each subset $A$ of the three labels and each $p$ with $|p|\le m-|A|$ we claim

```math
0\le \Big(\prod_{a\in A}\Delta_a\Big)u(p)\le u(p). \tag{3}
```

To prove the claim, preselect uniformly distinct star positions, one for each label in $A$. Couple all terms by filling some of these positions with their assigned labels. Every resulting arrangement is uniform given its counts. Hold the exterior, the label order and this arrangement of positions fixed. If the initial arrangement does not survive, filling any stars cannot make it survive. Otherwise, survival after several fillings is equivalent to survival after each of them separately. Each constraint is for just one color and can be affected by at most one of the selected fillings. This remains true with varying local third colors, since there is at most one filling with label 2 and its color is different from $b,c$. The alternating sum over the subsets of fillings is therefore the product of their individual failure indicators in a surviving initial arrangement. Averaging proves both inequalities in (3).

## Random marks

For $`A\subseteq\{0,1,2\}`$ let $G_A(r)$ be the mean survival probability divided by $Z$ when $r$ uniformly chosen positions of $T$ have the labels in $A$ suppressed. All colors before suppressions are drawn normally, and the label order is chosen as above. Then $G_A(0)=1$ and $G_A(r)\ge1$. By taking the first $r$ and then the first $r+1$ positions in a uniform order, the price hypotheses give

```math
G_A(r+1)-\lambda_A G_A(r)\le0,\qquad
\lambda_A=\begin{cases}
R&|A|=1,
\\ L&|A|=2.
\end{cases}\tag{4}
```

The quantities $G_A(r)$ are explicit linear forms in $u$. Their coefficients are the probabilities of each profile after the suppressions. For example, for $`A=\{1,2\}`$ the number $w$ of stars has law $`\mathop{\mathrm{Bin}}(r,2/3)`$, the other $r-w$ marked positions are zeros, and the remaining $m-r$ positions have ordinary uniform labels. For $`A=\{a\}`$ the number of stars instead has law $`\mathop{\mathrm{Bin}}(r,1/3)`$, and the count of unmarked occurrences of $a$ has independent law $`\mathop{\mathrm{Bin}}(m-r,1/3)`$. All other positions have independent uniform choices between the remaining two labels. In each case the arrangement conditional on the profile is uniform by permutation symmetry.

Write $G_0$ for the common unmarked value one. The left side of (1) is the linear form

```math
V=\sum_{j=0}^{38}2^{-38}\binom{38}{j}\,u(38,j,38-j).
```

Here the random order of the two designated colors performs precisely the required averaging.

## Exact inequality certificate

Run `python3 check_regular_paired.py` in this folder with [`regular-paired.txt`](regular-paired.txt) present. The [checker](check_regular_paired.py) uses only the Python standard library. The text file supplies nonnegative integer multipliers, all divided by $10^{12}$. The checker does not use an optimization solver or floating-point comparisons. It first works with $R_0=1.0268$, retaining $L=1.05$.

Form a linear expression $D$ by summing the following terms with the supplied multipliers.

* A **base** row adds $G_0$.
* A **first** or **second** row specifies a profile and one or two distinct coordinate indices. It adds the negative of the corresponding difference in (3).
* A **mark** row specifies a mode and a number $r$. The modes **one0**, **one2**, **both0** specify $`A=\{0\},\{2\},\{1,2\}`$ respectively. Its term is

```math
G_A(r+1)-\lambda_A^0G_A(r)+(\lambda_A^0-1)G_0,
```

where $\lambda_A^0$ is $R_0$ for singletons and $L$ for pairs.

Write $\alpha$ for the total coefficient of the explicit $G_0$ terms, before expanding $G_A(r)$, and $M$ for the sum of the mark multipliers for singleton sets. Equations (3) and (4) and $G_A(r)\ge1$ give

```math
D\le \alpha-(R_0-R)M.
```

The exact values are $\alpha=2.303470247368676$ and $M=18.388948830820$.

It remains to check that $D$ dominates $V$ up to a small explicit residual. In $D-V$ eliminate every profile $p$ with at least three stars, in increasing order of $|p|$, by the identity

```math
u(p)=\Delta_0\Delta_1\Delta_2u(p)
 +\sum_{\varnothing\ne A\subseteq\{0,1,2\}}
    (-1)^{|A|+1}u\Big(p+\sum_{a\in A}e_a\Big).
```

The checker sorts the first two coordinates of every profile using symmetry. Since $V$ has no interior profiles it may equally be subtracted after these substitutions.

All terms now involve either a third difference or a value of $u$. By (2) and (3) each is in $[0,(LR_0)^m]$. The checker sums the absolute values of all negative coefficients, obtaining $\varepsilon<0.000001120$. Its exact comparison gives

```math
V\le\alpha-(R_0-R)M+\varepsilon(LR_0)^{76}<2.295.
```

In particular the result does not rely on treating small coefficient errors as zero. Keeping $R=R_0$ also yields $V<2.304$ under that weaker price assumption.
