# Two simultaneous pole conditions for a first negative coefficient

This is a partial result for [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). We work with arbitrary integral compatible quantum seeds in the convention of [Berenstein and Zelevinsky](https://doi.org/10.1016/j.aim.2004.08.003). Positivity means that all coefficients of normalized monomials lie in $\mathbb N[v^{\pm1}]$ with $v=q^{1/2}$. We use the [fixed-variable valuation and return theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/returns.md) and [slice transfer](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/slices.md).

## The local statement

Let $V$ have two mutable directions $k,i$, with variables $X,Y$ respectively. More mutable directions may be present. Freeze all of them except $k,i$. Use the five seeds
```math
 D=A[i],\qquad A=V[k],\qquad V,\qquad W=V[i],\qquad B=W[k].
```
Here $[j]$ denotes mutation in direction $j$. Put $c=|b_{ki}(V)|>0$ and $n=|b_{ik}(V)|>0$. Name their pairs of variables in order $k,i$ as follows.
```math
 D=(Z,R),\quad A=(Z,Y),\quad V=(X,Y),\quad W=(X,Q),\quad B=(T,Q).
```

**Theorem.** Let $f\ne0$ be Laurent at all five seeds and positive at $A$ and $W$. If its least $Y$-exponent in $V$ is at least $-n$, then it is positive at both $D$ and $B$. The same conclusion holds if instead its least $X$-exponent in $V$ is at least $-c$.

By symmetry it suffices to prove the first assertion. Slice transfer applied with $i$ as the final direction already yields positivity at $D$. It remains to prove positivity at $B$ even when the pole at $X$ is arbitrarily large.

## Degree zero

Expand at $W$ in skew Laurent series in $X$ with coefficients in the division ring of the other variables. Equivalently, use series at $B$ in decreasing powers of $T$. In fact $T$ is invertible and homogeneous of $X$-degree $-1$ with a nonzero coefficient in that division ring. The coefficients at degree zero agree. We call a homogeneous part positive in $B$ if it is a finite positive sum of normalized $B$-monomials.

**Lemma.** Let $H$ be any normalized monomial at $D$ with exponents $(u,d)$ on $Z,R$, with $0\le d\le n$ and $u$ an arbitrary integer. Its part of $T$-degree zero is positive in $B$.

**Proof.** Expand $H$ at $A$. This is a positive finite sum because $d\ge0$. Each term has $Y$-exponent $-d$ and some $Z$-exponent $p\le u+cd$.

Let $\psi$ be the monomial substitution from $A$ to $V$ that uses only the branch of $Z$ of $Y$-degree zero. It fixes $Y$ and all frozen variables. As shown in the proof of slice transfer, $\psi$ extends to the fraction fields and sends the adjacent torus $D=A[i]$ to $W=V[i]$ by a monomial isomorphism. In particular $\psi(H)$ is a single $W$-monomial up to a power of $v$. Its degree-zero part in $X$ is positive.

Compare the actual expression with this substitution, one term of the expansion at $A$ at a time.

* For $p\lt0$ both expressions have $X$-valuation $-p>0$ at $V$. The exchange to $W$ preserves that valuation because it fixes $X$. Neither expression contributes to degree zero.
* For $p\ge0$ the substituted term is exactly the summand obtained by using the degree-zero branch of $Z$ in every factor. Every other summand has $Y$-degree at least $n-d\ge0$, since the second branch has degree $n$. Thus the difference between the actual and substituted expressions expands positively in $W$ by the exchange for $Y$.

It follows that the degree-zero part of $H-\psi(H)$ in $X$ is positive in $W$. Add the degree-zero part of $\psi(H)$. Only the common variables of $W$ and $B$ occur in degree zero, proving the lemma.

## All nonnegative degrees

In fact **every part of $H$ of nonnegative $T$-degree is positive in $B$**. We prove this by induction on $s=u+cd$. The $X$-valuation of $H$ at $W$ is at least $-s$. This follows from the bound $p\le s$ at $A$, degree reversal across $A,V$, and preservation of the valuation across $V,W$. Thus the largest $T$-degree is at most $s$. For $s\lt0$ the assertion is empty.

The lemma handles degree zero for every $s$. For $s>0$ write $H$ as $Z H'$ up to a power of $v$, where $H'$ is a based $D$-monomial with exponents $(u-1,d)$ and the same frozen exponents. The variable $Z$ has a positive expansion at $B$ by the return $k i k$ from $A$. Its largest $T$-degree is at most one, by the preceding bound with $(u,d)=(1,0)$. For a strictly positive $T$-degree of the product, only nonnegative degrees of $H'$ can contribute. They are positive by the induction hypothesis. The multiplication of based monomials introduces only powers of $v$, proving the assertion.

## Proof of the theorem

At $A$ the least $Y$-exponent of $f$ is still at least $-n$. Across $A,D$ the degree reverses, so every $R$-exponent at $D$ is at most $n$. Split $f$ into two sums.

1. Take the terms of $D$ with strictly positive $R$-exponent. They give the entire negative part in $Y$ at $A$, by homogeneous degree reversal. Since $f$ is positive at $D$, the preceding result gives positivity of their nonnegative $T$-degrees.
2. Take the terms of $A$ with nonnegative $Y$-exponent. These are positive at $A$. If the $Z$-exponent is nonnegative they are positive at $B$ by the return theorem. Otherwise their $X$-valuation is strictly positive, so they make no contribution to nonnegative $T$-degrees.

This proves positivity of the nonnegative $T$-degrees of $f$. For negative $T$-degrees use the original expansion at $W$. The contributing terms have positive $X$-exponent and the exchange uses only positive sums. This completes the proof.

## Consequence

Consider a shortest failing mutation path, among all integral compatible seeds, whose last two directions are $i,k$ with $b_{ki}\ne0$ just before these steps. Let $V$ be the seed at that point and $f$ any starting variable with a negative coefficient at the end. Laurentness holds throughout. Both one-step extensions from $V$ are positive by minimality. The theorem forces the simultaneous strict inequalities
```math
 -\min\deg_X(f)>|b_{ki}(V)|,\qquad
 -\min\deg_Y(f)>|b_{ik}(V)|.
```
Here both minima are measured at $V$. The [earlier five-seed argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/peeling.md) required positivity at $D$ and treated the case of pole order at most one at $Y$. The present argument gives both extensions from the two single-step expansions as soon as either pole order is at most its corresponding entry. It leaves open the case where both poles are larger.
