# Classifying the dense case at precision two

[The earlier matrix-orbits paper, Theorem 2 and Section 5](https://github.com/1337isnot1337/solved-conjectures/blob/2127aa4170c129ac28074568654dd8f446c18158/research/erdos-572-matrix-orbits/ORBITS.md) already proves $`e=O(n^{6/5})`$ in characteristic two at depth two for every choice of directions, and a sharp point minimum with full lines and sufficiently many directions. Here we classify the stabilizers in its more-than-half range outside the case of central scalars. We also give the optimal leading constant for the edge bound. This is a restriction on one construction for [Erdős problem 572](https://www.erdosproblems.com/572).

## Setting

Use its group $`K`$ of determinant-one matrices congruent to $`I`$ at zero over $`F[t]/(t^3)`$, where $`F=\mathbb F_q`$ is a finite field of characteristic two. For $`H\le K`$ use all right cosets $`Hg`$ as points. For each $`y`$ in a set $`Y\subseteq\mathbb P^1(F)`$ use the orbits of the steps $`U_y(b)=I+btN_y`$ as lines, retaining the direction labels. Here $`b\in F`$ and

```math
N_y=\binom{1}{y}(y,1),\qquad N_\infty=E_{21}.
```

Write $`s=|Y|`$, $`M=[K:H]`$, $`Z=\{I+t^2cI:c\in F\}`$. The graph has $`e=sM`$ edges and $`n\ge M(1+s/q)`$ vertices. A full line has $`q`$ points.

**Classification.** Suppose $`s\ge q/2+7`$ and $`H\cap Z=1`$. There is no simple eight-cycle if and only if one of the following holds, with $`B`$ an additive subgroup of $`F`$.

1. $`H=\{I+t^2 bN_\alpha:b\in B\}`$ for some projective direction $`\alpha`$.
2. $`H=\{I+t bN_\alpha+t^2 \ell(b) I:b\in B\}`$ for some $`\alpha\notin Y`$ and some additive $`\ell:B\to F`$.

In both cases all lines are full. In particular the point minimum $`q^5`$ in this regime occurs exactly for $`B=F`$ among these subgroups.

## Necessity

We use the conclusions of Section 5 of the earlier paper, through its subsection on more than half the directions. Squaring elements shows that every first coefficient is a multiple of a single nilpotent matrix. If the first coefficients are all zero, every second coefficient must be singular by the two-pair interchange argument there. Additivity then places all second coefficients in one nilpotent direction, giving case 1.

Otherwise take the common first direction $`\alpha`$ to infinity by a constant change of basis. Such a conjugation preserves the steps up to relabeling and rescaling their parameters, and fixes $`Z`$. The additive moment image in the earlier paper is then of the form $`(0,u,0,v,w)`$. The proof in that subsection shows that the entire image lies either in $`w=0`$ or on the axis $`u=v=0`$. The former is impossible by the nonzero first coefficient. On the latter axis every element has the form

```math
I+t bE_{21}+t^2 \ell(b)I .
```

Indeed both off-diagonal second entries vanish, and the determinant forces the diagonal entries to agree. The exclusion of $`Z`$ makes $`\ell`$ single-valued. Multiplication gives additivity.

It remains to rule out retaining this first direction, even when lines are allowed to be short. Suppose infinity is retained. Write $`A_b=U_\infty(b)`$ and $`V_a=U_y(a)`$ for another retained direction $`y`$. Fix $`d\in B\setminus\{0\}`$, take $`b\ne0,d`$ and put $`c=b+d`$. For $`a\ne0`$,

```math
A_b V_a A_c V_a=I+td E_{21}+t^2 acI .
```

Conjugating $`H`$ by a step $`I+tuE_{12}`$ replaces $`\ell(x)`$ by $`\ell(x)+ux`$. So this product fixes a point $`P`$ whose stabilizer has $`u=(ac+\ell(d))/d`$. Choose $`a`$ so that $`A_b`$ does not fix $`P`$. This excludes at most one further value, since if $`b\in B`$ the forbidden equation is $`\ell(b)+ub=0`$, and if $`b\notin B`$ it is automatic that the step moves $`P`$.

Now the two $`V_a`$ steps move their points, since the first coefficient of any conjugate stabilizer remains in $`F E_{21}`$. The $`A_c`$ step also moves its point, since otherwise $`PA_bV_a A_c V_a=P`$ would imply $`PA_b=P`$. No two consecutive steps return because a sum of two nonzero first coefficients in distinct directions is invertible. Opposite lines cannot agree either, since the intervening nonstationary step would then join points also joined by a step in another direction, giving a two-step return. Thus this is a simple eight-cycle, a contradiction.

## Sufficiency

In case 1 all lines are full. A four-step return with cyclically different adjacent directions and nonzero parameters would have first coefficient zero and singular second coefficient. The degree-four trace of the polynomial product equals the determinant of the second coefficient in this situation, by expanding its determinant one. The leading trace is nonzero by the rank-one product formula, including when infinity occurs. This excludes such a return.

In case 2 move $`\alpha`$ to infinity as before. Every retained direction is finite and acts freely. The five moment coordinates of a finite step are $`b(1,x,x^2,x^3,x^4)`$ with $`x^2=y`$, as in the [generation calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/generation.md). They add and are invariant under conjugation. In a four-step return their sum must lie on the last coordinate axis. The first four coordinates form a Vandermonde system, so the sum of parameters within each direction is zero. With cyclically distinct neighbors this forces two alternating directions with equal parameters at opposite occurrences. The product is then a nonidentity central scalar of degree two, which belongs to no conjugate of $`H`$. This proves sufficiency.

## Optimal leading constant

For all sufficiently large $`n`$, in this family with $`s\le q`$ every eight-cycle-free graph satisfies

```math
e\le 2^{-6/5}n^{6/5}.
```

Equality holds precisely for $`s=q`$ and the classified subgroups with $`B=F`$. If all $`q+1`$ projective directions are allowed, the corresponding bound at field size $`q`$ replaces the factor by $`(1+1/q)/(2+1/q)^{6/5}`$, with equality precisely for all directions and case 1 with $`B=F`$.

To verify the estimates, $`n\to\infty`$ forces $`q\to\infty`$ since $`n\le(1+s)q^6`$. The central-scalar case $`H\cap Z\ne1`$ has $`e=O(n)`$ by Section 5 of the earlier paper. Otherwise at most one direction can act nonfreely, by the first-coefficient argument. If $`s\ge 3q^{3/4}`$, deleting this direction if necessary still meets the second direction threshold of its Theorem 2 for all sufficiently large $`q`$. The point set is unchanged, so $`M\ge q^5`$. Hence

```math
\frac e{n^{6/5}}\le\frac{s/q}{(1+s/q)^{6/5}}.
```

This function of $`s/q`$ is strictly increasing up to five. Equality in the bound at the largest allowed $`s`$ thus forces that value of $`s`$, $`M=q^5`$ and full lines, which gives the listed cases.

For $`s\lt3q^{3/4}`$ the ratio tends uniformly to zero. Indeed, Section 5, in the moment-coordinate estimate, gives $`M\ge q^3`$ throughout and $`M\gg q^4s`$ when $`s`$ exceeds a sufficiently large constant times $`\sqrt q`$. The smaller range gives $`sM^{-1/5}=O(q^{-1/10})`$, and in the larger range $`sM^{-1/5}=O((s/q)^{4/5})=O(q^{-1/5})`$. This proves the claims.
