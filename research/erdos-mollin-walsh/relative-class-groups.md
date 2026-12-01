# Relative ideal class groups at primes in a powerful triple

**Partial result for Erdős #364.** The three coupled Pell indices give an exact formula for relative ideal class groups of orders in one real biquadratic field. In particular, if an odd prime $p\ge5$ occurs in a possible middle term to exponent $2m+1$, the corresponding relative group at depth $m$ has a cyclic factor of order $p^m$. Its second factor has order $p^{m-v_p(k_{ab}k_{bc})}$. This concerns the indicated orders, whose class groups can be larger than the ordinary class group of the field.

## The orders

Use the notation of the [Pell argument](simultaneous-pell.md) for any $4\mid n$. Put

```math
K=\mathbb Q(\sqrt{ab},\sqrt{ac}),\qquad
A=\mathbb Z+\mathbb Z\sqrt{ab}+\mathbb Z\sqrt{ac}+\mathbb Z\sqrt{bc}.
```

The four terms form an integral basis of the additive group of this order, since the three nontrivial squareclasses are distinct and their product is trivial. Closure under multiplication follows, for instance, from $\sqrt{ab}\sqrt{ac}=a\sqrt{bc}$. No assertion of maximality is needed.

Let $p$ be an odd prime dividing $abc$. Relabel $a,b,c$ for this construction so that $p\mid a$ and put $i=\sqrt{ab}$, $j=\sqrt{ac}$ and $w=\sqrt{bc}$. For an integer $t\ge1$, define the suborder

```math
B_t=\mathbb Z+\mathbb Zw+p^t\mathbb Zi+p^t\mathbb Zj.
```

For an order $R$, let $\mathrm{Pic}(R)$ denote its group of invertible fractional ideal classes. Write $v_1=v_p(y_{ab})$ and $v_2=v_p(y_{ac})$ for the valuations of the fundamental integer Pell coefficients in the two ramified quadratic fields. Then, for $p\ge5$,

```math
\ker\bigl(\mathrm{Pic}(B_t)\longrightarrow\mathrm{Pic}(A)\bigr)
\simeq C_{p^{\min(t,v_1)}}\times C_{p^{\min(t,v_2)}}.
```

Here $C_1$ is the trivial group. The same formula holds for $p=3$ at depth $t=1$.

## Proof

The ideal $I=p^t A$ is common to both orders. The standard exact sequence for a change of order gives

```math
A^\times\longrightarrow
(A/I)^\times/(B_t/I)^\times\longrightarrow
\mathrm{Pic}(B_t)\longrightarrow\mathrm{Pic}(A)\longrightarrow1.
```

Equivalently one glues invertible modules along the pullback of $A$ and $B_t/I$ over $A/I$; both finite quotient rings have trivial Picard group. See Kopp and Lagarias, [Theorem 6.5, specialized to trivial ray moduli](https://arxiv.org/abs/2212.09177).

First compute the middle residue-unit quotient $G_t$. At depth one, $A/pA$ has square-zero ideal spanned by $i,j$, with complementary subalgebra spanned by $1,w$. An element is a unit precisely when its component in the latter subalgebra is a unit. Thus the quotient has order $p^2$. Passing from level one to level $t$ multiplies the number of units in $A/I$ by $p^{4(t-1)}$ and those in $B_t/I$ by $p^{2(t-1)}$. This follows by lifting units through nilpotent ideals. Hence $|G_t|=p^{2t}$.

The classes of $1+i$ and $1+j$ generate independent cyclic subgroups of order $p^t$ for $p\ge5$. In a power $(1+i)^k=X+Y i$, the rational part $X$ is one modulo $p$ and $v_p(Y)=v_p(k)$ by the binomial argument in the [local calculation](simultaneous-pell.md). This argument only uses $v_p(i^2)=1$ and a unit rational part. It also yields the assertion at depth one for every odd $p$. For a product $(X+Y i)(X'+Y'j)$, the coefficients in the $i,j$ directions are $YX',XY'$, since $ij=aw$. Consequently it lies in the subalgebra spanned by $1,w$ precisely when both exponents are zero modulo $p^t$. The two cyclic subgroups therefore exhaust $G_t$ by the order calculation.

Consider the image of $A^\times$. If $u$ is a unit and $F$ runs over the three quadratic subfields, the product of the three relative norms $N_{K/F}(u)$ equals $u^2 N_{K/\mathbb Q}(u)$. Each relative norm is a unit of $A\cap F=\mathbb Z[\sqrt d]$ in its respective field. Signs, and passing from all units in any such quadratic order to its norm-one subgroup, introduce only powers of two in the indices. Since $G_t$ is an odd-order group, the images of the three fundamental norm-one Pell units generate the entire global unit image.

The field of $w$ contributes trivially. In the field of $i$, the fundamental unit has image in the first cyclic subgroup: the residue-unit group of the quadratic subalgebra modulo its scalar units has order $p^t$, by the same nilpotent lifting argument, and the class of $1+i$ already generates it. The order of the fundamental unit's image is $p^{\max(0,t-v_1)}$ by the binomial valuation formula. The identical argument in the field of $j$ gives the second cyclic factor. Quotienting $G_t$ by these images proves the assertion. At $p=3$, $t=1$, use the first-order congruence in place of the valuation formula.

## Consequences for the full supports

Return to the original labeling. Suppose $p\ge5$ divides the squarefree part $b$ of the middle term and $v_p(n)=2m+1$ with $m\ge1$. The two relevant fields are now those of $\sqrt{ab}$ and $\sqrt{bc}$. The [coprime-index theorem](simultaneous-pell.md) gives one fundamental valuation equal to $m$ and the other equal to $m-v_p(k_{ab}k_{bc})$. Setting $t=m$ proves the two factor orders claimed above.

There is also a simultaneous necessary divisibility with no restriction on which of the three terms supplies a prime. For a hypothetical powerful triple, let $P$ be the set of all primes $p\ge5$ dividing $D=abc$. At each such $p$ form the depth-one order killing the two ramified directions as above, and let $B$ be their intersection in $A$. Write $r_p$ for the number of the two ramified fundamental coefficients divisible by $p$. The Chinese remainder theorem splits the residue-unit quotient into the product of the local groups. Its global unit image splits into its primary groups, because the different local factors have pairwise coprime orders. Thus the relative kernel has order $\prod_{p\in P}p^{r_p}$. Since a missing coefficient forces $p$ into its index,

```math
\prod_{p\in P}p^2\ \mid
\ \left|\ker\bigl(\mathrm{Pic}(B)\to\mathrm{Pic}(A)\bigr)\right|
\,k_{ab}k_{ac}k_{bc}.
```

In particular, when all three indices equal one, the full relative kernel is the product of the rank-two groups $C_p\times C_p$ for every $p\in P$. To turn this into a contradiction would require an arithmetic restriction on those class groups for the complete support. The [congruence construction](shared-indices.md) shows why requiring the same local behavior at any prescribed finite list of primes cannot suffice.
