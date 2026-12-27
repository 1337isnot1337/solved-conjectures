# Orbits on tuples and the cycle index of a generalised wreath product

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3575)

[Cameron, Gewurz and Merola](https://doi.org/10.1016/j.disc.2006.11.054) ask for a formula that counts the orbits on $`n`$-tuples of an arbitrary generalised wreath product, "or (better) to calculate its cycle index". Theorem 1 gives the first and Theorem 2 gives the second, for finite groups and for oligomorphic groups.

An earlier version of this page proved Theorem 2 for finite groups only, by averaging over the group. The OpenAI Codex session that reviewed it suggested the present proof by counting fixed orbits, which also covers oligomorphic groups.

## Setting

Let $`I`$ be a finite partially ordered set. For each $`i\in I`$ let $`G_i`$ be a permutation group on a nonempty set $`X_i`$. Put $`U(i)=\{j\in I:j\gt i\}`$. For $`J\subseteq I`$ put $`X_J=\prod_{j\in J}X_j`$, which is one point if $`J=\emptyset`$, and let $`x_J`$ be the projection of $`x\in X_I`$ to $`X_J`$. The *generalised wreath product* $`W`$ ([Bailey, Praeger, Rowley and Speed](https://doi.org/10.1112/plms/s3-47.1.69)) consists of all families $`f=(f_i)_{i\in I}`$ of functions $`f_i:X_{U(i)}\to G_i`$. It acts on $`X=X_I`$ by

```math
(xf)_i=x_i\,f_i(x_{U(i)})\qquad(i\in I).
```

If $`I`$ has two elements, $`W`$ is the direct product in its product action or the wreath product in its imprimitive action.

For a finite set $`N`$ let $`\Pi(N)`$ be the set of partitions of $`N`$, ordered by refinement. So $`\pi\le\sigma`$ means that every block of $`\pi`$ lies in a block of $`\sigma`$. Let $`\pi\wedge\sigma`$ be the coarsest common refinement, let $`\hat0`$ be the partition into single points and $`\hat1`$ the partition with one block. A map $`\varphi:I\to\Pi(N)`$, $`i\mapsto\pi_i`$, is *order-preserving* if $`i\lt j`$ implies $`\pi_i\le\pi_j`$. For such a map put

```math
\pi_i^+=\bigwedge_{j\gt i}\pi_j,
```

which is $`\hat1`$ if $`i`$ is maximal. Then $`\pi_i\le\pi_i^+`$. For a block $`B`$ of $`\pi_i^+`$ let $`B/\pi_i`$ be the set of blocks of $`\pi_i`$ that lie in $`B`$.

## Orbits on tuples

For a permutation group $`G`$ on $`X`$ let $`F_n^*(G)`$ be the number of its orbits on $`X^n`$, and let $`F_n(G)`$ be the number of its orbits on $`n`$-tuples of distinct points, with $`F_0(G)=1`$. In this section the sets $`X_i`$ may be infinite. The numbers may then be infinite cardinals.

> **Theorem 1.** For every $`n`$-element set $`N`$,
>
> $`F_n^*(W)=\sum_{\varphi}\ \prod_{i\in I}\ \prod_{B\in\pi_i^+}F_{|B/\pi_i|}(G_i),`$
>
> where $`\varphi`$ runs over all order-preserving maps from $`I`$ to $`\Pi(N)`$. The number $`F_n(W)`$ is the sum of the same terms over those $`\varphi`$ for which $`\bigwedge_{i\in I}\pi_i=\hat0`$.

*Proof.* Write a tuple as $`x=(x^a)_{a\in N}`$ with $`x^a\in X`$. For $`i\in I`$ let $`\pi_i`$ be the partition of $`N`$ in which $`a`$ and $`b`$ are in the same block when $`x^a_j=x^b_j`$ for all $`j\ge i`$. This defines an order-preserving map $`\varphi`$, the *type* of $`x`$. Two elements $`a,b`$ are in the same block of $`\pi_i^+`$ if and only if $`x^a_{U(i)}=x^b_{U(i)}`$. For $`B\in\pi_i^+`$ let $`p_{i,B}`$ be this common projection. Then

(a) for fixed $`i`$, the points $`p_{i,B}`$ with $`B\in\pi_i^+`$ are distinct.

Two elements $`a,b`$ of the same block $`B`$ of $`\pi_i^+`$ are in the same block of $`\pi_i`$ if and only if $`x^a_i=x^b_i`$. So $`x`$ gives an injective map $`u_{i,B}:B/\pi_i\to X_i`$ for each $`i\in I`$ and $`B\in\pi_i^+`$, where the block of $`a`$ goes to $`x^a_i`$.

(b) For a given order-preserving map $`\varphi`$, this is a bijection between the tuples of type $`\varphi`$ and all families $`(u_{i,B})`$ of injective maps $`u_{i,B}:B/\pi_i\to X_i`$.

Indeed, a family defines a tuple $`x`$ with coordinates $`x_i^a`$. We show that $`x`$ has type $`\varphi`$, starting with the maximal elements of $`I`$ and going down. If the partitions of $`x`$ agree with $`\varphi`$ for all $`j\gt i`$, then $`x^a_{U(i)}=x^b_{U(i)}`$ means that $`a`$ and $`b`$ are in the same block $`B`$ of $`\pi_i^+`$. Since $`u_{i,B}`$ is injective, $`x^a_i=x^b_i`$ then means that they are in the same block of $`\pi_i`$.

An element $`f\in W`$ takes the tuple $`x`$ to the tuple with entries $`x^af`$. Equal projections to $`U(i)\cup\{i\}`$ or $`U(i)`$ have equal images, and the same holds for $`f^{-1}`$. So $`f`$ preserves the type. It takes $`u_{i,B}`$ to $`u_{i,B}`$ followed by $`f_i(p_{i,B})`$. By (a) the elements $`f_i(p_{i,B})\in G_i`$, for all $`i`$ and all $`B\in\pi_i^+`$, can be prescribed arbitrarily. So two families $`(u_{i,B})`$ and $`(v_{i,B})`$ are in the same orbit of $`W`$ if and only if $`u_{i,B}`$ and $`v_{i,B}`$ are in the same orbit of $`G_i`$ for all $`i`$ and $`B`$. An injective map from $`B/\pi_i`$ to $`X_i`$ is a tuple of $`|B/\pi_i|`$ distinct points. Hence the number of orbits on tuples of type $`\varphi`$ is the product in the theorem.

The entries $`x^a`$ are distinct if and only if no two elements of $`N`$ are in the same block of every $`\pi_i`$, that is, if $`\bigwedge_i\pi_i=\hat0`$. $`\square`$

**The two known cases.**

- *$`n`$-transitive factors* ([Praeger, Rowley and Speed](https://doi.org/10.1017/S1446788700026173)). If every $`G_i`$ is $`n`$-transitive, every factor in Theorem 1 is 1. So $`F_n^*(W)`$ is the number of order-preserving maps from $`I`$ to $`\Pi(N)`$.
- *Pairs* (Bailey, Praeger, Rowley and Speed). Let $`n=2`$ and let every $`G_i`$ be transitive. Then $`\Pi(N)=\{\hat0\lt\hat1\}`$. For an order-preserving map $`\varphi`$ let $`S`$ be the set of maximal elements of $`\{i:\pi_i=\hat0\}`$. This gives a bijection between the maps $`\varphi`$ and the antichains $`S`$ of $`I`$. A factor $`F_2(G_i)`$ occurs exactly when $`\pi_i=\hat0`$ and $`\pi_i^+=\hat1`$, that is, for $`i\in S`$. All other factors are $`F_1(G_i)=1`$. So $`F_2^*(W)=\sum_S\prod_{i\in S}F_2(G_i)`$.

## Orbits fixed by a permutation of the positions

Let $`G`$ be a permutation group on $`X`$, and let $`\tau`$ be a permutation of a finite set $`N`$. For an injective map $`u:N\to X`$ let $`\tau u`$ be the map $`a\mapsto u(a\tau)`$, and for $`g\in G`$ let $`ug`$ be the map $`a\mapsto u(a)g`$. Then $`\tau(ug)=(\tau u)g`$, so $`\tau`$ permutes the orbits of $`G`$ on injective maps $`N\to X`$. Let $`M_\tau(G)`$ be the number of orbits that $`\tau`$ fixes. In other words, $`M_\tau(G)`$ is the number of orbits that contain a map $`u`$ with $`\tau u=ug`$ for some $`g\in G`$. It depends only on $`G`$ and on the cycle lengths of $`\tau`$. For $`\tau=1`$ we have $`M_\tau(G)=F_n(G)`$ with $`n=|N|`$.

> **Theorem 2.** Let $`\tau`$ be a permutation of a finite set $`N`$. Then
>
> $`M_\tau(W)=\sum_{\varphi}\ \prod_{i\in I}\ \prod_{O}M_{\tau_{i,O}}(G_i).`$
>
> Here $`\varphi`$ runs over all order-preserving maps from $`I`$ to $`\Pi(N)`$ for which all partitions $`\pi_i`$ are invariant under $`\tau`$ and $`\bigwedge_{i\in I}\pi_i=\hat0`$. In the last product $`O`$ runs over the orbits of $`\tau`$ on the blocks of $`\pi_i^+`$. For such an orbit choose a block $`B\in O`$. Then $`\tau_{i,O}`$ is the permutation of $`B/\pi_i`$ induced by $`\tau^{|O|}`$.

If all $`\pi_j`$ are invariant under $`\tau`$, then so is $`\pi_i^+`$. Another choice of $`B\in O`$ gives a permutation $`\tau_{i,O}`$ with the same cycle lengths, because $`\tau`$ commutes with $`\tau^{|O|}`$. So the product is well defined.

*Proof.* We use the notation of the proof of Theorem 1. An injective map $`N\to X`$ is a tuple $`x=(x^a)_{a\in N}`$ of distinct points, and $`\tau x`$ is the tuple with entries $`x^{a\tau}`$. If $`x`$ has type $`(\pi_i)`$, then $`a`$ and $`b`$ are in the same block of the $`i`$-th partition of $`\tau x`$ if and only if $`a\tau`$ and $`b\tau`$ are in the same block of $`\pi_i`$. Since $`W`$ preserves types, an orbit that is fixed by $`\tau`$ has a type $`\varphi`$ whose partitions are all invariant under $`\tau`$. Fix such a $`\varphi`$ with $`\bigwedge_i\pi_i=\hat0`$.

By (b) and the description of the orbits in the proof of Theorem 1, the orbits of $`W`$ on tuples of type $`\varphi`$ correspond to the families $`(\omega_{i,B})`$, where $`\omega_{i,B}`$ is an arbitrary orbit of $`G_i`$ on the injective maps $`B/\pi_i\to X_i`$, for $`i\in I`$ and $`B\in\pi_i^+`$. If $`x`$ has the maps $`u_{i,B}`$, then $`\tau x`$ has the maps

```math
B/\pi_i\to X_i,\qquad b\mapsto u_{i,B\tau}(b\tau).
```

So $`\tau`$ fixes the orbit of $`x`$ if and only if

```math
\omega_{i,B}=\{\,b\mapsto u(b\tau)\ :\ u\in\omega_{i,B\tau}\,\}\qquad\text{for all }i\in I\text{ and }B\in\pi_i^+.\tag{1}
```

For different $`i`$, or for different orbits $`O`$ of $`\tau`$ on the blocks of $`\pi_i^+`$, the conditions (1) involve different $`\omega_{i,B}`$. Let $`O=\{B_0,B_1,\dots,B_{r-1}\}`$ with $`B_t=B_0\tau^t`$. Relabelling by $`\tau`$ is a bijection from the orbits of $`G_i`$ on injective maps $`B\tau/\pi_i\to X_i`$ to those on injective maps $`B/\pi_i\to X_i`$. So the conditions (1) for $`B_{r-1},B_{r-2},\dots,B_1`$ determine $`\omega_{i,B_{r-1}},\dots,\omega_{i,B_1}`$ from $`\omega_{i,B_0}`$. The condition for $`B_0`$ then says that $`\omega_{i,B_0}`$ does not change when it is relabelled by $`\tau^r`$. The number of such orbits $`\omega_{i,B_0}`$ is $`M_{\tau_{i,O}}(G_i)`$. Hence the number of fixed orbits of type $`\varphi`$ is the product in the theorem. $`\square`$

## The cycle index

For a sequence $`m=(m_1,m_2,\dots)`$ of nonnegative integers with finite sum put $`|m|=\sum_kkm_k`$ and $`z_m=\prod_kk^{m_k}m_k!`$. Let $`M_m(G)`$ be $`M_\tau(G)`$ for a permutation $`\tau`$ of $`|m|`$ points with $`m_k`$ cycles of length $`k`$ for all $`k`$. We write $`s^m=\prod_ks_k^{m_k}`$.

The *cycle index* of a permutation group $`H`$ on a finite set is

```math
Z(H)=\frac1{|H|}\sum_{h\in H}\ \prod_{k\ge1}s_k^{c_k(h)},
```

where $`c_k(h)`$ is the number of $`k`$-cycles of $`h`$. A permutation group $`G`$ on a set $`X`$ is *oligomorphic* if it has finitely many orbits on $`X^n`$ for every $`n`$. All permutation groups on finite sets are oligomorphic. The *modified cycle index* of an oligomorphic group $`G`$ is

```math
\widetilde Z(G)=\sum_\Delta Z(G_\Delta^\Delta),
```

where $`\Delta`$ runs over representatives of the orbits of $`G`$ on finite subsets of $`X`$, and $`G_\Delta^\Delta`$ is the permutation group on $`\Delta`$ induced by its setwise stabilizer ([Cameron, *Oligomorphic Permutation Groups*](https://doi.org/10.1017/CBO9780511549809)). It is a formal power series in $`s_1,s_2,\dots`$.

**Lemma 1.** For every oligomorphic group $`G`$,

```math
\widetilde Z(G)=\sum_m\frac{M_m(G)}{z_m}\,s^m.\tag{2}
```

If $`X`$ is finite, then moreover

```math
Z(G)=\sum_{|m|\le|X|}M_m(G)\prod_k\frac{(s_k-1)^{m_k}}{k^{m_k}\,m_k!},\qquad
M_m(G)=\Bigl[\ \prod_kk^{m_k}\frac{\partial^{m_k}}{\partial s_k^{m_k}}\ Z(G)\Bigr]_{s_1=s_2=\dots=1}.\tag{3}
```

*Proof.* Let $`\tau`$ be a permutation of $`N`$ with $`m_k`$ cycles of length $`k`$, and let $`|N|=n`$. Let $`\Delta`$ be an $`n`$-element subset of $`X`$ and $`H=G_\Delta^\Delta`$. Each orbit of $`G`$ on injective maps $`N\to X`$ whose image is in the orbit of $`\Delta`$ meets the set of bijections $`N\to\Delta`$ in one orbit of $`H`$, and $`H`$ acts freely on these bijections. So each such orbit contains $`|H|`$ bijections $`u:N\to\Delta`$. If $`\tau`$ fixes the orbit, then for each of these $`u`$ there is exactly one $`h\in H`$ with $`\tau u=uh`$. This $`h`$ has the same cycle lengths as $`\tau`$. Conversely, for each $`h\in H`$ with these cycle lengths there are exactly $`z_m`$ bijections $`u:N\to\Delta`$ with $`\tau u=uh`$. So the number of fixed orbits that belong to $`\Delta`$ is $`z_m/|H|`$ times the number of $`h\in H`$ with $`m_k`$ cycles of length $`k`$ for all $`k`$. This is $`z_m`$ times the coefficient of $`s^m`$ in $`Z(H)`$. The sum over all $`\Delta`$ with $`n`$ elements gives (2).

Now let $`X`$ be finite. For an injective map $`u:N\to X`$ the number of $`g\in G`$ with $`\tau u=ug`$ is $`|G|`$ divided by the size of the orbit of $`u`$ if $`\tau`$ fixes this orbit, and 0 otherwise. So $`M_m(G)`$ is the average over $`g\in G`$ of the number of injective maps $`u`$ with $`\tau u=ug`$. Such a map takes the cycles of $`\tau`$ to different cycles of $`g`$ of the same length. With $`c_k=c_k(g)`$ there are

```math
\prod_kk^{m_k}\,c_k(c_k-1)\cdots(c_k-m_k+1)
```

such maps. This is the value at $`s=(1,1,\dots)`$ of the derivative in (3), applied to $`\prod_ks_k^{c_k}`$. This proves the second formula in (3), and the first one is the Taylor expansion of the polynomial $`Z(G)`$ at $`s=(1,1,\dots)`$. There is no injective map if $`|m|\gt|X|`$. $`\square`$

So the numbers $`M_m(G)`$ and the cycle index, or the modified cycle index, determine each other. Every number $`M_m(W)`$ in Theorem 2 is a finite sum of products of numbers $`M_{m'}(G_i)`$. Together with Lemma 1 this calculates the cycle index of $`W`$ from the cycle indices of the factors if all $`X_i`$ are finite. If all $`G_i`$ are oligomorphic, then $`W`$ is oligomorphic by Theorem 1, and Theorem 2 calculates every coefficient of $`\widetilde Z(W)`$ from the series $`\widetilde Z(G_i)`$.

> **Corollary.** The cycle index of a generalised wreath product of finite permutation groups is determined by the partially ordered set and the cycle indices of the factors. The same holds for oligomorphic groups and the modified cycle index.

## Remarks

**Special cases.** For $`\tau=1`$ Theorem 2 is the formula for $`F_n(W)`$ in Theorem 1. If $`I`$ does not contain the four-element partially ordered set N with $`a\lt c`$, $`b\lt c`$, $`b\lt d`$ as an induced suborder, then $`W`$ is built from the factors by direct and wreath products, and $`Z(W)`$ can also be found by applying the known formulas for these two products repeatedly, as Cameron, Gewurz and Merola note. Theorem 2 needs no condition on $`I`$.

**Parker vectors.** Let $`\tau`$ be a cycle of length $`k`$ and let $`X`$ be finite. By (3), $`M_\tau(G)=k\,\partial Z(G)/\partial s_k`$ at $`s=(1,1,\dots)`$. This is the $`k`$-th entry $`P_k(G)`$ of the Parker vector of $`G`$. A partition of the $`k`$ points that is invariant under $`\tau`$ is determined by the number $`d`$ of its blocks, a divisor of $`k`$, and refinement corresponds to divisibility. Theorem 2 becomes

```math
P_k(W)=\sum_{(d_i)}\ \prod_{i\in I}P_{d_i/e_i}(G_i),\qquad e_i=\operatorname{lcm}\{d_j:j\gt i\},
```

where the sum runs over all families of divisors $`d_i`$ of $`k`$ with $`e_i\mid d_i`$ for all $`i`$ and $`\operatorname{lcm}\{d_i:i\in I\}=k`$. We use this case for [Problem 28 on Cameron's page](https://github.com/1337isnot1337/solved-conjectures/issues/3559).
