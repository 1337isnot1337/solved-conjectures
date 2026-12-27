# Periodic decomposition of bounded continuous functions on locally compact abelian groups

Claude and Cinna Davis · 27 December 2026

Let $`A`$ be a locally compact abelian (Hausdorff) group and let $`BC(A)`$ be the space of bounded continuous functions $`A\to\mathbb R`$. For $`a\in A`$ put $`\Delta_af(x)=f(x+a)-f(x)`$, and call $`f`$ $`a`$-periodic if $`\Delta_af=0`$. The space $`BC(A)`$ has the *$`n`$-decomposition property* if for all $`a_1,\dots,a_n\in A`$ every $`f\in BC(A)`$ with $`\Delta_{a_1}\cdots\Delta_{a_n}f=0`$ is a sum $`f_1+\dots+f_n`$ of functions $`f_j\in BC(A)`$ with $`\Delta_{a_j}f_j=0`$. It has the *decomposition property* if this holds for every $`n`$.

Laczkovich and Révész [LR] proved that $`BC(\mathbb R)`$ has the decomposition property. Farkas and Révész [FR, Problem 5.4] ask:

> Does the space $`BC(A)`$ of bounded and continuous functions, where $`A`$ is a locally compact Abelian group, has the decomposition property with respect to translations? If $`A`$ is compact or discrete or $`A=\mathbb R`$, this is so by the previous results. What about $`A=\mathbb R^2`$?

**Theorem 1.** *$`BC(\mathbb R^2)`$ does not have the $`2`$-decomposition property. For $`a=(1,0)`$ and $`b=(\sqrt2,0)`$ there is $`f\in BC(\mathbb R^2)`$ with $`\Delta_a\Delta_bf=0`$ that is not a sum of an $`a`$-periodic and a $`b`$-periodic continuous function, bounded or not. The same holds in $`\mathbb R^d`$ for every $`d\ge2`$.*

So the answer to the question is no. The next theorem gives all groups for which two translations are always enough. An element $`x\in A`$ is *compact* if the closure of $`\mathbb Zx`$ is compact. We write $`\mathbb T=\mathbb R/\mathbb Z`$, and $`\mathbb Z_p`$ is the group of $`p`$-adic integers.

**Theorem 2.** *$`BC(A)`$ has the $`2`$-decomposition property if and only if at least one of the following holds.*

- *(a) Every element of $`A`$ is compact.*
- *(b) $`A`$ has an open subgroup that is a compact torsion group. (This includes all discrete groups.)*
- *(c) $`A`$ has an open subgroup isomorphic to $`\mathbb R`$, to $`\mathbb T`$ or to $`\mathbb Z_p`$ for a prime $`p`$.*

**Corollary 3.** *Let $`A`$ be connected. Then $`BC(A)`$ has the decomposition property if and only if $`A`$ is compact or $`A\cong\mathbb R`$.*

*Proof of the corollary.* A connected group has no proper open subgroup. A connected locally compact abelian group is $`\mathbb R^m\times K`$ with $`K`$ compact. So (a) means that $`A`$ is compact, (b) implies this too, and (c) means $`A\cong\mathbb R`$ or $`A\cong\mathbb T`$. All other connected groups fail for $`n=2`$ by Theorem 2. For compact $`A`$ and for $`A=\mathbb R`$ the property for all $`n`$ is known [FR, Corollary 5.2 and Theorem 2.7]. ∎

For $`n\ge3`$ and disconnected groups with (b) or (c) we make no claim beyond the known cases. For groups with (a) see Remark 2.

## 1. Proof of Theorem 1

Let $`\alpha=\sqrt2`$, and let $`p_k/q_k`$ be convergents of $`\alpha`$ with $`q_1\lt q_2\lt\cdots`$. Then $`|q_k\alpha-p_k|\lt1/q_k`$. Put

```math
u_k(x)=\cos(2\pi q_kx),\qquad v_k(x)=\cos(2\pi p_kx/\alpha).
```

The function $`u_k`$ is $`1`$-periodic, $`v_k`$ is $`\alpha`$-periodic, and

```math
|u_k(x)-v_k(x)|\le2\pi|x|\,|q_k-p_k/\alpha|\le5|x|/q_k . \tag{1}
```

Let $`I_k`$ be the open interval with centre $`1/k`$ and length $`1/(2k^2)`$. These intervals are pairwise disjoint, because $`\frac1k-\frac1{k+1}\ge\frac1{2k^2}\gt\frac1{4k^2}+\frac1{4(k+1)^2}`$. Let $`\varphi_k:\mathbb R\to[0,1]`$ be continuous with $`\varphi_k(1/k)=1`$ and $`\varphi_k=0`$ outside $`I_k`$, and put

```math
f(x,y)=\sum_{k\ge1}\varphi_k(y)\,\bigl(u_k(x)-v_k(x)\bigr).
```

At most one term is nonzero at each point, so $`|f|\le2`$. Near each point with $`y\ne0`$ the sum is finite, so $`f`$ is continuous there. If $`(x,y)\to(x_0,0)`$, then either $`f(x,y)=0`$ or $`y\in I_k`$ with $`k\to\infty`$, and $`f(x,y)\to0=f(x_0,0)`$ by (1). So $`f\in BC(\mathbb R^2)`$. Clearly $`\Delta_a\Delta_bf=0`$.

Suppose $`f=F_1+F_2`$ with continuous $`F_1,F_2`$, $`\Delta_aF_1=0`$ and $`\Delta_bF_2=0`$. On the line $`y=1/k`$ we have $`f=u_k-v_k`$, so

```math
F_1(x,\tfrac1k)-u_k(x)=-v_k(x)-F_2(x,\tfrac1k)\qquad(x\in\mathbb R).
```

The left side has period $`1`$ and the right side has period $`\sqrt2`$. A continuous function on $`\mathbb R`$ with both periods is constant. Therefore

```math
F_1(0,\tfrac1k)-F_1(\tfrac1{2q_k},\tfrac1k)=u_k(0)-u_k(\tfrac1{2q_k})=2 .
```

Both points tend to $`(0,0)`$ as $`k\to\infty`$. This contradicts the continuity of $`F_1`$ at $`(0,0)`$.

For $`d\gt2`$ use $`f(x_1,x_2)`$ as a function on $`\mathbb R^d`$ and restrict a decomposition to the plane $`x_3=\dots=x_d=0`$. ∎

## 2. Pairs for which a decomposition exists

**Lemma 4.** *Let $`a,b\in A`$, let $`H`$ be the closure of $`\mathbb Za+\mathbb Zb`$, and let $`f\in BC(A)`$ with $`\Delta_a\Delta_bf=0`$. If $`H`$ is compact, discrete or open in $`A`$, then $`f=f_1+f_2`$ with $`f_1,f_2\in BC(A)`$, $`\Delta_af_1=0`$ and $`\Delta_bf_2=0`$.*

*Proof.* Note that $`\Delta_bf`$ is $`a`$-periodic and $`\Delta_af`$ is $`b`$-periodic.

*(i) $`H`$ is compact.* Let $`m`$ be the normalised Haar measure on the closure $`C`$ of $`\mathbb Za`$ and put $`f_1(x)=\int_Cf(x+h)\,dm(h)`$. Since $`C`$ is compact, $`f_1`$ is continuous. It is bounded and $`a`$-periodic. The function $`\Delta_bf`$ is continuous and $`a`$-periodic, so it is $`h`$-periodic for all $`h\in C`$, and $`\Delta_bf_1=\Delta_bf`$. Put $`f_2=f-f_1`$.

*(ii) $`ma=lb`$ for integers $`m\ge1`$ and $`l`$.* This case needs no assumption on $`H`$. Let $`c=ma`$. The function $`\Delta_cf=\sum_{i\lt m}\Delta_af(\cdot+ia)`$ is $`b`$-periodic, so it is $`c`$-periodic because $`c=lb`$. Hence $`f(x+Nc)=f(x)+N\Delta_cf(x)`$ for all $`N`$. As $`f`$ is bounded, $`\Delta_cf=0`$. Put $`f_1(x)=\frac1m\sum_{i\lt m}f(x+ia)`$. Then $`\Delta_af_1=\frac1m\Delta_cf=0`$, and $`\Delta_bf_1=\Delta_bf`$ because $`\Delta_bf`$ is $`a`$-periodic. Put $`f_2=f-f_1`$.

By symmetry the lemma also holds if $`ma=lb`$ with $`l\ge1`$. So from now on we assume that $`ma=lb`$ only for $`m=l=0`$. Then each element of $`\mathbb Za+\mathbb Zb`$ is $`ia+jb`$ with unique integers $`i,j`$.

*(iii) $`H`$ is discrete.* Then $`H=\mathbb Za+\mathbb Zb`$. Choose an open neighbourhood $`V`$ of $`0`$ with $`(V-V)\cap H=\{0\}`$. Let $`x_0\in A`$ and $`U=x_0+V`$. The open sets $`U+h`$, $`h\in H`$, are pairwise disjoint. On $`U+H`$ define

```math
g_U(u+ia+jb)=f(u+jb)\qquad(u\in U,\ i,j\in\mathbb Z).
```

This function is continuous, $`|g_U|\le\sup|f|`$, and it is $`a`$-periodic. The function $`(f-g_U)(u+ia+jb)=f(u+ia+jb)-f(u+jb)`$ does not depend on $`j`$, because $`\Delta_a\Delta_bf=0`$. So $`f-g_U`$ is $`b`$-periodic on $`U+H`$. The sets $`U+H`$ are the preimages of open sets that cover $`A/H`$. The locally compact group $`A/H`$ is paracompact, so there is a partition of unity $`(\lambda_s)`$ on $`A/H`$ subordinate to this cover, with sets $`U_s`$. Let $`f_1=\sum_s\lambda_sg_{U_s}`$, where $`\lambda_s`$ is regarded as an $`H`$-periodic function on $`A`$. Then $`f_1`$ is continuous, bounded and $`a`$-periodic, and $`f-f_1=\sum_s\lambda_s(f-g_{U_s})`$ is $`b`$-periodic.

*(iv) $`H`$ is open.* Let $`\mathrm{LIM}`$ be a Banach limit on $`\ell^\infty(\mathbb N)`$ and put $`g(x)=\mathrm{LIM}_kf(x+ka)`$. This is a bounded $`a`$-periodic function, possibly discontinuous, and $`\Delta_bg=\Delta_bf`$ because $`\Delta_bf`$ is $`a`$-periodic. So $`f-g`$ is $`b`$-periodic. Let

```math
g^*(x)=\inf_W\sup_{x+W}g,\qquad g_*(x)=\sup_W\inf_{x+W}g,
```

where $`W`$ runs over the neighbourhoods of $`0`$. Then $`g^*`$ is upper semicontinuous, $`g_*`$ is lower semicontinuous, and both are bounded and $`a`$-periodic. Let $`\omega=g^*-g_*`$. It is $`a`$-periodic. Since $`f`$ is continuous, $`(f-g)_*=f-g^*`$ and $`(f-g)^*=f-g_*`$. So $`f-g^*`$ is $`b`$-periodic, and $`\omega=(f-g)^*-(f-g)_*`$ is $`b`$-periodic too.

Thus $`\omega`$ is upper semicontinuous and constant on each coset of $`\mathbb Za+\mathbb Zb`$. Let $`y\in x+H`$. Then $`y`$ is a limit of points $`x+h`$ with $`h\in\mathbb Za+\mathbb Zb`$, so $`\omega(y)\ge\omega(x)`$. By symmetry $`\omega(x)=\omega(y)`$. Hence $`\omega`$ is constant on the cosets of the open subgroup $`H`$, so it is continuous. Now $`g^*=g_*+\omega`$ is both upper and lower semicontinuous, that is, continuous. Put $`f_1=g^*`$ and $`f_2=f-g^*`$. ∎

**Lemma 5.** *If (a), (b) or (c) holds, then for all $`a,b\in A`$ the closure $`H`$ of $`\mathbb Za+\mathbb Zb`$ is compact, discrete or open.*

*Proof.* If (a) holds, $`H`$ is contained in the sum of the closures of $`\mathbb Za`$ and $`\mathbb Zb`$, which is compact.

If (b) holds, let $`U`$ be a compact open torsion subgroup and $`L=\mathbb Za+\mathbb Zb`$. The group $`L\cap U`$ is a finitely generated torsion group, so it is finite. It is dense in $`H\cap U`$, because $`U`$ is open. So $`H\cap U`$ is finite. It is also open in $`H`$, and therefore $`H`$ is discrete.

If (c) holds, let $`U`$ be the open subgroup. A closed subgroup of $`\mathbb R`$, $`\mathbb T`$ or $`\mathbb Z_p`$ is discrete or open. So $`H\cap U`$ is discrete or open in $`U`$, and $`H`$ is discrete or open in $`A`$. ∎

Lemmas 4 and 5 prove one half of Theorem 2.

## 3. The other groups

**Lemma 6.** *Suppose that (a), (b) and (c) all fail. Then $`A`$ has a closed subgroup $`H`$ that is not open, and elements $`a,b\in H`$ for which $`\mathbb Za+\mathbb Zb`$ is dense in $`H`$, such that one of the following holds.*

- *(R) $`H\cong\mathbb R`$, with $`a=1`$ and $`b=\sqrt2`$.*
- *(Z) $`H=\mathbb Zd\oplus C`$ is topologically the direct sum of an infinite discrete group $`\mathbb Zd`$ and an infinite compact group $`C`$ that is the closure of $`\mathbb Zc`$. Here $`a=d`$ and $`b=d+c`$.*

*Proof.* By the structure theorem $`A`$ has an open subgroup $`\mathbb R^m\times K`$ with $`K`$ compact. If $`m\ge1`$, there is a closed subgroup $`H\cong\mathbb R`$. It is not open, because (c) fails. This is case (R).

Let $`m=0`$. Then $`K`$ is a compact open subgroup. Since (a) fails, there is $`d\in A`$ for which the closure of $`\mathbb Zd`$ is not compact. Then $`\mathbb Zd`$ is an infinite closed discrete subgroup [HR, 9.1]. Since (b) fails, $`K`$ contains an element $`c_0`$ of infinite order. Let $`C_0`$ be the closure of $`\mathbb Zc_0`$.

Suppose first that some $`c\in C_0`$ has infinite order and the closure $`C`$ of $`\mathbb Zc`$ is not open in $`A`$. The group $`\mathbb Zd\cap C`$ is discrete and compact, so it is finite, so it is $`0`$. The sum $`H=\mathbb Zd+C`$ of a closed discrete and a compact subgroup is closed, and $`\mathbb Z\times C\to H`$, $`(n,z)\mapsto nd+z`$, is a continuous bijective homomorphism of $`\sigma`$-compact locally compact groups, so it is a homeomorphism. In particular $`C`$ is open in $`H`$, and $`H`$ is not open in $`A`$. This is case (Z).

It remains to exclude that the closure of $`\mathbb Zc`$ is open in $`A`$ for every $`c\in C_0`$ of infinite order. Assume this. We show that $`C_0`$ has an open subgroup isomorphic to $`\mathbb T`$ or $`\mathbb Z_p`$. Since $`C_0`$ is open in $`A`$, this contradicts the failure of (c).

Let $`\Gamma`$ be the (discrete) dual group of $`C_0`$. A compact abelian group is the closure of a cyclic group if and only if its dual is isomorphic to a subgroup of the abstract group $`\mathbb T`$. As an abstract group $`\mathbb T`$ is $`\mathbb Q/\mathbb Z\oplus V`$, where $`V`$ is a rational vector space of dimension $`2^{\aleph_0}`$. So $`\Gamma`$ is an infinite subgroup of this group, and

> (∗) if $`B\le\Gamma`$ and $`\Gamma/B`$ is infinite and isomorphic to a subgroup of $`\mathbb T`$, then $`B`$ is finite.

Indeed the annihilator $`B^\perp\subset C_0`$ has the dual $`\Gamma/B`$. So $`B^\perp`$ is infinite and is the closure of some $`\mathbb Zc`$, where $`c`$ has infinite order. By assumption $`B^\perp`$ is open. Hence $`C_0/B^\perp`$ is finite, and so is its dual $`B`$.

*Case 1: $`\Gamma`$ has an element $`\gamma`$ of infinite order.* Let $`B`$ be the group of all $`g\in\Gamma`$ with $`ng\in\mathbb Z\gamma`$ for some $`n\ge1`$. Then $`\Gamma/B`$ is torsion-free with at most $`2^{\aleph_0}`$ elements, so it embeds in $`V`$. If it were not $`0`$, it would be infinite, and $`B`$ would be finite by (∗), a contradiction to $`\gamma\in B`$. So $`\Gamma=B`$, and $`\Delta=\Gamma/\mathbb Z\gamma`$ is a torsion group. For each prime $`p`$ the group $`\Delta[p]`$ of elements with $`px=0`$ has at most $`p^2`$ elements: the map $`g\mapsto pg`$ from $`\{g\in\Gamma:pg\in\mathbb Z\gamma\}`$ to $`\mathbb Z\gamma/p\mathbb Z\gamma`$ has the kernel $`\Gamma[p]+\mathbb Z\gamma`$, and $`|\Gamma[p]|\le p`$. So the $`p`$-part $`\Delta_p`$ is a direct sum of finitely many copies of $`\mathbb Z(p^\infty)`$ and a finite group.

Suppose that $`\Delta`$ is infinite. If $`\mathbb Z(p^\infty)`$ occurs for some $`p`$, it is a quotient of $`\Delta`$. Otherwise all $`\Delta_p`$ are finite and infinitely many are nonzero, and $`\bigoplus_{p\in S}\mathbb Z/p`$ with an infinite set $`S`$ is a quotient of $`\Delta`$. In both cases $`\Gamma`$ has an infinite quotient $`\Gamma/B`$ with $`\gamma\in B`$ that embeds in $`\mathbb Q/\mathbb Z`$. This contradicts (∗). So $`\Delta`$ is finite, and $`\Gamma\cong\mathbb Z\oplus F`$ with a finite group $`F`$. Then $`C_0\cong\mathbb T\times\widehat F`$ has an open subgroup isomorphic to $`\mathbb T`$.

*Case 2: $`\Gamma`$ is a torsion group.* Then $`\Gamma\subset\mathbb Q/\mathbb Z`$, and each $`p`$-part $`\Gamma_p`$ is finite or $`\mathbb Z(p^\infty)`$. If infinitely many $`\Gamma_p`$ were nonzero, we could divide the set of these primes into two infinite sets. The sum $`B`$ of the $`\Gamma_p`$ over one of them and the quotient $`\Gamma/B`$ would both be infinite, against (∗). So only finitely many $`\Gamma_p`$ are nonzero, and since $`\Gamma`$ is infinite, $`\Gamma_p\cong\mathbb Z(p^\infty)`$ for some $`p`$. By (∗) with $`B=\Gamma_p`$ the group $`\Gamma/\Gamma_p`$ is finite. So $`\Gamma\cong\mathbb Z(p^\infty)\oplus F`$ with $`F`$ finite, and $`C_0\cong\mathbb Z_p\times\widehat F`$ has an open subgroup isomorphic to $`\mathbb Z_p`$. ∎

**Lemma 7.** *Let $`H,a,b`$ be as in Lemma 6. There are continuous characters $`\psi_k,\theta_k:A\to\{|z|=1\}`$, $`k\ge1`$, with $`\psi_k(a)=1`$, $`\theta_k(b)=1`$, $`\psi_k|_H\ne1`$, and $`\psi_k-\theta_k\to0`$ uniformly on compact subsets of $`H`$.*

*Proof.* Characters of the closed subgroup $`H`$ extend to $`A`$. So it is enough to define them on $`H`$. In case (R) let $`\psi_k(x)=e^{2\pi iq_kx}`$ and $`\theta_k(x)=e^{2\pi ip_kx/\sqrt2}`$ with $`p_k,q_k`$ from Section 1. In case (Z) the dual $`\widehat C`$ is infinite, and $`\chi\mapsto\chi(c)`$ is injective because $`\mathbb Zc`$ is dense in $`C`$. The image is an infinite subgroup of the circle, so there are $`\chi_k\ne1`$ in $`\widehat C`$ with $`\chi_k(c)\to1`$. Let

```math
\psi_k(nd+z)=\chi_k(z),\qquad\theta_k(nd+z)=\chi_k(c)^{-n}\chi_k(z)\qquad(n\in\mathbb Z,\ z\in C).
```

Then $`\psi_k(d)=1`$, $`\theta_k(d+c)=1`$ and $`|\psi_k(nd+z)-\theta_k(nd+z)|=|1-\chi_k(c)^{-n}|`$, which tends to $`0`$ uniformly for $`z\in C`$ and $`n`$ in a finite set. ∎

**Construction.** Let $`H,a,b,\psi_k,\theta_k`$ be as in Lemmas 6 and 7, and let $`S`$ be a compact subset of $`H`$ with $`\mathbb Za+S=H`$, namely $`S=[0,1]`$ in case (R) and $`S=C`$ in case (Z). The group $`H`$ is a union of compact sets $`Q_1\subset Q_2\subset\cdots`$ whose interiors in $`H`$ cover $`H`$. Pass to a subsequence such that $`|\psi_k-\theta_k|\le1/k`$ on $`Q_k`$. Choose open neighbourhoods $`O_1\supset O_2\supset\cdots`$ of $`0`$ in $`A`$ such that $`\overline{O_1}`$ is compact and

```math
|\psi_k-1|\le\tfrac1{10k},\qquad|\theta_k-1|\le\tfrac1{10k}\qquad\text{on }O_k .
```

For $`h\in Q_k`$ and $`o\in O_k`$ we get

```math
|\psi_k(h+o)-\theta_k(h+o)|\le|\psi_k(h)-\theta_k(h)|+|\psi_k(o)-1|+|\theta_k(o)-1|\le2/k . \tag{2}
```

Let $`\pi:A\to A/H`$ be the quotient map. It is open. The group $`A/H`$ is Hausdorff and not discrete, because $`H`$ is closed and not open. We choose points $`w_k\ne0`$ and open sets $`W_k\ni w_k`$, $`V_k\ni0`$ in $`A/H`$ inductively, with $`V_0=A/H`$, such that $`W_k\subset\pi(O_k)\cap V_{k-1}`$, $`V_k\subset V_{k-1}`$ and $`W_k\cap V_k=\emptyset`$. The sets $`W_k`$ are pairwise disjoint. Let $`\varphi_k:A/H\to[0,1]`$ be continuous with $`\varphi_k(w_k)=1`$ and $`\varphi_k=0`$ outside $`W_k`$. Put

```math
f(x)=\sum_{k\ge1}\varphi_k(\pi(x))\,\mathrm{Re}\,\bigl(\psi_k(x)-\theta_k(x)\bigr).
```

*The function $`f`$ is in $`BC(A)`$ and $`\Delta_a\Delta_bf=0`$.* At each point at most one term is nonzero, so $`|f|\le2`$. Let $`Q\subset A`$ be compact. If $`x\in Q`$ and $`\pi(x)\in W_k`$, then $`x=h+o`$ with $`h\in H`$ and $`o\in O_k`$, so $`h`$ lies in the compact set $`(Q-\overline{O_1})\cap H`$, which is contained in some $`Q_{k_0}`$. For $`k\ge k_0`$ the $`k`$-th term is at most $`2/k`$ on $`Q`$ by (2). So the series converges uniformly on compact sets, and $`f`$ is continuous. The functions $`\varphi_k\circ\pi`$ are $`H`$-periodic, $`\mathrm{Re}\,\psi_k`$ is $`a`$-periodic and $`\mathrm{Re}\,\theta_k`$ is $`b`$-periodic. This gives $`\Delta_a\Delta_bf=0`$.

*There is no decomposition.* Suppose $`f=F_1+F_2`$ with continuous functions $`F_1,F_2`$, $`\Delta_aF_1=0`$ and $`\Delta_bF_2=0`$. Choose $`o_k\in O_k`$ with $`\pi(o_k)=w_k`$. On $`o_k+H`$ we have $`f=\mathrm{Re}(\psi_k-\theta_k)`$, so there

```math
F_1-\mathrm{Re}\,\psi_k=-F_2-\mathrm{Re}\,\theta_k .
```

This function is continuous, $`a`$-periodic and $`b`$-periodic, so it is constant on $`o_k+H`$. For $`h\in H`$ we obtain

```math
F_1(o_k+h)-F_1(o_k)=\mathrm{Re}\,\bigl[\psi_k(o_k)(\psi_k(h)-1)\bigr]\le\mathrm{Re}\,(\psi_k(h)-1)+\tfrac2{10} . \tag{3}
```

The group $`H/\mathbb Za`$ is compact, being the image of $`S`$, and $`\psi_k`$ induces a nontrivial character of it. The mean value of this character is $`0`$, so there is $`h_k\in S`$ with $`\mathrm{Re}\,\psi_k(h_k)\le0`$. By (3)

```math
F_1(o_k+h_k)-F_1(o_k)\le-\tfrac45 .
```

The points $`(o_k,h_k)`$ lie in the compact set $`\overline{O_1}\times S`$. Let $`(o,h)`$ be a cluster point of this sequence. Then $`F_1(o+h)-F_1(o)\le-\frac45`$. On the other hand $`\pi(o)`$ is a cluster point of $`(w_k)`$. It lies in no $`W_j`$, because $`W_j`$ is open and contains $`w_k`$ only for $`k=j`$. So $`f=0`$ on $`o+H`$, and there $`F_1=-F_2`$ is continuous, $`a`$-periodic and $`b`$-periodic. Hence $`F_1`$ is constant on $`o+H`$, a contradiction. ∎

This proves Theorem 2. The proof shows more: if (a), (b) and (c) fail, there are $`a,b\in A`$ and $`f\in BC(A)`$ with $`\Delta_a\Delta_bf=0`$ that is not a sum of an $`a`$-periodic and a $`b`$-periodic continuous function, bounded or not.

## 4. Remarks

1. *Examples.* The property for two translations holds for $`\mathbb R\times D`$, $`\mathbb T\times D`$, $`\mathbb Q_p\times D`$ with $`D`$ discrete, for $`(\mathbb Z/2)^{\mathbb N}\times\mathbb Z`$ and for every compact group. It fails for $`\mathbb R\times K`$ with $`K`$ infinite and compact, for $`\mathbb T^2\times\mathbb Z`$ and for $`\mathbb Z_p^2\times\mathbb Z`$.
2. *All $`n`$ in case (a).* For $`a_1,\dots,a_n\in A`$ let $`M_jf`$ be the average of $`f`$ over the compact closure of $`\mathbb Za_j`$, as in part (i) of Lemma 4. The operators $`M_j`$ act on $`BC(A)`$, commute with each other and with all $`\Delta_{a_i}`$, and $`M_jf=f`$ if and only if $`\Delta_{a_j}f=0`$. By induction on $`n`$ the operator $`\prod_j(I-M_j)`$ vanishes on the solutions of $`\Delta_{a_1}\cdots\Delta_{a_n}f=0`$: the function $`h=(I-M_n)f`$ satisfies $`\Delta_{a_1}\cdots\Delta_{a_{n-1}}h=(I-M_n)\Delta_{a_1}\cdots\Delta_{a_{n-1}}f=0`$. Expanding the product writes $`f`$ as a sum of functions $`f_j\in BC(A)`$ in the ranges of the $`M_j`$. So $`BC(A)`$ has the decomposition property in case (a).
3. *One-parameter groups.* The operators $`T(t)f(x,y)=f(x+t,y)`$ form a group of isometries of $`BC(\mathbb R^2)`$, and $`t\mapsto T(t)f`$ is continuous for the topology of uniform convergence on compact sets. Theorem 1 says that $`\ker(T(1)-I)(T(\sqrt2)-I)\ne\ker(T(1)-I)+\ker(T(\sqrt2)-I)`$. So the theorem of Kadets and Shumyatskiy on bounded $`C_0`$-groups [FR, Theorem 3.29] does not extend to groups that are continuous only in this sense. This concerns the third part of [FR, Problem 3.33].

## References

- [FR] B. Farkas and Sz. Gy. Révész, The periodic decomposition problem, in: Theory and Applications of Difference Equations and Discrete Dynamical Systems, Springer 2014, 143–169, https://doi.org/10.1007/978-3-662-44140-4_8 , https://arxiv.org/abs/1312.3798 .
- [HR] E. Hewitt and K. A. Ross, Abstract Harmonic Analysis I, Springer 1963.
- [LR] M. Laczkovich and Sz. Révész, Periodic decompositions of continuous functions, Acta Math. Hungar. 54 (1989), 329–341.
