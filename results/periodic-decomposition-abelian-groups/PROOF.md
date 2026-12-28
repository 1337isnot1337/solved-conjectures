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

Three translations are a stronger condition than two. For example $`BC(\mathbb R\times\mathbb Z)`$ has the $`2`$-decomposition property but not the $`3`$-decomposition property. More than three translations give nothing new. Theorem 8 in Section 4 states this and gives all groups with the decomposition property: those with (a), those with (b), the groups $`\mathbb R\times D`$ with a discrete torsion group $`D`$, and the groups with an open subgroup $`U`$ isomorphic to $`\mathbb T`$ or $`\mathbb Z_p`$ for which $`A/U`$ does not contain $`\mathbb Z^2`$.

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

## 4. Three and more translations

**Theorem 8.** *For a locally compact abelian group $`A`$ the following are equivalent.*

- *(i) $`BC(A)`$ has the decomposition property.*
- *(ii) $`BC(A)`$ has the $`3`$-decomposition property.*
- *(iii) At least one of the following holds: condition (a) of Theorem 2, condition (b) of Theorem 2,*
  - *(c1) $`A`$ has an open subgroup $`U`$ isomorphic to $`\mathbb T`$ or to $`\mathbb Z_p`$ for a prime $`p`$, and $`A/U`$ has no subgroup isomorphic to $`\mathbb Z^2`$,*
  - *(c2) $`A\cong\mathbb R\times D`$ with a discrete torsion group $`D`$.*

For example $`\mathbb R\times\mathbb Z`$, $`\mathbb T\times\mathbb Z^2`$ and $`\mathbb Z_p\times\mathbb Z^2`$ have the $`2`$-decomposition property but not the $`3`$-decomposition property. The groups $`\mathbb T\times\mathbb Z`$ and $`\mathbb Q_p\times\mathbb Z`$ have the decomposition property.

We write $`\Delta_j=\Delta_{a_j}`$, and $`\langle\cdot\rangle`$ for the subgroup generated by some elements.

### 4.1 Translations that generate a discrete subgroup

For a discrete group $`H`$ let $`\ell^\infty(H)=BC(H)`$, the dual space of $`\ell^1(H)`$. On bounded sets its weak\* topology is the topology of pointwise convergence.

**Lemma 9.** *Let $`H`$ be a discrete abelian group, $`a_1,\dots,a_n\in H`$ and $`K=\{f\in\ell^\infty(H):\Delta_1\cdots\Delta_nf=0\}`$. There are bounded linear maps $`\Lambda_1,\dots,\Lambda_n:K\to\ell^\infty(H)`$ with $`\Delta_j\Lambda_jf=0`$ and $`f=\Lambda_1f+\dots+\Lambda_nf`$ for $`f\in K`$ that are continuous on bounded subsets of $`K`$ for pointwise convergence.*

*Proof.* We use induction on $`n`$, for all groups $`H`$ at the same time. For $`n=1`$ let $`\Lambda_1f=f`$. Let $`n\ge2`$. Let $`K_-`$ be the space of all $`f\in\ell^\infty(H)`$ with $`\Delta_1\cdots\Delta_{n-1}f=0`$, let $`N`$ be the space of all $`f`$ with $`\Delta_nf=0`$, and $`K'=K_-\cap N`$. With $`H'=H/\langle a_n\rangle`$ we have $`N=\ell^\infty(H')`$, and $`K'`$ is the space that belongs to $`H'`$ and the images $`a_1',\dots,a_{n-1}'`$.

*A projection.* We claim that there is a bounded linear projection $`\rho`$ of $`N`$ onto $`K'`$ that is weak\* continuous. The space $`K'`$ is weak\* closed in $`\ell^\infty(H')`$. So it is the dual of a quotient $`Z`$ of $`\ell^1(H')`$. Let $`\pi:\ell^1(H')\to Z`$ be the quotient map. Its adjoint is the inclusion of $`K'`$. Let $`\Gamma`$ be the disjoint union of the sets $`H'/\langle a_j'\rangle`$, $`j\lt n`$. The induction hypothesis for $`H'`$ gives a map $`\Lambda':K'\to\ell^\infty(\Gamma)`$, and $`\Sigma'\Lambda'=\mathrm{id}`$ for the map $`\Sigma':\ell^\infty(\Gamma)\to K'`$, $`(g_j)\mapsto\sum g_j`$. By the theorem of Krein and Šmulian $`\Lambda'`$ is weak\* continuous, and $`\Sigma'`$ is so too. Hence they are the adjoints of bounded maps $`\lambda:\ell^1(\Gamma)\to Z`$ and $`\sigma:Z\to\ell^1(\Gamma)`$ with $`\lambda\sigma=\mathrm{id}_Z`$. For each unit vector of $`\ell^1(\Gamma)`$ choose a preimage under $`\pi`$ of its image under $`\lambda`$, with bounded norms. This defines $`\tilde\lambda:\ell^1(\Gamma)\to\ell^1(H')`$ with $`\pi\tilde\lambda=\lambda`$. Then $`\pi\tilde\lambda\sigma=\mathrm{id}_Z`$, and the adjoint $`\rho`$ of $`\tilde\lambda\sigma:Z\to\ell^1(H')`$ is a weak\* continuous map $`\ell^\infty(H')\to K'`$ that is the identity on $`K'`$.

*Definition of $`\Lambda_n`$.* Let $`f\in K`$. There are $`e\in K_-`$ and $`g\in N`$ with $`f=e+g`$, $`\|g\|\le\|f\|`$ and $`\|e\|\le2\|f\|`$. For instance let $`g(x)=\mathrm{LIM}_kf(x+ka_n)`$ with a Banach limit. This function is $`a_n`$-periodic. Since $`\Delta_1\cdots\Delta_{n-1}f`$ is $`a_n`$-periodic, $`\Delta_1\cdots\Delta_{n-1}(f-g)=0`$. The function $`g`$ is determined by $`f`$ up to an element of $`K'`$. So $`\Lambda_nf=g-\rho(g)`$ depends only on $`f`$. It is linear in $`f`$ and bounded, it lies in $`N`$, and $`f-\Lambda_nf=e+\rho(g)\in K_-`$.

*Continuity.* Let $`f_\nu\to f`$ be a bounded net in $`K`$ that converges pointwise, with decompositions $`f_\nu=e_\nu+g_\nu`$ as above. By compactness each subnet has a further subnet for which $`g_\nu\to g\in N`$ and $`e_\nu\to e\in K_-`$ pointwise. Then $`f=e+g`$, and $`\Lambda_nf_\nu=g_\nu-\rho(g_\nu)\to g-\rho(g)=\Lambda_nf`$ along it. So $`\Lambda_nf_\nu\to\Lambda_nf`$.

Finally apply the induction hypothesis for $`H`$ and $`a_1,\dots,a_{n-1}`$ to $`f-\Lambda_nf\in K_-`$. ∎

**Lemma 10.** *Let $`a_1,\dots,a_n\in A`$ generate a discrete subgroup $`H`$ of $`A`$. Then every $`f\in BC(A)`$ with $`\Delta_1\cdots\Delta_nf=0`$ is a sum of functions $`f_j\in BC(A)`$ with $`\Delta_jf_j=0`$.*

*Proof.* A discrete subgroup is closed. As in part (iii) of Lemma 4 choose $`V`$ with $`(V-V)\cap H=\{0\}`$, and for $`x_0\in A`$ let $`W=x_0+V`$. The sets $`W+h`$, $`h\in H`$, are open and pairwise disjoint. For $`u\in W`$ let $`f_u(h)=f(u+h)`$. This is an element of the space $`K`$ of Lemma 9, $`\|f_u\|\le\|f\|`$, and $`f_u`$ depends continuously on $`u`$ for pointwise convergence. So $`g_j(u+h)=(\Lambda_jf_u)(h)`$ defines a bounded continuous function on $`W+H`$, $`\Delta_jg_j=0`$, and $`f=\sum g_j`$ on $`W+H`$. The bound does not depend on $`W`$. As in Lemma 4 we glue these functions with a partition of unity on $`A/H`$. ∎

### 4.2 Groups with compact quotients

Two elements $`a,b`$ are *commensurable* if $`pa=qb`$ for some nonzero integers $`p,q`$.

**Proposition 11.** *Let $`B`$ be a locally compact abelian group with these properties.*

- *(P1) If $`a\in B`$ is not compact, then $`\langle a\rangle`$ is discrete and $`B/\langle a\rangle`$ is compact.*
- *(P2) If $`a,b\in B`$ are not compact and not commensurable, then the closure of $`\langle a,b\rangle`$ is open.*

*Then $`BC(B)`$ has the decomposition property.*

*Proof.* Let $`f\in BC(B)`$ with $`\Delta_1\cdots\Delta_nf=0`$. We use induction on $`n`$. For $`n=0`$ this means $`f=0`$, and for $`n=1`$ there is nothing to prove. Let $`n\ge2`$.

*Compact elements.* Let one of the elements be compact, say $`a_n`$. Let $`Mf`$ be the average of $`f`$ over the closure of $`\langle a_n\rangle`$, as in part (i) of Lemma 4. The function $`g=\Delta_1\cdots\Delta_{n-1}f`$ is $`a_n`$-periodic. So $`\Delta_1\cdots\Delta_{n-1}(f-Mf)=g-Mg=0`$. By the induction hypothesis $`f-Mf`$ is a sum as required, and $`Mf`$ is $`a_n`$-periodic.

*Commensurable elements.* Let two of them be commensurable, say $`c=pa_1=qa_2`$ with $`p,q\ne0`$. Let $`M_1`$ be the mean of the translations by $`ia_1`$, $`0\le i\lt|p|`$, and $`M_2`$ the mean of the translations by $`ia_2`$, $`0\le i\lt|q|`$. If a function $`g`$ is $`c`$-periodic, then $`M_ig`$ is $`a_i`$-periodic, and $`M_ig=g`$ if $`g`$ is $`a_i`$-periodic. Let $`g=\Delta_3\cdots\Delta_nf`$. Then $`\Delta_1\Delta_2g=0`$. By part (ii) of Lemma 4 $`g`$ is a sum of an $`a_1`$-periodic and an $`a_2`$-periodic function. So $`\Delta_cg=0`$ and $`(I-M_1)(I-M_2)g=0`$. By the induction hypothesis for $`c,a_3,\dots,a_n`$ we have $`f=f_c+\sum_{j\ge3}f_j`$ with a $`c`$-periodic $`f_c`$ and $`a_j`$-periodic $`f_j`$. Now

```math
f_c=M_1f_c+M_2(f_c-M_1f_c)+(I-M_1)(I-M_2)f_c .
```

The first term is $`a_1`$-periodic and the second is $`a_2`$-periodic. The last term is $`(I-M_1)(I-M_2)f-\sum_{j\ge3}(I-M_1)(I-M_2)f_j`$. The functions in the sum are $`a_j`$-periodic, and $`(I-M_1)(I-M_2)f`$ is annihilated by $`\Delta_3\cdots\Delta_n`$. By the induction hypothesis for $`a_3,\dots,a_n`$ it is a sum of $`a_j`$-periodic functions, $`j\ge3`$.

*The main case.* Now let no $`a_j`$ be compact and no two of them commensurable. Let $`H_{ij}`$ be the closure of $`\langle a_i,a_j\rangle`$ for $`i\ne j`$. It is open by (P2). The group $`B/H_{ij}`$ is discrete, and it is a quotient of the compact group $`B_j=B/\langle a_j\rangle`$. So it is finite. Let $`O`$ be the intersection of all $`H_{ij}`$. Then $`O`$ is an open subgroup, and $`B/O`$ is finite. The continuous $`a_j`$-periodic functions are the continuous functions on $`B_j`$. We use two kinds of averages of such a function $`\varphi`$.

- For $`i\ne j`$ the means $`\frac1N\sum_{s\lt N}\varphi(x+sa_i)`$ converge uniformly for $`N\to\infty`$ to the average $`E_i\varphi`$ of $`\varphi`$ over the closed subgroup of $`B_j`$ that is generated by the image of $`a_i`$. The function $`E_i\varphi`$ is $`H_{ij}`$-periodic. In particular it is $`O`$-periodic and $`a_i`$-periodic.
- Let $`P\varphi`$ be the average of $`\varphi`$ over the image of $`O`$ in $`B_j`$, which is an open subgroup of a compact group and therefore compact. The function $`P\varphi`$ is continuous, $`a_j`$-periodic and $`O`$-periodic, and $`P\varphi=\varphi`$ if $`\varphi`$ is $`O`$-periodic.

The map $`P`$ commutes with translations, and $`\|P\varphi\|\le\|\varphi\|`$. By the induction hypothesis $`\Delta_nf=u_1+\dots+u_{n-1}`$ with $`u_j\in BC(B)`$ and $`\Delta_ju_j=0`$. For $`k\ge0`$ let $`U_j^k(x)=\sum_{s\lt k}u_j(x+sa_n)`$. Then

```math
\sum_{j\lt n}U_j^k(x)=f(x+ka_n)-f(x),\qquad\Bigl\|\sum_{j\lt n}U_j^k\Bigr\|\le2\|f\| .
```

Fix $`i\lt n`$ and take the means over the translations by $`sa_i`$, $`s\lt N`$, and the limit $`N\to\infty`$. We get $`\|U_i^k-r\|\le2\|f\|`$ with $`r=-\sum_{j\lt n,\,j\ne i}E_iU_j^k`$. The function $`r`$ is $`O`$-periodic and $`a_i`$-periodic, so $`Pr=r`$ and

```math
\|U_i^k-PU_i^k\|=\|(I-P)(U_i^k-r)\|\le4\|f\|\qquad(k\ge0).
```

Let $`v_i=u_i-Pu_i`$. Then $`U_i^k-PU_i^k=\sum_{s\lt k}v_i(\cdot+sa_n)`$. So these sums are bounded uniformly in $`k`$. This gives a function $`\varphi_i\in BC(B)`$ with $`\Delta_i\varphi_i=0`$ and $`\Delta_n\varphi_i=v_i`$ (theorem of Gottschalk and Hedlund). We repeat the argument from part (iv) of Lemma 4. Let $`h(x)=-\mathrm{LIM}_k\sum_{s\lt k}v_i(x+sa_n)`$. This function is bounded and $`a_i`$-periodic, and $`h(x+a_n)=h(x)+v_i(x)`$. Since $`v_i`$ is continuous, $`h^*(x+a_n)=h^*(x)+v_i(x)`$ and $`h_*(x+a_n)=h_*(x)+v_i(x)`$. So $`h^*-h_*`$ is upper semicontinuous, $`a_i`$-periodic and $`a_n`$-periodic. As in Lemma 4 it is constant on the cosets of the open subgroup $`H_{in}`$, and $`h^*`$ is continuous. Put $`\varphi_i=h^*`$.

Let $`f'=f-\sum_{i\lt n}\varphi_i\in BC(B)`$. Then $`\Delta_nf'=w`$ with the $`O`$-periodic function $`w=\sum_{i\lt n}Pu_i`$. Let $`q`$ be the order of $`B/O`$. Then $`qa_n\in O`$. The function $`w'=\sum_{s\lt q}w(\cdot+sa_n)=\Delta_{qa_n}f'`$ is $`O`$-periodic, so $`f'(x+kqa_n)=f'(x)+kw'(x)`$ for all $`k`$. Since $`f'`$ is bounded, $`w'=0`$. Let

```math
\psi(x)=\frac1q\sum_{s=0}^{q-1}s\,w(x+sa_n).
```

Then $`\Delta_n\psi=\frac1q\bigl((q-1)w(\cdot+qa_n)-\sum_{s=1}^{q-1}w(\cdot+sa_n)\bigr)=\frac1q\bigl((q-1)w+w\bigr)=w`$. So $`f'-\psi`$ is $`a_n`$-periodic. The function $`\psi`$ is $`O`$-periodic and $`\Delta_1\cdots\Delta_n\psi=0`$. So it is a function on the finite group $`B/O`$, and it is a sum of $`a_j`$-periodic functions on this group by Remark 2 below. This gives the decomposition of $`f=\sum\varphi_i+(f'-\psi)+\psi`$. ∎

### 4.3 Two counterexamples

Let $`X`$ be an infinite compact abelian group with an element $`c`$ for which $`\langle c\rangle`$ is dense. Then $`c`$ has infinite order. The sets $`\{x+kc:k\ge1\}`$ and $`\{x+kc:k\le0\}`$ are dense in $`X`$ for each $`x`$, because a closed subsemigroup of a compact group is a group. Let $`v:X\to[0,1]`$ be a function with $`v(0)=0`$ that is continuous on $`X\setminus\{0\}`$, and suppose that no continuous function on $`X`$ agrees with $`v`$ on $`X\setminus\{0\}`$. We use two examples.

- $`X=\mathbb T`$, $`c`$ is an irrational element, and $`v(x)\in[0,1)`$ is the representative of $`x`$.
- $`X=\mathbb Z_p`$, $`c=1`$, and $`v(x)=1`$ if $`x\ne0`$ and the exponent of $`p`$ in $`x`$ is even, and $`v(x)=0`$ otherwise.

**Lemma 12.** *There is no continuous $`w:X\to\mathbb R`$ for which the sums $`\sum_{s\lt k}(v-w)(x+sc)`$ are bounded uniformly in $`x\in X`$ and $`k\ge0`$.*

*Proof.* Suppose that $`w`$ is such a function and let $`u=v-w`$. The function $`h(x)=-\mathrm{LIM}_k\sum_{s\lt k}u(x+sc)`$ is bounded, and $`h(x+c)=h(x)+u(x)`$. Let $`x\ne0`$. Then $`u`$ is continuous at $`x`$, so $`h^*(x+c)=h^*(x)+u(x)`$ and $`h_*(x+c)=h_*(x)+u(x)`$. Hence $`\omega=h^*-h_*`$ satisfies $`\omega(x+c)=\omega(x)`$ for all $`x\ne0`$. So $`\omega`$ is constant on each of the sets $`\{x+kc:k\in\mathbb Z\}`$ with $`x\notin\langle c\rangle`$, $`\{kc:k\le0\}`$ and $`\{kc:k\ge1\}`$. These sets cover $`X`$, and each of them is dense. Since $`\omega`$ is upper semicontinuous, its value on one of these sets is a lower bound for $`\omega`$ on $`X`$. So all these values are equal, and $`\omega`$ is constant. Then $`h^*=h_*+\omega`$ is upper and lower semicontinuous, hence continuous. For $`x\ne0`$ we get $`v(x)=w(x)+h^*(x+c)-h^*(x)`$. So $`v`$ agrees on $`X\setminus\{0\}`$ with a continuous function, a contradiction. ∎

For $`k\ge0`$ let $`V(k,x)=\sum_{s\lt k}v(x+sc)`$ and $`V(-k,x)=-V(k,x-kc)`$. Then

```math
V(k+l,x)=V(k,x)+V(l,x+kc)\qquad(k,l\in\mathbb Z,\ x\in X). \tag{4}
```

There are continuous functions $`F(k,\cdot)`$ on $`X`$ with $`|F(k,x)-V(k,x)|\le1`$ for all $`k`$ and $`x`$. Indeed, for $`k\ge0`$ choose a neighbourhood $`Y`$ of $`0`$ such that the sets $`Y-sc`$, $`0\le s\lt k`$, are pairwise disjoint, and a continuous $`\lambda:X\to[0,1]`$ with $`\lambda(0)=1`$ and $`\lambda=0`$ outside $`Y`$. The function $`v(1-\lambda)`$ is continuous. Let $`F(k,x)=\sum_{s\lt k}(v(1-\lambda))(x+sc)`$ and $`F(-k,x)=-F(k,x-kc)`$.

**Proposition 13.** *Let $`X=\mathbb T`$ or $`X=\mathbb Z_p`$. Then $`BC(X\times\mathbb Z^2)`$ does not have the $`3`$-decomposition property.*

*Proof.* Let

```math
f(x,k,l)=F(k+l,x)-F(k,x)-F(l,x+kc).
```

This function is continuous, and $`|f|\le3`$ by (4). The three terms are periodic with the periods $`a_1=(0,1,-1)`$, $`a_2=(0,0,1)`$ and $`a_3=(-c,1,0)`$, in this order. So $`\Delta_1\Delta_2\Delta_3f=0`$. Suppose that $`f=f_1+f_2+f_3`$ with $`f_j\in BC(X\times\mathbb Z^2)`$ and $`\Delta_jf_j=0`$. Then

```math
f_1(x,k,l)=p(k+l,x),\qquad f_2(x,k,l)=q(k,x),\qquad f_3(x,k,l)=r(l,x+kc)
```

with bounded functions $`p,q,r`$ on $`\mathbb Z\times X`$ that are continuous in $`x`$. Let $`F_1=F-p`$, $`F_2=F+q`$ and $`F_3=F+r`$. Then $`F_1(k+l,x)=F_2(k,x)+F_3(l,x+kc)`$. For $`l=0`$ and for $`k=0`$ we get

```math
F_2(k,x)=F_1(k,x)-F_3(0,x+kc),\qquad F_3(l,x)=F_1(l,x)-F_2(0,x).
```

Let $`e(x)=F_1(0,x)=F_2(0,x)+F_3(0,x)`$. Then $`F_1(k+l,x)=F_1(k,x)+F_1(l,x+kc)-e(x+kc)`$. So $`G(k,x)=F_1(k,x)-e(x)`$ satisfies $`G(k+l,x)=G(k,x)+G(l,x+kc)`$. Let $`w=G(1,\cdot)`$. This is a continuous function, and $`G(k,x)=\sum_{s\lt k}w(x+sc)`$ for $`k\ge0`$. Since $`|G-V|\le|G-F|+1\le\|p\|+\|e\|+1`$, the sums $`\sum_{s\lt k}(v-w)(x+sc)`$ are bounded, contrary to Lemma 12. ∎

**Proposition 14.** *$`BC(\mathbb R\times\mathbb Z)`$ does not have the $`3`$-decomposition property.*

*Proof.* Let $`\alpha\gt0`$ be irrational. We apply the construction to $`X=\mathbb R/\alpha\mathbb Z\cong\mathbb T`$ and the image $`c`$ of $`1`$, and regard $`v`$, $`V(k,\cdot)`$ and $`F(k,\cdot)`$ as $`\alpha`$-periodic functions on $`\mathbb R`$. In (4) we can then write $`x+k`$ for $`x+kc`$. Let $`S_0(k+t)=V(k,t)`$ for $`k\in\mathbb Z`$ and $`0\le t\lt1`$. By (4)

```math
S_0(x+l)-S_0(x)=V(l,x)\qquad(x\in\mathbb R,\ l\in\mathbb Z). \tag{5}
```

Let $`S(k+t)=(1-t)F(k,t)+tF(k+1,t-1)`$ for $`k\in\mathbb Z`$ and $`0\le t\le1`$. For $`t=1`$ this is $`F(k+1,0)`$, so $`S`$ is well defined and continuous on $`\mathbb R`$. By (4) $`V(k+1,t-1)=v(t-1)+V(k,t)`$. Hence $`|S-S_0|\le2`$.

For $`n\in\mathbb Z`$ the function $`d_n(x)=S_0(x+n\alpha)-S_0(x)`$ is $`1`$-periodic, because $`d_n(x+1)-d_n(x)=v(x+n\alpha)-v(x)=0`$ by (5). The continuous function $`D_n(x)=S(x+n\alpha)-S(x)`$ satisfies $`|D_n-d_n|\le4`$. Let $`p_n`$ be the $`1`$-periodic function with $`p_n(t)=(1-t)D_n(t)+tD_n(t-1)`$ for $`0\le t\le1`$. It is well defined and continuous, since both ends give $`D_n(0)`$, and $`|p_n-d_n|\le4`$. So

```math
f(x,n)=S(x+n\alpha)-S(x)-p_n(x)
```

is continuous on $`\mathbb R\times\mathbb Z`$, and $`|f|\le8`$. The three terms have the periods $`a_1=(-\alpha,1)`$, $`a_2=(0,1)`$ and $`a_3=(1,0)`$, so $`\Delta_1\Delta_2\Delta_3f=0`$.

Suppose that $`f=f_1+f_2+f_3`$ with $`f_j\in BC(\mathbb R\times\mathbb Z)`$ and $`\Delta_jf_j=0`$. Then $`f_1(x,n)=g_1(x+n\alpha)`$ and $`f_2(x,n)=g_2(x)`$ with bounded continuous functions $`g_1,g_2`$ on $`\mathbb R`$, and $`f_3(x,n)`$ is $`1`$-periodic in $`x`$. Let $`S_1=S-g_1`$ and $`S_2=S+g_2`$. Then $`S_1(x+n\alpha)-S_2(x)=p_n(x)+f_3(x,n)`$ is $`1`$-periodic in $`x`$ for each $`n`$. We subtract the case $`n=0`$ and see that $`S_1(x+n\alpha)-S_1(x)`$ is $`1`$-periodic for each $`n`$. So the continuous function $`w(x)=S_1(x+1)-S_1(x)`$ is $`\alpha`$-periodic, and we regard it as a function on $`X`$. For $`k\ge0`$ we have

```math
\sum_{s\lt k}w(x+s)=S_1(x+k)-S_1(x),\qquad\sum_{s\lt k}v(x+s)=V(k,x)=S_0(x+k)-S_0(x).
```

Since $`S_1-S_0`$ is bounded, this contradicts Lemma 12. ∎

### 4.4 Proof of Theorem 8

*(i) implies (ii)* by definition.

*(ii) implies (iii).* Let $`BC(A)`$ have the $`3`$-decomposition property. If $`\Delta_a\Delta_bf=0`$, then $`\Delta_a\Delta_b\Delta_bf=0`$, and we get a decomposition of $`f`$ for $`a`$ and $`b`$. So $`BC(A)`$ has the $`2`$-decomposition property, and one of (a), (b), (c) in Theorem 2 holds. We also use that $`BC(A_0)`$ has the $`3`$-decomposition property for every open subgroup $`A_0`$ of $`A`$: extend a function on $`A_0`$ by $`0`$, decompose it and restrict the summands. Suppose that (c) holds with the open subgroup $`U`$.

If $`U\cong\mathbb R`$, then $`U`$ is divisible and open, so $`A\cong\mathbb R\times D`$ with a discrete group $`D`$. If $`D`$ had an element of infinite order, $`A`$ would have an open subgroup isomorphic to $`\mathbb R\times\mathbb Z`$, contrary to Proposition 14. So (c2) holds.

If $`U`$ is isomorphic to $`\mathbb T`$ or $`\mathbb Z_p`$ and $`A/U`$ has a subgroup isomorphic to $`\mathbb Z^2`$, let $`d_1,d_2\in A`$ be representatives of generators of it. Then $`U+\mathbb Zd_1+\mathbb Zd_2`$ is an open subgroup isomorphic to $`U\times\mathbb Z^2`$, contrary to Proposition 13. So (c1) holds.

*(iii) implies (i).* In case (a) this is Remark 2 below. Let $`a_1,\dots,a_n\in A`$ and $`L=\langle a_1,\dots,a_n\rangle`$.

In case (b) let $`U`$ be a compact open torsion subgroup. Then $`L\cap U`$ is a finitely generated torsion group, so it is finite. Hence $`L`$ is discrete, and Lemma 10 applies.

In the cases (c1) and (c2) we show that there is an open subgroup $`B`$ of $`A`$ with $`L\subset B`$ that satisfies (P1) and (P2). This is enough. Indeed, by Proposition 11 the sum map from the product of the Banach spaces $`\{g\in BC(B):\Delta_jg=0\}`$ to the Banach space $`\{f\in BC(B):\Delta_1\cdots\Delta_nf=0\}`$ is surjective. By the open mapping theorem there is a constant $`C`$ such that each $`f`$ in the second space has a decomposition with $`\|f_j\|\le C\|f\|`$. For a function on $`A`$ we use such decompositions on all cosets of $`B`$. Since the cosets are open and the bound is the same for all of them, we get functions in $`BC(A)`$.

*Case (c1).* Let $`B=U+L`$. The group $`B/U`$ is finitely generated and has no subgroup isomorphic to $`\mathbb Z^2`$. So it is finite, or it is the direct sum of $`\mathbb Z`$ and a finite group. Let $`a\in B`$. If the image of $`a`$ in $`B/U`$ has finite order, then a multiple of $`a`$ is in the compact group $`U`$, and $`a`$ is compact. Otherwise $`\langle a\rangle\cap U=0`$, so $`\langle a\rangle`$ is discrete, and $`B/(U+\langle a\rangle)`$ is finite. So $`B/\langle a\rangle`$ is compact. This is (P1). Let $`a,b\in B`$ be not compact. Then there are nonzero integers $`p,q`$ with $`c=pa-qb\in U`$. If $`c`$ has finite order, $`a`$ and $`b`$ are commensurable. Otherwise the closure of $`\langle c\rangle`$ is an infinite closed subgroup of $`U`$. In $`\mathbb T`$ and in $`\mathbb Z_p`$ every infinite closed subgroup is open. This is (P2).

*Case (c2).* Let $`A=\mathbb R\times D`$. The components of $`a_1,\dots,a_n`$ in $`D`$ generate a finite group $`D_0`$. Let $`B=\mathbb R\times D_0`$ and let $`m`$ be the order of $`D_0`$. An element $`(r,d)\in B`$ with $`r=0`$ is compact. If $`r\ne0`$, then $`\langle(r,d)\rangle`$ is discrete, and it contains $`(mr,0)`$, so the quotient is compact. This is (P1). Let $`a=(r,d)`$ and $`a'=(r',d')`$ with $`r,r'\ne0`$. If $`pr=qr'`$ with nonzero integers $`p,q`$, then $`mpa=mqa'`$. Otherwise $`\langle ma,ma'\rangle`$ is dense in $`\mathbb R\times\{0\}`$, so the closure of $`\langle a,a'\rangle`$ is open. This is (P2). ∎

## 5. Remarks

1. *Examples for Theorem 2.* The property for two translations holds for $`\mathbb R\times D`$, $`\mathbb T\times D`$, $`\mathbb Q_p\times D`$ with $`D`$ discrete, for $`(\mathbb Z/2)^{\mathbb N}\times\mathbb Z`$ and for every compact group. It fails for $`\mathbb R\times K`$ with $`K`$ infinite and compact, for $`\mathbb T^2\times\mathbb Z`$ and for $`\mathbb Z_p^2\times\mathbb Z`$.
2. *All $`n`$ in case (a).* For $`a_1,\dots,a_n\in A`$ let $`M_jf`$ be the average of $`f`$ over the compact closure of $`\mathbb Za_j`$, as in part (i) of Lemma 4. The operators $`M_j`$ act on $`BC(A)`$, commute with each other and with all $`\Delta_{a_i}`$, and $`M_jf=f`$ if and only if $`\Delta_{a_j}f=0`$. By induction on $`n`$ the operator $`\prod_j(I-M_j)`$ vanishes on the solutions of $`\Delta_{a_1}\cdots\Delta_{a_n}f=0`$: the function $`h=(I-M_n)f`$ satisfies $`\Delta_{a_1}\cdots\Delta_{a_{n-1}}h=(I-M_n)\Delta_{a_1}\cdots\Delta_{a_{n-1}}f=0`$. Expanding the product writes $`f`$ as a sum of functions $`f_j\in BC(A)`$ in the ranges of the $`M_j`$. So $`BC(A)`$ has the decomposition property in case (a).
3. *One-parameter groups.* The operators $`T(t)f(x,y)=f(x+t,y)`$ form a group of isometries of $`BC(\mathbb R^2)`$, and $`t\mapsto T(t)f`$ is continuous for the topology of uniform convergence on compact sets. Theorem 1 says that $`\ker(T(1)-I)(T(\sqrt2)-I)\ne\ker(T(1)-I)+\ker(T(\sqrt2)-I)`$. So the theorem of Kadets and Shumyatskiy on bounded $`C_0`$-groups [FR, Theorem 3.29] does not extend to groups that are continuous only in this sense. This concerns the third part of [FR, Problem 3.33].

## References

- [FR] B. Farkas and Sz. Gy. Révész, The periodic decomposition problem, in: Theory and Applications of Difference Equations and Discrete Dynamical Systems, Springer 2014, 143–169, https://doi.org/10.1007/978-3-662-44140-4_8 , https://arxiv.org/abs/1312.3798 .
- [HR] E. Hewitt and K. A. Ross, Abstract Harmonic Analysis I, Springer 1963.
- [LR] M. Laczkovich and Sz. Révész, Periodic decompositions of continuous functions, Acta Math. Hungar. 54 (1989), 329–341.
