# Mixing Cantor maps with completely positive entropy

## 1. Statement

A system is a pair $`(X,T)`$ of a nonempty compact metrizable space $`X`$ and a continuous map $`T:X\to X`$. It is **mixing** if for all nonempty open $`U,V\subset X`$ there is $`N`$ with $`U\cap T^{-n}V\ne\emptyset`$ for all $`n\ge N`$. It has **completely positive entropy** (CPE) if every factor with more than one point has positive topological entropy. We write $`h`$ for topological entropy.

For compact metrizable $`X`$ let $`\mathrm{TDS}(X)`$ be the Polish space of all continuous maps $`X\to X`$ with the uniform topology, and let $`\mathrm{Mix}(X)`$ and $`\mathrm{CPE}(X)`$ be the sets of mixing maps and of maps with CPE. A subset $`P`$ of a Polish space $`\mathcal X`$ is **complete coanalytic** if it is coanalytic and for every coanalytic subset $`Q`$ of a Polish space $`\mathcal Y`$ there is a Borel map $`\beta:\mathcal Y\to\mathcal X`$ with $`\beta^{-1}(P)=Q`$. A **Cantor space** is a nonempty compact metrizable totally disconnected space without isolated points. All Cantor spaces are homeomorphic.

Let $`\mathcal C\subset[0,1]`$ be the ternary Cantor set and let $`\mathcal K`$ be the space of its nonempty compact subsets with the Hausdorff metric.

**Theorem 1.** Let $`X`$ be a Cantor space. There is a Borel map $`\mathcal K\to\mathrm{TDS}(X)`$, $`A\mapsto\widehat T_A`$, such that every $`\widehat T_A`$ is a mixing homeomorphism with dense periodic points, and $`\widehat T_A`$ has CPE if and only if $`A`$ is countable.

**Corollary 2.** Let $`X`$ be a Cantor space. The set $`\mathrm{Mix}(X)\cap\mathrm{CPE}(X)`$ is complete coanalytic. The same holds for $`\mathrm{CPE}(X)`$, and for the set of all mixing maps with dense periodic points and CPE.

*Proof.* These sets are coanalytic, since $`\mathrm{CPE}(X)`$ is coanalytic and the set of mixing maps and the set of maps with dense periodic points are Borel (Darji and García-Ramos, [arXiv 2107.09263](https://arxiv.org/abs/2107.09263), Proposition 2.12 and Remark 3.8. For dense periodic points: a map $`T`$ has them if and only if for every nonempty set $`U`$ of a countable base there is $`n`$ such that $`T^n`$ has a fixed point in $`U`$, and the set of these $`T`$ is Borel, because $`U`$ is a countable union of compact sets $`Q`$ and the condition that $`T^n`$ has a fixed point in $`Q`$ is closed). By a theorem of Hurewicz (Kechris, *Classical Descriptive Set Theory*, 27.5) the set of countable compact subsets of $`\mathcal C`$ is complete coanalytic. This remains true in $`\mathcal K`$, since we can replace the value $`\emptyset`$ of a reduction by $`\{0\}`$. The composition of a reduction to this set with the map of Theorem 1 is a reduction to each of the three sets. $`\square`$

This answers Question 6.1 of Darji and García-Ramos, which is Question 5.20 of García-Ramos and Li ([arXiv 2401.10012](https://arxiv.org/abs/2401.10012)). They had proved that $`\mathrm{Mix}(X)\cap\mathrm{CPE}(X)`$ is not Borel.

## 2. A mixing system of entropy zero

**Lemma 3.** There is a closed shift-invariant set $`Y_0\subset\{0,1\}^{\mathbb Z}`$ that contains the constant sequences $`0^\infty`$ and $`1^\infty`$ and on which the shift is mixing, has entropy $`0`$ and has dense periodic points.

*Proof.* Let $`1=K_0<K_1<K_2<\cdots`$ be integers that will be chosen below. Let $`\mathcal A_0=\{1^j:j\ge1\}`$ and

```math
\mathcal A_{n+1}=\mathcal A_n\cup\{u0^kv:\ u,v\in\mathcal A_n,\ k\ge K_n\}\cup\{(u0^k)^ru:\ u\in\mathcal A_n,\ k\ge K_n,\ r\ge1\}.
```

For a word $`u`$ let $`\bar u=0^\infty u0^\infty`$. Let $`Y_0`$ be the set of all $`x\in\{0,1\}^{\mathbb Z}`$ such that every finite subword of $`x`$ occurs in $`\bar u`$ for some $`u\in\bigcup_n\mathcal A_n`$. This set is closed and shift-invariant and contains $`0^\infty`$ and $`1^\infty`$.

*Entropy.* Let $`N_n(L)`$ be the number of words of length $`L`$ that occur in some $`\bar u`$ with $`u\in\mathcal A_n`$. We claim that $`N_n(L)\le(2L)^{D_n}`$ for all $`L\ge1`$, where $`D_0=2`$ and $`D_{n+1}=2D_n+4`$. For $`n=0`$ the words are $`0^a1^b0^c`$, and there are at most $`(L+1)^2`$ of them. Suppose the claim holds for $`n`$, and let $`w`$ be a word of length $`L`$ that occurs in $`\bar u'`$ with $`u'\in\mathcal A_{n+1}\setminus\mathcal A_n`$. Then $`u'`$ consists of words of $`\mathcal A_n`$, which we call copies, with blocks of zeros between them.

* If $`w`$ meets at most two of the copies, then $`w=w_1w_2`$, where each $`w_i`$ occurs in some $`\bar u`$ with $`u\in\mathcal A_n`$. There are at most $`(L+1)(2L)^{2D_n}`$ such words.
* Otherwise $`u'=(u0^k)^ru`$, and $`w`$ contains a copy of $`u`$ together with the blocks $`0^k`$ on both sides. So $`p=|u|+k\le L`$. Then $`w`$ is determined by $`p`$, by the word $`u0^k`$ of length $`p`$, which occurs in $`\bar u`$, by the first and the last position in $`w`$ of the part that lies in $`u'`$, and by the position of $`w`$ relative to the period. There are at most $`L\cdot(2L)^{D_n}\cdot(L+1)^2\cdot L\le(2L)^{D_n+4}`$ such words.

Together with $`N_n(L)`$ the number is at most $`(2L)^{D_n}+(2L)^{2D_n+1}+(2L)^{D_n+4}\le4(2L)^{2D_n+2}\le(2L)^{2D_n+4}`$, because $`D_n\ge2`$. This proves the claim. The numbers $`D_n`$ do not depend on the $`K_n`$. So we can choose $`K_n`$ for $`n\ge1`$ such that $`(2K_n)^{D_n}\le2^{K_n/n}`$.

Let $`m\ge n`$. By induction on $`m`$, every element of $`\mathcal A_m`$ is a concatenation of words of $`\mathcal A_n`$ with blocks of at least $`K_n`$ zeros between them. Words of $`\mathcal A_n`$ begin and end with $`1`$. A word of length $`K_n`$ cannot contain such a block and a $`1`$ on both sides of it. So every word of length $`K_n`$ that occurs in $`Y_0`$ occurs in $`\bar u`$ for some $`u\in\mathcal A_n`$. Their number is at most $`2^{K_n/n}`$. Hence the entropy of $`Y_0`$ is at most $`\frac1n\log2`$ for every $`n\ge1`$.

*Mixing.* Let $`w,w'`$ be words that occur in $`Y_0`$. There are $`n`$ and $`u,u'\in\mathcal A_n`$ such that $`w`$ occurs in $`\bar u`$ and $`w'`$ occurs in $`\bar u'`$. For every $`k\ge K_n`$ the sequence $`0^\infty u0^ku'0^\infty`$ belongs to $`Y_0`$. If $`k\ge K_n+|w|+|w'|`$, it contains $`w`$ and $`w'`$ in the same positions relative to $`u`$ and $`u'`$, respectively, as before. If $`k`$ increases by $`1`$, the distance of the two occurrences increases by $`1`$. So for all large $`N`$ there is a point of $`Y_0`$ with $`w`$ at the place $`0`$ and $`w'`$ at the place $`N`$.

*Periodic points.* For $`u\in\mathcal A_n`$ and $`k\ge K_n`$ the periodic sequence with period $`u0^k`$ belongs to $`Y_0`$. If a word $`w`$ occurs in $`\bar u`$ and $`k\ge|w|`$, then $`w`$ occurs in this sequence. $`\square`$

Let $`Y=Y_0^{\mathbb N}`$, where $`\mathbb N=\{1,2,\dots\}`$, and let $`R:Y\to Y`$ be the shift in each coordinate. Let $`W=Y^{\mathbb N}`$ and let $`R_W:W\to W`$ be $`R`$ in each coordinate. Both are countable products of copies of the system $`Y_0`$. So $`(Y,R)`$ and $`(W,R_W)`$ are mixing and have entropy $`0`$. Their periodic points are dense, because one can prescribe finitely many coordinates by periodic points of $`Y_0`$ and take $`0^\infty`$ in all others. Both spaces are Cantor spaces.

All points of $`\{0^\infty,1^\infty\}^{\mathbb N}\subset Y`$ are fixed points of $`R`$. This set is homeomorphic to $`\mathcal C`$. So **we regard $`\mathcal C`$ as a subset of $`Y`$ that consists of fixed points of $`R`$**. On $`\mathcal C`$ we use the order of $`[0,1]`$.

For $`n\ge0`$, $`v=(v_1,\dots,v_n)\in Y^n`$ and $`x\in\mathcal C`$ let

```math
[v\,|\,x]=(v_1,\dots,v_n,x,x,x,\dots)\in W .
```

Then $`R_W[v\,|\,x]=[Rv\,|\,x]`$, where $`R`$ acts in each coordinate of $`v`$. Clearly

```math
[v_1,\dots,v_{n-1},x\,|\,x]=[v_1,\dots,v_{n-1}\,|\,x]. \tag{1}
```

**The full shift.** Let $`(X_0,T_0)`$ be the full shift $`\mathcal C^{\mathbb Z}`$ with alphabet $`\mathcal C`$. It is a mixing homeomorphism of a Cantor space and has dense periodic points.

**Lemma 4.** Let $`k\ge1`$. If a factor of $`(X_0,T_0^k)`$ has entropy $`0`$, then it is a single point.

*Proof.* Let $`\varphi:(X_0,T_0^k)\to(Q,S)`$ be a factor map and $`\varphi(x)\ne\varphi(x')`$. Choose neighbourhoods $`O,O'`$ of $`\varphi(x),\varphi(x')`$ with positive distance $`\varepsilon`$, and $`m`$ such that $`\varphi(y)\in O`$ if $`y`$ is close to $`x`$ on $`[-m,m]`$, and $`\varphi(y)\in O'`$ if $`y`$ is close to $`x'`$ on $`[-m,m]`$. The windows $`[-m,m]+k(2m+1)i`$, $`i\ge0`$, are disjoint. So for all $`l`$ and $`\omega\in\{0,1\}^l`$ there is $`y_\omega\in X_0`$ such that $`S^{(2m+1)i}\varphi(y_\omega)`$ is in $`O`$ if $`\omega_i=0`$ and in $`O'`$ if $`\omega_i=1`$, $`0\le i<l`$. The $`2^l`$ points $`\varphi(y_\omega)`$ are $`\varepsilon`$-separated in time $`(2m+1)l`$. So $`h(S)\ge\frac{\log2}{2m+1}>0`$. $`\square`$

## 3. The systems

**Data from a compact set.** Let $`A\in\mathcal K`$. A **gap** of $`A`$ is a connected component of $`[\min A,\max A]\setminus A`$. It has the form $`(x,x')`$ with $`x,x'\in A`$. We fix two kinds of data that depend on $`A`$ in a Borel way.

* Points $`p_1(A),p_2(A),\dots\in A`$ that form a dense subset of $`A`$. By the selection theorem of Kuratowski and Ryll-Nardzewski (Kechris, 12.13) there are such points for which every map $`A\mapsto p_m(A)`$ is Borel.
* Let $`q_1,q_2,\dots`$ be an enumeration of the rational numbers in $`(0,1)`$. We call $`i`$ admissible for $`A`$ if $`q_i`$ lies in a gap of $`A`$ and no $`q_{i'}`$ with $`i'<i`$ lies in the same gap. Then let $`(x_i,x'_i)`$ be the gap of $`q_i`$. In this way every gap of $`A`$ belongs to exactly one admissible $`i`$. The set of all $`A`$ for which $`i`$ is admissible is Borel, and on this set $`x_i=\max(A\cap[0,q_i])`$ and $`x'_i=\min(A\cap[q_i,1])`$ are Borel functions of $`A`$.

**Pairs in $`W`$.** We write $`p_m`$ for $`p_m(A)`$. For $`m\ge1`$ let

```math
N_m=\{([v,a\,|\,p_m],[v,a'\,|\,p_m]):\ v\in Y^{m-1},\ a,a'\in Y\}.
```

For $`n\ge0`$ and admissible $`i`$ let

```math
N_{n,i}=\{([v\,|\,x_i],[v\,|\,x'_i]),\ ([v\,|\,x'_i],[v\,|\,x_i]):\ v\in Y^n\},
```

and let $`N_{n,i}=\emptyset`$ if $`i`$ is not admissible. Let $`\mathcal J`$ be the countable set of all indices $`m\ge1`$ and $`(n,i)`$ with $`n\ge0,i\ge1`$. Each $`N_j`$, $`j\in\mathcal J`$, is a compact subset of $`W^2`$ that is invariant under $`R_W\times R_W`$ and its inverse, because $`R`$ fixes $`p_m,x_i,x'_i`$. With the diagonal $`\Delta_W`$, each set $`N_j\cup\Delta_W`$ is an equivalence relation on $`W`$. For $`N_{n,i}`$ note that $`x_i\ne x'_i`$, so the sets $`\{[v\,|\,x_i],[v\,|\,x'_i]\}`$, $`v\in Y^n`$, are pairwise disjoint.

**Gluing.** Choose different fixed points $`u_j`$, $`j\in\mathcal J`$, and $`u_\infty`$ of $`(X_0,T_0)`$ such that $`u_j\to u_\infty`$ as $`j\to\infty`$ in $`\mathcal J`$, for example constant sequences. This choice does not depend on $`A`$. Let $`Z=X_0\times W`$ and $`S=T_0\times R_W`$. This is a mixing homeomorphism of a Cantor space with dense periodic points. Let

```math
F_A=\Delta_Z\cup\bigcup_{j\in\mathcal J}\{((u_j,w),(u_j,w')):(w,w')\in N_j\}\subset Z^2 .
```

**Lemma 5.** $`F_A`$ is a closed equivalence relation on $`Z`$, and it is invariant under $`S\times S`$ and its inverse.

*Proof.* As the points $`u_j`$ are different, $`F_A`$ is an equivalence relation by the remark on $`N_j\cup\Delta_W`$. It is invariant since the $`u_j`$ are fixed points. Let $`\rho\le1`$ be a metric on $`Y`$ and use the metric $`\sum_i2^{-i}\rho(w_i,w'_i)`$ on $`W`$. Let $`\delta_j`$ be the largest distance of $`w,w'`$ for $`(w,w')\in N_j`$. We claim that $`\delta_j\to0`$ as $`j\to\infty`$. Indeed $`\delta_m\le2^{-m}`$ and $`\delta_{(n,i)}\le2^{-n}\rho(x_i,x'_i)`$. For different admissible $`i`$ the gaps $`(x_i,x'_i)`$ are disjoint intervals, so $`|x_i-x'_i|\to0`$ as $`i\to\infty`$, and then $`\rho(x_i,x'_i)\to0`$ since $`\mathcal C`$ is compact. So for $`\delta>0`$ there are only finitely many $`j`$ with $`\delta_j\ge\delta`$. Hence a limit of points of $`F_A`$ that belong to infinitely many different $`j`$ is in $`\Delta_Z`$. As all $`N_j`$ are compact, $`F_A`$ is closed. $`\square`$

Let $`X_A=Z/F_A`$ with the quotient map $`\pi:Z\to X_A`$. This is a compact metrizable space, and $`S`$ induces a homeomorphism $`T_A`$ of $`X_A`$. As a factor of $`(Z,S)`$, the system $`(X_A,T_A)`$ is mixing and has dense periodic points.

**Lemma 6.** $`X_A`$ is a Cantor space.

*Proof.* *No isolated points.* If a point of $`X_A`$ is isolated, then its class in $`Z`$ is open. But every class is contained in a set $`\{x\}\times W`$, which has empty interior since $`X_0`$ has no isolated points.

*Totally disconnected.* A compact metrizable space that is a countable union of closed zero-dimensional subsets is zero-dimensional (countable sum theorem). Let $`P=\{u_\infty\}\cup\{u_j:j\in\mathcal J\}`$, a compact set. The set $`(X_0\setminus P)\times W`$ is a countable union of compact sets, and $`\pi`$ is injective on it. So its image is a countable union of compact zero-dimensional sets. The same is true for the image of $`\{u_\infty\}\times W`$. Let $`j\in\mathcal J`$ and let $`H_j\subset W`$ be the compact set of all points that occur in the pairs of $`N_j`$. The map $`\pi`$ is injective on $`\{u_j\}\times(W\setminus H_j)`$, and this set is a countable union of compact sets. For $`j=m`$ the image of $`\{u_m\}\times H_m`$ is homeomorphic to $`Y^{m-1}`$, by $`[v,a\,|\,p_m]\mapsto v`$. For $`j=(n,i)`$ with $`i`$ admissible the image of $`\{u_j\}\times H_j`$ is the image of $`\{(u_j,[v\,|\,x_i]):v\in Y^n\}`$, on which $`\pi`$ is injective. So it is homeomorphic to $`Y^n`$. All these sets are zero-dimensional. $`\square`$

## 4. Countable sets

**Proposition 7.** If $`A`$ is countable, then $`(X_A,T_A)`$ has CPE.

*Proof.* Let $`(Q,S_Q)`$ be a factor of $`(X_A,T_A)`$ with entropy $`0`$, and let $`\Phi:Z\to Q`$ be the composition of $`\pi`$ and the factor map. We show that $`\Phi`$ is constant.

*Step 1: the first coordinate.* We show that $`\Phi(x,w)`$ does not depend on $`x`$. Let $`w\in W`$ be periodic, $`R_W^kw=w`$ with $`k\ge1`$. Then $`x\mapsto\Phi(x,w)`$ is a factor map from $`(X_0,T_0^k)`$ onto a closed $`S_Q^k`$-invariant subset of $`Q`$. The entropy of $`S_Q^k`$ is $`k\,h(S_Q)=0`$. By Lemma 4 the map is constant. As periodic points are dense in $`W`$ and $`\Phi`$ is continuous, $`\Phi(x,w)=\Phi(x',w)`$ for all $`x,x'\in X_0`$ and $`w\in W`$. So $`\Phi(x,w)=\psi(w)`$ with a continuous map $`\psi:W\to Q`$. Since $`\Phi`$ is constant on the classes of $`F_A`$, we have

```math
\psi(w)=\psi(w')\qquad\text{for all }(w,w')\in N_j,\ j\in\mathcal J. \tag{2}
```

*Step 2: tails.* Let $`n\ge0`$ and $`v\in Y^n`$. The map $`\kappa:A\to Q`$, $`\kappa(x)=\psi([v\,|\,x])`$, is continuous. Let $`(x,x')`$ be a gap of $`A`$. It belongs to an admissible $`i`$, and (2) for $`N_{n,i}`$ gives $`\kappa(x)=\kappa(x')`$. So we can extend $`\kappa`$ to $`[\min A,\max A]`$ such that it is constant on the closure of every gap. This extension is continuous, because the lengths of the gaps tend to $`0`$. Its image is $`\kappa(A)`$. This is a connected countable metrizable space, so it is a single point. Hence $`\psi([v\,|\,x])`$ does not depend on $`x\in A`$.

*Step 3: coordinates.* Let $`m\ge1`$, $`v\in Y^{m-1}`$, $`a\in Y`$ and $`x\in A`$. By Step 2, (2) for $`N_m`$, (1), and Step 2 again,

```math
\psi([v,a\,|\,x])=\psi([v,a\,|\,p_m])=\psi([v,p_m\,|\,p_m])=\psi([v\,|\,p_m])=\psi([v\,|\,x]).
```

By induction on $`m`$, $`\psi([v\,|\,x])=\psi([\ |\,x])`$ for all $`m\ge0`$, $`v\in Y^m`$ and $`x\in A`$, where $`[\ |\,x]`$ is the constant sequence. By Step 2 with $`n=0`$ this does not depend on $`x`$. The set of all $`[v\,|\,x]`$ with $`x\in A`$ is dense in $`W`$. So $`\psi`$ is constant, and $`Q`$ is a single point. $`\square`$

## 5. Uncountable sets

**Proposition 8.** If $`A`$ is uncountable, then $`(X_A,T_A)`$ has a factor with more than one point and with entropy $`0`$. So it does not have CPE.

*Proof.* The set $`A`$ contains a nonempty perfect compact set, which carries a probability measure $`\mu`$ without atoms. Let $`g(t)=\mu([0,t])`$ for $`t\in[0,1]`$. This is a continuous nondecreasing function from $`[0,1]`$ onto $`[0,1]`$ that is constant on every connected component of $`[0,1]\setminus A`$. So $`g(A)=[0,1]`$, and

```math
g(x)=g(x')\quad\text{for every gap }(x,x')\text{ of }A. \tag{3}
```

For $`s\in[0,1]`$ let $`G_s=\{x\in A:g(x)=s\}`$ and $`J_s=\{m\ge1:g(p_m)=s\}`$. The sets $`G_s`$ are nonempty, compact and pairwise disjoint, and the sets $`J_s`$ are pairwise disjoint. The points $`p_m`$ are dense in $`A`$, so the numbers $`g(p_m)`$ are dense in $`[0,1]`$ and take infinitely many values. Hence

> (4) for all $`s,s'\in[0,1]`$ the set $`\mathbb N\setminus(J_s\cup J_{s'})`$ is infinite.

For $`s\in[0,1]`$ and $`n\ge0`$ let $`E_{s,n}`$ be the set of all $`(w,w')\in W^2`$ with

```math
w_i=w'_i\ \text{ for }i\le n,\qquad w_i,w'_i\in G_s\ \text{ for all }i>n\text{ with }i\notin J_s .
```

There is no condition on $`w_i,w'_i`$ for $`i>n`$, $`i\in J_s`$. Let $`E=\Delta_W\cup\bigcup_{s,n}E_{s,n}`$.

*Equivalence.* The relation $`E`$ is an equivalence relation. It is reflexive and symmetric. Let $`(w,w')\in E_{s,n}`$ and $`(w',w'')\in E_{s',n'}`$. By (4) there is $`i>\max(n,n')`$ outside $`J_s\cup J_{s'}`$. Then $`w'_i\in G_s\cap G_{s'}`$, and so $`s=s'`$. By symmetry we may assume $`n\le n'`$. For $`i\le n`$ we have $`w_i=w'_i=w''_i`$. Let $`i>n`$ and $`i\notin J_s`$. Then $`w_i,w'_i\in G_s`$. If $`i\le n'`$, then $`w''_i=w'_i\in G_s`$. If $`i>n'`$, then $`w''_i\in G_s`$ by the definition of $`E_{s,n'}`$. So $`(w,w'')\in E_{s,n}`$.

*Closedness.* The set $`E`$ is closed. Let $`(w^k,w'^k)\in E_{s_k,n_k}`$ converge to $`(w,w')`$. If the $`n_k`$ are unbounded, then $`w=w'`$. Otherwise we pass to a subsequence with $`n_k=n`$ and $`s_k\to s`$, for which the $`s_k`$ are either all equal or pairwise different. If they are all equal, then $`(w,w')\in E_{s,n}`$, since $`G_s`$ is closed. If they are pairwise different, let $`i>n`$. There is at most one $`k`$ with $`i\in J_{s_k}`$. For all other $`k`$ we have $`w^k_i,w'^k_i\in A`$ and $`g(w^k_i)=g(w'^k_i)=s_k`$. In the limit $`w_i,w'_i\in G_s`$. So $`(w,w')\in E_{s,n}`$.

*Invariance.* The set $`E`$ is invariant under $`R_W\times R_W`$ and its inverse, because the points of $`G_s\subset\mathcal C`$ are fixed by $`R`$.

*Containment.* The set $`E`$ contains all $`N_j`$. Let $`w=[v,a\,|\,p_m]`$ and $`w'=[v,a'\,|\,p_m]`$ with $`v\in Y^{m-1}`$, and let $`s=g(p_m)`$. Then $`w_i=w'_i`$ for $`i\le m-1`$. We have $`m\in J_s`$, and $`w_i=w'_i=p_m\in G_s`$ for $`i>m`$. So $`(w,w')\in E_{s,m-1}`$. For a pair in $`N_{n,i}`$ with admissible $`i`$ we have $`x_i,x'_i\in G_s`$ with $`s=g(x_i)=g(x'_i)`$ by (3), and the pair is in $`E_{s,n}`$.

*Two classes.* We have $`E\ne W^2`$. Let $`x,x'\in A`$ with $`g(x)\ne g(x')`$. If the constant sequences $`w=(x,x,\dots)`$ and $`w'=(x',x',\dots)`$ were in relation $`E_{s,n}`$, then $`x,x'\in G_s`$ by (4), a contradiction.

So $`W/E`$ is a compact metrizable space with more than one point, and $`R_W`$ induces a homeomorphism on it. As a factor of $`(W,R_W)`$ it has entropy $`0`$. The map $`Z\to W/E`$ that sends $`(x,w)`$ to the class of $`w`$ is constant on the classes of $`F_A`$, because $`N_j\subset E`$ for all $`j`$. So it induces a factor map from $`(X_A,T_A)`$ onto $`W/E`$. $`\square`$

## 6. The reduction is Borel

It remains to realize all systems $`(X_A,T_A)`$ on one Cantor space in a Borel way. We take $`X=\{0,1\}^{\mathbb N}`$. For a finite word $`s`$ in $`0,1`$ let $`[s]\subset X`$ be the set of all sequences that begin with $`s`$.

Let $`D_1,D_2,\dots`$ be an enumeration of all clopen subsets of $`Z`$. We call $`D_i`$ saturated for $`A`$ if it is a union of classes of $`F_A`$.

**Lemma 9.** For every $`i`$ the set of all $`A\in\mathcal K`$ for which $`D_i`$ is saturated is Borel.

*Proof.* Let $`D=D_i`$. The set $`D`$ is saturated if and only if for every $`j\in\mathcal J`$ there is no $`(w,w')\in N_j(A)`$ with $`(u_j,w)\in D`$ and $`(u_j,w')\notin D`$. We consider each $`j`$ separately. Let $`j=m`$. The set of all $`(p,v,a,a')\in\mathcal C\times Y^{m-1}\times Y\times Y`$ with $`(u_m,[v,a\,|\,p])\in D`$ and $`(u_m,[v,a'\,|\,p])\notin D`$ is compact. Its projection $`B_m`$ to $`\mathcal C`$ is compact. The condition for $`j=m`$ is $`p_m(A)\notin B_m`$, and it defines a Borel set because $`A\mapsto p_m(A)`$ is Borel. Let $`j=(n,i')`$. In the same way there is a compact set $`B_j\subset\mathcal C^2`$ such that the condition is that $`i'`$ is not admissible for $`A`$ or that $`(x_{i'}(A),x'_{i'}(A))\notin B_j`$. This defines a Borel set, too. $`\square`$

**Construction of the coordinates.** Let $`A\in\mathcal K`$. We define nonempty clopen sets $`Z_s=Z_s(A)`$, saturated for $`A`$, for all finite words $`s`$. Let $`Z_\emptyset=Z`$. Suppose $`Z_s`$ is defined. By Lemma 6 its image in $`X_A`$ is a nonempty clopen set without isolated points, and clopen sets separate points of $`X_A`$. So there is a least index $`i=i(s)`$ such that $`D_i`$ is saturated and both $`Z_s\cap D_i`$ and $`Z_s\setminus D_i`$ are nonempty. Let

```math
Z_{s0}=Z_s\cap D_i,\qquad Z_{s1}=Z_s\setminus D_i .
```

For each length $`l`$ the sets $`Z_s`$ with $`|s|=l`$ form a partition of $`Z`$. Let $`h_A:Z\to X`$ be the map with $`h_A(z)\in[s]`$ if $`z\in Z_s`$. It is continuous. It is onto because the sets $`Z_s`$ are nonempty and $`Z`$ is compact. It is constant on the classes of $`F_A`$.

It separates different classes. Let $`z,z'`$ be in different classes. There is $`i`$ such that $`D_i`$ is saturated and contains exactly one of $`z,z'`$. Suppose $`h_A(z)=h_A(z')`$. Then for every $`l`$ there is a word $`s_l`$ of length $`l`$ with $`z,z'\in Z_{s_l}`$, and $`s_{l+1}`$ extends $`s_l`$. The set $`D_i`$ splits all $`Z_{s_l}`$ into two nonempty parts, so $`i(s_l)\le i`$ for all $`l`$. But $`i(s_0)<i(s_1)<\cdots`$, because a set $`D_{i'}`$ that does not split $`Z_{s_l}`$ does not split its subset $`Z_{s_{l+1}}`$, and $`D_{i(s_l)}`$ does not split $`Z_{s_{l+1}}`$. This is a contradiction.

So $`h_A`$ induces a homeomorphism $`X_A\to X`$. Let $`\widehat T_A:X\to X`$ be the homeomorphism that corresponds to $`T_A`$. Then $`\widehat T_A\circ h_A=h_A\circ S`$.

**Borel measurability.** By Lemma 9 and induction on the length of $`s`$, for all $`s`$ and $`i`$ the set $`\{A:Z_s(A)=D_i\}`$ is Borel. For words $`s,t`$ we have

```math
\widehat T_A([s])\subset[t]\iff S(Z_s(A))\subset Z_t(A),
```

because $`h_A^{-1}([s])=Z_s(A)`$ and $`h_A`$ is onto. So the set of all $`A`$ with $`\widehat T_A([s])\subset[t]`$ is the union of the Borel sets $`\{A:Z_s(A)=D_i,\ Z_t(A)=D_{i'}\}`$ over all pairs $`(i,i')`$ with $`S(D_i)\subset D_{i'}`$. The sets $`\{T\in\mathrm{TDS}(X):T([s])\subset[t]\}`$ are open, and by uniform continuity their finite intersections form a countable base of $`\mathrm{TDS}(X)`$. Hence $`A\mapsto\widehat T_A`$ is Borel.

The system $`(X,\widehat T_A)`$ is conjugate to $`(X_A,T_A)`$. It is mixing and has dense periodic points. By Propositions 7 and 8 it has CPE if and only if $`A`$ is countable. This proves Theorem 1 for $`X=\{0,1\}^{\mathbb N}`$, and hence for every Cantor space. $`\blacksquare`$

## 7. Remarks

1. The maps $`\widehat T_A`$ are homeomorphisms. The set of homeomorphisms is a Borel subset of $`\mathrm{TDS}(X)`$. So the set of mixing homeomorphisms of $`X`$ with CPE is complete coanalytic as well.

2. Darji and García-Ramos also attach a mixing Cantor system to every compact $`A\subset\mathcal C`$ such that CPE holds exactly for countable $`A`$. They use the Cantor–Bendixson derivatives of $`A`$ in the definition and remark that their assignment does not seem to be Borel. The construction here uses only the gaps of $`A`$ and a dense sequence in $`A`$.

3. The theorem is proved in ZFC. Under $`\mathbf\Sigma^1_1`$-determinacy every coanalytic set that is not Borel is complete coanalytic, so in that case Corollary 2 follows from the theorem of Darji and García-Ramos.
