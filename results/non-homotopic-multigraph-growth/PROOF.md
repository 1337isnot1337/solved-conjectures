# Growth of non-homotopic multigraphs with few crossings

## 1. Statements

A drawing of a multigraph $`G`$ with vertex set $`V`$ in the plane is *$`k`$-crossing* if every two edges cross at most $`k`$ times and every edge crosses itself at most $`k`$ times. It is *non-homotopic* if no two parallel edges (or loops at one vertex) are homotopic with fixed ends in the plane minus the other vertices. It is *monotone* if every edge is an $`x`$-monotone curve. Let $`h(n,k)`$ be the maximum number of edges of an $`n`$-vertex multigraph with a non-homotopic $`k`$-crossing drawing, and $`h_{\mathrm{mon}}(n,k)`$ the maximum over monotone non-homotopic drawings in which every two edges cross at most $`k`$ times. Girão, Illingworth, Scott and Wood [GISW, §6] ask for the growth rate of $`h(n,k)`$, and whether $`h_{\mathrm{mon}}(n,k)\le c\sum_{\ell=0}^{k}\binom{n}{\ell+1}`$ for an absolute constant $`c`$.

**Theorem 1.** There are absolute constants $`c,C>0`$ such that for all $`n\ge 3`$ and $`k\ge 1`$

```math
c\,\Phi(n,k)\le \log h(n,k)\le C\,\Phi(n,k),\qquad
\Phi(n,k)=\begin{cases}k\log(2n/k), & k\lt n,\\ \sqrt{nk}, & k\ge n.\end{cases}
```

The range $`k\ge n`$ is known. The upper bound there is due to Hubard and Parlier and the lower bound to Pach, Tardos and Tóth. The new part is the upper bound for $`k<n`$.

**Theorem 2.** For all $`n\ge 2`$ and $`k\ge 0`$

```math
h_{\mathrm{mon}}(n,k)=4\sum_{\ell=1}^{k+1}\binom{n-2}{\ell}-n+3 .
```

If only pairs of incident edges are required to cross at most $`k`$ times, the maximum is $`2\sum_{\ell=1}^{k+2}\binom{n-1}{\ell}-(n-1)`$. If only pairs of parallel edges are required to do so, the maximum is $`\sum_{\ell=2}^{k+3}\binom n\ell`$.

Since $`\binom{n-2}{\ell}\le\binom n\ell`$, Theorem 2 answers the second question with $`c=4`$. For fixed $`k\ge1`$ the ratio $`h_{\mathrm{mon}}(n,k)/\sum_{\ell=0}^k\binom n{\ell+1}`$ tends to $`4`$ as $`n\to\infty`$, so no smaller constant works for all $`n`$ and $`k`$. (For $`k=0`$ the value is $`3n-5`$ and the ratio tends to $`3`$.)

## 2. Monotone drawings

### 2.1 Types

Take a monotone non-homotopic drawing. If two vertices have the same $`x`$-coordinate, move one of them slightly sideways: a small box around a vertex $`v`$ meets only edges that end at $`v`$, and no two of these cross near $`v`$, so a horizontal rescaling inside the box moves $`v`$ and changes no crossing. Number the vertices $`1,\dots,n`$ from left to right.

A *type* is a triple $`(x,y,s)`$ with $`1\le x<y\le n`$ and $`s:\{x,\dots,y\}\to\{-1,0,1\}`$, where $`s(x)=s(y)=0`$ and $`s(z)=\pm1`$ for $`x<z<y`$. The type of an edge records its ends and whether it passes above ($`+1`$) or below ($`-1`$) each vertex in between. Two edges of the same type are homotopic by vertical interpolation. So the edges have distinct types. There are $`2^n-n-1`$ types.

For types $`e,f`$ let $`I(e,f)`$ be the set of indices between the larger left end and the smaller right end, inclusive. Put $`D=s_e-s_f`$ on $`I(e,f)`$, and let $`a(e,f)`$ be the number of sign changes in the sequence of nonzero values of $`D`$. (If $`I(e,f)`$ is empty, $`a(e,f)=0`$.) If $`D(z)>0`$ then $`e`$ is strictly above $`f`$ on the vertical line through $`z`$. By the intermediate value theorem two edges of types $`e,f`$ cross at least $`a(e,f)`$ times.

**Lemma 2.1.** Every set of types is realised by a non-homotopic monotone drawing in which every two edges $`e\ne f`$ cross exactly $`a(e,f)`$ times.

*Proof.* Put vertex $`z`$ at $`(z,0)`$. On the vertical line at $`z`$ order the edges passing above $`z`$ as follows. Compare the words $`s(z+1),s(z+2),\dots`$, each ending at its first $`0`$, lexicographically. No such word is a proper prefix of another. Break ties by comparing $`s(z-1),s(z-2),\dots`$ in the same way. This is a linear order, since an edge is determined by $`s(z)`$ and the two words. Order the edges passing below $`z`$ in the same way. Give the edges distinct heights, positive or negative, in this order, and join consecutive columns by segments. Two edges cross at most once between consecutive columns, never on a column, and never in a strip next to a common end. For $`z\in I(e,f)`$ that is not a common end, $`e`$ is above $`f`$ at $`z`$ exactly when $`D(w)>0`$ at the first $`w\ge z`$ with $`D(w)\neq 0`$, or, if there is none, at the last $`w<z`$ with $`D(w)\ne0`$. So the order changes $`a(e,f)`$ times. If two types have the same ends and differ at $`z`$, the closed curve formed by the two edges has winding number $`\pm1`$ about $`z`$, so the edges are not homotopic. $`\square`$

The three maxima in Theorem 2 are therefore the largest sizes of sets of types with $`a(e,f)\le k`$ for all pairs, for all incident pairs, and for all parallel pairs, respectively.

### 2.2 Upper bounds

Deleting a term from a sequence does not increase its number of sign changes.

**Lemma 2.2.** Let $`k\ge -1`$ and $`n\ge2`$. Let $`\mathcal E`$ be a set of types with right end $`n`$ and $`a(e,f)\le k`$ for all $`e\neq f`$ in $`\mathcal E`$ (for $`k=-1`$ this means $`|\mathcal E|\le1`$). Then $`|\mathcal E|\le G(n,k):=2\sum_{\ell=0}^{k+1}\binom{n-2}{\ell}-1`$.

*Proof.* For $`n=2`$ or $`k=-1`$ both sides are at least $`|\mathcal E|`$, as $`G=1`$. Let $`n\ge3`$ and $`k\ge0`$. Apart from $`(n-1,n)`$, each $`e\in\mathcal E`$ has left end at most $`n-2`$ and $`s_e(n-1)=\pm1`$. Let $`\pi(e)`$ be the type on $`\{1,\dots,n-1\}`$ with the same left end, right end $`n-1`$ and the same signs in between. Let $`\mathcal E'`$ be the image of $`\pi`$ and $`\mathcal E''`$ the set of types with two preimages, so $`|\mathcal E|\le1+|\mathcal E'|+|\mathcal E''|`$. The difference sequence of $`\pi(e),\pi(f)`$ comes from that of $`e,f`$ by deleting the term at $`n-1`$, so $`a\le k`$ on $`\mathcal E'`$. Let $`p\ne q`$ be in $`\mathcal E''`$. Their difference sequence has a nonzero term at an index at most $`n-2`$: either the left ends agree and some sign differs, or it is nonzero at the larger left end. Let $`\sigma`$ be the sign of the last nonzero term. Choose the preimages $`e,f`$ of $`p,q`$ for which $`s_e(n-1)-s_f(n-1)`$ has sign $`-\sigma`$. Then $`a(p,q)+1=a(e,f)\le k`$. By induction

```math
|\mathcal E|\le1+G(n-1,k)+G(n-1,k-1)=2\sum_{\ell=0}^{k+1}\binom{n-3}{\ell}+2\sum_{\ell=0}^{k}\binom{n-3}{\ell}-1=G(n,k).\qquad\square
```

*All pairs.* Let $`H(n,k)`$ be the maximum for all pairs, so $`H(2,k)=1`$. Let $`n\ge3`$ and let $`\mathcal E`$ be an extremal set. Leave out $`(n-1,n)`$. Define $`\pi`$ as the identity on types with right end at most $`n-1`$, and as in Lemma 2.2 on types with right end $`n`$. As before, $`a\le k`$ on the image, because at most the term at $`n-1`$ is deleted. A type $`p`$ with right end $`n-1`$ has up to three preimages: $`p_0=p`$, and $`p_+`$ and $`p_-`$ with right end $`n`$ and sign $`+`$ or $`-`$ at $`n-1`$. Let $`\mathcal A`$ be the set of $`p`$ for which $`p_+`$ and at least one of $`p_0,p_-`$ occur, and $`\mathcal B`$ the set for which $`p_-`$ and at least one of $`p_0,p_+`$ occur. The number of preimages of $`p`$ minus one is at most $`[p\in\mathcal A]+[p\in\mathcal B]`$. Let $`p\neq q`$ be in $`\mathcal A`$. Each has one preimage with value $`+1`$ at $`n-1`$ and one with a smaller value, so preimages $`e,f`$ can be chosen with $`s_e(n-1)-s_f(n-1)`$ of either sign. As in Lemma 2.2, $`a(p,q)\le k-1`$. The same holds for $`\mathcal B`$. So $`|\mathcal A|,|\mathcal B|\le G(n-1,k-1)`$ and

```math
H(n,k)\le H(n-1,k)+1+2G(n-1,k-1)=H(n-1,k)+4\sum_{\ell=0}^{k}\binom{n-3}{\ell}-1 .
```

Summation gives $`H(n,k)\le 1-(n-2)+4\sum_{\ell=0}^{k}\binom{n-2}{\ell+1}`$, which is the bound in Theorem 2.

*Incident pairs.* The edges with right end $`y`$ are pairwise incident. By Lemma 2.2 the maximum is at most $`\sum_{y=2}^{n}G(y,k)=2\sum_{\ell=0}^{k+1}\binom{n-1}{\ell+1}-(n-1)`$.

*Parallel pairs.* Fix the ends $`x<y`$ and let $`m=y-x-1`$. If the sign vectors shattered a set of $`k+2`$ vertices, two of them would be opposite and alternating on that set, and $`a\ge k+1`$. By the Sauer–Shelah lemma there are at most $`\sum_{\ell=0}^{k+1}\binom m\ell`$ edges. Sum over $`x<y`$ and use $`\sum_{x<y}\binom{y-x-1}{\ell}=\binom n{\ell+2}`$.

### 2.3 Constructions

Let $`\mathrm{sc}(e)`$ be the number of sign changes of $`s_e`$ on the vertices strictly between its ends, and $`\mathrm{sc}(e)=-1`$ if there are none. Let $`t=a(e,f)\ge1`$ and let $`p_0<\dots<p_t`$ be indices in $`I(e,f)`$ at which $`D`$ is nonzero with alternating signs. At an index interior to both edges with $`D\neq0`$ we have $`s_e=-s_f`$, and at an index interior to $`e`$ that is an end of $`f`$ we have $`D=s_e`$. So $`s_e`$ alternates on those $`p_i`$ that are interior to $`e`$, and likewise for $`f`$. The indices $`p_1,\dots,p_{t-1}`$ are interior to both. The index $`p_0`$ is interior to at least one of the edges, and so is $`p_t`$. Hence:

1. If one edge contains both $`p_0`$ and $`p_t`$ in its interior, its $`\mathrm{sc}`$ is at least $`t`$. Otherwise both edges have $`\mathrm{sc}\ge t-1`$.
2. If $`e`$ and $`f`$ have a common left end or a common right end, then $`t\le\max(\mathrm{sc}(e),\mathrm{sc}(f))`$. If they are parallel, $`t\le\min(\mathrm{sc}(e),\mathrm{sc}(f))`$.

For $`d=y-x\ge2`$ there are $`2\binom{d-2}{\ell}`$ types from $`x`$ to $`y`$ with $`\mathrm{sc}=\ell`$, and $`\sum_{y-x\ge2}\binom{y-x-2}{\ell}=\binom{n-1}{\ell+2}`$.

*All pairs.* Take all types with $`\mathrm{sc}\le k-1`$ and all types with right end $`n`$ and $`\mathrm{sc}=k`$. Suppose $`a(e,f)=t\ge k+1`$. The first case of 1 is impossible. The second needs $`\mathrm{sc}(e)=\mathrm{sc}(f)=k`$, so both edges end at $`n`$, and 2 gives $`t\le k`$. This is a contradiction, so $`a\le k`$ throughout. The number of types is

```math
(n-1)+2\sum_{\ell=0}^{k-1}\binom{n-1}{\ell+2}+2\binom{n-2}{k+1}=4\sum_{\ell=1}^{k+1}\binom{n-2}{\ell}-n+3,
```

by $`\binom{n-1}{\ell+2}=\binom{n-2}{\ell+2}+\binom{n-2}{\ell+1}`$.

*Incident pairs.* Take all types with $`\mathrm{sc}\le k`$. By 2 incident edges with a common left or right end have $`a\le k`$, and if the right end of one is the left end of the other then $`a=0`$. The number of types is $`(n-1)+2\sum_{\ell=0}^{k}\binom{n-1}{\ell+2}`$, which equals the upper bound.

*Parallel pairs.* Take all types with $`\mathrm{sc}\le k`$ and all types with $`\mathrm{sc}=k+1`$ whose first interior sign is $`+`$. If parallel $`e\ne f`$ had $`a(e,f)=k+1`$, both would have $`\mathrm{sc}=k+1`$, and $`p_0`$ would lie in the first sign block of each. Then $`s_e(p_0)=s_f(p_0)=+1`$, against $`D(p_0)\ne0`$. With $`m\ge1`$ vertices in between the number of types is $`2\sum_{\ell\le k}\binom{m-1}{\ell}+\binom{m-1}{k+1}=\sum_{\ell\le k+1}\binom m\ell`$, and for $`m=0`$ it is $`1`$. This proves Theorem 2. $`\square`$

### 2.4 Lower bound in Theorem 1

For $`k\ge n`$ use the bound $`2^{\sqrt{Nk}/3}`$ of Pach, Tardos and Tóth for loops at one point in the plane minus $`N=n-1\ge2`$ points [PTT, Theorem 5]. They count oriented loops and may count a trivial one, so $`h(n,k)\ge\max(2,\tfrac12 2^{\sqrt{Nk}/3}-1)`$, whose logarithm has order at least $`\sqrt{nk}`$. Let $`1\le k\le n`$ and $`N=n-3`$. The types from $`1`$ to $`n`$ with $`\mathrm{sc}\le k`$ give $`h(n,k)\ge2\sum_{\ell\le k}\binom{N}{\ell}`$. If $`k\ge N`$, this is $`2^{n-2}\ge2^{n/3}`$, while $`k\log_2(2n/k)<1.07\,n`$. If $`k<N`$, the sum is at least $`2^k`$ and at least $`(N/k)^k`$, and $`n\le4N`$, so

```math
\log_2(2n/k)\le3+\log_2(N/k)\le4\max(1,\log_2(N/k))\quad\text{and}\quad \log_2h(n,k)\ge\tfrac14k\log_2(2n/k).
```

## 3. Systems of curves and one deleted point

It remains to prove the upper bound in Theorem 1 for $`k\le n`$. This section treats simple curves on a punctured sphere.

### 3.1 Definitions

Let $`P'\subset S^2`$ be finite and let $`B\subset P'`$ with $`|B|\ge3`$. The set $`B`$ is fixed throughout. A *system* through $`J`$ on $`P'`$, where $`J\subset P'\setminus B`$, is a closed 1-manifold $`M\subset S^2`$ with $`M\cap P'=J`$ such that

> (B) every component of $`M`$ separates two points of $`B`$, and different components divide $`B`$ into two parts in different ways,

considered up to isotopy of $`S^2`$ that fixes $`P'`$ pointwise. The components of $`M\setminus J`$ are its *pieces*: circles, and arcs with ends in $`J`$.

For $`w\in J`$ the system $`M`$ can be pushed off $`w`$ to either side. This gives two systems through $`J\setminus\{w\}`$, the *resolutions* of $`M`$ at $`w`$. Resolutions at different points commute. A *full resolution* resolves all points of $`J`$. There are $`2^{|J|}`$ of them, all through $`\emptyset`$. Moving $`M`$ across points outside $`B`$, resolving it at points of $`J`$, and deleting points outside $`B`$ do not change how the components divide $`B`$. So (B) is preserved by all operations below.

Fix a complete hyperbolic metric of finite area on $`S^2\setminus P'`$, with universal cover $`\mathbb H`$ and deck group $`\Gamma`$. By (B) no piece is homotopically trivial and no two pieces are homotopic. So different lifts of pieces have different pairs of ends. Realise the pieces by disjoint simple geodesics, except that a circle around one puncture is realised by a horocycle. A *line* of $`M`$ is a lift of a piece. A lift of a horocycle counts as a line whose two ends coincide. Lines of one system do not cross. Two lines are *linked* if their ends are four distinct points and separate each other on $`\partial\mathbb H`$. For systems $`M,N`$ on $`P'`$ let

```math
i(M,N)=\#\{\Gamma\text{-orbits of linked pairs }(A,L): A\text{ a line of }M,\ L\text{ a line of }N\}.
```

This is the number of crossings of the geodesic pieces away from $`P'`$. For systems through $`\emptyset`$ it is the minimum of $`|M'\cap N'|`$ over systems isotopic to $`M`$ and $`N`$ [FM, §1.2]. In particular it does not increase when points of $`P'\setminus B`$ are deleted from $`P'`$.

### 3.2 Resolving one point

Let $`M`$ be a system through $`J`$, $`z\in J`$, and let $`N`$ be a system through some $`J'`$, where $`z\in J'`$ is allowed. Use the upper half-plane with a lift of $`z`$ at $`\infty`$ whose stabiliser is generated by $`T(\zeta)=\zeta+1`$. The two ends of $`M`$ at $`z`$ give vertical lines at $`m_1+\mathbb Z`$ and $`m_2+\mathbb Z`$ with $`m_1<m_2<m_1+1`$. They are distinct modulo $`\mathbb Z`$, because the two ends belong to two non-homotopic arcs, or to the two ends of one loop. The *windows* at $`\infty`$ are $`W_+=(m_1,m_2)`$ and $`W_-=(m_2,m_1+1)`$. Let $`M_+`$ be the resolution that joins the vertical lines at $`m_1`$ and $`m_2`$ by a horizontal segment over $`W_+`$, and $`M_-`$ the other one.

A line $`L`$ with real ends $`b_1<b_2`$ *covers* a window $`W`$ if $`[b_1,b_2]\supsetneq\overline W`$.

**Lemma 3.1.** Let $`n_\pm\in\{0,1,2\}`$ be the number of ends of $`N`$ at $`z`$ that lie in $`W_\pm`$ modulo $`\mathbb Z`$, with $`n_\pm=0`$ if $`z\notin J'`$. There are integers $`l_\pm\ge0`$, with $`l_\pm>0`$ if and only if a line of $`N`$ covers a translate of $`W_\pm`$, such that

```math
i(M_\pm,N)=i(M,N)+n_\pm-l_\pm ,\qquad l_+\,l_-=0 .
```

Consequently $`\max(i(M_+,N),i(M_-,N))\ge i(M,N)`$, and if $`z\notin J'`$ then this is an equality.

*Proof.* Let $`c`$ be the component of $`M`$ through $`z`$. A *$`+`$ chain* is a maximal concatenation of lines of $`c`$ that are joined at lifts of $`z`$ through the $`+`$ windows. The lines of $`M`$ are disjoint and none of them ends at $`\infty`$ inside $`W_+`$. So the two vertical lines at $`m_1,m_2`$ are boundary lines of one component $`R`$ of the complement in $`\mathbb H`$ of all geodesic lines of $`M`$ (horocycles are left out here), and by equivariance the whole chain lies on the boundary of the convex set $`R`$. The chain runs parallel to one line $`L_+`$ of $`M_+`$. Every line of $`c`$ with an end at a lift of $`z`$ lies in exactly one $`+`$ chain, and the other pieces of $`M`$ are pieces of $`M_+`$. So $`i(M_+,N)-i(M,N)`$ is the sum, over $`\Gamma`$-orbits of pairs (chain, line $`L`$ of $`N`$), of $`\lambda-\nu`$. Here $`\nu`$ is the number of edges of the chain linked with $`L`$, and $`\lambda`$ is $`1`$ if $`L`$ is linked with $`L_+`$ and $`0`$ otherwise. Horocyclic lines $`L`$ contribute nothing.

*Case I. $`c`$ contains a point of $`J\setminus\{z\}`$.* The chain through $`\infty`$ is $`m_1,\infty,m_2`$, and $`L_+`$ has ends $`m_1,m_2`$. If $`L`$ is vertical at $`b`$, then $`\nu=0`$, and $`\lambda=1`$ exactly when $`b\in W_+`$. Let $`L`$ have real ends $`b_1<b_2`$. It is linked with the vertical line at $`m_i`$ exactly when $`b_1<m_i<b_2`$. If $`b_1<m_1`$ and $`m_2<b_2`$, then $`\nu=2`$ and $`\lambda=0`$. If $`m_1\le b_1<m_2<b_2`$, then $`\nu=1`$, and $`\lambda=1`$ unless $`b_1=m_1`$. The case $`b_1<m_1<b_2\le m_2`$ is symmetric. In all other cases $`\nu=\lambda=0`$. So $`\lambda-\nu`$ is $`-2`$ or $`-1`$ if $`L`$ covers $`W_+`$, and $`0`$ otherwise.

*Case II. $`c\cap J=\{z\}`$.* The chain is bi-infinite with vertices $`v_j`$ ($`j\in\mathbb Z`$), all lifts of $`z`$, where $`v_0=\infty`$, $`v_{-1}=m_1`$, $`v_1=m_2`$. A primitive element $`\eta\in\Gamma`$ maps $`v_j`$ to $`v_{j+1}`$. It maps $`v_0=\infty`$ to the real point $`v_1=m_2`$. A nontrivial element of $`\Gamma`$ has no periodic points on $`\partial\mathbb H`$ except its fixed points, so the $`v_j`$ are distinct. As $`R`$ is convex and has all edges $`(v_{j-1},v_j)`$ of the chain on its boundary, no edge separates two others, and the $`v_j`$ lie on the circle in the cyclic order of their indices. Since $`R`$ lies between the vertical lines at $`m_1`$ and $`m_2`$, this means $`m_1=v_{-1}<v_{-2}<\cdots`$ and $`\cdots<v_2<v_1=m_2`$. The limits $`e_1=\lim v_{-j}`$ and $`e_2=\lim v_j`$ satisfy $`m_1<e_1\le e_2<m_2`$. They are the fixed points of $`\eta`$ and the ends of $`L_+`$. Around the circle the order is $`\dots,v_{-1},v_0,v_1,\dots,e_2,e_1,\dots`$. Call the arc between $`v_{j-1}`$ and $`v_j`$ that contains no other vertex the *$`j`$-th gap*. Let $`L`$ be a line of $`N`$.

First, $`L`$ has an end in $`\{e_1,e_2\}`$ only if $`L=L_+`$ or $`L`$ has the same two ends as $`L_+`$, and then $`\lambda=\nu=0`$. For hyperbolic $`\eta`$ this holds because a parabolic fixed point is not fixed by $`\eta`$ and two axes with one common end coincide. For parabolic $`\eta`$ the point $`e_1=e_2`$ lies over some $`p\in P'`$, and one side of the component of $`M_+`$ obtained from $`c`$ contains only $`p`$. By (B) $`p\in B`$, so $`p\notin J'`$ and no line of $`N`$ ends at $`e_1`$, except horocyclic ones.

Next, $`L`$ and $`\eta L`$ are not linked, as both are lines of $`N`$.

* Suppose no end of $`L`$ is a vertex. If both ends lie in one gap or both lie in $`(e_1,e_2)`$, then $`\lambda=\nu=0`$. If one lies in a gap and the other in $`(e_1,e_2)`$, then $`\lambda=\nu=1`$. If they lie in gaps $`i<j`$, then $`\eta L`$ has its ends in gaps $`i+1`$ and $`j+1`$. If $`j>i+1`$, then $`L`$ and $`\eta L`$ are linked, a contradiction. So $`j=i+1`$ and $`L`$ separates exactly one vertex, $`v_i`$, from the others. In this case $`\nu=2`$ and $`\lambda=0`$. After translating $`v_i`$ to $`\infty`$ this says $`b_1<m_1`$ and $`b_2>m_2`$, so $`L`$ covers $`W_+`$. Conversely a line that covers $`W_+`$ has its ends in gaps $`0`$ and $`1`$.
* Suppose one end of $`L`$ is a vertex, say $`v_0=\infty`$, and let $`b`$ be the other end. If $`b=v_j`$, then $`j=\pm1`$, since otherwise $`L`$ and $`\eta L`$ (or $`\eta^{-1}L`$) are linked. Then $`L`$ is an edge of the chain and $`\lambda=\nu=0`$. If $`b`$ lies in gap $`j\ge2`$, then $`L=(v_0,b)`$ and $`\eta L=(v_1,\eta b)`$ are linked, a contradiction. Similarly $`j\le-1`$ is impossible, using $`\eta^{-1}`$. If $`b`$ lies in gap $`0`$ or $`1`$, that is, $`b<m_1`$ or $`b>m_2`$, then $`\lambda=\nu=0`$. The only remaining possibility is $`b\in(e_1,e_2)`$, and then $`\nu=0`$ and $`\lambda=1`$. The points of $`W_+`$ outside $`[e_1,e_2]`$ are vertices $`v_j`$ with $`|j|\ge2`$ and points of gaps $`j\ge2`$ or $`j\le-1`$, all of which were excluded. So $`\lambda-\nu=1`$ if $`b\in W_+`$, and $`\lambda-\nu=0`$ otherwise.

In both cases the nonzero contributions belong to lines $`L`$ that end at $`\infty`$ in $`W_+`$ or cover $`W_+`$, after a translation that is unique up to $`\langle T\rangle`$. This proves the formula for $`M_+`$, and the one for $`M_-`$ is the same.

*Proof of $`l_+l_-=0`$.* Suppose $`L=(b_1,b_2)`$ covers $`W_+`$ and $`L'=(b_1',b_2')`$ covers $`W_-`$, after translations. Since $`L`$ and $`TL`$ are not linked, $`b_2\le b_1+1`$. Suppose $`b_2=b_1+1`$. Then $`L`$ and $`TL`$ are different lines with a common end, so $`L`$ is not a lift of a closed geodesic. It is a lift of an arc from a point $`w\in J'`$ to itself. This loop is a whole component of $`N`$, and the region above the lines $`T^jL`$ projects to a disc punctured only at $`z`$. This contradicts (B), as $`z\notin B`$. So $`b_2<b_1+1`$, and likewise $`b_2'<b_1'+1`$. Now $`b_1\le m_1`$, $`m_2\le b_2`$, $`b_1'\le m_2`$ and $`m_1+1\le b_2'`$. Hence $`b_1\le m_1\le b_2'-1<b_1'\le m_2\le b_2<b_1+1\le m_1+1\le b_2'`$. If $`b_1'<b_2`$, then $`L`$ and $`L'`$ are linked, a contradiction. Otherwise $`b_1'=m_2=b_2`$. Then $`b_1'<b_1+1\le b_2'<b_1'+1=b_2+1`$. If $`b_1+1<b_2'`$, then $`L'`$ and $`TL`$ are linked, a contradiction. If $`b_1+1=b_2'`$, then $`b_1=m_1`$ and $`[b_1,b_2]=\overline{W_+}`$, so $`L`$ does not cover $`W_+`$, a contradiction.

The last statement of the lemma follows, because $`l_+=0`$ or $`l_-=0`$, and $`n_\pm=0`$ if $`z\notin J'`$. $`\square`$

### 3.3 The fibre over a deleted point

Let $`z\in P'\setminus(B\cup J)`$ and $`P''=P'\setminus\{z\}`$. Every system $`M`$ through $`J`$ on $`P'`$ has an image on $`P''`$. Fix a system $`g`$ through $`J`$ on $`P''`$, represented by $`G\subset S^2`$ with $`z\notin G`$. Let $`\mathbb H''`$ be the universal cover of $`S^2\setminus P''`$ and $`\widetilde G`$ the preimage of $`G`$. By (B) each component of $`\widetilde G`$ is a properly embedded line. So the graph $`\mathcal T_G`$, whose vertices are the components of $`\mathbb H''\setminus\widetilde G`$ and whose edges are the lines of $`\widetilde G`$, is a tree. Fix a lift $`\tilde z`$ of $`z`$.

If $`M`$ has image $`g`$, choose an isotopy $`\varphi_t`$ of $`S^2`$ that fixes $`P''`$, with $`\varphi_0=\mathrm{id}`$ and $`\varphi_1(M)=G`$. Lift the path $`\varphi_t(z)`$ to a path from $`\tilde z`$, and let $`v(M)`$ be the component that contains its end.

**Lemma 3.2.** The map $`M\mapsto v(M)`$ is a well-defined bijection from the systems on $`P'`$ with image $`g`$ to the vertices of $`\mathcal T_G`$. Write $`M_v`$ for the system with $`v(M_v)=v`$. If $`\ell`$ is the edge between $`v`$ and $`v'`$, then moving $`z`$ onto $`\ell`$ gives a system $`\widehat M_\ell`$ through $`J\cup\{z\}`$ whose two resolutions at $`z`$ are $`M_v`$ and $`M_{v'}`$.

*Proof.* Let $`\varphi,\varphi'`$ be two isotopies for $`M`$. Then $`\chi_t=\varphi'_t\varphi_t^{-1}`$ is an isotopy from the identity to a map $`\chi_1`$ with $`\chi_1(G)=G`$. Its lift $`\tilde\chi_1`$ that starts at the identity fixes $`\partial\mathbb H''`$ and takes the end of one lifted path to the end of the other. It maps each line of $`\widetilde G`$ to a line with the same ends, which is the same line. So it preserves every line and every component, and $`v(M)`$ is well defined. If $`v(M)=v(M')`$, join the ends of the two lifted paths inside the component. After composing $`\varphi`$ with an isotopy that preserves $`G`$ we may assume that $`\varphi_1(z)=\varphi_1'(z)`$ and that the two paths of $`z`$ are homotopic with fixed ends in $`S^2\setminus P''`$. Then $`(\varphi_1')^{-1}\varphi_1`$ maps $`M`$ to $`M'`$, fixes $`P'`$ and is isotopic to the identity relative to $`P'`$ by the Birman exact sequence [FM, Theorem 4.6]. So $`M=M'`$. Every vertex occurs, since $`z`$ can be moved along any path by an isotopy that fixes $`P''`$. For the last statement take a representative of $`M_v`$ for which $`z`$ lies in the component $`v`$, close to $`\ell`$, and move $`z`$ across $`\ell`$ along a short path that meets $`\widetilde G`$ only once. Halfway $`z`$ lies on $`\ell`$. $`\square`$

**Lemma 3.3.** Let $`N`$ be a system on $`P'`$ through some $`J'\not\ni z`$, and let $`v_0,v_1,\dots,v_d`$ be a path without repetition in $`\mathcal T_G`$. Then $`i(M_{v_j},N)\le\max(i(M_{v_0},N),i(M_{v_d},N))`$ for all $`j`$.

*Proof.* Write $`f(v)=i(M_v,N)`$. It suffices to show for consecutive vertices $`v_0,v_1,v_2`$ of the path that $`f(v_0)<f(v_1)`$ implies $`f(v_1)<f(v_2)`$. Indeed, then $`f`$ is strictly increasing along the path once it has increased, so it is at most the maximum of its end values.

Let $`X=\widehat M_{\ell}`$ and $`Y=\widehat M_{\ell'}`$ for the edges $`\ell=v_0v_1`$ and $`\ell'=v_1v_2`$. Choose signs so that $`M_{v_1}=X_+=Y_+`$, $`M_{v_0}=X_-`$ and $`M_{v_2}=Y_-`$. Use the notation of Lemma 3.1 in $`\mathbb H`$, the universal cover of $`S^2\setminus P'`$ with $`z`$ at $`\infty`$: $`m_i,e_i,L_+`$ for $`X`$ and $`m_i',e_i',L_+'`$ for $`Y`$. In Case I put $`e_i=m_i`$. By Lemma 3.1, $`f(v_0)<f(v_1)`$ gives $`l_-(X)>0`$ and $`l_+(X)=0`$. So there is a line $`L=(b_1,b_2)`$ of $`N`$ that covers $`W_-(X)=(m_2,m_1+1)`$, and no line of $`N`$ covers a translate of $`W_+(X)`$.

*Step 1. $`[e_1',e_2']\subset[e_2,e_1+1]`$ after a translation of $`Y`$ by an integer.* Realise $`M_{v_1}`$ by geodesics and horocycles on $`S^2\setminus P'`$. Both $`L_+`$ and $`L_+'`$ are lines of $`M_{v_1}`$. Let $`U`$ be the component of the complement of the lines of $`M_{v_1}`$ that contains a horoball at $`\infty`$. By the definition of the resolutions, $`L_+`$ and $`L_+'`$ are reached from $`\infty`$ by short arcs $`\alpha,\alpha'`$ in $`U`$ that descend over $`W_+(X)`$ and $`W_+(Y)`$. So both lie on the boundary of $`U`$.

They are not translates of each other under $`\langle T\rangle`$. To see this, fill in $`z`$. Let $`G_0`$ be the chosen realisation of $`M_{v_1}`$. The inclusion $`S^2\setminus P'\subset S^2\setminus P''`$ lifts to a map $`F:\mathbb H\to\mathbb H''`$ for which $`F(\zeta)`$ tends to $`\tilde z`$ as $`\mathrm{Im}\,\zeta\to\infty`$. It satisfies $`F\circ T=F`$, because the loop around $`z`$ is trivial in $`S^2\setminus P''`$. As in the definition of $`v(M_{v_1})`$, choose an isotopy of $`S^2`$ that fixes $`P''`$ and takes $`G_0`$ to $`G`$. Lift it to $`\mathbb H''`$, starting at the identity, and let $`\Psi`$ be the time-one map of the lift. Then $`\Psi(\tilde z)`$ lies in the component $`v_1`$. The map $`\Psi F`$ takes lines of $`M_{v_1}`$ to lines of $`\widetilde G`$, and it takes $`U`$ into the component $`v_1`$. It takes $`\alpha`$ and $`\alpha'`$ to arcs in $`v_1`$ from $`\Psi(\tilde z)`$ to the lines $`\Psi F(L_+)`$ and $`\Psi F(L_+')`$. These lines do not depend on the isotopy, because in the proof of Lemma 3.2 the map $`\tilde\chi_1`$ preserves every line. Moving $`z`$ along $`\alpha`$ onto the curve gives $`X=\widehat M_\ell`$, and moving it along $`\alpha'`$ gives $`Y=\widehat M_{\ell'}`$. So $`\Psi F(L_+)=\ell\ne\ell'=\Psi F(L_+')`$, while $`\Psi F(T^jL_+)=\Psi F(L_+)`$ for all $`j`$.

Now compare the intervals $`[e_1,e_2]+j`$ and $`[e_1',e_2']`$. The lines $`T^jL_+`$ and $`L_+'`$ are different lines of $`M_{v_1}`$, so they are not linked and do not have the same ends. If one interval contained the other, one of the two lines would separate the other from $`\infty`$, but both lie on the boundary of $`U`$. (If an interval is a single point, the line is a horocycle around a point of $`B`$, and the same argument applies when this point lies in the interior of the other interval.) So the interiors of the intervals are disjoint for all $`j`$, no interval is a single point inside another, and the claim follows.

*Step 2. $`[b_1,b_2]\supsetneq[e_2,e_1+1]`$.* In Case I for $`X`$ this is the statement that $`L`$ covers $`W_-(X)`$. In Case II the ends of $`L`$ are not vertices, because $`z\notin J'`$. So $`b_1<m_2`$ and $`b_2>m_1+1>m_2`$, and $`b_2`$ lies in gap $`1`$ of the chain through $`\infty`$, between $`v_0=\infty`$ and $`v_1=m_2`$. The line $`L`$ is linked with the edge at $`m_2`$. By the list in Case II of Lemma 3.1, $`b_1`$ lies in $`(e_1,e_2)`$, or in gap $`0`$ or gap $`2`$. In the last two cases $`L`$ separates exactly one vertex from the others and covers the $`+`$ window at that vertex, against $`l_+(X)=0`$. So $`b_1<e_2`$. Applying the same argument to the edge at $`m_1+1`$ and the chain translated by $`T`$ gives $`b_2>e_1+1`$.

*Step 3. $`L`$ covers $`W_+(Y)`$.* By Steps 1 and 2, $`[b_1,b_2]\supsetneq[e_1',e_2']`$. In Case I for $`Y`$ this is the claim. In Case II for $`Y`$, an end of $`L`$ equal to $`e_1'`$ or $`e_2'`$ would force $`L`$ to have the same ends as $`L_+'`$, as shown in Lemma 3.1, against the strict inclusion. So $`b_1<e_1'\le e_2'<b_2`$, both ends of $`L`$ lie in gaps of the chain of $`Y`$ through $`\infty`$, and $`L`$ separates $`\infty`$ from $`e_1'`$ and $`e_2'`$. By Lemma 3.1, Case II, $`L`$ separates exactly one vertex from the others, so this vertex is $`\infty`$ and $`L`$ covers $`W_+(Y)`$.

Hence $`l_+(Y)>0`$ and $`l_-(Y)=0`$, and $`f(v_2)=i(Y,N)>i(Y,N)-l_+(Y)=f(v_1)`$. $`\square`$

### 3.4 Eliminating one point

A finite family $`\mathcal A`$ of systems through $`J`$ on $`P'`$ is *$`\kappa`$-bounded* if $`i(M^\ast,N^\ast)\le\kappa`$ for all $`M,N\in\mathcal A`$, all full resolutions $`M^\ast`$ of $`M`$ and all full resolutions $`N^\ast`$ of $`N`$. The case $`M=N`$ is included.

By Lemma 3.1, applied at the points of $`J`$ one after the other, for a system $`N`$ through $`\emptyset`$

```math
i(M,N)=\max_{M^\ast}i(M^\ast,N). \tag{3.1}
```

**Lemma 3.4.** Let $`\mathcal A`$ be a $`\kappa`$-bounded family through $`J`$ on $`P'`$ and $`z\in P'\setminus(B\cup J)`$. There are a $`\kappa`$-bounded family $`\mathcal A_0`$ through $`J`$ on $`P'\setminus\{z\}`$ and a $`\kappa`$-bounded family $`\mathcal A_1`$ through $`J\cup\{z\}`$ on $`P'`$ with $`|\mathcal A|\le|\mathcal A_0|+|\mathcal A_1|`$. Every member of $`\mathcal A_0`$ is the image of a member of $`\mathcal A`$, and every member of $`\mathcal A_1`$ has a resolution at $`z`$ that belongs to $`\mathcal A`$.

*Proof.* Let $`\mathcal A_0`$ be the set of images. It is $`\kappa`$-bounded, since resolutions commute with deleting $`z`$ and intersection numbers of systems through $`\emptyset`$ do not increase. For each $`g\in\mathcal A_0`$ choose a member $`M_g`$ of the fibre $`\mathcal A_g`$ over $`g`$. For every other $`M\in\mathcal A_g`$ let $`\ell(M)`$ be the last edge of the path in $`\mathcal T_G`$ from $`v(M_g)`$ to $`v(M)`$. Let $`\mathcal A_1`$ consist of all $`\widehat M_{\ell(M)}`$. One of its resolutions at $`z`$ is $`M`$. A system $`\widehat M_\ell`$ determines its two resolutions at $`z`$, hence $`g`$ and the edge $`\ell`$, and $`\ell(M)`$ determines $`M`$ as the system at the end farther from $`v(M_g)`$. So $`|\mathcal A_1|=|\mathcal A|-|\mathcal A_0|`$.

Let $`\overline{\mathcal A}`$ be the set of all $`M_v`$ with $`v`$ on a path between two members of one fibre. We show that $`\overline{\mathcal A}`$ is $`\kappa`$-bounded. Let $`M'\in\overline{\mathcal A}`$ lie on the path between $`M_1,M_2\in\mathcal A`$, and let $`N`$ be a full resolution of a member of $`\mathcal A`$. By (3.1), Lemma 3.3 and (3.1) again

```math
i((M')^\ast,N)\le i(M',N)\le\max_{a=1,2}i(M_a,N)=\max_{a,M_a^\ast}i(M_a^\ast,N)\le\kappa .
```

If $`M''\in\overline{\mathcal A}`$ lies between $`M_3,M_4\in\mathcal A`$, apply the same chain with $`N=(M')^\ast`$ to get $`i((M'')^\ast,(M')^\ast)\le\max_{a,M_a^\ast}i(M_a^\ast,(M')^\ast)\le\kappa`$, where $`a=3,4`$ and the last step is the bound just shown. Both ends of $`\ell(M)`$ are vertices of members of $`\overline{\mathcal A}`$, so every full resolution of a member of $`\mathcal A_1`$ is a full resolution of a member of $`\overline{\mathcal A}`$. Hence $`\mathcal A_1`$ is $`\kappa`$-bounded. $`\square`$

**Lemma 3.5.** Let $`M`$ be a member of a $`\kappa`$-bounded family through $`J`$, and let $`r`$ be the number of its components. Then $`|J|\le\kappa+r`$.

*Proof.* Let $`c`$ be a component with $`j\ge2`$ points $`w_1,\dots,w_j`$ of $`J`$ in cyclic order. Resolve $`c`$ at $`w_1,\dots,w_j`$ alternately to its two sides, and let $`c^1`$ be the result. Let $`c^2`$ be the result of the opposite choices. Drawn close to $`c`$, the curves $`c^1`$ and $`c^2`$ cross $`2\lfloor j/2\rfloor`$ times. Their complement consists of discs that contain points $`w_i`$ and two further regions, one on each side of $`c`$, each of which contains a point of $`B`$. So there is no bigon without points of $`P'`$, and $`i(c^1,c^2)=2\lfloor j/2\rfloor\ge j-1`$ by the bigon criterion [FM, Proposition 1.7]. Summing over the components gives two full resolutions of $`M`$ with intersection number at least $`|J|-r`$. $`\square`$

**Lemma 3.6.** If $`M,N`$ belong to a $`\kappa`$-bounded family through $`J`$, then $`i(M,N)\le\kappa`$.

*Proof.* By Lemma 3.1 at each point of $`J`$ in turn, some full resolution $`M^\ast`$ has $`i(M,N)\le i(M^\ast,N)`$. By (3.1) $`i(M^\ast,N)=\max_{N^\ast}i(M^\ast,N^\ast)\le\kappa`$. $`\square`$

## 4. From edges to systems

### 4.1 The curves around an edge

Let $`1\le k\le n`$, $`n\ge3`$, and take a non-homotopic $`k`$-crossing drawing. Add the point $`\infty`$ and put $`P=V\cup\{\infty\}`$, so $`|P|=n+1\ge4`$. Edges that are homotopic in $`S^2\setminus P`$, as arcs between punctures, are homotopic in the sense of Section 1. So the edges are pairwise non-homotopic in $`S^2\setminus P`$. Leave out trivial loops, at most one per vertex. Replace each edge by the geodesic arc in its class for a fixed complete hyperbolic metric on $`S^2\setminus P`$. This does not increase any number of crossings or self-crossings. Perturb the arcs slightly near multiple points. We may assume that crossings are double points and that

> ($`\star`$) in the universal cover of $`S^2\setminus P`$ every lift of an edge is embedded, and two different lifts of one edge meet at most once.

Fix two vertices $`x,y`$, possibly equal, and let $`\mathcal F`$ be the set of edges between them, where of two edges that differ only by orientation we keep one. For $`e\in\mathcal F`$ let $`E`$ be its image. It is a connected plane graph with at most $`k`$ crossing points. By Euler's formula $`S^2\setminus E`$ has at most $`k+2`$ components, all of them open discs. Call them the *faces* of $`e`$. In every face $`f`$ with $`f\cap P\ne\emptyset`$ let $`c_f`$ be a circle close to the boundary of $`f`$ that bounds a closed disc $`\Delta_f\subset f`$ with $`\Delta_f\cap P=f\cap P`$. Let $`M(e)`$ be the union of the circles $`c_f`$. Choose one point of $`P`$ in each such face and let $`R(e)`$ be the set of chosen points. So $`|R(e)|\le k+2`$.

Fix a set $`R`$ and let $`\mathcal F_R=\{e\in\mathcal F:R(e)=R\}`$. Let $`B\supset R\cup\{x,y\}`$ be a subset of $`P`$ with $`3\le|B|\le k+5`$. For $`e\in\mathcal F_R`$ the discs $`\Delta_f`$ are disjoint, each contains a point of $`R`$, and none contains $`x`$. So the sets $`\Delta_f\cap B`$ are nonempty, disjoint and do not contain $`x`$. Hence $`M(e)`$ satisfies (B) and is a system through $`\emptyset`$ on $`P`$.

If $`N(E)`$ and $`N(E')`$ are thin neighbourhoods of the images of $`e,e'\in\mathcal F`$, their boundaries cross four times near each crossing of $`E`$ and $`E'`$ and at most four times in total near $`x`$ and $`y`$. So $`\{M(e):e\in\mathcal F_R\}`$ is $`\kappa`$-bounded with $`\kappa=4k+4`$.

### 4.2 The theorem of Hubard and Parlier

Let $`\Sigma`$ be an orientable surface of finite type with $`\chi=\chi(\Sigma)<0`$. Hubard and Parlier prove [HP, Theorem 1.2 and Corollaries 1.3, 1.4] that a set of pairwise non-homotopic primitive closed curves, or of pairwise non-homotopic non-trivial arcs between punctures, whose pairwise crossing numbers and self-crossing numbers are at most $`K`$, has at most

```math
\exp(C\sqrt{(K+1)|\chi|}+\log(|\chi|+1)+C) \tag{4.1}
```

members, where $`C`$ is an absolute constant. (In [HP] the number $`i(\alpha,\alpha)`$ is twice the number of self-crossings. This only affects $`C`$. Their proof packs circles around the crossing points of the curves. On a punctured surface the punctures are added as vertices with cone angle zero. No curve passes through them, so the estimate is the same.) For $`\Sigma=S^2\setminus P`$ and $`K=k\ge n`$ this gives the upper bound in Theorem 1 for $`k\ge n`$. Below, (4.1) is applied only with $`K`$ and $`|\chi|`$ of order $`k`$, where it is $`e^{O(k)}`$. All implied constants are absolute.

**Lemma 4.1.** For every system $`M`$ on $`P`$ there are at most $`e^{O(k)}`$ edges $`e\in\mathcal F_R`$ with $`M(e)=M`$.

*Proof.* Let $`\Delta_1,\dots,\Delta_r`$ be the disjoint discs bounded by the components of $`M`$ on the side away from $`x`$. After isotopies relative to $`P`$ all these edges lie in the complement of the discs. Collapse each $`\Delta_i`$ to a point $`p_i`$, and let $`Q'=\{x,y,p_1,\dots,p_r\}`$, so $`|Q'|\le k+4`$. A homotopy between two of the edges in $`S^2\setminus Q'`$ can be moved off neighbourhoods of the $`p_i`$ and gives a homotopy in $`S^2\setminus P`$. So the edges remain pairwise non-homotopic and non-trivial in $`S^2\setminus Q'`$. In particular $`|Q'|\ge3`$, since on a sphere with at most two marked points every loop based at a marked point is trivial. By (B) the boundary curves of the discs are essential and pairwise non-isotopic on $`S^2\setminus P`$. Straighten those that surround at least two points of $`P`$ to disjoint geodesics, and shrink the others to cusps. This turns the complement of the discs into a convex subsurface that contains the geodesic representatives of the edges. So crossing numbers in $`S^2\setminus Q'`$ are at most $`k`$, and (4.1) applies. $`\square`$

### 4.3 The end of the elimination

Apply Lemma 3.4 successively to all points of $`P\setminus B`$, starting with $`\{M(e):e\in\mathcal F_R\}`$. Each family through $`J`$ is replaced by one through $`J`$ and one through $`J\cup\{z\}`$, so at the end there is one $`\kappa`$-bounded family $`\mathcal A_J`$ through $`J`$ on $`Q=J\cup B`$ for each $`J\subset P\setminus B`$, and

```math
\#\{M(e):e\in\mathcal F_R\}\le\sum_J|\mathcal A_J| . \tag{4.2}
```

By Lemma 3.5, $`\mathcal A_J=\emptyset`$ unless $`|J|\le\kappa+k+2\le5k+6`$. The number of components does not change in the process. So $`|Q|\le6k+11`$ in (4.2). By the last statement of Lemma 3.4, every $`M\in\mathcal A_J`$ has a full resolution that is the image on $`Q`$ of $`M(e)`$ for some $`e\in\mathcal F_R`$. Call such an $`e`$ a *tag* of $`M`$.

**Lemma 4.2.** $`|\mathcal A_J|\le e^{O(k)}`$ for every $`J`$.

A system is determined by the isotopy classes of its pieces. The circles among the pieces of $`M`$ are components of the image of $`M(e)`$ on $`Q`$, where $`e`$ is a tag. So the lemma follows from two claims.

* (a) There are at most $`e^{O(k)}`$ possible images on $`Q`$ of systems $`M(e)`$, $`e\in\mathcal F_R`$. Each has at most $`2^{k+2}`$ sets of components.
* (b) There are at most $`e^{O(k)}`$ possible sets of arcs among the pieces of members of $`\mathcal A_J`$.

*Proof of (a).* The edges in $`\mathcal F_R`$ have crossing numbers at most $`k`$ on $`S^2\setminus Q`$, so by (4.1) they represent at most $`e^{O(k)}`$ homotopy classes on $`S^2\setminus Q`$, counting one more for loops that become trivial. We show that the class of $`e`$ on $`S^2\setminus Q`$ determines the image of $`M(e)`$ on $`Q`$.

*First, ($`\star`$) holds for $`e\in\mathcal F_R`$ also on $`S^2\setminus Q`$.* Suppose that in the universal cover of $`S^2\setminus Q`$ a lift of $`e`$ meets itself or two different lifts meet twice. Then there is a closed disc $`D`$ in this universal cover whose boundary consists of one or two segments of lifts of $`e`$. The disc $`D`$ is a union of closures of components of the complement of all lifts of $`E`$, and each component covers $`f\setminus Q`$ for a face $`f`$ of $`e`$. If $`f\cap Q\ne\emptyset`$, such a component does not have compact closure, so it does not lie in $`D`$. If $`f\cap Q=\emptyset`$, then $`f\cap P=\emptyset`$, because otherwise $`f`$ contains a point of $`R\subset Q`$. So $`D`$ projects into $`S^2\setminus P`$ and lifts to the universal cover of $`S^2\setminus P`$. There its boundary gives a lift of $`e`$ that meets itself or two different lifts that meet twice, against ($`\star`$).

*Second, let $`e,e'\in\mathcal F_R`$ be homotopic on $`S^2\setminus Q`$, let $`E'`$ be the image of $`e'`$, and let $`d`$ be a component of $`M(e)`$. Then $`d`$ is isotopic relative to $`Q`$ to a curve in a face of $`e'`$.* If $`d`$ surrounds a single point $`p\in Q`$, then $`p\notin\{x,y\}`$, so $`p\notin E'`$ and a small circle around $`p`$ will do. Otherwise $`d`$ has at least two points of $`Q`$ on each side. On the side of $`x`$ this holds because $`|Q'|\ge3`$ in the proof of Lemma 4.1, so $`y\ne x`$ or another component of $`M(e)`$ surrounds a point of $`R`$. Let $`\tilde d`$ be a lift of $`d`$ to the universal cover $`\mathbb H_Q`$ of $`S^2\setminus Q`$ and $`\tau`$ a generator of its stabiliser. Since $`d`$ is disjoint from $`E`$, the two ends of any lift of $`e`$ lie on the same side of $`\tilde d`$. The same holds for the lifts of $`e'`$, which have the same ends. Let $`A_1`$ and $`A_2`$ be the unions of the lifts of $`e'`$ with ends on the first and on the second side. A lift in $`A_1`$ and one in $`A_2`$ have unlinked ends, so they meet an even number of times, and by ($`\star`$) they are disjoint. So $`A_1\cap A_2=\emptyset`$. Both sets are closed, locally finite unions and invariant under $`\tau`$. Let $`K_1,K_2`$ be their images in the open annulus $`\mathbb H_Q/\langle\tau\rangle`$, and compactify the annulus to a sphere by two points $`\omega_1,\omega_2`$ on the first and the second side. Only finitely many lifts of $`e'`$ modulo $`\tau`$ meet $`\tilde d`$, and each of them has only a compact part on the side of $`\tilde d`$ that does not contain its ends. So $`K_1\cup\{\omega_1\}`$ and $`K_2\cup\{\omega_2\}`$ are disjoint compact sets. Hence $`\omega_1`$ and $`\omega_2`$ lie in different components of their union, and some simple closed curve in the complement of the union separates $`\omega_1`$ from $`\omega_2`$ [N, Ch. V]. It projects to a closed curve $`\gamma`$ in $`S^2\setminus(Q\cup E')`$ that is homotopic to $`d`$ on $`S^2\setminus Q`$.

The curve $`\gamma`$ may cross itself. It lies in one face $`f'`$ of $`e'`$. Let $`\Delta'\subset f'`$ be a closed disc that contains $`\gamma`$ and $`f'\cap Q`$ in its interior. As $`d`$ is neither trivial nor homotopic into a puncture, $`\Delta'`$ contains at least two points of $`Q`$. So $`\Delta'\setminus Q`$ is isotopic to a convex subsurface of $`S^2\setminus Q`$ whose boundary is a closed geodesic, or a cusp at $`x`$ if $`x`$ is the only point of $`Q`$ outside $`\Delta'`$. The geodesic homotopic to $`\gamma`$ lies in this subsurface. It is also the geodesic homotopic to $`d`$, so it is simple and isotopic to $`d`$. This proves the claim.

*Third*, let $`e,e'`$ be as before and let $`c_f`$ be a component of $`M(e)`$. By the second step it is isotopic to a curve in a face $`f'`$ of $`e'`$. This curve bounds a disc in $`f'`$ that contains the points $`f\cap Q`$ and not $`x`$. So $`\Delta_f`$ is isotopic into $`\Delta_{f'}`$ and $`f\cap Q\subset f'\cap Q`$. By symmetry $`\Delta_{f'}`$ is isotopic into $`\Delta_{f''}`$ for a face $`f''`$ of $`e`$, and $`f\cap Q\subset f'\cap Q\subset f''\cap Q`$. As $`f\cap Q\ne\emptyset`$, this gives $`f''=f`$ and $`f\cap Q=f'\cap Q`$. Then $`c_f`$ and $`c_{f'}`$ have isotopic representatives that bound an annulus without points of $`Q`$, so they are isotopic. Hence $`M(e)`$ and $`M(e')`$ have the same image on $`Q`$. This proves (a).

*Proof of (b).* We may assume $`J\neq\emptyset`$. Let $`J=\{w_1,\dots,w_j\}`$. We encode the arcs of $`M\in\mathcal A_J`$ by one closed curve on a larger surface.

Remove a small open disc around each $`w_a`$ from $`S^2\setminus Q`$. Let $`S^\circ`$ be the result, with boundary circles $`\partial_1,\dots,\partial_j`$. Let $`Z`$ be a sphere with $`j`$ boundary circles, also called $`\partial_1,\dots,\partial_j`$ and arranged in this order along a horizontal axis, and with $`j+1`$ punctures $`h_0,h_1,\dots,h_j`$, where $`h_a`$ is next to $`\partial_a`$ for $`a\ge1`$ and $`h_0`$ lies at the far end of the axis. Glue $`S^\circ`$ and $`Z`$ along the $`\partial_a`$ to obtain a surface $`\Sigma`$. It has $`|\chi(\Sigma)|\le|Q|+2j=O(k)`$ and $`\chi(\Sigma)<0`$. In $`Z`$ fix for each $`a`$ an arc $`\lambda_a`$ from $`\partial_a`$ to itself that goes around $`h_a`$. Fix for $`a\neq b`$ an arc $`\tau_{ab}`$ from $`\partial_a`$ to $`\partial_b`$ that runs along the axis, passing above all circles and punctures in between.

Let $`c_1,\dots,c_s`$ be the components of $`M`$ that meet $`J`$, ordered by the smallest index $`u_i`$ of a point $`w_{u_i}\in c_i`$, so $`u_1<\dots<u_s`$. Orient each $`c_i`$. Define a closed curve $`\gamma_M`$ on $`\Sigma`$ as follows. Start at $`w_{u_1}`$, traverse $`c_1`$ once back to $`w_{u_1}`$, follow $`\tau_{u_1u_2}`$, traverse $`c_2`$ once from $`w_{u_2}`$, and so on. After $`c_s`$ return along $`\tau_{u_su_1}`$. Whenever $`c_i`$ passes through a point $`w_a`$ with $`a\ne u_i`$, use $`\lambda_a`$. If $`s=1`$, use $`\lambda_{u_1}`$ at $`w_{u_1}`$ and no $`\tau`$. To fix the choices, take the pieces of all members of the finite family $`\mathcal A_J`$ as geodesics on $`S^2\setminus Q`$, let the removed discs be small horocyclic neighbourhoods of the $`w_a`$ that are the same for the whole family, and near each $`\partial_a`$ join the ends of the arcs by arcs in a collar that make less than one turn, chosen once for each $`M`$.

*Crossings.* For $`M,N\in\mathcal A_J`$ the arcs of $`M`$ and $`N`$ in $`S^\circ`$ can be drawn with at most $`i(M,N)\le\kappa`$ crossings (Lemma 3.6). Each curve $`\gamma_M`$ passes $`\partial_a`$ at most twice. Over each index $`a`$ it has a bounded number of strands in $`Z`$, because the arcs $`\tau_{u_iu_{i+1}}`$ cover each part of the axis at most once and the returning arc covers it once more. So $`\gamma_M`$ and $`\gamma_N`$ have $`O(1)`$ crossings near each index $`a`$, and $`i(\gamma_M,\gamma_N)\le\kappa+O(j)=O(k)`$. In the same way $`\gamma_M`$ has $`O(k)`$ self-crossings.

*$`\gamma_M`$ determines the arcs of $`M`$.* The circles $`\partial_a`$ cut $`\gamma_M`$ into arcs in $`S^\circ`$ and arcs in $`Z`$. None of them can be pushed into the boundary. In $`S^\circ`$ this holds because an arc of $`M`$ either joins two different points of $`J`$, or is a loop that is a whole component and is not trivial by (B). In $`Z`$ it holds because $`\lambda_a`$ separates $`h_a`$ from $`h_0`$ and $`\tau_{ab}`$ joins two different circles. So $`\gamma_M`$ is in reduced form with respect to the splitting of $`\pi_1(\Sigma)`$ along the circles $`\partial_a`$. Two homotopic closed curves in reduced form have the same cyclic sequence of arcs up to homotopies that slide the ends along the $`\partial_a`$, since lifts of the two curves cross the same lifts of the $`\partial_a`$ in the same order. Arcs in $`S^\circ`$ up to such homotopies are the same as arcs in $`S^2\setminus Q`$ with ends in $`J`$ up to homotopy. So the homotopy class of $`\gamma_M`$ determines the set of arcs of $`M`$. It is not trivial and not homotopic into a puncture, because it has reduced form with at least two arcs. It is primitive: if it were a proper power, its cyclic sequence of arcs would be periodic up to homotopy, but exactly one arc in $`S^\circ`$ leaves $`\partial_{u_1}`$ in the direction of travel.

By (4.1) for $`\Sigma`$ with $`K=O(k)`$ there are at most $`e^{O(k)}`$ classes $`\gamma_M`$. This proves (b) and Lemma 4.2. $`\square`$

### 4.4 Proof of the upper bound in Theorem 1 for $`k\le n`$

By (4.2) and Lemmas 4.1 and 4.2, $`|\mathcal F_R|\le e^{O(k)}\cdot\#\{J:|J|\le5k+6\}`$. The sets $`R`$ and $`J`$ are subsets of $`P`$ with at most $`5k+6\le11k`$ elements, and $`|P|=n+1`$. Hence

```math
|\mathcal F|\le e^{O(k)}\left(\sum_{i\le 11k}\binom{n+1}{i}\right)^2 .
```

If $`22k\ge n+1`$, the sum is at most $`2^{n+1}\le2^{22k}`$. Otherwise it is at most $`(e(n+1)/(11k))^{11k}`$. In both cases its logarithm is $`O(k\log(2n/k))`$, as $`\log(2n/k)\ge\log2`$. There are at most $`n^2`$ pairs $`x,y`$. Orientation costs a factor of at most $`2`$, and there are at most $`n`$ trivial loops. So $`h(n,k)\le n+2n^2\max|\mathcal F|`$. Finally $`\log n=O(k\log(2n/k))`$ for $`1\le k\le n`$, because $`k\log(2n/k)`$ is concave in $`k`$ and the claim holds for $`k=1`$ and $`k=n`$. This gives $`\log h(n,k)=O(k\log(2n/k))`$ and completes the proof of Theorem 1. $`\square`$

## References

* [FM] B. Farb, D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012.
* [GISW] A. Girão, F. Illingworth, A. Scott, D. R. Wood, *Non-Homotopic Drawings of Multigraphs*, Discrete Comput. Geom. (2026), <https://arxiv.org/abs/2401.10615v2>.
* [HP] A. Hubard, H. Parlier, *Crossing number inequalities for curves on surfaces*, 2025, <https://arxiv.org/abs/2504.00916v1>.
* [N] M. H. A. Newman, *Elements of the Topology of Plane Sets of Points*, 2nd ed., Cambridge University Press, 1951.
* [PTT] J. Pach, G. Tardos, G. Tóth, *Crossings between non-homotopic edges*, J. Combin. Theory Ser. B 156 (2022), 389–404, <https://arxiv.org/abs/2006.14908>.
