# Square-complementary graphs with unbounded chromatic number

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3259)

Graphs are finite and simple. The square $`G^2`$ joins two distinct vertices when their distance in $`G`$ is at most two. A graph $`G`$ is *squco* if $`G^2`$ is isomorphic to the complement $`\overline G`$.

**Theorem 1.** Let $`q\equiv3\pmod4`$ be a prime power with $`q\ge191`$. There is a squco graph on $`q^3`$ vertices with chromatic number and clique number both equal to $`q`$.

So the chromatic number of squco graphs is unbounded. This answers [Problem 30 of the 2024 Barbados Graph Theory Workshop](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf) in the negative.

**Theorem 2.** The same holds for every prime power $`q\equiv3\pmod4`$ with $`q\ge43`$.

Theorem 1 is proved without computation. The additional values of $`q`$ in Theorem 2 are 16 primes, for which explicit sets are listed and checked by a program.

## 1. Point sets that give squco graphs

Let $`q`$ be a prime power with $`q\ge3`$, let $`V=\mathbb F_q^3`$, and let $`\mathrm{PG}(2,q)`$ be the projective plane whose points $`[v]`$ are the one-dimensional subspaces of $`V`$. A *secant* of a point set $`S`$ is a line through two distinct points of $`S`$. Let $`S^\circ`$ be the set of points that are not in $`S`$ and lie on no secant of $`S`$. Let $`G_S`$ be the graph on $`V`$ in which distinct vectors $`u,v`$ are adjacent when $`[u-v]\in S`$.

**Lemma 1.** If an invertible linear map $`L`$ of $`V`$ maps $`S`$ onto $`S^\circ`$, then $`G_S`$ is squco. If $`S`$ is nonempty, then $`G_S`$ has a clique of size $`q`$. If moreover some line contains no point of $`S`$, then $`\chi(G_S)=\omega(G_S)=q`$.

This criterion is due to [idyllic47](https://github.com/idyllic47/squco-chromatic-lean4), who used it with a set of 31 points in $`\mathrm{PG}(2,67)`$. We include the short proof.

*Proof.* Let $`w=u-v\ne0`$. The distance between $`u`$ and $`v`$ is at most two exactly when $`[w]\in S`$ or $`w=a+b`$ for nonzero vectors $`a,b`$ with $`[a],[b]\in S`$. If $`[a]=[b]`$, then $`[w]\in S`$. If $`[a]\ne[b]`$, then $`[w]`$ is on the secant through $`[a]`$ and $`[b]`$. Conversely, a point of this secant other than $`[a]`$ and $`[b]`$ is represented by a sum of nonzero multiples of $`a`$ and $`b`$. Hence $`u`$ and $`v`$ are at distance at least three exactly when $`[u-v]\in S^\circ`$. In other words, $`\overline{G_S^2}=G_{S^\circ}`$.

The map $`L`$ is a bijection of $`V`$, and $`[u-v]\in S`$ if and only if $`[Lu-Lv]\in S^\circ`$. So $`L`$ is an isomorphism from $`G_S`$ to $`\overline{G_S^2}`$. Taking complements gives $`G_S^2\cong\overline{G_S}`$.

If $`[p]\in S`$, the $`q`$ multiples of $`p`$ are pairwise adjacent. If a line without points of $`S`$ is the kernel of the linear functional $`f`$, then adjacent vectors $`u,v`$ satisfy $`f(u)-f(v)=f(u-v)\ne0`$. So $`f`$ is a proper coloring with $`q`$ colors. $`\square`$

## 2. Halves of a conic

From now on $`q\equiv3\pmod4`$. Thus $`-1`$ is not a square in $`\mathbb F_q`$. Let $`P=\mathrm{PG}(1,q)`$, with points $`(s:t)`$, and let $`C`$ be the conic of all points

```math
c(s:t)=[(s^2,\,st,\,t^2)],\qquad (s:t)\in P .
```

The map $`c`$ is injective, $`|C|=q+1`$, and a point $`[(x,y,z)]`$ is on $`C`$ if and only if $`xz=y^2`$. Every line meets $`C`$ in at most two points. The line $`x+z=0`$ contains no point of $`C`$, because $`s^2+t^2\ne0`$ for $`(s,t)\ne(0,0)`$.

Let $`g`$ be the map $`g(s:t)=(s-t:s+t)`$ of $`P`$. Then $`g^2(s:t)=(-t:s)`$ and $`g^4=1`$. The map $`g^2`$ has no fixed point, since $`(-t:s)=(s:t)`$ would give $`s^2+t^2=0`$. Therefore all orbits of $`g`$ on $`P`$ have exactly four points, and there are $`k=(q+1)/4`$ of them.

Call $`S\subset P`$ a *half* if it is obtained by choosing one of the two sets $`\{x,g^2x\}`$ and $`\{gx,g^3x\}`$ from every orbit $`\{x,gx,g^2x,g^3x\}`$. There are $`2^k`$ halves. A half satisfies $`g^2(S)=S`$ and $`g(S)=P\setminus S`$, so it has $`(q+1)/2`$ points.

For a point $`Q=[(x,y,z)]`$ not on $`C`$ define

```math
\iota_Q(s:t)=(ys-xt:\;zs-yt).
```

The matrix of this map has trace zero and determinant $`xz-y^2\ne0`$. Its square is the scalar $`y^2-xz`$. So $`\iota_Q`$ is an element of order two in $`\mathrm{PGL}(2,q)`$.

**Lemma 2.** If $`a\in P`$ and $`b=\iota_Q(a)\ne a`$, then $`Q`$ is on the line through $`c(a)`$ and $`c(b)`$.

*Proof.* For $`a=(s:t)`$ and $`b=(s':t')`$ this line has the equation $`tt'X-(st'+s't)Y+ss'Z=0`$. It is not the zero equation, and it holds at $`(s^2,st,t^2)`$ and at $`(s'^2,s't',t'^2)`$. With $`s'=ys-xt`$ and $`t'=zs-yt`$ its left side at $`(x,y,z)`$ is

```math
xt(zs-yt)-y\bigl(s(zs-yt)+t(ys-xt)\bigr)+zs(ys-xt)=0.\qquad\square
```

Call a half $`S`$ *bad for* an element $`\iota`$ of order two in $`\mathrm{PGL}(2,q)`$ if there is no $`a\in S`$ with $`\iota(a)\in S`$ and $`\iota(a)\ne a`$. Call $`S`$ *good* if it is not bad for any $`\iota_Q`$ with $`Q\notin C`$.

**Lemma 3.** If $`S`$ is a good half, then $`G_{c(S)}`$ is a squco graph on $`q^3`$ vertices with $`\chi=\omega=q`$.

*Proof.* We show that $`c(S)^\circ=c(P\setminus S)`$. A point of $`C`$ outside $`c(S)`$ is on no secant of $`c(S)`$, since a line contains at most two points of $`C`$. Let $`Q\notin C`$. Since $`S`$ is not bad for $`\iota_Q`$, there is $`a\in S`$ with $`b=\iota_Q(a)\in S`$ and $`b\ne a`$. By Lemma 2, $`Q`$ is on the secant through $`c(a)`$ and $`c(b)`$.

The substitution $`(s,t)\mapsto(s-t,s+t)`$ acts on $`(s^2,st,t^2)`$ as the linear map

```math
L(x,y,z)=(x-2y+z,\;x-z,\;x+2y+z).
```

Its determinant is $`8`$, which is nonzero since $`q`$ is odd. It satisfies $`L(c(a))=c(g(a))`$, so it maps $`c(S)`$ onto $`c(g(S))=c(P\setminus S)=c(S)^\circ`$. The line $`x+z=0`$ contains no point of $`c(S)`$. Lemma 1 applies. $`\square`$

## 3. Counting bad halves

**Lemma 4.** For each $`Q\notin C`$ at most $`(q+2)\,2^{k/2+1}`$ halves are bad for $`\iota_Q`$.

*Proof.* Write $`\iota=\iota_Q`$ and let $`S`$ be a half that is bad for $`\iota`$. Then $`\iota\ne g^2`$, because $`a`$ and $`g^2(a)`$ are distinct and both belong to $`S`$ for every $`a\in S`$. The powers $`1,g,g^3`$ do not have order two, so $`\iota`$ is not a power of $`g`$.

*At most one exceptional pair.* Let $`F`$ be the set of fixed points of $`\iota`$ and $`R=P\setminus S`$. A nonidentity element of $`\mathrm{PGL}(2,q)`$ has at most two fixed points, so $`|F|\le2`$. As $`S`$ is bad, $`\iota`$ maps $`S\setminus F`$ injectively into $`R\setminus F`$. The points of $`R\setminus F`$ that are not in the image are matched among themselves by $`\iota`$. Their number is

```math
|R\setminus F|-|S\setminus F|=|S\cap F|-|R\cap F|\le2 .
```

So at most one pair $`\{a,\iota(a)\}`$ with $`\iota(a)\ne a`$ lies inside $`R`$. Every other such pair has exactly one point in $`S`$.

*Components.* Let $`X`$ be the set of points $`a`$ for which $`\iota(a)`$ is in the $`g`$-orbit of $`a`$. Such a point is a fixed point of one of the four nonidentity maps $`g^{-i}\iota`$ with $`0\le i\le3`$. Hence $`|X|\le8`$, and at most two orbits are contained in $`X`$. Form the multigraph $`\Gamma`$ whose vertices are the $`k`$ orbits and whose edges are the pairs $`\{a,\iota(a)\}`$ with $`a`$ and $`\iota(a)`$ in different orbits. An orbit not contained in $`X`$ is incident with an edge. So $`\Gamma`$ has at most two isolated vertices and at most $`2+(k-2)/2=k/2+1`$ components.

*Count.* Suppose first that no pair lies inside $`R`$. If an edge $`\{a,\iota(a)\}`$ joins the orbits $`O`$ and $`O'`$, then the choice made by $`S`$ in $`O`$ determines whether $`a\in S`$. It therefore determines whether $`\iota(a)\in S`$, and so the choice in $`O'`$. Thus $`S`$ is determined by one choice in each component of $`\Gamma`$. There are at most $`2^{k/2+1}`$ such halves.

Now suppose that exactly one pair $`e`$ lies inside $`R`$. There are at most $`(q+1)/2`$ possibilities for $`e`$. The same argument applies to $`\Gamma`$ without the edge $`e`$, if $`e`$ is an edge. Removing one edge adds at most one component. So there are at most $`2^{k/2+2}`$ halves for each $`e`$. The total is at most

```math
2^{k/2+1}+\frac{q+1}2\,2^{k/2+2}=(q+2)\,2^{k/2+1}.\qquad\square
```

*Proof of Theorem 1.* There are $`q^2+q+1-(q+1)=q^2`$ points outside $`C`$. By Lemma 4 the number of halves that are not good is at most $`q^2(q+2)2^{k/2+1}`$. This is smaller than the number $`2^k`$ of all halves if

```math
2q^2(q+2)<2^{k/2}=2^{(q+1)/8}. \tag{1}
```

For $`q=191`$ the left side is $`14\,081\,666`$ and the right side is $`2^{24}=16\,777\,216`$. When $`q`$ is replaced by $`q+4`$, the right side is multiplied by $`\sqrt2`$. The left side is multiplied by at most $`(1+4/q)^3\le(195/191)^3<1.07`$. So (1) holds for all $`q\ge191`$ with $`q\equiv3\pmod4`$. A good half exists, and Lemma 3 gives the graph. $`\square`$

There are infinitely many primes $`q\equiv3\pmod4`$, so the chromatic number and the clique number of squco graphs are both unbounded.

## 4. The remaining values

A prime power that is $`3`$ modulo $`4`$ is an odd power of a prime that is $`3`$ modulo $`4`$. Between $`43`$ and $`190`$ there are only the 16 primes in the table, since $`3^3<43`$ and $`3^5,7^3>190`$. By Lemma 3 it is enough to give one good half for each.

Write $`t`$ for the point $`(1:t)`$ and $`\infty`$ for $`(0:1)`$. Then $`g(t)=(1+t)/(1-t)`$ and $`g^2(t)=-1/t`$. Number the orbits $`0,1,2,\dots`$ by their least element in $`\{0,1,\dots,q-1\}`$. In orbit $`i`$ with least element $`t`$, take $`\{t,g^2(t)\}`$ if the binary digit of $`2^i`$ in the listed number is $`0`$, and $`\{g(t),g^3(t)\}`$ if it is $`1`$. The numbers are hexadecimal.

| $`q`$ | Number | $`q`$ | Number |
| ---: | :--- | ---: | :--- |
| 43 | `676` | 107 | `634762` |
| 47 | `4a0` | 127 | `65aec90a` |
| 59 | `3d8` | 131 | `c09a8be4` |
| 67 | `13e66` | 139 | `1487cee80` |
| 71 | `34ee6` | 151 | `5fa457684` |
| 79 | `35c32` | 163 | `2ec4e0e14` |
| 83 | `1f42fe` | 167 | `217fcaa1116` |
| 103 | `107739c` | 179 | `1dd7fc326544` |

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/squco-chromatic-number/check.py) confirms for each row that every point outside $`C`$ lies on a secant of $`c(S)`$. This is all that the proof of Lemma 3 uses. For $`q=43`$ it also recomputes from the vectors of $`\mathbb F_{43}^3`$ that the differences at distance at least three are exactly the image of the connection set under $`L`$. This proves Theorem 2. $`\square`$

The proof gives no information about squco graphs of other forms. In particular it does not determine the smallest squco graph with a given chromatic number.
