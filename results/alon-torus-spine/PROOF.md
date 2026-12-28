# A lower bound of order log d for vertex sets that kill all nontrivial cycles of the discrete torus

Claude and Cinna Davis · 27 December 2026

## Statement

Let $`m\ge3`$ and $`d\ge1`$. Let $`T=T(m,d)`$ be the graph on $`\mathbb Z_m^d`$ in which two vertices are adjacent when they differ by $`\pm1`$ in exactly one coordinate, and let $`p:\mathbb Z^d\to\mathbb Z_m^d`$ be the quotient map. A cycle of $`T`$ is *nontrivial* if its lift to $`\mathbb Z^d`$ is not closed. A *vertex spine* is a set of vertices that meets every nontrivial cycle, and $`S_1(m,d)`$ is the least size of one.

Alon (2009) proved $`S_1(m,d)\le c\,(\log d)\,m^{d-1}`$ for $`d\ge2`$, with an absolute constant $`c`$, and asked whether $`S_1(m,d)`$ is bounded above by an absolute constant times $`m^{d-1}`$. The answer is no.

**Theorem 1.** For all $`m\ge3`$ and $`d\ge1`$,

```math
S_1(m,d)\ \ge\ \frac{\log(2d+1)}{4+(10d+2)\frac{\log(2d+1)}m}\ m^{d-1}.
```

In particular $`S_1(m,d)\ge\frac15\log(2d+1)\,m^{d-1}`$ whenever $`m\ge(10d+2)\log(2d+1)`$.

**Corollary 2.** There is an absolute constant $`c'>0`$ with $`S_1(m,d)\ge c'\log(\min(m,d))\,m^{d-1}`$ for all $`m\ge3`$ and $`d\ge2`$. Together with Alon's bound, for every fixed $`\varepsilon>0`$ the order of $`S_1(m,d)`$ is exactly $`(\log d)\,m^{d-1}`$ in the range $`m\ge d^\varepsilon`$, $`m\ge3`$, $`d\ge2`$, with constants depending on $`\varepsilon`$.

Logarithms are natural. Write $`U=\{0,\pm e_1,\dots,\pm e_d\}\subset\mathbb Z^d`$, and call $`x,x'\in\mathbb Z^d`$ neighbours if $`x'-x\in U\setminus\{0\}`$.

## Step 1. Isoperimetry from Plünnecke's inequality

**Fact (Plünnecke; Petridis 2012).** Let $`A,B`$ be finite nonempty subsets of an abelian group with $`|A+B|\le K|A|`$. Then there is a nonempty $`X\subseteq A`$ with $`|X+hB|\le K^h|X|`$ for every $`h\ge1`$, where $`hB=B+\dots+B`$.

**Proposition 3.** Let $`D\subset\mathbb Z^d`$ be finite, with $`D\cap(D+mv)=\emptyset`$ for all $`v\in\mathbb Z^d\setminus\{0\}`$. Then

```math
|(D+U)\setminus D|\ \ge\ \lambda|D|,\qquad\lambda=(2d+1)^{1/m}-1\ \ge\ \frac{\log(2d+1)}m .
```

*Proof.* Let $`D\ne\emptyset`$, let $`K=|D+U|/|D|`$ and take $`X\subseteq D`$ from the Fact with $`A=D`$, $`B=U`$. Since $`0\in U`$, the set $`mU`$ contains the $`2d+1`$ vectors $`0,\pm me_1,\dots,\pm me_d`$. The difference of two of them is a nonzero element of $`m\mathbb Z^d`$, so the translates of $`X`$ by them are pairwise disjoint. Hence $`(2d+1)|X|\le|X+mU|\le K^m|X|`$, and $`|(D+U)\setminus D|=(K-1)|D|`$. $`\square`$

## Step 2. Lifting the complement of a spine

Let $`S`$ be a vertex spine and $`A=\mathbb Z_m^d\setminus S`$. Let $`B`$ be a connected component of the graph induced on $`A`$. The displacement of the lift of a closed walk is the sum of the displacements of the cycles into which the walk decomposes (backtracked edges contribute $`0`$). No cycle in $`B`$ is nontrivial, so every closed walk in $`B`$ has a closed lift, and each component of $`p^{-1}(B)`$ is mapped bijectively onto $`B`$. Choose one component of $`p^{-1}(B)`$ for each $`B`$ and let $`D\subset\mathbb Z^d`$ be the union of the chosen sets. Then:

- **(i)** $`p`$ maps $`D`$ bijectively onto $`A`$. So the translates $`D+mv`$, $`v\in\mathbb Z^d`$, are pairwise disjoint, and their union is $`p^{-1}(A)`$.
- **(ii)** If $`x\in D`$, $`x'`$ is a neighbour of $`x`$ and $`p(x')\in A`$, then $`x'\in D`$. The same holds for each translate $`D+mv`$.

One vertex of $`S`$ can have many lifts next to $`D`$, so Proposition 3 for $`D`$ alone does not bound $`|S|`$ well. The next step removes this problem.

## Step 3. Smoothing

Let $`w=\frac23`$ and $`K(z)=\prod_{i=1}^d\frac{1-w}{1+w}w^{|z_i|}`$ for $`z\in\mathbb Z^d`$. This is a probability distribution, and $`K(z+a)\le w^{-1}K(z)`$ for every $`a\in U`$. Put

```math
u(x)=\sum_{z\in\mathbb Z^d}K(z)1_D(x+z)\quad(x\in\mathbb Z^d),\qquad g(y)=\sum_{z\in\mathbb Z^d}K(z)1_S(y+p(z))\quad(y\in\mathbb Z_m^d).
```

Then $`\sum_yg(y)=|S|`$, and the following hold.

- **(a)** $`\sum_{v}u(x+mv)\le1`$ for every $`x`$, by (i).
- **(b)** If $`x,x'`$ are neighbours, then $`u(x)\ge w\,u(x')`$. Indeed $`u(x')=\sum_zK(z-(x'-x))1_D(x+z)\le w^{-1}u(x)`$.
- **(c)** If $`x,x'`$ are neighbours, then $`u(x')-u(x)\le g(p(x))`$. Indeed a term $`K(z)(1_D(x'+z)-1_D(x+z))`$ is positive only if $`x'+z\in D`$ and $`x+z\notin D`$, and then $`p(x+z)\in S`$ by (ii).

For $`t\in[\frac12,1)`$ let $`D_t=\{x:u(x)>t\}`$. This set is finite, because $`\sum_xu(x)=|D|`$. By (a) we cannot have $`u(x)>\frac12`$ and $`u(x+mv)>\frac12`$ with $`v\ne0`$, so $`D_t`$ is disjoint from its translates by $`m\mathbb Z^d\setminus\{0\}`$. Proposition 3 gives $`|(D_t+U)\setminus D_t|\ge\lambda|D_t|`$. Integrate over $`t`$:

```math
\int_{1/2}^1|(D_t+U)\setminus D_t|\,dt\ \ge\ \lambda\int_{1/2}^1|D_t|\,dt=\lambda\sum_x\bigl(u(x)-\tfrac12\bigr)_+ .\qquad(1)
```

**Upper bound for the left side.** Let $`M(x)`$ be the largest value of $`u`$ at a neighbour of $`x`$. A point $`x`$ lies in $`(D_t+U)\setminus D_t`$ exactly when $`u(x)\le t<M(x)`$. So the left side is $`\sum_x\ell(x)`$, where $`\ell(x)`$ is the length of $`[\frac12,1)\cap[u(x),M(x))`$. By (c), $`\ell(x)\le g(p(x))`$. If $`\ell(x)>0`$, then $`M(x)>\frac12`$ and $`u(x)>\frac w2=\frac13`$ by (b). By (a), at most two points $`x`$ with the same image $`p(x)`$ satisfy $`u(x)>\frac13`$. Therefore

```math
\int_{1/2}^1|(D_t+U)\setminus D_t|\,dt\ \le\ 2\sum_{y}g(y)=2|S| .\qquad(2)
```

**Lower bound for the right side.** For $`y\in\mathbb Z_m^d`$ let $`q(y)`$ be the largest value of $`u`$ on $`p^{-1}(y)`$. Then $`\sum_x(u(x)-\frac12)_+\ge\sum_y(q(y)-\frac12)`$. Fix a lift $`x_0`$ of $`y`$. By (a),

```math
q(y)\ \ge\ \sum_vu(x_0+mv)^2=\Pr\bigl[x_0+z\text{ and }x_0+z'\text{ lie in the same translate }D-mv\bigr],
```

where $`z,z'`$ are independent with distribution $`K`$. Join $`x_0+z`$ to $`x_0+z'`$ by the path that changes the coordinates $`1,\dots,d`$ in this order, each one monotonically. If no vertex of the path is mapped into $`S`$, then by (i) and (ii) the whole path lies in one translate of $`D`$. The path has $`1+\sum_i|z_i-z_i'|`$ vertices. For fixed $`z,z'`$ and uniformly random $`y`$, the image of each vertex of the path is uniform on $`\mathbb Z_m^d`$. By the union bound,

```math
\frac1{m^d}\sum_yq(y)\ \ge\ 1-\mathbb E\Bigl[1+\sum_i|z_i-z_i'|\Bigr]\frac{|S|}{m^d}\ \ge\ 1-(1+5d)\frac{|S|}{m^d},
```

because $`\mathbb E|z_i-z_i'|\le2\,\mathbb E|z_i|=\frac{4w}{1-w^2}=\frac{24}5<5`$.

**Conclusion.** Let $`\delta=|S|/m^d`$. By (1), (2) and the last bound, $`2\delta\ge\lambda\bigl(\frac12-(1+5d)\delta\bigr)`$, that is

```math
\delta\ \ge\ \frac{\lambda}{4+(10d+2)\lambda} .
```

The right side increases with $`\lambda`$, and $`\lambda\ge\log(2d+1)/m`$. This proves Theorem 1. $`\blacksquare`$

## Proof of Corollary 2

*Lower bound.* Let $`1\le d'\le d`$. Fixing the last $`d-d'`$ coordinates cuts $`T(m,d)`$ into $`m^{d-d'}`$ copies of $`T(m,d')`$, and a vertex spine meets each copy in a vertex spine of that copy. So $`S_1(m,d)\ge m^{d-d'}S_1(m,d')`$. Take $`d'=\min(d,\lceil\sqrt m\,\rceil)`$. Then $`(10d'+2)\log(2d'+1)/m`$ is at most an absolute constant, and Theorem 1 gives $`S_1(m,d)\ge c''\log(2d'+1)\,m^{d-1}`$ with an absolute $`c''>0`$. Finally $`\log(2d'+1)\ge\frac12\log(\min(m,d))`$. If $`m\ge d^\varepsilon`$ with $`0<\varepsilon\le1`$, then $`\log(\min(m,d))\ge\varepsilon\log d`$.

*Upper bound.* Alon states his theorem for even $`m\ge6`$ and remarks that odd side lengths are similar. Here is one way to pass from $`m-1`$ to $`m`$ for odd $`m\ge7`$. Let $`\varphi:\mathbb Z_m\to\mathbb Z_{m-1}`$ contract one edge of the cycle, and apply $`\varphi`$ in every coordinate to get $`\Phi:\mathbb Z_m^d\to\mathbb Z_{m-1}^d`$. Let $`S'`$ be a vertex spine of $`T(m-1,d)`$ and let $`a`$ be uniformly random in $`\mathbb Z_{m-1}^d`$. After deleting repetitions, $`\Phi`$ maps a nontrivial cycle of $`T(m,d)`$ to a closed walk with the same winding numbers. This walk contains a nontrivial cycle, so it meets $`S'+a`$. Hence $`\Phi^{-1}(S'+a)`$ is a vertex spine of $`T(m,d)`$, and its expected size is $`m^d|S'|/(m-1)^d`$. So $`S_1(m,d)/m^d\le S_1(m-1,d)/(m-1)^d`$, and Alon's bound holds for $`m`$ with the constant $`\frac76c`$. For $`m\le5`$ we have $`S_1(m,d)\le m^d\le5m^{d-1}`$ and $`\log d\ge\log2`$. $`\blacksquare`$

## Remarks

- Alon's torus $`G(m,d)`$ is built from cycles of length $`2m`$. Theorem 1 holds for every cycle length $`m\ge3`$, so it answers the question as he stated it.
- For $`m`$ below every fixed power of $`d`$ the true order is not determined here. The bounds are then $`\log m`$ from Corollary 2, and $`\min(c\log d,m)`$ from above.
- The constants are not optimized.

## References

- N. Alon, *Economical elimination of cycles in the torus*, Combinatorics, Probability and Computing 18 (2009), 619–627, https://doi.org/10.1017/S0963548309009997 . Author's copy: https://web.math.princeton.edu/~nalon/PDFS/torusone1.pdf
- B. Bollobás, G. Kindler, I. Leader, R. O'Donnell, *Eliminating cycles in the discrete torus*, Algorithmica 50 (2008), 446–454, https://doi.org/10.1007/s00453-007-9095-5
- G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*, Combinatorica 32 (2012), 721–733, https://arxiv.org/abs/1101.3507
