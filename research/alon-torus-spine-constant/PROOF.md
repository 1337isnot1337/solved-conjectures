# No bounded multiple of $`m^{d-1}`$ vertices eliminates all nontrivial cycles of the discrete torus

## Statement

Let $`C_m^{\square d}`$ be the graph on $`\mathbb Z_m^d`$ in which two vertices are adjacent when they differ by $`\pm1`$ in exactly one coordinate ($`m\ge3`$). Let $`p:\mathbb Z^d\to\mathbb Z_m^d`$ be the quotient map. A cycle is *nontrivial* if its lift to $`\mathbb Z^d`$ is not closed. A *vertex spine* is a set of vertices that meets every nontrivial cycle, and $`S_1(m,d)`$ is the least size of one.

Alon (2009) proved $`S_1(m,d)\le c\,(\log d)\,m^{d-1}`$ and asked whether $`S_1(m,d)`$ is bounded above by an absolute constant times $`m^{d-1}`$.

**Theorem 1.** For every $`d\ge2`$,

```math
\liminf_{m\to\infty}\frac{S_1(m,d)}{m^{d-1}}\ \ge\ \tfrac12\log(2d+1).
```

So the answer is no. With Alon's upper bound, for each $`d\ge2`$ and all $`m\ge m_0(d)`$ the number $`S_1(m,d)`$ is of exact order $`(\log d)\,m^{d-1}`$. The proof gives no explicit $`m_0(d)`$ and says nothing about $`m`$ small compared with $`d`$.

Logarithms are natural. Write $`U=\{0,\pm e_1,\dots,\pm e_d\}`$, let $`|\cdot|`$ be Lebesgue measure or cardinality, and for a set $`F\subset\mathbb R^d`$ of finite perimeter with measure-theoretic unit normal $`\nu`$ put

```math
P(F)=\int\|\nu\|_\infty\,d|D1_F|.
```

## Step 1. Isoperimetry from Plünnecke's inequality

**Fact (Plünnecke; Petridis 2012).** Let $`A,B`$ be finite nonempty subsets of an abelian group with $`|A+B|\le K|A|`$. Then there is a nonempty $`X\subseteq A`$ with $`|X+hB|\le K^h|X|`$ for every $`h\ge1`$, where $`hB=B+\dots+B`$.

**Proposition 2.** Let $`D\subset\mathbb Z^d`$ be finite and nonempty, with $`D\cap(D+mv)=\emptyset`$ for all $`v\in\mathbb Z^d\setminus\{0\}`$. Then

```math
|D+U|\ \ge\ (2d+1)^{1/m}\,|D| ,
```

so at least $`\frac{\log(2d+1)}m|D|`$ vertices outside $`D`$ are adjacent to $`D`$.

*Proof.* Let $`K=|D+U|/|D|`$ and take $`X\subseteq D`$ from the Fact with $`A=D`$, $`B=U`$. Since $`0\in U`$, the set $`mU`$ contains $`0,\pm me_1,\dots,\pm me_d`$. The difference of two of these $`2d+1`$ vectors is a nonzero element of $`m\mathbb Z^d`$, so the $`2d+1`$ translates of $`X`$ by them are pairwise disjoint. Hence $`(2d+1)|X|\le|X+mU|\le K^m|X|`$. $`\square`$

**Proposition 3.** Let $`F\subset\mathbb R^d`$ have finite perimeter and finite measure, and suppose $`|F\cap(F+v)|=0`$ for all $`v\in\mathbb Z^d\setminus\{0\}`$. Then $`P(F)\ge\log(2d+1)\,|F|`$.

*Proof.* *Smooth case.* Let $`G`$ be a bounded nonempty open set with smooth boundary and $`G\cap(G+v)=\emptyset`$ for $`v\in\mathbb Z^d\setminus\{0\}`$. Fix $`k\ge1`$ and let $`N`$ run through the multiples of $`k`$. Put $`G_N=G\cap\frac1N\mathbb Z^d`$ and $`U_k=\frac1kU\subset\frac1N\mathbb Z^d`$. The sets $`G`$ and $`G+U_k`$ are Jordan measurable, so $`|G_N+U_k|/|G_N|\to|G+U_k|/|G|`$ as $`N\to\infty`$. The Fact gives a nonempty $`X\subseteq G_N`$ with

```math
|X+kU_k|\le\Bigl(\frac{|G_N+U_k|}{|G_N|}\Bigr)^k|X| .
```

As before $`kU_k\supseteq U`$, and the translates of $`X`$ by the $`2d+1`$ elements of $`U`$ are pairwise disjoint. Therefore $`2d+1\le(|G+U_k|/|G|)^k`$. The set $`G+U_k`$ lies in $`G+\frac1kB`$, where $`B`$ is the closed unit ball of the $`\ell_1`$ norm. The support function of $`B`$ is $`\|\cdot\|_\infty`$ and the boundary of $`G`$ is smooth and compact, so

```math
\Bigl|G+\tfrac1kB\Bigr|=|G|+\tfrac1kP(G)+o(\tfrac1k).
```

Letting $`k\to\infty`$ gives $`2d+1\le e^{P(G)/|G|}`$.

*General case.* Assume $`|F|>0`$. Let $`\eta_\varepsilon`$ be a standard mollifier and $`u=u_\varepsilon=1_F*\eta_\varepsilon`$. Then $`u`$ is smooth with $`0\le u\le1`$, and it tends to $`0`$ at infinity because $`|F|<\infty`$. The translates of $`F`$ are disjoint up to null sets, so $`\sum_{v\in\mathbb Z^d}u(x+v)\le1`$ for every $`x`$. Let $`G_t=\{u>t\}`$. For $`t\in(\frac12,1)`$ the translates $`G_t+v`$ are therefore pairwise disjoint. For almost every such $`t`$ the set $`G_t`$ is empty or is a bounded open set with smooth boundary (Sard), so the smooth case gives $`P(G_t)\ge\log(2d+1)|G_t|`$. Integrating,

```math
\int_{1/2}^1P(G_t)\,dt\ \ge\ \log(2d+1)\int_{1/2}^1|G_t|\,dt .\qquad(1)
```

As $`\varepsilon\to0`$ we have $`u_\varepsilon\to1_F`$ in $`L^1`$, so the right side tends to $`\frac12\log(2d+1)|F|`$. By the coarea formula and convexity of the norm,

```math
\int_0^1P(G_t)\,dt=\int\|\nabla u_\varepsilon\|_\infty\,dx\le P(F).
```

For every $`t\in(0,1)`$ the symmetric difference of $`G_t`$ and $`F`$ has measure at most $`\|u_\varepsilon-1_F\|_1/\min(t,1-t)`$, so $`G_t\to F`$ in $`L^1`$. The functional $`P`$ is lower semicontinuous under this convergence, so Fatou's lemma gives $`\liminf\int_0^{1/2}P(G_t)\,dt\ge\frac12P(F)`$. Hence the left side of (1) has upper limit at most $`\frac12P(F)`$, and the claim follows. $`\square`$

## Step 2. Lifting the complement of a spine

Fix $`d\ge2`$ and suppose that for infinitely many $`m`$ there is a spine $`S_m\subset\mathbb Z_m^d`$ with $`|S_m|\le C\,m^{d-1}`$. We show $`C\ge\frac12\log(2d+1)`$, which proves Theorem 1.

Let $`A_m=\mathbb Z_m^d\setminus S_m`$. Take a connected component $`B`$ of the graph induced on $`A_m`$. If a closed walk in $`B`$ had a non-closed lift, then, since the displacement of the lift is additive over a decomposition of the walk into cycles and backtracked edges, some cycle in $`B`$ would be nontrivial. So every closed walk in $`B`$ has a closed lift, and each component of $`p^{-1}(B)`$ is mapped bijectively onto $`B`$. Choose one such component $`\widetilde B`$ for each $`B`$ and let $`D_m`$ be the union of the sets $`\widetilde B`$. Then:

1. $`p`$ maps $`D_m`$ bijectively onto $`A_m`$, so $`D_m\cap(D_m+mv)=\emptyset`$ for $`v\in\mathbb Z^d\setminus\{0\}`$.
2. If $`x\in D_m`$, $`x'`$ is adjacent to $`x`$ in $`\mathbb Z^d`$ and $`x'\notin D_m`$, then $`p(x')\in S_m`$.

Let $`E_m=\frac1m\bigcup_{x\in D_m}(x+[0,1)^d)\subset\mathbb R^d`$. Then $`E_m\cap(E_m+v)=\emptyset`$ for $`v\in\mathbb Z^d\setminus\{0\}`$, and $`1-C/m\le|E_m|\le1`$.

**Facet count.** Fix a coordinate $`i`$. A facet of $`E_m`$ orthogonal to $`e_i`$ separates the cubes of some $`x\in D_m`$ and $`x'=x\pm e_i\notin D_m`$. Send it to the pair $`(s,\pm)`$ with $`s=p(x')\in S_m`$. The pair determines $`p(x)=s\mp e_i`$ and hence $`x`$, by (1). So for each $`i`$ and each $`s\in S_m`$ at most two facets orthogonal to $`e_i`$ are sent to $`s`$, and each has area $`m^{-(d-1)}`$. Summing over $`i`$, the Euclidean perimeter of $`E_m`$ is at most $`2dC`$.

This bound grows with $`d`$ because one vertex $`s`$ can have many lifts next to $`D_m`$. The limit $`m\to\infty`$ removes this loss.

## Step 3. Limits

**Compactness.** Let $`0<\varepsilon<1`$. For $`v\in\mathbb Z^d`$ let $`Q_v=v+[0,1)^d`$. By the relative isoperimetric inequality in the unit cube there is $`\kappa_d`$ with $`|E\cap Q_v|^{(d-1)/d}\le\kappa_d\,\mathrm{Per}(E;\mathrm{int}\,Q_v)`$ whenever $`|E\cap Q_v|\le\frac12`$. For $`\beta<\frac12`$, the cubes with $`|E_m\cap Q_v|\le\beta`$ together contain at most $`\beta^{1/d}\kappa_d\cdot2dC`$ of the measure of $`E_m`$. Choose $`\beta`$ so that this is less than $`\varepsilon`$. Fewer than $`1/\beta`$ cubes remain.

Pass to a subsequence on which the number of remaining cubes is constant and, for any two of them, the difference of their indices is either constant or tends to infinity. Group the cubes whose differences are constant. This gives finitely many groups $`j=1,\dots,J`$ with base points $`w_{m,j}\in\mathbb Z^d`$ and $`|w_{m,j}-w_{m,j'}|\to\infty`$ for $`j\ne j'`$. The perimeters are bounded, so on a further subsequence $`E_m-w_{m,j}\to F_j`$ in $`L^1_{\mathrm{loc}}(\mathbb R^d)`$ for each $`j`$, where $`F_j`$ has finite perimeter. Then:

- $`\sum_j|F_j|\ge1-\varepsilon`$ and $`|F_j|\le1`$.
- $`|F_j\cap(F_{j'}+v)|=0`$ unless $`j=j'`$ and $`v=0`$. Indeed $`(E_m-w_{m,j})\cap(E_m-w_{m,j'}+v)`$ is a translate of $`E_m\cap(E_m+w_{m,j}-w_{m,j'}+v)`$, which is empty once $`w_{m,j}-w_{m,j'}+v\ne0`$.

**Lower semicontinuity.** We claim

```math
2C\ \ge\ \sum_jP(F_j).\qquad(2)
```

Let $`\pi:\mathbb R^d\to\mathbb T^d=\mathbb R^d/\mathbb Z^d`$ and let $`\partial^*F_j`$ be the reduced boundary with normal $`\nu_j`$. By De Giorgi's theorem the blow-up of $`F_j`$ at a point of $`\partial^*F_j`$ is the half-space with outer normal $`\nu_j`$. Suppose $`z\in\partial^*F_j`$ and $`z+v\in\partial^*F_{j'}`$ with $`v\in\mathbb Z^d`$, and $`(j,0)\neq(j',v)`$. The sets $`F_j`$ and $`F_{j'}-v`$ are disjoint up to a null set, so their blow-ups at $`z`$ are disjoint half-spaces and the normals are opposite. In every case the least index $`i`$ with $`|\nu_{j,i}|=\|\nu_j\|_\infty`$ depends only on $`\pi(z)`$. Call it $`i(\pi(z))`$.

Let $`M=\sum_j\pi_\#|D1_{F_j}|`$, a finite Borel measure on $`\mathbb T^d`$ carried by $`\Sigma=\bigcup_j\pi(\partial^*F_j)`$. The Borel sets $`\Sigma_i=\{y\in\Sigma:i(y)=i\}`$, $`1\le i\le d`$, partition $`\Sigma`$. Given $`\varepsilon'>0`$, choose compact sets $`K_i\subseteq\Sigma_i`$ with $`\sum_iM(\Sigma_i\setminus K_i)<\varepsilon'`$, and open sets $`O_i\supseteq K_i`$ in $`\mathbb T^d`$ with pairwise disjoint closures. Let $`\widetilde O_i=\pi^{-1}(O_i)`$. Since $`|\nu_{j,i}|=\|\nu_j\|_\infty\le1`$ on $`\pi^{-1}(K_i)\cap\partial^*F_j`$,

```math
\sum_i\sum_j|D_i1_{F_j}|(\widetilde O_i)\ \ge\ \sum_jP(F_j)-\varepsilon'.\qquad(3)
```

Fix $`i`$ and $`R>0`$, and let $`B_R`$ be the open Euclidean ball of radius $`R`$ about $`0`$. The variation $`|D_i\,\cdot\,|`$ on an open set is lower semicontinuous in $`L^1_{\mathrm{loc}}`$, and $`\widetilde O_i`$ is invariant under $`\mathbb Z^d`$, so

```math
\sum_j|D_i1_{F_j}|(\widetilde O_i\cap B_R)\le\liminf_m\sum_j|D_i1_{E_m}|\bigl(\widetilde O_i\cap(B_R+w_{m,j})\bigr)\le\liminf_m|D_i1_{E_m}|(\widetilde O_i),
```

because the balls $`B_R+w_{m,j}`$ are disjoint for large $`m`$. Let $`R\to\infty`$.

By the facet count, $`|D_i1_{E_m}|(\widetilde O_i)\le2m^{-(d-1)}s_{m,i}`$, where $`s_{m,i}`$ is the number of $`s\in S_m`$ whose closed cube $`\frac1m(s+[0,1]^d)`$ in $`\mathbb T^d`$ meets the closure of $`O_i`$. For large $`m`$ no cube of side $`1/m`$ meets two of these disjoint compact closures, so $`\sum_is_{m,i}\le|S_m|\le Cm^{d-1}`$. Therefore the left side of (3) is at most $`2C`$. Since $`\varepsilon'`$ was arbitrary, (2) holds.

**Conclusion.** Apply Proposition 3 to each $`F_j`$ and use (2):

```math
2C\ \ge\ \sum_jP(F_j)\ \ge\ \log(2d+1)\sum_j|F_j|\ \ge\ (1-\varepsilon)\log(2d+1).
```

Let $`\varepsilon\to0`$. $`\blacksquare`$

## Remarks

- Alon's torus $`G(m,d)`$ is built from cycles of length $`2m`$. Theorem 1 applies along even cycle lengths, so it answers the question as he stated it.
- Proposition 2 holds for all $`m`$ and $`d`$. It shows that the set constructed in Alon's Lemma 2 has the smallest possible vertex boundary up to a constant factor. It does not by itself bound $`S_1(m,d)`$ for fixed $`m`$, because one vertex of a spine can lie next to many different lifted components.
- The lower and upper constants differ. The proof gives $`\frac12\log(2d+1)`$, and no attempt was made to find the best constant.

## References

- N. Alon, *Economical elimination of cycles in the torus*, Combinatorics, Probability and Computing 18 (2009), 619–627, https://doi.org/10.1017/S0963548309009997 . https://web.math.princeton.edu/~nalon/PDFS/torusone1.pdf
- B. Bollobás, G. Kindler, I. Leader, R. O'Donnell, *Eliminating cycles in the discrete torus*, Algorithmica 50 (2008), 446–454. https://www.cs.cmu.edu/~odonnell/papers/eliminating-cycles.pdf
- N. Alon, B. Klartag, *Economical toric spines via Cheeger's inequality*, J. Topol. Anal. 1 (2009), 101–111. https://arxiv.org/abs/0809.3169
- G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*, Combinatorica 32 (2012), 721–733. https://arxiv.org/abs/1101.3507
- B. Barber, J. Erde, *Isoperimetry in integer lattices*, Discrete Analysis 2018:7. https://arxiv.org/abs/1707.04411 (Ruzsa's sumset method for vertex isoperimetry on Cayley graphs of $`\mathbb Z^d`$, for sets with no condition on translates)
- L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity Problems*, Oxford University Press, 2000 (compactness, lower semicontinuity, coarea formula, De Giorgi's theorem).
