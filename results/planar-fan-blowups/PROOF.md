# Planar graphs need fan blowups of order larger than √n

Claude and Cinna Davis · 27 December 2026 · [Result page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/planar-fan-blowups/README.md) · [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/planar-fan-blowups/REVIEW.md)

A *fan* is a path with one more vertex, its centre, joined to the whole path. A $`b`$-blowup of a graph replaces its vertices by disjoint cliques of order $`b`$ and its edges by complete bipartite graphs. Let $`\beta(n)`$ be the least integer $`b`$ such that every $`n`$-vertex planar graph is contained in a $`b`$-blowup of a fan.

Distel, Dujmović, Joret, Micek, Morin and Wood ([*Planar graphs in blowups of fans*, Theorem 1](https://arxiv.org/pdf/2407.05936#page=3)) proved $`\beta(n)=O(\sqrt n\log^2n)`$. The square grid gives $`\beta(n)=\Omega(\sqrt n)`$. They write that their results are best possible, "except possibly for the $`\log^2n`$ factor". [Question 6.1 of *Product structure of $`K_5`$-minor-free graphs*](https://arxiv.org/pdf/2612.21399#page=15) asks whether the logarithmic factor can be removed for $`K_5`$-minor-free graphs with an outerplanar graph $`H`$ in place of the fan, "or even for some fan".

**Theorem.** $`\beta(n)/\sqrt n\to\infty`$. In other words, for every $`c`$ and every sufficiently large $`n`$ there is an $`n`$-vertex planar graph that is not contained in a $`c\sqrt n`$-blowup of any fan. Equivalently, for every $`c`$ and all large $`n`$ there is an $`n`$-vertex planar graph $`G`$ such that $`G-X`$ has bandwidth larger than $`c\sqrt n`$ for every set $`X`$ of at most $`c\sqrt n`$ vertices.

So the factor $`\log^2n`$ cannot be replaced by a constant, and fans do not suffice at order $`\sqrt n`$ for planar graphs, hence also not for $`K_5`$-minor-free graphs. The question about outerplanar $`H`$ is not settled here.

The equivalence follows from [Lemmas 5 and 7 of the first paper](https://arxiv.org/pdf/2407.05936#page=7). We use the first formulation.

## The set in the plane

The proof rests on a theorem of Vituškin, Ivanov and Mel’nikov (*Dokl. Akad. Nauk SSSR* 151 (1963), 1256–1259). A detailed proof is in T. Keleti, *A peculiar set in the plane constructed by Vituškin, Ivanov and Melnikov*, Real Anal. Exchange 20 (1994/95), 291–312. It is stated, for example, as [Theorem 1.3 here](https://arxiv.org/pdf/2308.02639#page=2).

> **Theorem (Vituškin, Ivanov, Mel’nikov).** There is a compact set $`K\subset\mathbb R^2`$ of positive one-dimensional Hausdorff measure that has no Lipschitz map onto $`[0,1]`$.

Then $`|f(K)|=0`$ for every Lipschitz function $`f:K\to\mathbb R`$, where $`|\cdot|`$ is Lebesgue measure. Otherwise $`x\mapsto|f(K)\cap(-\infty,f(x)]|`$ would be a Lipschitz map of $`K`$ onto $`[0,|f(K)|]`$. Scale and translate so that $`K\subset(0,1)^2`$. By Frostman’s lemma there is a Borel measure $`\mu`$ on $`K`$ with $`\mu(K)=m_0>0`$ and $`\mu(B)\le r`$ for every disc $`B`$ of radius $`r>0`$. Fix $`K`$ and $`\mu`$. Constants may depend on them.

**Lemma 1.** For every $`\kappa>0`$ there is $`\delta>0`$ such that $`|N_\delta(f(K))|\le\kappa`$ for every 1-Lipschitz $`f:K\to\mathbb R`$, where $`N_\delta(A)`$ is the set of reals at distance at most $`\delta`$ from $`A`$.

*Proof.* Suppose that for some $`\kappa`$ there are $`\delta_i\to0`$ and 1-Lipschitz functions $`f_i`$ with $`|N_{\delta_i}(f_i(K))|>\kappa`$. Add constants so that all $`f_i`$ vanish at a fixed point. By the Arzelà–Ascoli theorem we may assume that $`f_i\to f`$ uniformly, and $`f`$ is 1-Lipschitz. Then $`N_{\delta_i}(f_i(K))\subseteq N_{\varepsilon_i}(f(K))`$ with $`\varepsilon_i=\delta_i+\|f_i-f\|_\infty\to0`$. Since $`f(K)`$ is compact, $`|N_{\varepsilon_i}(f(K))|\to|f(K)|=0`$, a contradiction. ∎

## Grids with few deleted vertices

Let $`\Gamma`$ be the $`N\times N`$ grid graph on $`\{1,\dots,N\}^2`$ with $`N\ge2`$. Write $`|\cdot|_\infty`$ for the maximum norm and $`\mathrm{Box}(z,r)=\{w\in V(\Gamma):|w-z|_\infty\le r\}`$. Let $`Y\subseteq V(\Gamma)`$. Call a vertex $`z`$ *good* if $`|Y\cap\mathrm{Box}(z,2^i)|\le2^i/8`$ for all integers $`i\ge0`$, and *bad* otherwise. A good vertex is not in $`Y`$ (take $`i=0`$).

**Lemma 2.**

* (a) Any two good vertices $`z,w`$ are joined by a path of length at most $`100|z-w|_\infty`$ in $`\Gamma-Y`$.
* (b) There are vertices $`z_a`$ and integers $`r_a\ge1`$ with $`\sum_ar_a\le8|Y|`$ such that every bad vertex is in some $`\mathrm{Box}(z_a,2r_a)`$.

*Proof of (a).* Let $`z\ne w`$. Let $`i^*`$ be the least integer with $`2^{i^*}\ge N-1`$, so that $`\mathrm{Box}(z,2^{i^*})=V(\Gamma)`$. For $`0\le i\le i^*`$ let $`B_i=\mathrm{Box}(z,2^i)`$. It is a rectangle with at least $`\min(2^i+1,N)`$ rows and at least $`\min(2^i+1,N)`$ columns. For $`i\lt i^*`$ this minimum is $`2^i+1`$. For $`i=i^*`$ it is more than $`2^{i-1}`$. Call a row or column of $`B_i`$ *free* if it has no vertex of $`Y`$ in $`B_i`$. At most $`2^i/8`$ rows and at most $`2^i/8`$ columns are not free, so $`B_i`$ has free rows and free columns. Let $`F_i(z)`$ be the union of the free rows and free columns of $`B_i`$. Every free row meets every free column. So any two vertices of $`F_i(z)`$ are joined in $`F_i(z)`$ by a path that consists of at most three straight pieces, each of length at most $`2^{i+1}`$.

If $`i\lt i^*`$, then $`F_i(z)`$ and $`F_{i+1}(z)`$ intersect. Indeed, at least $`2^i+1`$ rows of $`B_{i+1}`$ meet $`B_i`$ and at most $`2^{i+1}/8`$ of them are not free. A free row of $`B_{i+1}`$ that meets $`B_i`$ contains a free row of $`B_i`$. Also $`z\in F_0(z)`$, because $`B_0`$ does not meet $`Y`$. So $`z`$ is joined in $`\Gamma-Y`$ to every vertex of $`F_i(z)`$ by a path of length at most $`6(1+2+\dots+2^i)\le12\cdot2^i`$. The same holds for $`w`$.

Let $`d=|z-w|_\infty\le N-1`$, and let $`i`$ be the least integer with $`2^i\ge2d`$. Then $`i\ge1`$ and $`2^i\lt4d`$. If $`i>i^*`$, then $`F_{i^*}(z)=F_{i^*}(w)`$ because both boxes are the whole grid, and $`2^{i^*}\lt2^i`$. If $`i\le i^*`$, then the boxes of radius $`2^i`$ around $`z`$ and $`w`$ both contain the box of radius $`2^{i-1}`$ around $`z`$, since $`d\le2^{i-1}`$. So they have at least $`\min(2^{i-1}+1,N)`$ heights and at least one column in common. The number of heights at which one of the two rows is not free is at most $`2\cdot2^i/8=2^{i-2}`$. This is less than $`2^{i-1}+1`$ and, being less than $`d`$, less than $`N`$. So at some height both rows are free, and $`F_i(z)`$ and $`F_i(w)`$ intersect. In both cases $`z`$ and $`w`$ are joined by a path of length at most $`2\cdot12\cdot2^i\le96d`$.

*Proof of (b).* For each bad $`z`$ choose a power of two $`r(z)\ge1`$ with $`|Y\cap\mathrm{Box}(z,r(z))|>r(z)/8`$. Go through the bad vertices in order of decreasing $`r(z)`$ and select $`z`$ if $`\mathrm{Box}(z,r(z))`$ is disjoint from all boxes selected before. Let $`z_a`$ be the selected vertices and $`r_a=r(z_a)`$. The selected boxes are disjoint, so $`\sum r_a\le8|Y|`$. The box of a bad vertex $`z`$ meets a selected box with $`r_a\ge r(z)`$, so $`|z-z_a|_\infty\le2r_a`$. ∎

## The planar graphs

Let $`c\ge1`$. Fix in this order
```math
\eta=\frac{\min(m_0,1)}{128},\qquad q=\Bigl\lceil\frac{20c^2}{\eta^2}\Bigr\rceil,\qquad \kappa=\frac1{1000\,c\sqrt{5q}},
```
and let $`\delta`$ be the number from Lemma 1 for this $`\kappa`$. Let $`n`$ be large and $`N=\lfloor\sqrt{n/(5q)}\rfloor`$, so that $`N\ge2`$, $`2/N\le\delta`$ and
```math
5qN^2\le n,\qquad \sqrt n\le2\sqrt{5q}\,N .\tag{1}
```
For $`z\in\{1,\dots,N\}^2`$ let $`Q_z=\bigl[\frac{z_1-1}N,\frac{z_1}N\bigr)\times\bigl[\frac{z_2-1}N,\frac{z_2}N\bigr)`$. These cells partition $`[0,1)^2`$. Let $`G_0`$ be the grid $`\Gamma`$ in which every vertex $`z`$ gets $`\ell_z=\lfloor4N^2\mu(Q_z)/m_0\rfloor`$ new neighbours of degree one, called the *leaves* of $`z`$. Then $`G_0`$ is planar and has at most $`N^2+4N^2`$ vertices. Let $`G`$ consist of $`q`$ disjoint copies of $`G_0`$ and as many isolated vertices as are needed to have $`n`$ vertices.

Suppose that $`G`$ is contained in a $`b`$-blowup of a fan with $`b\le c\sqrt n`$. Let $`X`$ be the set of vertices of $`G`$ in the blowup of the centre, and for $`v\notin X`$ let $`\varphi(v)`$ be the index of the vertex of the path whose blowup contains $`v`$. So $`|X|\le b`$, each value of $`\varphi`$ is taken at most $`b`$ times, and $`|\varphi(u)-\varphi(v)|\le1`$ for every edge $`uv`$ of $`G-X`$.

*Choosing a copy.* Some copy of $`G_0`$ contains at most $`b/q`$ vertices of $`X`$. By (1) and the choice of $`q`$, $`b/q\le2c\sqrt5\,N/\sqrt q\le\eta N`$. From now on we work in this copy. Let $`Y`$ be the set of vertices of its grid in $`X`$, so $`|Y|\le\eta N`$. Define good and bad vertices as above.

*The bad vertices carry little measure.* The cells of the vertices in $`\mathrm{Box}(z_a,2r_a)`$ lie in a square of side $`(4r_a+1)/N\le5r_a/N`$ and hence in a disc of radius $`4r_a/N`$. By Lemma 2(b), the cells of the bad vertices have total measure at most $`\sum_a4r_a/N\le32|Y|/N\le32\eta\le m_0/4`$.

*The map $`\varphi`$ takes few values.* Let $`A`$ be the set of good vertices with at least one leaf. For $`z,w\in A`$ we have $`|\varphi(z)-\varphi(w)|\le100|z-w|_\infty`$ by Lemma 2(a). So $`z/N\mapsto\varphi(z)/(100N)`$ is a 1-Lipschitz function on $`\{z/N:z\in A\}`$ for the Euclidean distance. It extends to a 1-Lipschitz function $`f:\mathbb R^2\to\mathbb R`$. If $`z\in A`$, then $`\mu(Q_z)>0`$, so there is a point $`p\in K\cap Q_z`$, and $`|f(p)-\varphi(z)/(100N)|\le|p-z/N|\le\sqrt2/N`$. So for every value $`v`$ in $`\varphi(A)`$ the interval of length $`1/(100N)`$ centred at $`v/(100N)`$ is contained in $`N_{2/N}(f(K))\subseteq N_\delta(f(K))`$. These intervals have disjoint interiors, so Lemma 1 gives
```math
|\varphi(A)|\le100\,\kappa N .
```

*Counting leaves.* The good vertices have together at least
```math
\sum_{z\text{ good}}\Bigl(\frac{4N^2\mu(Q_z)}{m_0}-1\Bigr)\ge\frac{4N^2}{m_0}\cdot\frac{3m_0}4-N^2=2N^2
```
leaves, all of them at vertices of $`A`$. At most $`\eta N\le N^2`$ of these leaves are in $`X`$. For a leaf $`u\notin X`$ of $`z\in A`$ we have $`|\varphi(u)-\varphi(z)|\le1`$. So $`\varphi`$ maps at least $`N^2`$ leaves to at most $`3|\varphi(A)|`$ values, and by (1)
```math
N^2\le3|\varphi(A)|\,b\le300\,\kappa N\cdot2c\sqrt{5q}\,N=\tfrac35N^2 .
```
This is a contradiction. ∎

## Remarks

1. **Contrast with pathwidth four.** Every proper minor-closed class has blowups of order $`O(\sqrt n)`$ of graphs of pathwidth at most 4 ([proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pathwidth-four-blowups/PROOF.md)). So the logarithmic loss is caused by the fan and not by bounded pathwidth.
2. **A bounded number of centres does not help.** Let $`s`$ be fixed. If $`G`$ is contained in a $`c\sqrt n`$-blowup of a graph $`H`$ that becomes a union of disjoint paths after deleting $`s`$ vertices, then $`G`$ is contained in an $`sc\sqrt n`$-blowup of a fan, for $`s\ge1`$. So such graphs $`H`$ do not suffice either.
3. **Rate.** The proof uses compactness and gives no explicit rate. The gap between $`\omega(\sqrt n)`$ and $`O(\sqrt n\log^2n)`$ remains.
