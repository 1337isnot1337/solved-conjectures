# The sharp palette bounds

Let $`G`$ be a finite simple graph of maximum degree $`\Delta`$ and minimum degree $`\delta`$. A proper $`h`$-conflict-free coloring is a proper vertex coloring in which the open neighborhood of each $`v`$ has at least $`\min\{h,d(v)\}`$ singleton colors. A singleton is a color occurring exactly once in the given set. We prove [Chuet, Dai, Ouyang and Pirot, Conjectures 7 and 11](https://arxiv.org/pdf/2505.04543v2#page=3).

Use the absolute constants $`C,\gamma,\xi`$ of the [partial coloring lemma](PROOF.md). We may increase $`C`$ whenever necessary.

## Theorem 1. A positive fraction of singletons

For sufficiently large $`\Delta`$, there is a proper coloring with at most $`\Delta+1`$ colors giving at least $`\gamma d(v)`$ singletons in the open neighborhood of every vertex $`v`$ with $`d(v)\ge C\log\Delta`$.

**Proof.** Apply the lemma with $`F=G`$, $`Q=\Delta`$, no small sets, and the neighborhoods of the indicated vertices as tests. Each point occurs in at most $`\Delta`$ tests. Complete the partial coloring greedily, using one extra color if necessary. The lemma ensures the claimed singletons under any completion.

In particular if $`\delta\ge C\log\Delta`$ then for every integer $`1\le h\le\gamma\delta`$ this one coloring is proper $`h`$-conflict-free. This proves Conjecture 11 with $`\Delta+1`$ in place of $`\Delta+O(h)`$. Indeed take $`c_2=\gamma`$ and $`c_1`$ at least $`C`$, increasing it to make the range $`c_1\log\Delta\le h\le c_2\delta`$ empty for the finitely many smaller $`\Delta\ge2`$. Maximum degree at most one is immediate.

## Theorem 2. Arbitrary degrees

There are absolute $`b>0`$ and $`\Delta_0`$ such that, for $`\Delta\ge\Delta_0`$ and every integer $`1\le h\le b\Delta`$, there is a proper $`h`$-conflict-free coloring with at most $`h\Delta+1`$ colors.

In particular, the result holds for each fixed positive $`h`$ and all sufficiently large $`\Delta`$, as in Conjecture 7.

### The auxiliary graph

Set

```math
 Q=h\Delta,\qquad
 L=\left\lceil C\log Q+h/\gamma+2\right\rceil .
```

Choose $`b`$ sufficiently small and $`\Delta_0`$ sufficiently large that the lemma applies at $`Q`$ and

```math
 L\le\Delta/8,\qquad L+h\le\Delta/8,\qquad
 \Delta L^3\le\xi Q^2 .
```

This is possible uniformly in the stated range. Both $`L/\Delta`$ and $`h/\Delta`$ can be made arbitrarily small by the choices of $`b`$ and $`\Delta_0`$. Indeed take $`b\le1`$, so $`\log Q\le2\log\Delta`$. With constants depending only on $`C,\gamma`$,

```math
 \frac{\Delta L^3}{Q^2}
 =O\left(\frac{(\log\Delta)^3}{\Delta}+\frac{h}{\Delta}\right).
```

Let $`X`$ be the vertices of degree greater than $`\Delta/4`$, and $`Z=V(G)\setminus X`$. For each vertex $`v`$ write $`S_v=N_G(v)\cap X`$ and $`r_v=|S_v|`$.

Start a graph $`F`$ with $`G[X]`$. For every $`v\in Z`$ with $`r_v\le h+1`$, make $`S_v`$ a clique in $`F`$. Take as the small sets $`\mathcal B`$ the sets $`S_v`$ for $`v\in Z`$ with $`h+2\le r_v\lt L`$. The tests are **all** $`S_v`$ of size at least $`L`$, including those indexed by vertices in $`X`$.

Each vertex of $`X`$ lies in at most $`\Delta`$ tests and at most $`\Delta`$ small sets. More precisely, writing $`m_x`$ for its number of incident small sets, we have

```math
 d_F(x)+h m_x\le h\Delta=Q . \tag{4}
```

Each neighbor in $`X`$ costs one, and each neighbor in $`Z`$ costs at most $`h`$, either for clique edges or for its small set.

### Coloring the high-degree vertices

Apply the partial coloring lemma with $`M=\Delta`$. Complete the coloring on $`X`$ using a palette of $`Q+1`$ colors. In addition to properness on $`F`$, every small set must finish with at least $`h`$ singleton colors. This can be done in any vertex order.

To verify the cost, consider one small set. If it already has $`h`$ singleton colors, protect any $`h`$ of them by forbidding those colors on all later vertices of the set. Otherwise its initially colored vertices have distinct colors except for at most one pair. Demand fresh colors within this set until it has $`h`$ singletons, then protect $`h`$ as before. With $`j\lt h`$ singletons before a fresh choice, there are at most $`j+1\le h`$ used colors, since at most one nonsingleton color has appeared. A fresh choice adds one singleton. Even with one pair the final number would reach at least $`|S_v|-2\ge h`$ if all subsequent choices were fresh. Thus every incident small set forbids at most $`h`$ colors at each step. Inequality (4) proves availability.

Every test now has at least $`\gamma L\ge h`$ singletons by the lemma. The forced cliques, small sets and tests give the following conclusion.

* For each $`v\in Z`$, the colors on $`S_v`$ have at least $`\min\{h,r_v\}`$ singletons.
* For $`v\in X`$ the same holds when $`r_v\ge L`$.

### Providing witnesses for the exceptional neighborhoods

Let $`Y=\{v\in X:r_v\lt L\}`$. No requirement has been placed on the pattern within $`S_v`$ for $`v\in Y`$. Such a vertex has more than $`\Delta/4-L`$ neighbors in $`Z`$. Designate $`h`$ distinct neighbors in $`Z`$ for each $`v\in Y`$ so that each vertex of $`Z`$ is designated at most $`2h`$ times.

Indeed, perform $`h`$ rounds, deleting the chosen edges after each round. The remaining degree from $`Y`$ to $`Z`$ before every round is at least $`\Delta/8`$, whereas each vertex of $`Z`$ has degree at most $`\Delta/4`$. Counting edges gives $`|A|\le2|N_Z(A)|`$ for each $`A\subseteq Y`$ in that round. Hall's theorem with two copies of each vertex of $`Z`$ gives the required choices.

### Completing the coloring

Color $`Z`$ greedily in any order. For each $`v\notin Y`$ initially protect $`\min\{h,r_v\}`$ singleton colors in $`S_v`$. Its later neighbors must avoid the protected colors. When fewer than $`h`$ have been protected, protect the new neighbor's color as well. This is valid because in that case **all** previously colored neighbors have distinct, protected colors.

For $`v\in Y`$ let $`P_v`$ be the possibly repeated palette on $`S_v`$, taken as a set of size less than $`L`$. Initially protect nothing at $`v`$. All later neighbors must avoid its protected colors. While fewer than $`h`$ colors are protected, protect each new color outside $`P_v`$ as soon as it occurs. Every such color is fresh, since before reaching $`h`$ all earlier colors outside $`P_v`$ are protected. In addition, at a neighbor designated for $`v`$, forbid all of $`P_v`$. Consequently the protected count reaches $`h`$ by the last designated neighbor, even if no other neighbor has supplied a witness.

At a vertex $`z\in Z`$, properness and all protected colors together forbid at most $`(h+1)d_G(z)`$ colors. The additional restrictions for designations forbid at most $`2hL`$ more. Hence the number forbidden is at most

```math
 (h+1)\Delta/4+2hL
 \le (h+1)\Delta/4+h\Delta/4
 \le h\Delta .
```

This completes the coloring with $`h\Delta+1`$ colors. All protected colors remain singletons at their respective vertices. The final count is at least $`\min\{h,d_G(v)\}`$ at every vertex, as required.

## Dependence on the parameters

The constants and degree threshold from the partial coloring lemma are absolute and can be very large. No explicit useful threshold for small maximum degrees is asserted. In particular the proof with $`h=1`$ leaves the general bounded-degree part of the Caro–Petruševski–Škrekovski conjecture open.
