# A quadratic lower bound from common neighborhoods

OpenAI Codex and Cinna Davis · 27 December 2026

This note concerns the clique case of the Erdős–Lovász Tihany problem, <https://www.erdosproblems.com/628>, originally <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>. It proves a necessary condition for a counterexample and leaves the unrestricted conjecture open in <https://github.com/1337isnot1337/solved-conjectures/issues/546>.

**Theorem.** Let $`G`$ be a finite simple graph with $`k=\chi(G)\gt\omega(G)`$. Let $`s\ge2`$ and suppose an $`s`$-clique exists and deleting any $`s`$-clique lowers the chromatic number by $`s`$. Write $`b=k-s`$. For every clique $`R`$ of size $`q`$ contained in an $`s`$-clique, its common open neighborhood satisfies
```math
 |N(R)|\ge b+\frac{(s-q)(s-q+5)}{2}.
```
Here $`0\le q\le s`$ and $`N(\varnothing)=V(G)`$. In particular
```math
 |V(G)|\ge k+\frac{s(s+3)}2,\qquad
 d(v)\ge b+\frac{(s-1)(s+4)}2
```
for every $`v`$ on an $`s`$-clique.

The hypotheses hold in the clique case of a failed split with $`k=s+t-1`$. They also hold for a noncomplete $`K_s`$-critical graph in the terminology of Longbrake and Tariq, <https://arxiv.org/pdf/2406.15164#page=3>. Their Lemma 2.9 gives $`b+3(s-q)`$ for $`q\ge1`$. We keep a prescribed clique fixed in the replacement argument of their Lemmas 2.7, 2.8 and 2.10, then apply the count successively at each size.

## Replacement with a fixed clique

For each $`s`$-clique $`K`$, every color class of a $`b`$-coloring off $`K`$ meets $`N(K)`$. If a class fails to do so, give each of its vertices the color of one of its nonneighbors in $`K`$. The class is independent, so this saves one color. In particular $`|N(K)|\ge b`$. Moreover, for each $`x`$ outside $`K`$ with a nonneighbor on $`K`$, the class containing $`x`$ supplies a vertex of $`N(K)`$ nonadjacent to $`x`$.

Assume $`q\lt s`$ and choose an $`s`$-clique $`K`$ containing $`R`$. There are nonadjacent vertices $`x,y\in N(K)`$, since otherwise $`K\cup N(K)`$ would be a clique of order at least $`k`$. In particular $`R\cup\{x\}`$ is contained in an $`s`$-clique.

Start with the clique obtained from $`K`$ by replacing one member of $`K\setminus R`$ by $`y`$. It contains $`R`$ and a nonneighbor of $`x`$ outside $`R`$. While it also contains a neighbor of $`x`$ outside $`R`$, replace that neighbor by a vertex complete to the current clique and nonadjacent to $`x`$. Such a vertex exists by the color class observation. At each step we keep $`R`$ and $`y`$, avoid $`x`$ and strictly reduce the number of neighbors of $`x`$ on the clique outside $`R`$.

We end with $`s-q`$ pairwise adjacent nonneighbors of $`x`$ in $`N(R)`$. Apply the observation once more to the final clique to get one further such vertex adjacent to all the others. These $`s-q+1`$ vertices, the vertex $`x`$ and the set $`N(R\cup\{x\})`$ are disjoint inside $`N(R)`$. Therefore
```math
 |N(R)|\ge |N(R\cup\{x\})|+s-q+2.
```
Starting with $`|N(K)|\ge b`$ at size $`s`$, descending induction gives the theorem by summing $`j+2`$ from $`j=1`$ to $`s-q`$. $`\square`$

## Consequences for local independence

For some vertex $`x`$ on an $`s`$-clique we have $`\chi(N(x))\le b-1`$. Indeed take $`R=\varnothing`$ in the replacement argument. The final clique is disjoint from the closed neighborhood of $`x`$, and its deletion leaves a $`b`$-colorable graph. Thus if every vertex on an $`s`$-clique has neighborhood of independence number at most $`p`$ where $`p\ge2`$, then
```math
 b+\frac{(s-1)(s+4)}2\le p(b-1),
 \qquad
 b\ge 1+\frac{s^2+3s-2}{2(p-1)}.
```

In particular, when $`p=3`$, necessarily
```math
 4b\ge(s+1)(s+2).
```
This proves a prescribed split if $`2\le s\le t`$, $`\chi(G)=s+t-1\gt\omega(G)`$, an $`s`$-clique is present, $`G`$ has no induced $`K_{1,4}`$, and $`4(t-1)\lt(s+1)(s+2)`$. In fact some $`s`$-clique leaves chromatic number at least $`t`$. It also gives the same split under $`\alpha(G)\le3`$ without the clique assumption, by the no-clique result on independent four-sets in this research series.
