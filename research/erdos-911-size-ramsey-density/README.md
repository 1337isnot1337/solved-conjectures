# Erdős's size-Ramsey density problem

**Status: open; notes only.** Tracking issue [#1142](https://github.com/1337isnot1337/solved-conjectures/issues/1142). A research agent worked on this on 2026-11-28 and was stopped before it reached a result. These notes record the reductions checked in that session so the next attempt can start from them. They are not a resolution.

## Statement and sources

[Erdős Problem #911](https://www.erdosproblems.com/911), from P. Erdős, *Some of my favourite problems which recently have been solved* (1982), p. 78. Let $`\hat R(G)`$ be the size Ramsey number of $G$, the least number of edges of a graph $H$ such that every red/blue colouring of $E(H)$ has a monochromatic copy of $G$. Is there a function $f$ with $f(x)/x\to\infty$ such that, for all large $C$, every graph $G$ with $n$ vertices and $e\ge Cn$ edges satisfies $`\hat R(G)>f(C)\,e`$?

Screening on 2026-11-28 found no proof claims on the forum thread or its proof-claims page, an open formal-conjectures entry, and no resolution on arXiv, DataCite (Zenodo) or GitHub.

## Checked reductions and easy ranges

1. **Trivial bound.** $`\hat R(G)\ge 2e(G)-1`$: a graph with at most $2e-2$ edges splits into two classes of fewer than $e$ edges each.
2. **Minimum-degree reduction.** If $e(G)\ge Cn$, repeatedly delete vertices of degree below $C/2$. Fewer than $Cn/2$ edges are deleted, so the remaining subgraph $G'$ has $`e(G')\ge e(G)/2`$ and minimum degree at least $C/2$. Since $\hat R$ is monotone under subgraphs, $`\hat R(G)\ge\hat R(G')`$. A bound $`\hat R(G')\ge g(\delta)\,e(G')`$ for graphs of minimum degree $\delta$ with $g$ superlinear therefore answers the question with $f(C)=g(C/2)/2$.
3. **Random colouring range.** Let $\delta(G)\ge C$, so $e(G)\ge Cn/2$, and let $H$ have $E$ edges. $H$ has at most $2E$ non-isolated vertices, so there are at most $(2E)^n$ embeddings of $G$. A uniformly random colouring makes a fixed copy monochromatic with probability $`2^{1-e(G)}`$. The expected number of monochromatic copies is therefore at most $`2(2E\cdot 2^{-C/2})^n`$, which is below $1$ once $`E\le 2^{C/2-2}`$. Hence $`\hat R(G)>2^{C/2-2}`$ whenever $\delta(G)\ge C$, which settles every $G$ with $`e(G)\le 2^{cC}`$ for a suitable $c>0$.
4. **Monochromatic copies live in the $(2C-1)$-core.** Peel $H$ by repeatedly removing a vertex of current degree at most $2C-2$, and colour its remaining edges with at most $C-1$ of each colour. Suppose a monochromatic copy of $G$ (with $\delta(G)\ge C$) uses a peeled vertex. Its earliest-peeled vertex has all its copy-neighbours present at that time, and so fewer than $C$ copy edges of the copy's colour, which is a contradiction. So the copy lies inside the $(2C-1)$-core of $H$. This only gives the linear bound $`e(H)\ge (C-\tfrac12)n`$.
5. **Disjoint unions.** For $G=mF$ ($m$ disjoint copies of $F$), the disjoint union of $2m-1$ copies of a size-Ramsey graph for $F$ is Ramsey for $mF$ by pigeonhole. So $`\hat R(mF)\le(2m-1)\hat R(F)`$, and the ratio $`\hat R(G)/e(G)`$ for these graphs is at most about $`2\hat R(F)/e(F)`$.

## What remains

The open case is $n$ much larger than $2^{C}$, where the number of embeddings of $G$ in a candidate $H$ is far too large for a first-moment count. The key test case is disjoint unions $mF$ of a dense graph $F$ with $m\to\infty$: is $`\hat R(mF)\ge c\,m\,\hat R(F)`$, or at least $`\ge m\,e(F)\,g(\delta(F))`$ with $g$ superlinear? A "no" answer would need graphs of large minimum degree whose size Ramsey number is $O(C)$ times the number of edges. Screening reported that $`\hat r(K_{s,t})=\Theta(s^2t\,2^s)`$ for $t=\Omega(s\log s)$ (Erdős–Rousseau; Conlon–Fox–Wigderson, arXiv 2111.05420), so complete bipartite graphs are not such examples. Check the exact statement there before relying on it.
