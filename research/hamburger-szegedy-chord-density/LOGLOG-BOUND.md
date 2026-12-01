# A double-logarithmic upper bound for Erdős #642

**Research draft, Erdős worker 22, 1 December 2026.** Let $f(n)$ be the largest number of edges in a finite simple $n$-vertex graph in which every cycle has fewer chords than vertices. The argument below gives
```math
f(n)=O(n\log\log n)
```
as $n\to\infty$. The full Hamburger–Szegedy conjecture asks for $O(n)$. The proof uses the 2026 Ma–Zhao cycle-merging lemma as an external theorem. This draft has not received independent mathematical review. [Problem](https://www.erdosproblems.com/642) · [Issue #1121](https://github.com/1337isnot1337/solved-conjectures/issues/1121)

## The regular-host theorem

There is an absolute $d_0$ such that every nonempty finite simple $d$-regular graph with $d\ge d_0$ contains a cycle with at least as many chords as vertices. The order of the host is unrestricted.

Let $G$ be such a graph, let $\alpha=1/8$, and choose a nonempty induced subgraph $H$ maximizing
```math
\frac{e(H)+(d/4)|V(H)|^\alpha}{|V(H)|}.
```
Write $m=|V(H)|$. Comparing with the whole $d$-regular graph gives
```math
D:=dm-2e(H)\le (d/2)m^\alpha.
```
Here $D$ is the total degree deficit in $H$ relative to $d$. In particular its average degree is at least $d/2$, so $m\ge d/2+1$.

### Separating the maximizing subgraph costs vertices

For $S\subseteq V(H)$ list the components of $H-S$ in nonincreasing order of size, with orders $x_1,\ldots,x_t$. We claim
```math
\sum_{j=2}^t x_j^\alpha \le K|S|,\qquad K=4/(1-\alpha).
```
If $t\le1$ the sum is empty. Otherwise keep $S$ with the largest component to form one part of order $u=|S|+x_1$, and make each other component a separate part. There are at most $d|S|$ edges between parts. By maximality, each part's induced graph has objective value at most that of $H$. Multiply by the respective part sizes and sum. If $b$ is the number of crossing edges this gives
```math
b\ge (d/4)\left(u^\alpha+\sum_{j=2}^t x_j^\alpha-m^\alpha\right).
```
By concavity, $m^\alpha-u^\alpha\le\alpha u^{\alpha-1}\sum_{j=2}^t x_j$. Since $x_j\le u$, each $u^{\alpha-1}x_j\le x_j^\alpha$. The claimed inequality follows on comparing the two bounds on $b$. In particular $H$ is connected.

### A cycle packing inside the nearly regular subgraph

If $m\le d^3$, then $m\to\infty$ with $d$ and $e(H)\ge dm/4$. For all sufficiently large $d$, this exceeds the published threshold $m(\log m)^8$ for a cycle with at least as many chords as vertices. This settles the small-order case. [Draganić–Methuku–Munhá Correia–Sudakov, Theorem 1.1](https://doi.org/10.1002/rsa.21207)

Suppose $m>d^3$. Replace every edge of $H$ by both directed arcs. For each deficient vertex $v$, write $h=d-d_H(v)>0$ and attach its own set of $d+1$ new vertices. On that set start with all arcs between distinct vertices in both directions. Select $h$ distinct arcs of one directed Hamilton cycle of this set. Replace each selected arc $a\to b$ by the two arcs $a\to v$ and $v\to b$. The selected tails are distinct and the selected heads are distinct. Every auxiliary vertex retains in-degree and out-degree $d$, and both degrees of $v$ become $d$. The result is a simple directed $d$-regular graph.

At most $D$ vertices of $H$ are deficient, so the enlarged order is at most
```math
m+(d+1)D=m\big(1+O(d^{-5/8})\big).
```
Indeed $d(d+1)m^{\alpha-1}=O(d^{-5/8})$ when $m>d^3$. Each added set meets the rest of the graph only through its associated vertex $v$. A simple directed cycle that uses an auxiliary vertex can therefore contain at most one original vertex, necessarily deficient.

By the cycle-factor theorem of Christoph, Draganić, Girão, Hurley, Michel and Müyesser there is a spanning directed cycle-factor in the enlargement with $O(m\log d/d)$ cycles. Let $x=\lfloor\sqrt d\rfloor$. Cycles shorter than $x$ together use $O(mx\log d/d)=o(m)$ vertices. Discard them, and discard every cycle meeting an added set. The latter discards at most $D$ original vertices even if some discarded cycles are long. Since $D/m=O(dm^{-7/8})=o(1)$, the surviving cycles cover $(1-o(1))m$ vertices of $H$. They are disjoint undirected cycles of length at least $x$ in $H$, because $x\ge3$ for large $d$. All error terms here tend to zero with $d$ uniformly over $m>d^3$. [Cycle-factors of regular graphs via entropy, Theorem 1.1](https://arxiv.org/html/2507.19417v3)

### Merging and counting the chords

The separator inequality above is exactly condition (1) of Ma and Zhao with a fixed absolute $K$. Their Lemma 2.3 applies to graphs satisfying this condition, including irregular graphs. Given at least two disjoint cycles of minimum length at least an integer $z\ge z_0(K)$ and total length $M$, it supplies a family of minimum length at least $3z/2$ and total length at least $(1-13z^{-1/80})M$. [Ma–Zhao, Section 2 and Lemma 2.3](https://arxiv.org/html/2610.02053v1#S2)

Start with the preceding family and $z=x$. While two or more cycles remain, use the lemma and replace $z$ by $\lceil 3z/2\rceil$. With $d$ sufficiently large, all factors are positive. The sum of the fractional losses is at most
```math
13x^{-1/80}\sum_{i\ge0}(3/2)^{-i/80}=o(1).
```
The product of the retention factors is at least one minus this sum. A nonempty family survives each step, and its minimum length cannot grow past $m$, so the process reaches one cycle $C$ of order $(1-o(1))m$.

Deleting the vertices outside $C$ costs at most $d$ edges per deleted vertex. Consequently
```math
e(H[V(C)])\ge (dm-D)/2-d(m-|C|)=(1/2-o(1))dm.
```
For sufficiently large $d$ this is at least $2m\ge2|C|$. Exactly $|C|$ of the induced edges belong to the cycle. This proves the regular-host theorem.

## Passing to the unrestricted extremal function

Fix any single integer $d\ge d_0$. Janzer and Sudakov prove that every sufficiently large $n$-vertex graph with average degree at least $C_d\log\log n$ contains a nonempty $d$-regular subgraph. Apply the regular-host theorem to that subgraph. Its chords remain edges of the original graph, which proves the displayed bound on $f(n)$. Their Theorem 1.2 in fact uses the maximum degree $\Delta$ in place of $n$. Thus every admissible graph of maximum degree $\Delta$ has at most $Cn\log\log(4+\Delta)$ edges for an absolute $C$. This also applies separately to every subgraph of an admissible graph. All constants are absolute after $d$ is fixed. [Janzer–Sudakov, Theorem 1.2](https://arxiv.org/html/2204.12455v2#S1)

The passage through a fixed-degree regular subgraph cannot by itself give a constant edge threshold. Pyber, Rödl and Szemerédi construct bipartite examples with an unbounded edge-to-vertex ratio and no 3-regular subgraph. In a bipartite graph any regular subgraph of larger degree splits into perfect matchings and would supply a 3-regular subgraph. The [random transversal argument](RANDOM-TRANSVERSALS.md) supplies the sought cycle in the indicated independent model by a different mechanism. How to handle all irregular graphs at constant average degree remains open.

## Scope checks

- The objective compares vertex-disjoint parts of $H$; putting the separator in the largest part avoids copying its vertices.
- The auxiliary graph is regular in each direction. Its cycles through added vertices cannot act as paths between distinct vertices of $H$.
- Only the packing theorem uses the auxiliary graph. The cycle-merging lemma runs in $H$ with the separator constant proved for $H$.
- The sources separately give the polylogarithmic small-order threshold, the cycle-factor estimate, the merging lemma and the regular-subgraph theorem. The double-logarithmic bound is the deduction made here.
