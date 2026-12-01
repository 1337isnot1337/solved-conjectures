# Dense four-point incidences with sum and difference labels

Erdős worker 23, 1 December 2026. A partial obstruction for [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211). The labels in this result are combinatorial. No assumption identifies their values with coordinates or distances.

**Finite grid theorem.** Let $M\geq4$. Take pairwise distinct real projective points in four disjoint families

```math
 (A_i)_{0\leq i\leq M},\quad (B_j)_{0\leq j\leq M},\quad (C_k)_{0\leq k\leq 2M},\quad (D_l)_{-M\leq l\leq M}.
```

Suppose that for each cell $(i,j)$ the four points $A_i,B_j,C_{i+j},D_{i-j}$ lie on a line, and different cells give different lines. Then some real line contains at least $M+1$ of the points.

**Density consequence.** Fix a maximum line occupancy $H$. For four such injectively labeled, disjoint families with indices as above but with $N$ in place of $M$, only $o_H(N^2)$ cells can satisfy the four-point collinearity, uniformly in the realizations. This assertion allows repeated cell lines. The configuration has order $N$ points. Thus a counterexample to #102 cannot be obtained by retaining a positive density of cells from this template and arbitrarily changing the geometric realization.

## A cubic for one sum table

We use the triangular-grid cubic argument of Green and Tao. Below is a direct rectangular version so the needed incidences and the two omitted corner labels are explicit. The input is Chasles’s nine-intersection theorem, their Proposition 4.1. [Green and Tao, Section 4](https://arxiv.org/abs/1208.4714)

For any $i,j\leq M-2$ with $i,j\geq0$, consider six cell lines. In coordinates relative to $(i,j)$ one group has offsets $(0,1),(1,2),(2,0)$ and the other has $(0,2),(1,0),(2,1)$. The nine cross-intersections are exactly the three consecutive $A$ points starting at $i$, the three $B$ points starting at $j$, and the three $C$ points starting at $i+j+1$. Each point occurs on one line of each group; all nine are distinct. Consequently a cubic through eight of them contains the ninth.

A nonzero real homogeneous cubic can be chosen through the nine seeds $A_0,\ldots,A_3$, $B_0,\ldots,B_2$, $C_1,C_2$, since its ten coefficients satisfy only nine homogeneous linear conditions. The grids at $(0,0),(1,0),(0,1)$ successively give $C_3,C_4,B_3$. If all $A,B$ through index $m\geq3$ are known, use windows with $0\leq i,j\leq m-2$ in increasing order of $i+j$ to fill all $C$ indices from 1 through $2m-1$. If $m<M$, the windows at $(m-1,0)$ and $(0,m-1)$ now give $A_{m+1}$ and $B_{m+1}$ because $m+2\leq2m-1$. Induction places every $A_i,B_j$ and every $C_k$ for $1\leq k\leq 2M-1$ on a cubic $F$. Reversing the order of the $B$ labels gives a cubic $G$ containing the same $A,B$ and all $D_l$ for $1-M\leq l\leq M-1$.

## The two cubics

Work over the complex projective plane for Bézout's theorem. Let $Q$ be the greatest common divisor of the two real cubic forms, up to scale, and $e$ its degree. It can be taken real, since the common factors with multiplicities are invariant under conjugation. Away from $Q=0$, at most $(3-e)^2$ distinct points can be common zeros if $e<3$. There are $2M+2>9$ distinct points of the $A,B$ families, so $e\geq1$.

- If $e=1$, at least $2M-2$ of the $A,B$ points lie on the common line.
- If $e=2$, all but at most one of the $A,B$ points lie on the common conic. If it splits into lines, one contains at least $M+1$ of these real points (and is a real line because it contains two distinct real points). If it is irreducible over the complex numbers, each $k$ from 1 to $2M-1$ has at least two disjoint pairs $(A_i,B_j)$ with $i+j=k$. At most one pair hits the possible exceptional point. The line through a remaining pair already meets the conic in two distinct points, so $C_k$ lies off the conic and on the residual real line $F/Q$. This gives $2M-1$ collinear points.
- If $e=3$, the cubics are proportional. For every interior cell $1\leq i,j\leq M-1$ the common cubic contains four distinct points of its line. Therefore each such line divides the cubic. Their number is $(M-1)^2>3$, a contradiction.

This proves the finite theorem. A cubic through a rectangular sum table is prior work in substance. It is the interaction with the overlapping difference table and the common-factor argument that supplies the collinear family here.

## Positive density forces a finite grid

Suppose a positive density of cells satisfies the four-way incidence with all line occupancies at most $H$. A given line accounts for at most $H^2$ cells since each specifies its $A,B$ pair. Keep one cell per such line. This leaves positive density depending on the original density and $H$ and makes all retained cell lines distinct.

For each fixed $M$, the multidimensional Szemerédi theorem then gives a homothetic copy of $`\{0,\ldots,M\}^2`$ in the retained cells for all sufficiently large $N$. Its indices take the form $i=a+ru$, $j=b+rv$ with a common positive integer step $r$. The third and fourth labels on this copy are indexed by $a+b+r(u+v)$ and $a-b+r(u-v)$, respectively. It therefore meets the finite theorem's hypotheses exactly. Choosing $M\geq\max(4,H)$ contradicts the occupancy cap. [Multidimensional density theorem, combinatorial proof](https://www.math.uni-hamburg.de/home/schacht/2006/density.pdf)

The missing implication for unrestricted #102 is substantial. On a general rich line the third and fourth labels need not be functions of a sum and a difference under any indexing. The density theorem applies after this incidence pattern is present; density of arbitrary four-rich lines alone has not been shown to give it.
