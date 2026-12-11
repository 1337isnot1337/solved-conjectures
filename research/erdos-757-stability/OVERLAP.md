# Counting overlapping neighborhoods in the transversal bound

Research draft for [Erdős 757](https://www.erdosproblems.com/757). This uses [Ouahchi's inequality](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/main/paper.tex), the [local deletion argument](PACKING.md) and its [two-sided extension](TWO-SIDED.md). The conclusion concerns all sizes. It leaves an obstruction from short cycles. No independent review or Lean verification of the new argument.

## The bound

Use the sparse linear $F_7$-free triples and notation of [the packing argument](PACKING.md#configuration). Count a nonisolated point $v$ in $g$ if either of the following holds.

- Its degree is one or two.
- Its degree is three. On two different edges through $v$ one can choose other points $x,y$ which are nonadjacent and have no common neighbor other than $v$. Neither $x$ nor $y$ is adjacent to either of the two remaining points on the third edge through $v$.

There is **no separation condition** between counted points. We claim

```math
60\tau + g/2048 \le 13n+15m+25c/4.
```

In particular every point of degree three lying on neither a Berge triangle nor a Berge quadrilateral is counted. For a progression hypergraph with $N$ original points and Sidon number $h=N-\tau$, this gives

```math
60h \ge 32N+28(N-n)+15(n-m)-25c/4+g/2048.
```

Since $n-m\ge 2c$, a sequence with $h/N\to8/15$ must have $g=o(N)$. In the special case with maximum degree three and no Berge triangles or quadrilaterals we get $h/N\ge 8/15+1/122880$ for $N>0$. More generally, a positive lower bound on $g/N$ gives a strict improvement.

## Proof by minimum number of edges

Write $C=25/4$, $\eta=1/2048$, $A=13-\eta$, $D=2+\eta$. Use

```math
s=13n+15m+Cc-60\tau-\eta g.
```

Take a counterexample of minimum edge count. It is connected by additivity. All graphs with fewer edges in the class have nonnegative slack. In a deletion every surviving counted vertex stays counted. Indeed it either loses an incident edge and has degree at most two, or can keep its former witnesses. Thus a deletion saves at least $A$ per vertex lost, including any newly isolated point. Use actual slack on each remaining component.

As before light means slack below 20. Any point of a light connected graph under consideration belongs to a minimum transversal. Otherwise if its degree is $d$, deletion saves at least $A+15d-C(2d-1)>20$ without lowering $\tau$. The single-edge test still works. A light component touched by only one removed edge makes that edge redundant in the original graph, costing at least $15-2C=2.5$ in slack. Here and below decimals are exact rationals.

Delete a vertex of degree $d$ from the counterexample. With $k$ remaining components, $i$ new isolates and $h_0$ components of slack at least 20, the single-edge test and linearity give

```math
20h_0 \le s+60-A-15d+C(k-1)-Ai,\qquad
2k-h_0+i\le 2d.
```

In particular

```math
(20-C/2)h_0+(A+C/2)i
\le s+60-A-C-(15-C)d.
```

For $d\ge5$ the right side is negative. For $d=4$ we need $h_0=i=0$ and $k=4$, since $60-A-60+2C<0$. But then the four components and four incident edges have a 2-regular bipartite incidence graph. A perfect matching and a choice of minimum transversal through each matched terminal cover the whole graph without the deleted point, impossible. Thus the maximum degree is at most three.

## Find a counted point surrounded by cubic points

Put $d_0=n-m-2\ge0$. Four times Ouahchi's bound implies $s\ge d_0+1/4-\eta g$, so

```math
g>2048d_0+512.
```

At most $3(n-m)=3d_0+6$ points have degree below three. Within three steps of any one of them there are at most $1+4+16+64=85$ points, since every point reached by an edge has at most two further edges. Thus $85(3d_0+6)<g$. There is a counted $v$ with every point within three steps of degree three, and hence with the witnesses $x,y$ of the [two-sided test](TWO-SIDED.md).

## Verify the local inequalities with the new weights

For clarity the numerical margins and the use of induction are given here. We reuse the combinatorial arguments of the two linked proofs. All the replacements stay in the sparse class by the arguments there. Every addition or replacement used in the tests has fewer edges than the original counterexample. In particular the two-edge incompatibility gadget is added to a piece missing at least the three incident edges and the opposite piece. A replaceable piece here has at least one terminal of degree two in the piece, so contains more than one edge.

When adding at most two triples we allow a loss of $42\eta$ from points which cease being counted. Indeed an old counted point can lose its status only if it or one of its old neighbors is an endpoint of a new triple. Each of at most six endpoints has at most six old neighbors. This uses the old degree bound only. For a replacement, first keep the outside and the terminals. A retained counted point outside the removed piece can lose its status only in this same neighborhood. The removed piece's terminals need not retain their count.

**Cubic deletion.** Use the two displayed deletion inequalities with $d=3$ and parent slack at most $D<2.001$. This gives $h_0=i=0$ since the remaining budget is below $16.51$, the coefficient of $h_0$ is $16.875$, and if $i=1$ then $k\le2$ and $2D+C-A<0$. The case $k=3$ is impossible by the matching argument. A connected remainder has slack at most the parent slack plus $D$. A split has two light pieces with total slack at most the parent slack plus $D+C$.

**Leaf.** A parent of slack at most $D$ cannot have a cubic point next to a leaf. In a parent of slack at most $2D$, a leaf edge with two cubic points is still impossible. Deleting one of those points would give $i\ge1$. If the incidence inequality holds, then the budget for $h_0,i$ is below 19, forcing $h_0=0,i=1,k\le2$ and contradicting $3D+C-A<0$. Otherwise the single-edge test removes an edge and leaves total slack at most $2D-2.5<D$. This edge cannot contain the leaf, as an isolate would cost at least $A$ more. The second cubic point retains its degree. Also the same calculation with a single cubic neighbor rules it out for a parent of slack at most $2.3$ because the single-edge test is then impossible.

**Compatibility.** In a mixed split each piece has $p$ incompatible with $q$ and $r$ as in [the packing argument](PACKING.md#compatibility). The same gadget forces slack at least $4-42\eta>3.97$ per piece. Each piece therefore has slack below $2D+C-3.97<6.3$. In such a piece deleting an incompatible degree-two pair still leaves every light component touched by at least two removed edges. Otherwise the single-edge test leaves total slack below $6.3-2.5=3.8$. It must give three light pieces and no isolate. As before the two incompatibilities must survive in the same piece, contradicting the bound $3.97$. For a piece of slack at most $2.3$ we need no incompatibility pattern to rule out this single-edge test.

On deleting an incompatible degree-two pair from either kind of piece of slack $s_L$, the estimates for $j$ removed edges and $a$ boundary points are

```math
20h_0\le s_L+60-2A-15j+C(k-1)-Ai,\qquad
2k-h_0+i\le a.
```

With $(j,a)=(3,5)$ or $(4,8)$ and $s_L<6.3$, both $h_0$ and $i$ vanish. In the adjacent case $s_L\ge 2A+45-60-C>4.74$, and the only possibility is two remaining components with total slack below $6.3-4.74=1.56$. In the nonadjacent case $s_L\ge 2A+60-60-3C>7.24$, impossible.

**Split.** On the first deletion take $u=x$ or $u=y$. On the second deletion take the other witness. If a piece $L$ can be replaced by one triple, the slack bound is now

```math
s(L)\le s(J)+39+15+C-60+42\eta
\le D+1/4+42\eta<2.3.
```

In a two-against-four split this piece cannot contain the newly exposed leaf, and its two terminals are compatible. In a fully crossing split, two degree-two terminals on a replaceable side are compatible. These covers give the same contradictions as before. A mixed split on the first deletion needs both slacks above $4.74$, but their sum is below $D+C$. On the second deletion a mixed split would be mixed in both orders. The argument in [the two-sided test](TWO-SIDED.md) now applies verbatim to the component avoiding $v$. In particular its adjacent-pair deletion leaves exactly two components with total slack below $1.56$, so compatibility and the leaf exclusion both apply.

Thus the two deletions leave one component of slack below $2D$ with a leaf adjacent to two cubic points, which is impossible. This proves the bound.
