# The fractional threshold at two

**Partial result for Erdős 761.** Write $\delta_f(G)$ for the maximum fractional dichromatic number over all orientations of a finite simple graph. As average degree $d$ tends to infinity, $\delta_f(G)$ is uniformly at least $2-O(1/d)$. This rate is sharp up to a constant. For each $s\ge3$ and each girth target, there are graphs of ordinary and maximum dichromatic number exactly $s$ with $\delta_f(G)<2$. Thus even the strict fractional inequality $\delta_f(G)>2$ cannot be a necessary intermediate step for forcing three ordinary acyclic colours from high chromatic number. These statements concern the fractional dichromatic parameter defined by Mohar and Wu. [Definitions and fractional conjecture](https://arxiv.org/abs/1510.05982)

## Forcing nearly two from average degree alone

There is an orientation of every graph on $n\ge1$ vertices in which **every induced acyclic set spans fewer than $5n$ edges**. Orient independently and fairly. For a fixed set inducing $m$ edges, the number of acyclic orientations is at most the product of one plus the degrees in its induced graph. Indeed, distinct acyclic orientations have different indegree sequences. If two sequences agreed, the edges on which the orientations differ would form a balanced digraph in either orientation and, if nonempty, would contain a directed cycle. Padding the degree sequence with zeros to length $n$ and using the arithmetic-geometric mean bounds the product by $(1+2m/n)^n$. This uses the same acyclic-orientation counting bound as Mohar and Wu. [Their counting argument](https://arxiv.org/abs/1510.05982)

For $m/n\ge5$ the function $(1+2m/n)2^{-m/n}$ decreases and is at most $11/32$. A union bound over all $2^n$ subsets therefore bounds the failure probability by $(22/32)^n<1$.

Let $e=|E(G)|>0$, $d=2e/n$, and give vertex $v$ weight $\deg(v)/(2e)$. If $A$ spans $m_A$ edges, its degree sum is $e+m_A-m_{V\setminus A}\le e+m_A$. In the orientation just found, every acyclic set has weight less than $1/2+5/d$. The weighted-set lower bound for fractional covering gives

```math
\delta_f(G)>\frac{2}{1+10/d}.
```

The same conclusion applies with $d$ the maximum average degree of any subgraph, since an orientation of a subgraph extends and fractional dichromatic number is monotone under taking subdigraphs. A critical subgraph of an $s$-chromatic graph has minimum degree at least $s-1$.

For the sharpness in $d$, take the balanced complete bipartite graph $K_{d,d}$. Choose one part uniformly, keep all of it, and add one uniformly chosen vertex from the other part. Every chosen set is a star and each vertex is included with probability $(d+1)/(2d)$. For every orientation the fractional dichromatic number is at most $2d/(d+1)$. Together the bounds show that the infimum of $\delta_f$ over graphs of average degree at least an integer $d$ is $2-\Theta(1/d)$.

## Staying strictly below two while the integral answer grows

Let $G$ have maximum degree $\Delta\ge1$ and fractional chromatic number $t$. There is a distribution on independent sets $I$ including each vertex with probability at least $1/t$. Independently choose a colour class $S$ uniformly from a proper $(\Delta^2+1)$-colouring of the square of $G$ (unused colours are allowed). It exists by greedy colouring since each vertex has at most $\Delta^2$ other vertices at distance at most two. Distinct vertices of $S$ are nonadjacent and have no common neighbour. The graph induced by $I\cup S$ is therefore a star forest. Every component with an edge is centred at a vertex of $S\setminus I$, and a vertex of $I$ has at most one such neighbour.

Each vertex belongs to the union with probability at least $1/t+(1-1/t)/(\Delta^2+1)$. The same distribution works for every orientation, since a forest has no directed cycle in any orientation. Scaling it gives

```math
\delta_f(G)\le \frac{t(\Delta^2+1)}{\Delta^2+t}.
```

This also bounds fractional vertex arboricity, defined using undirected induced forests in the fractional cover. [Fractional vertex arboricity](https://cfc.nankai.edu.cn/_upload/article/files/c6/e1/a2c52bf04b1896f59003b5993582/f489750c-aa8e-40df-88fb-e4fc0a11747f.pdf)

The [bounded-degree spherical lift](near-bipartite-orientations.md) supplies, for fixed $s\ge3$, a degree bound $D=D(s)\ge2$ independent of both the girth target and the choice of $\epsilon>0$. Its hosts satisfy $t\le2+\epsilon$ and admit an orientation of dichromatic number exactly $s=\chi(G)$. Choose $\epsilon<2/(D^2-1)$. The displayed upper bound increases in $t$ and in $\Delta^2$ for $t>1$. Substituting $2+\epsilon$ and $D$ gives a value strictly below two. In particular every nonnegative weighting of the vertices gives **more than half** the total weight to some induced star forest whenever the total weight is positive.

Taking $s$ to infinity, the maximum fractional dichromatic numbers of these graphs tend to two from below, while their maximum integral dichromatic numbers are unbounded. The high-degree lower bound and the star-forest cover describe exactly which side of two can still fail to reveal the integral obstruction.
