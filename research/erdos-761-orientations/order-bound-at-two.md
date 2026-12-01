# A superexponential order requirement at dichromatic number two

**Partial theorem for Erdős 761.** Suppose every orientation of a finite simple graph $G$ on $n$ vertices can be partitioned into two acyclic sets. Write $s=\chi(G)$. There are absolute constants $c,C>0$ such that, for sufficiently large $s$,

```math
n\ \ge\ \left(\frac{s}{C\ln s}\right)^{\lfloor s/24\rfloor}
\ \ge\ \exp(c s\ln s).
```

In particular $\chi(G)=O(\ln n/\ln\ln n)$ as $n$ grows. Equivalently, exceeding a suitable constant multiple of $\ln n/\ln\ln n$ guarantees a single orientation requiring at least three acyclic vertex colours. The general order bound of Aboulker, Havet, Pirot and Schabanel gives $O(\ln n)$ when every orientation needs at most two colours. The full Erdős–Neumann-Lara conjecture would remove dependence on $n$ and give a threshold for every requested number of colours. [Published order bound](https://doi.org/10.37236/12862) · [Erdős 761](https://www.erdosproblems.com/761)

## A partition with reasonably large probability

Pass to a vertex-minimal induced subgraph of chromatic number $s$. The two-colour orientation hypothesis is inherited by every subgraph, since every orientation on that subgraph can be extended to the whole graph. In this section let $n$ denote the order of the critical subgraph.

Let $t=\lfloor(s-1)/2\rfloor\ge10$. For a uniform independent orientation there is a **fixed** bipartition $(A,B)$ that is a dicolouring with probability at least

```math
p=\frac{1-(11/16)^n}{2t\,2^{nH_2(5/t)}}.
```

Here $H_2$ is binary entropy. For clarity the counting steps from the [first-fit argument](first-fit-partitions.md) also work without maximality.

1. Every nontrivial edge cut has size at least $s-1$. Otherwise properly $(s-1)$-colour both shores, randomly permute the colours on one shore, and the expected number of crossing conflicts is less than one. Summing cut sizes over a vertex partition and applying Nash-Williams–Tutte gives $t$ edge-disjoint spanning trees. [Tree packing theorem](https://doi.org/10.1112/jlms/s1-36.1.445)
2. A bipartition with at most $5n$ monochromatic edges has at most $5n/t$ of them on one of these trees. Its root colour and the set of monochromatic tree edges determine the entire bipartition. The total number of such ordered bipartitions is at most $`2t\,2^{nH_2(5/t)}`$.
3. An undirected graph on $n$ vertices with $m$ edges has at most $(1+2m/n)^n$ acyclic orientations. Indeed, indegrees determine an acyclic orientation: two orientations with the same indegrees would differ on a balanced digraph, which contains a directed cycle if it is nonempty. Apply the arithmetic-geometric mean inequality to the product of one plus each vertex degree. For a bipartition with $m>5n$ monochromatic edges the probability that its monochromatic graph is acyclic is therefore at most $(11/32)^n$, since $(1+2x)2^{-x}$ decreases for $x\ge5$. Summing over at most $2^n$ choices gives at most $(11/16)^n$. [Acyclic-orientation counting bound](https://arxiv.org/abs/1510.05982)

The rest of the probability space must be covered by the sparse bipartitions since every orientation has a dicolouring. Dividing its probability by their number proves the claim. In particular $-\ln p\le C_0 n\ln(s)/s$ for an absolute $C_0$ and all sufficiently large $s$. This follows from $H_2(x)\le x\log_2(e/x)$ and $n\ge s$.

## Removing most vertices loses at most twelve colours

In the monochromatic graph $G[A]\cup G[B]$ of this fixed partition, repeatedly delete vertices of current degree at most five. Let $W$ be the set of vertices left, and write $w=|W|$. If nonempty, its monochromatic graph has at least $3w$ edges. The acyclic-orientation bound in step 3, now on $W$ alone, puts its probability of being acyclic at most $(7/8)^w$, since $(1+2x)2^{-x}$ decreases for $x\ge3$. That event contains the event that $(A,B)$ is a dicolouring. Thus

```math
w\le\frac{-\ln p}{\ln(8/7)}
 \le C_1\,\frac{n\ln s}{s}.
```

Among the deleted vertices, the monochromatic graph on each shore is 5-degenerate: the deletion order has at most five later neighbours per vertex within its shore. Give the two shores disjoint palettes of six ordinary colours. This properly colours $G[V(G)\setminus W]$ with at most twelve colours, including its crossing edges. Ordinary subadditivity now gives $\chi(G[W])\ge s-12$. In taking $G[W]$ we restore **all** crossing edges of $G$ on $W$. High chromatic number may rely on them.

## Iteration

For $s$ sufficiently large, extract a critical induced subgraph of chromatic number exactly $s-12$ from $G[W]$. Deleting vertices one by one lowers chromatic number by at most one, so this extraction is possible. It still has the two-colour orientation property. Repeat $\lfloor s/24\rfloor$ times. At every step the input chromatic number $s_i$ lies between $s/2$ and $s$, and the order drops to at most $2C_1(\ln s)/s$ times its previous value. The last subgraph contains at least one vertex. Multiplication gives the first displayed bound with $C=2C_1$. The logarithm of $s/(C\ln s)$ is at least $(\ln s)/2$ for all sufficiently large $s$, proving the second bound and its inverse order estimate.

This descent identifies an induced subgraph retaining all but twelve ordinary colours and occupying a vanishing fraction of the vertices. It can run for order $s$ steps without contradiction on arbitrarily large inputs. The threshold independent of the graph's order remains open.
