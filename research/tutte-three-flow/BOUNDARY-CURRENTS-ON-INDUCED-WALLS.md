# Boundary currents that fail on large induced walls

For every positive integer $`q`$ and every prescribed wall height there is a simple, five-regular, five-edge-connected bipartite graph $`G`$ with an induced wall subdivision $`H`$ of at least that height and the following properties.

- Every nontrivial edge cut of $`G`$ has size at least six.
- The graph has a nowhere-zero three-flow. Its exterior, consisting of all edges outside $`E(H)`$, supports $`2^q`$ distinct assignments to the actual boundary $`\delta(V(H))`$, each satisfying conservation at every vertex outside $`H`$.
- The assignments arise from independent switches on $`q`$ disjoint pairs of boundary edges. Exactly one of the $`2^q`$ traces extends across $`H`$. Each nonempty set of switches has a certificate of failure on three successive wall edges.

Thus even the absence of every nontrivial four- or five-edge cut permits a wall with exponentially many mutually compatible external choices on disjoint port pairs, all but one blocking extension. The construction concerns fixed currents on an actual edge cut. No chords inside the wall are prescribed. [Remote-wall criterion](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md).

If a trace uses $`k`$ switches, its Hamming distance to the entire set of boundary traces of global flows is at least $`k`$ and at most $`2k`$. Thus allowing every exterior assignment still gives no constant bound on the number of boundary currents a repair can require.

## The exact constraint on a subdivided edge

Orient a wall link $`v_0v_1\ldots v_\ell`$ from left to right. At its internal degree-two vertices let $`\beta_i\in\mathbb F_3`$ be the divergence required of the two wall incidences by the fixed exterior currents. Divergence is outgoing current minus incoming current. Write $`s_0=0`$ and $`s_j=\sum_{i=1}^j\beta_i`$ for $`1\le j\le\ell-1`$. If the first edge takes value $`z`$, edge $`j+1`$ has value $`z+s_j`$. The number of allowable starting values, before imposing the endpoint constraints, is exactly

```math
3-\big|\{s_0,\ldots,s_{\ell-1}\}\big|.
```

In particular two successive demands equal to the same nonzero residue already preclude an extension. The three wall currents on the incident path would run through all of $`\mathbb F_3`$, even when the two end currents are unconstrained. At least one must vanish.

## A five-regular completion with no small separating interface

Choose a bipartite elementary wall $`J`$ large enough to have the prescribed height and a matching of $`q`$ edges. One horizontal row supplies a matching growing with the wall size. Use the standard wall with the degree-one corner vertices removed, so every edge lies on a brick cycle and degrees are two or three. Form $`H`$ by replacing each edge of $`J`$ by a path of length three. It remains bipartite and bridgeless.

Start with the Cartesian product $`H\square C_6`$, with layers numbered $`0,\ldots,5`$ cyclically. For every degree-two vertex $`v`$ of $`H`$, add the three edges $`(v,i)(v,i+3)`$ for $`i=0,1,2`$. Degree-three vertices already have degree five in the product. The added matching raises the remaining degrees to five. It joins opposite colors of the product bipartition and creates neither loops nor parallel edges. The copy of $`H`$ in layer zero is induced.

For any vertex cut partition, call a layer mixed if it meets both shores, and apply the same definition to each column $`\{v\}\times V(C_6)`$. Each mixed layer contributes at least two horizontal cut edges by bridgelessness of $`H`$. Each mixed column contributes at least two vertical cut edges by the cycle. These edge sets are disjoint. If a nonempty proper shore has at most five cut edges, the sum of the numbers of mixed layers and mixed columns is at most two. There are unmixed layers and unmixed columns because both factors have at least three vertices. Every unmixed layer and every unmixed column has the same shore color by their intersections. Vertices of the opposite color must therefore lie in the intersection of mixed layers and mixed columns. Each of the two counts is positive, so both are one. Their intersection is a single vertex. This proves that every cut of size at most five is trivial. Every singleton cut has size five.

## Exterior switches on an actual cut

Take the vertical perfect matching pairing layers $`0,1`$ and $`2,3`$ and $`4,5`$ at every column. Direct the matching edges from white to black and all other edges from black to white. Every black vertex has divergence $`3`$ and every white vertex has divergence $`-3`$, giving a global nowhere-zero $`\mathbb F_3`$-flow with all oriented values one.

For each selected edge of $`J`$, name its link in layer zero $`c,a,b,d`$, starting from its white endpoint. Then $`a`$ is black and $`b`$ is white. Write $`v_i`$ for the copy of $`v`$ in layer $`i`$. The five-edge path

```math
a_0,\ a_5,\ a_4,\ c_4,\ c_5,\ c_0
```

is directed in the displayed order. The first and last edges are vertical edges outside the perfect matching, its second and fourth are matching edges, and its middle edge is horizontal outside the wall layer. The path lies entirely in the exterior and meets the wall only at its two endpoints. Reversing it preserves conservation at every vertex outside the wall. It flips exactly the two actual boundary edges at $`a_0`$ and $`c_0`$.

Originally the required wall divergences at $`a_0,b_0`$ are $`2,-2`$, respectively. At $`a_0`$ the reversal decreases exterior divergence by two, so the required wall divergence increases by two, becoming $`1`$ modulo three. At $`b_0`$ it remains $`-2=1`$ modulo three. The three-edge link through $`a_0,b_0`$ now fails the exact path constraint for every assignment of the other wall edges.

The selected original edges form a matching, so their exterior paths have pairwise disjoint vertices and distinct boundary pairs. Reversing any subset preserves exterior conservation. The resulting boundary traces are distinct, and the failed link for each switched pair is unaffected by the other switches. The empty subset extends by the displayed global flow. This proves the claimed count.

Two is also the smallest possible Hamming distance between distinct realizable exterior traces on the cut. Summing conservation over the exterior forces the signed boundary sum to vanish. Flipping a single nonzero $`\mathbb F_3`$ current changes that sum. In this construction, every one-switch trace is a nonextendible trace at distance two from the extendible trace. A wall reduction in a minimum counterexample must use additional structure of its exterior or a choice among exterior flows.

For a trace with $`k`$ active switches, any trace extending across the wall must change at least one boundary current at one of the two internal vertices of each failed link. Otherwise both internal demands stay equal to one. These sets of boundary edges are pairwise disjoint, giving a Hamming lower bound of $`k`$ against every extendible trace, including those outside the constructed cube. Reversing the $`k`$ switches returns to a global flow with exactly $`2k`$ changes.
