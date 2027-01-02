# Three-flow orientations after deleting a small odd-cycle transversal

Let $`G`$ be a loopless four-edge-connected five-regular multigraph. An odd-cycle transversal is a set $`Z`$ for which $`G-Z`$ is bipartite.

- If $`G`$ has an odd-cycle transversal of size at most two, it admits a nowhere-zero three-flow.
- If $`|Z|=3`$, either $`G`$ admits a three-flow or at least two distinct nontrivial four-edge cuts separate different individual members of $`Z`$ from the other two. Thus a three-vertex transversal lying on the same side of every nontrivial four-edge cut suffices. This includes every five-edge-connected quintic graph with a three-vertex odd-cycle transversal.
- Each isolated-member shore supplied by the proof admits at least two of the three projective balanced boundary types. In a globally vertex-minimum counterexample it admits exactly two, its complement admits exactly one, and the two isolated-member shores are disjoint.

Consequently deleting any three vertices of a single region in the remote-wall theorem leaves an odd cycle in the chosen quintic minimum. The argument varies all physical edges, including those outside the wall. [Remote-wall theorem](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md).

## Orienting a bisection with few monochromatic edges

For a bisection $`A,B`$ write $`m=|E(G[A])|=|E(G[B])|`$, by the degree sum. Seek divergence $`+3`$ on $`A`$ and $`-3`$ on $`B`$, giving outdegrees four and one. Put $`\Delta(X)=|A\cap X|-|B\cap X|`$ and $`\delta(X)=|E(X,V(G)\setminus X)|`$. The exact criterion is

```math
3|\Delta(X)|\le\delta(X)\qquad(X\subseteq V(G)).
```

Indeed, the prescribed outdegrees $`b(v)`$ sum to the number of edges. Assign each edge to an endpoint as its tail, with capacity $`b(v)`$. By integral bipartite matching this requires and suffices that $`|E(G[X])|\le\sum_{v\in X}b(v)`$ for all $`X`$: the endpoints of any edge set contain that set among their induced edges. Substituting $`2b(v)=5\pm3`$ and taking complements gives the criterion. The oriented edges with value one yield a flow over $`\mathbb F_3`$. [Background on modulo-three orientable equipartitions](https://www.servidores.ufscar.br/candida/publications/silva-dahab-05.pdf).

For a failed orientation choose the shore $`X`$ with $`3\Delta(X)>\delta(X)`$. Both sides have the same parity since $`\delta(X)\equiv5|X|\equiv\Delta(X)\pmod2`$. Let $`e_A,e_B`$ count the internal monochromatic edges of the two colors in $`X`$, and $`p_A,p_B`$ the cut edges with the indicated endpoint color inside $`X`$. The signed degree sum gives

```math
5\Delta(X)=2(e_A-e_B)+p_A-p_B
\le2m+\delta(X)\le2m+3\Delta(X)-2.
```

Four-edge connectivity now gives $`2\le\Delta(X)\le m-1`$. Thus $`m\le2`$ always works. For $`m=3`$ a failed shore has $`\Delta(X)=2`$ and $`\delta(X)=4`$. Equality puts every $`A`$-monochromatic edge inside $`X`$, with every inside port in $`A`$. Apply the same equality with colors interchanged on the complementary shore. Every $`B`$-monochromatic edge is outside $`X`$ and every outside port is in $`B`$. Each shore is nontrivial. Conversely $`\Delta(X)=2`$ and $`\delta(X)=4`$ certify failure of this prescribed bisection.

## Allocating the exceptional vertices

For a transversal of size at most two, enlarge it to two vertices. A two-vertex quintic graph has a three-flow directly. Choose a bipartition $`A_0,B_0`$ of the remainder with $`g=|A_0|-|B_0|\ge0`$. Let $`a=|E(G[Z])|`$. The difference between the attachment counts from $`Z`$ to $`A_0`$ and $`B_0`$ is $`5g`$, and their sum is $`10-2a`$. Thus $`g=0`$ or $`2`$. For $`g=2`$ equality forces $`a=0`$ and all attachments in $`A_0`$, giving a bipartite bisection by placing both marked vertices in $`B`$. For $`g=0`$, exactly $`5-a`$ edges go from $`Z`$ to $`A_0`$. Put the marked vertex with fewer such incidences in $`A`$, and the other in $`B`$. This gives $`m\le\lfloor(5-a)/2\rfloor\le2`$.

For three marks, $`g`$ is odd and at most three. If $`g=3`$, equality again gives a bipartite bisection. Otherwise $`g=1`$. Put one $`z\in Z`$ in $`A`$ and the other two in $`B`$. Then $`m=d_{A_0}(z)`$ and

```math
\sum_{z\in Z}d_{A_0}(z)=(15-2a+5)/2=10-a.
```

If any choice gives $`m\le2`$, it orients. Otherwise $`a\le1`$. For $`a=0`$ the three numbers are $`3,3,4`$ in some order. For $`a=1`$ they are $`3,3,3`$. Hence at least two choices give $`m=3`$. For each such choice both other marked vertices have a neighbor in $`B_0`$. When $`a=0`$ each has at most four edges to $`A_0`$, and when $`a=1`$ each has three there and at most one in $`Z`$.

If this bisection fails, the positive shore $`X_z`$ contains all three $`A`$-monochromatic edges incident to $`z`$. The $`B`$-monochromatic edges at the other marks lie entirely outside. Thus $`X_z\cap Z=\{z\}`$. Distinct choices give distinct unoriented cuts, since they induce distinct unordered partitions of $`Z`$. In an original vertex minimum the cuts cannot cross. Their isolated-member shores cannot contain one another, and their union omits the third mark. Hence they are disjoint. [Original four-cut compatibility FCT4](AT-MOST-FOUR-ORIGINAL-FOUR-CUTS.md).

## Boundary support of an isolated-member shore

In $`X_z-z`$ use the residual bipartition inherited from $`A_0,B_0`$. Every surviving port endpoint is in $`A_0`$. Glue two copies of $`G[X_z]`$ by any permutation of their four ports. The double is quintic and four-edge-connected. For an internal split of either copy with $`t`$ ports on one side and $`d`$ internal crossing edges, the original cuts give $`d+t\ge4`$ and $`d+4-t\ge4`$, hence $`d\ge2`$. A cut splitting both copies therefore costs at least four. A cut splitting just one copy has the size of an original cut of that shore or its complement. The joining cut has size four.

Deleting both copies of $`z`$ makes the double bipartite, using the opposite color convention on one copy. The two-vertex theorem gives a flow for every port permutation. At four ports a balanced sign tuple has two signs of each kind, giving three types up to reversal. Port permutations act transitively on the types. The identity double already ensures nonempty support. If the support were a singleton, a permutation moving its sole type would give a double with disjoint supports. Thus at least two types extend.

In a globally vertex-minimum counterexample, contracting either nontrivial shore to a vertex shows that the opposite shore has nonempty support. The two supports must be disjoint. Hence the isolated-member shore has precisely two types and the complement has the third. [Original four-port supports FCT1](AT-MOST-FOUR-ORIGINAL-FOUR-CUTS.md).

The [crossing five-cut argument](FOUR-VERTICES-NEEDED-TO-HIT-ODD-CYCLES.md) excludes this separated three-vertex transversal in a globally minimum counterexample. For arbitrary four-edge-connected quintic graphs the separated case remains open, as does the general wall reduction.
