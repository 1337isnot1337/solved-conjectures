# Oddness bounds the number of paths between the two sets of uncut ends

Let $`G`$ be a connected simple bridgeless cubic graph of cyclic edge connectivity at least six. Fix any maximum cut $`U,W`$. Let $`H`$ consist of the cross edges and let $`F=F_U\cup F_W`$ consist of all $`k`$ uncut edges, indexed by shore. These edges form a matching. Write $`P_U,P_W`$ for their two sets of ends, and $`\omega`$ for the minimum number of odd circuits in a spanning 2-factor. Let $`\lambda`$ be the maximum number of edge-disjoint paths in $`H`$ from $`P_U`$ to $`P_W`$ whose starting vertices are distinct and whose final vertices are distinct. Then

```math
 4\lambda\le 7(2k-3\omega).                                      \tag{MO1}
```

One can find a set $`X`$ with $`d_G(X)\le\lambda`$ and at most $`\lambda`$ misplaced ends, counting $`P_U\setminus X`$ and $`P_W\cap X`$. Thus near equality in $`3\omega\le2k`$ supplies a small edge cut in the **original graph**, with its misplaced terminals recorded. The side may be empty when one terminal class is small. In a smallest five-flow counterexample $`k\ge9`$, $`k\ne10`$, and at $`k=9`$ every maximum cut places all uncut edges in one shore. Every 2-factor then contains exactly six odd circuits, each meeting exactly one uncut edge, and every even circuit avoids the uncut edges.

## The matching perturbation is an exact path-packing dual

Let $`A`$ be the unsigned vertex-edge incidence matrix, and let $`f=\mathbf1_F`$. We claim the exact identity

```math
 \max_{Az=0,\ \|z\|_\infty\le1} f^{\mathsf T}z
 =\min_{a\in\mathbb R^{V}}\sum_{uv\in E}|f_{uv}-a_u-a_v|
 =\min_{X\subseteq V}\big[d_H(X)+|P_U\setminus X|+|P_W\cap X|\big]
 =\lambda .                                                       \tag{MO2}
```

The first equality is finite-dimensional linear programming duality. Put $`t_v=a_v`$ on $`U`$ and $`t_v=-a_v`$ on $`W`$. Each cross-edge term becomes $`|t_u-t_v|`$. An $`F_U`$ term becomes $`|1-t_u-t_v|`$, and an $`F_W`$ term becomes $`|1+t_u+t_v|`$.

Clip the $`t_v`$ to $`[-1/2,1/2]`$. To justify the upper clipping, lower a common cap $`s>1/2`$ through the finitely many distinct coordinate values. At any regular level the clipped vertices $`S`$ all have value $`s`$. Per unit decrease of the cap the cross-edge cost falls by $`d_H(S)`$. Each uncut edge with both ends in $`S`$ lowers its cost because $`2s>1`$. The remaining uncut edges can increase the cost by at most $`d_F(S)`$ in total. Flipping $`S`$ in the original maximum cut gives $`d_F(S)\le d_H(S)`$. Lower clipping follows by the same argument, raising a common floor below $`-1/2`$. Thus clipping never increases the objective. [Maximum-cut inequality](MAXIMUM-CUT-CROSS-CORE-AND-MATCHING-INTERACTIONS.md).

Within the interval every $`F_U`$ cost is the sum of $`1/2-t_v`$ on its ends, and every $`F_W`$ cost is the sum of $`1/2+t_v`$ on its ends. Put $`X_s=\{v:t_v>s\}`$. The objective is exactly the integral, over $`-1/2<s<1/2`$, of $`d_H(X_s)+|P_U\setminus X_s|+|P_W\cap X_s|`$. Conversely each set $`X`$ realizes its value using $`t=1/2`$ on $`X`$ and $`-1/2`$ outside. The third objective is therefore exact. It is the minimum cut after attaching a source to $`P_U`$ and $`P_W`$ to a sink, with unit capacities throughout. Integral max-flow/min-cut proves the last equality in MO2. Every crossing $`F`$ edge has a misplaced endpoint, so $`d_G(X)\le d_H(X)+|P_U\setminus X|+|P_W\cap X|`$.

## Turning the perturbation into a perfect matching

For any maximizing $`z`$ in MO2 put $`x=\mathbf1/3+4z/21`$. Its vertex sums are one and each coordinate is at least $`1/7`$. Consider an odd shore $`S`$. If $`G[S]`$ is bipartite, the internal edge weight is at most the cardinality of its smaller color class, by summing the vertex equations on that class. Thus $`x(\delta(S))=|S|-2x(E(S))\ge1`$. Since the order of a cubic graph is even, the same argument applies if the complement is bipartite. Otherwise both shores contain cycles, and cyclic six-edge connectivity gives $`d_G(S)\ge6`$. Its parity is odd, so $`d_G(S)\ge7`$ and again $`x(\delta(S))\ge1`$.

Edmonds' perfect matching polytope theorem now yields a perfect matching $`M`$ with $`|M\cap F|\ge k/3+4\lambda/21`$. Each odd circuit of the complementary 2-factor contains an uncut edge, since its cross edges change shore an even number of times. Hence $`\omega\le k-|M\cap F|`$, proving MO1. If the smallest odd cut with a nonbipartite graph on both sides has size $`b`$, the same proof gives the stronger coefficient $`1/3-1/b`$ in place of $`4/21`$ in the matching bound. With no such cut one may use $`1/3`$. [Edmonds, *Maximum Matching and a Polyhedron with 0,1-Vertices*](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf) · [Schrijver, *Short Proofs on the Matching Polyhedron*](https://ir.cwi.nl/pub/10052/10052D.pdf).

## Cutoffs in a smallest counterexample

Here $`H`$ is connected and bridgeless. A zero or one-edge $`H`$ cut would, by the maximum-cut inequality, give a cut of size zero or at most two in $`G`$, contradicting its three-edge connectivity. We have

```math
 \lambda\ge\min\{2|F_U|,2|F_W|,6\}.                              \tag{MO3}
```

Take a minimizing $`X`$ in MO2. The empty and full sets cost $`2|F_U|`$ and $`2|F_W|`$. More generally, suppose $`d_G(X)\le7`$ and a nonempty shore $`S`$ is a forest. A forest with $`c`$ components in a cubic graph has $`d_G(S)=|S|+2c`$, so $`|S|\le5`$. Each tree component of $`H[S]`$ has bipartition imbalance at most two. For orders at most five, a larger imbalance in a nontrivial tree would require a unique vertex on the smaller side with at least four neighbors. Write $`c_H`$ for the number of components of $`H[S]`$, and $`a=|S\cap P_U|`$, $`b=|S\cap P_W|`$. The imbalance bound implies $`2a\le |S|+2c_H`$. Summing the $`H`$ degrees within $`S`$ now gives

```math
 d_H(S)+b-a=2c_H+|S|-2a\ge0.
```

Consequently a forest $`X`$ costs at least $`2|F_U|`$ in MO2, and a forest complement costs at least $`2|F_W|`$ by symmetry. In particular, if $`\lambda<6`$, then $`d_G(X)\le\lambda`$ and cyclic connectivity forces a forest shore for every nontrivial minimizing cut. This proves MO3.

A smallest counterexample has $`\omega\ge6`$ by Mazzuoccolo and Steffen. Thus MO1 requires $`k\ge9`$. If $`k=10`$, the identity $`3(|U|-|W|)=2(|F_U|-|F_W|)`$ makes the smaller of $`|F_U|,|F_W|`$ at least two. MO3 gives $`\lambda\ge4`$, but MO1 gives $`4\lambda\le14`$. At $`k=9`$, MO1 forces $`\lambda=0`$ and $`\omega=6`$. Connectivity puts all uncut edges in a single shore, say $`U`$. Then $`|U|-|W|=6`$ and every perfect matching uses exactly three edges of $`F`$, by counting its cross edges at $`W`$. Each complementary 2-factor has six remaining uncut edges and at least six odd circuits. This proves the asserted circuit-by-circuit conclusion. [Mazzuoccolo–Steffen, Theorem 1.2](https://arxiv.org/pdf/1412.5398v1).

At $`k=11`$ the degree count allows only the splits $`1+10`$ and $`4+7`$. In the latter case MO1 gives $`\lambda\le7<2\min(|F_U|,|F_W|)`$. The forest-shore estimate now forces a cycle in each shore of the minimizing cut. This gives an **original cyclic six- or seven-edge cut**, with its misplaced-terminal count bounded by $`\lambda-d_H(X)`$.

Neither the surplus $`2k-3\omega`$ nor the number of uncut edges has a universal upper bound from MO1. The argument gives no order bound for a minimum counterexample with large surplus or with all uncut edges on one side.
