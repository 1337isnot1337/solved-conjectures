# Three-flows on arbitrary networks of signed quintic pieces

Consider connected loopless pieces of degree five counting their ports. Each vertex has a sign in $`\{+1,-1\}`$. Each port has a distinct owner, and all ordinary edges at a port owner join opposite signs. Pair all ports to form physical edges. The resulting graph $`G`$ may have arbitrarily many pieces, any wiring between them and wires within a piece.

In a piece $`B`$, let $`q_B`$ be its number of ports, $`b_B`$ its number of positive vertices minus its number of negative vertices, and $`s_B`$ the larger of the counts of positive-positive and negative-negative ordinary edges. Write $`p_B`$ for the minimum width of an ordinary cut with cycles on both sides, or infinity when no such cut exists. Choose a phase $`\epsilon_B\in\{+1,-1\}`$ in each piece to multiply all its vertex signs.

If all pieces are balanced, meaning $`b_B=0`$, and
```math
                  p_B\ge 3q_B/4+3s_B,                                  \tag{NW1}
```
**every choice of phases gives a nowhere-zero three-flow on the original wired graph**. More precisely, the flow has an orientation of integer divergence three times the chosen vertex sign. Its seam orientations admit a distribution with mean zero on every wire.

If in addition the monochromatic ordinary edges form a matching in each piece and $`p_B\ge q_B+4s_B`$, the circular flow number satisfies $`F_c(G)\le20/7`$. At larger internal cyclic width it drops to $`11/4`$. These cut hypotheses concern the ordinary graphs inside the pieces. The [cyclic edge-connectivity and bipartization bound](CYCLIC-EDGE-CONNECTIVITY-AND-EDGE-BIPARTIZATION-IN-QUINTIC-GRAPHS.md#strict-and-weak-cut-conditions) instead uses the total monochromatic edge count and cyclic width of the whole graph.

## Prescribing the mean currents at every seam

Give the wires arbitrary reference directions. Contract each whole piece to a vertex, retaining the wires to form a quotient multigraph. Give them real signed currents $`\beta_e`$. Their divergence in the quotient is outgoing minus incoming current, with the two incidences of a loop cancelling. The following statement includes unbalanced pieces. Suppose for some $`0\le a\le1/5`$ that
```math
  |\beta_e|\le a,\qquad
  \mathop{\mathrm{div}}_B\beta=3\epsilon_B b_B,\qquad
  p_B\ge\frac{3+5a}{4}q_B+3s_B\quad\text{in every piece}.             \tag{NW2}
```
If the internal monochromatic edges form a matching in each piece, the same statement holds up to $`a=1/2`$ by the tree estimate below. Under these hypotheses a probability distribution on actual full three-flow orientations of $`G`$, all with the chosen vertex divergences, has expected signed wire currents exactly $`\beta_e`$. Take $`a=0`$ for (NW1).

For a vertex subset $`X\subseteq V(B)`$ write $`d`$ for its ordinary boundary width, $`t`$ for its number of ports and $`\Delta(X)`$ for the sum of its original vertex signs. Let $`\beta(X)`$ be the signed sum of the specified outward currents at these ports. Its residual ordinary demand
```math
           D(X)=3\epsilon_B\Delta(X)-\beta(X)
```
satisfies $`D(B)=0`$. Sum the five signed incidences at every vertex of $`X`$. Internal edges joining opposite signs cancel. Internal monochromatic edges contribute a difference of two counts, each bounded by $`s_B`$, with a factor of two. The ordinary boundary and the ports contribute at most $`d+t`$ in absolute value. Applying this also on the complementary shore, where the residual demand is $`-D(X)`$, gives
```math
  |D(X)|\le\frac35d+\left(\frac35+a\right)\min(t,q_B-t)+\frac65s_B.   \tag{NW3}
```
When both shores are cyclic, (NW2) makes the right side at most $`d`$.

Suppose one shore is a forest. In a tree component on at least two vertices label the majority color positive and write $`x\ge y`$ for the two color counts. Let $`t'`$ denote its ports. Every positive port owner has a negative neighbor in the tree, since its ordinary neighbors have the opposite sign. Each negative site has at most five ordinary incidences minus its own port count. Charging positive owners to their distinct chosen incidences and also counting negative ports proves $`t'\le5y`$. The ordinary boundary of the tree component is $`d'=3(x+y)+2-t'`$. Thus
```math
              3(x-y)+a t'\le 3(x+y)+2-t'=d',
```
since $`(1+a)t'\le6y`$. A singleton has at most one port and its residual demand has magnitude at most $`3+a`$ on ordinary boundary at least four. Summing over components and using the zero total residual demand when it is the complementary shore proves the cut test $`|D(X)|\le d`$ on every shore. The monochromatic edges away from port owners may intersect arbitrarily in this argument.

The real cut criterion for flows with signed capacities $`[-1,1]`$ now fills the ordinary edges of each piece with the prescribed demands. It follows, for example, by replacing every ordinary edge by two unit arcs in opposite directions and applying max-flow/min-cut. Sew these fractional assignments using the common wire values. In any reference orientation with incidence matrix $`\partial`$, their full edge vector $`u`$ satisfies $`\partial u=3\sigma`$, where $`\sigma_v`$ is the chosen vertex sign. The vector $`(\mathbf1+u)/2`$ is in the unit network-flow box with integral divergences $`(\partial\mathbf1+3\sigma)/2`$, since every physical degree is odd. The incidence matrix is totally unimodular, so this vector is a convex combination of zero-one vectors with those divergences. Transforming back gives signed unit orientations of full support, each conserving modulo three. Their means include the original values on every wire. A given orientation with nonzero divergence three times a sign determines that sign. In a balanced network on $`k`$ nonempty pieces the $`2^k`$ independent phase choices therefore yield at least $`2^k`$ distinct physical orientations.

For example, suppose $`|b_B|\le1`$, $`p_B\ge q_B+3s_B`$, and the quotient pairs joined by at least fifteen distinct wires form a connected spanning subgraph. There is an even number of pieces of odd order, since $`G`$ is quintic. These are exactly the pieces with $`|b_B|=1`$. In a spanning tree of the indicated subgraph take the unique edge set having this odd-degree set. Pair its incidences at each site, leaving one unpaired incidence at every odd site. Orient the resulting paths and send three units along each path, divided equally over fifteen physical wires for each tree edge used. The flows have absolute value at most $`1/5`$ and divergences zero or $`\pm3`$ exactly as required. Select the phases of the unbalanced pieces accordingly. This supplies an actual three-flow for every such network.

## Circular-flow bounds

Assume that each piece is balanced and the internal monochromatic edges form a matching. On a cyclic split, the signed-degree estimate on both shores gives
```math
        5|\Delta(X)|\le d+\min(t,q_B-t)+2s_B\le 3d/2
                  \qquad(p_B\ge q_B+4s_B).
```
For a tree component as above, let $`m_+,m_-`$ be its counts of monochromatic edges of the two colors and $`t_+,t_-`$ the corresponding port counts. The tree has $`x+y-1-m_+-m_-`$ edges joining opposite colors. The sum of degrees at its minority sites, including their ports, is at most $`5y`$, hence
```math
             x\le 4y+1+m_+-m_- -t_-.
```
The majority matching avoids port owners, so $`2m_+\le x-t_+`$. Combining these inequalities gives $`x+t_++2t_-\le8y+2`$. Since $`t_+\le x`$, this gives $`t'\le4y+1`$. In particular $`(1+a)t'\le6y+2`$ for $`a\le1/2`$, as needed for the larger interval in (NW2). Also $`x+t'\le8y+2`$, so $`2x+3t'\le20y+5`$. Hence the tree sign imbalance satisfies
```math
             \frac{x-y}{3(x+y)+2-t'}\le\frac3{11}.
```
A singleton has ratio at most $`1/4`$. Add these estimates over all components of a forest shore.

For any physical shore add the absolute bounds on its traces in all pieces. Reversing a piece's phase preserves each bound, and the sum of internal boundaries is at most the full physical width. For odd degrees, Jaeger's balanced-valuation criterion gives $`F_c\le 2/(1-r)`$ whenever the ratio of absolute sign imbalance to width is at most $`r<1`$ on every nontrivial cut for a balanced signing. At $`p_B\ge q_B+4s_B`$ the cyclic estimate $`3/10`$ dominates the forest bound, giving $`20/7`$. More generally the cyclic ratio is at most $`(1+(q_B/2+2s_B)/p_B)/5`$, interpreting the fraction as zero at infinite cyclic width. Thus $`F_c\le11/4`$ if $`p_B\ge11q_B/8+11s_B/2`$ in every piece. [Balanced valuations and circular flows, Section 2](https://doi.org/10.1002/jgt.22746).

## Choosing the phases on an edge-connected quotient

Suppose $`|b_B|\le1`$. The parity of $`b_B`$ is the parity of the quotient degree, since the physical degrees are five. Delete quotient loops temporarily, preserving that parity and all cut widths. Take an odd integer $`k\ge3`$ such that $`a=3/k`$ is in the applicable interval of (NW2). If the quotient is $`(3k-3)`$-edge-connected, orient it with outdegree congruent to half its degree modulo $`k`$ and strictly within $`k`$ of half its degree over the reals. The residues sum to its edge count modulo $`k`$ because two is invertible. The integer divergence is a multiple of $`k`$, is smaller in magnitude than $`2k`$, and has the parity of the degree. Thus it is zero at every balanced piece and $`\pm k`$ at every unbalanced one. Scale the quotient currents by $`3/k`$, give loops mean zero, and choose each unbalanced phase accordingly. This is a simultaneous solution of (NW2). [Hasanvand, bounded modulo orientations](https://doi.org/10.1016/j.disc.2023.113634).

In particular, **a 42-edge-connected quotient suffices** for $`|b_B|\le1`$ and $`p_B\ge q_B+3s_B`$, using $`k=15`$. When the internal monochromatic edges form a matching, **an 18-edge-connected quotient suffices** at $`p_B\ge9q_B/7+3s_B`$, using $`k=7`$. These criteria permit simple quotient graphs and arbitrary wiring at the individual ports.

More generally suppose $`D=\max_B|b_B|\ge1`$ and their magnitudes admit a choice of signs with sum zero. With $`k`$ and the internal width as above, $`8k^2D^2`$-edge-connectivity of the quotient suffices. At a loop-deleted quotient vertex of degree $`d`$ take the two target outdegrees $`(d\pm k|b_B|)/2`$. Both are integers, they straddle $`d/2`$ and their difference is at most $`kD`$. The zero-sum assumption lets one choose targets totaling the edge count. Hasanvand's two-outdegree theorem gives an orientation taking a target at every vertex. Scaling by $`3/k`$ and taking the phases from that orientation gives the required means. The necessary total balance is the only condition on the list of imbalances in this sufficiently connected case. [Hasanvand, Theorem 1.4 and Lemma 2.6](https://arxiv.org/pdf/2205.09038).

## A physical network and the limit of the cut test

Such networks can have unbalanced pieces at every site. Start with a large simple bipartite quintic graph of cyclic width at least seventy. Delete one vertex and open twenty ordinary edges whose forty endpoints are all distinct and avoid its five neighbors. The piece has forty-five distinct port owners and color imbalance one. Any cut with two cyclic shores inside the piece gives a cut in the original graph at most twenty-five edges wider, so the internal cyclic width is at least forty-five. Its minimum ordinary degree is four, so a zero cut would have two cyclic shores. The piece is therefore connected. Take any connected loopless cubic quotient and join each adjacent pair by fifteen wires per quotient edge, using all forty-five ports at every site. All the preceding hypotheses hold. One may instead join the same forty-five-port pieces over any 42-edge-connected loopless 45-regular quotient. The starting bipartite quintic graphs of arbitrarily large fixed cyclic width exist by the [high-girth expander construction](BOUNDED-INTERFACES-AND-STRICTLY-LINKED-BIPARTITE-PIECES.md#bounded-physical-replacements-for-full-leaves).

Start from $`K_{5,5}`$ on $`a_1,\ldots,a_5`$ and $`b_1,\ldots,b_5`$. Replace $`a_1b_1,a_2b_2`$ by $`a_1a_2,b_1b_2`$ and open $`a_3b_3,a_4b_4`$ to make four ports. The piece has a triangle, $`s_B=1`$ and $`p_B\ge8`$. On a cyclic split the smaller shore has three to five vertices. A three-vertex cyclic shore contains a monochromatic edge with two degree-five endpoints, giving ordinary boundary at least $`5+5+4-6=8`$. For four or five vertices the old complete bipartite graph had width at least twelve, and at most four old edges were removed. Wire arbitrarily many copies over any connected loopless four-regular quotient, using a bijection between the four incidences and the four distinct port owners at each site. Every resulting simple quintic graph has circular flow number at most $`20/7`$. If the quotient is four-edge-connected, so is the physical graph: a cut splitting a piece already costs at least four ordinary edges, and any remaining nontrivial cut is a quotient cut.

For a fixed balanced signed piece the intrinsic inequalities $`3|\Delta(X)|\le|\delta_B(X)|`$ on all shores are also necessary if every wiring must work at every prescribed phase. Join two copies port for corresponding port with equal phases. A shore consisting of the same $`X`$ in both copies has exactly twice its original ordinary boundary and twice its signed imbalance. A failed local inequality therefore excludes that phase assignment in this physical wiring. Other sign assignments can still give full flows. Whether every quintic minimum counterexample admits a decomposition meeting (NW1) remains open.

The [exact verifier](verify_signed_quintic_piece_networks.py) checks the ordinary shore inequalities and the cyclic width of the illustrated piece, realizes every choice of chamber signs by integer orientations on a physical network, and tests the seam-current cut inequalities for a bipartite piece at the corners of its balanced boundary cube.
