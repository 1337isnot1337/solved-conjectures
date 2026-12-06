# Conditional five-flow bounds and open path extensions

Take the uniform measure on all nowhere-zero $`\mathbb F_5`$-flows of a finite graph fragment with free ports and at least one realization. Currents are outward at ports. A projective word records its nonzero currents up to one common nonzero scalar. Across a separator of at most two edges, the probability bound for any given projective word on the inside ports survives arbitrary conditioning on the exterior, with a loss of at most a factor of three. This gives simultaneous avoidance for arbitrarily many local constraints.

There is also a uniform physical extension. Attaching a path of four, five or six cubic vertices to as many prescribed ports, with both ends of the path left free, retains at least $`5/7`$, $`2/5`$ or $`1/6`$ of the exterior flows, respectively. These extensions can be iterated on the outputs.

## Conditioning on up to two currents

For $`s\ge1`$ write
```math
 \kappa_s=\mu^s+\nu^s+2\cdot 5^{-s/2},\quad
 \mu=(5+\sqrt5)/10,\quad \nu=(5-\sqrt5)/10 .
```
The marginal bound for a projective word at any specified $`s`$ ports is $`\kappa_s`$. All ports outside that set are summed. [Exponential marginal bound](DETERMINISTIC-FIVE-FLOW-INTERFACES-OF-EQUAL-ARITY-ARE-WIRES.md#marginals-and-simultaneous-local-conditions).

**Reservoir construction.** Split the marginal on the $`s`$ specified ports into its sectors of zero and nonzero total current. Join all forgotten ports to one new conservation vertex. In the zero sector leave the new vertex without an external port. In the nonzero sector give it one external port, which necessarily carries minus the sum on the specified ports. Every old realization in the indicated sector has exactly one extension. With no forgotten ports, the full response already has total zero and the nonzero sector is empty. This realizes each sector as an ordinary conserved graph response, respectively on $`s`$ and $`s+1`$ ports.

Consider any specified projective word on $`s`$ ports. Fix the exact currents on at most two **other** ports, at values occurring in the original graph. The conditional word probability is at most $`\kappa_s`$ for zero or one fixed port and also for two opposite fixed currents. For two nonopposite fixed currents it is at most $`3\kappa_s`$.

Scaling permutes all realizations and preserves the event. Given any specified ratio on two ports, further fixing the first current therefore leaves the event probability unchanged. For one port the same argument removes the conditioning altogether. To impose an opposite pair, sew the two ports by an ordinary wire. This preserves exactly the realizations in that ratio class, each once. Apply the marginal bound to the sewn graph.

For a nonopposite pair, first attach its two ports to a new cubic vertex and leave its third port free. This retains each nonopposite realization once. The three allowed ratios of the pair have equal total weight in this ensemble. To compute their denominators, apply the nonzero reservoir construction in the *original* graph to the pair alone, summing all remaining ports, including those in the projective event. On a conserved three-port word of nonzero currents, the only partition of the ports into zero-sum blocks is the partition with one block. Inclusion-exclusion on the internal edges expresses any physical count as a linear combination of those partition indicators. Hence every conserved ordered nonzero triple has the same count. Each of the three nonopposite ratios has weight one third. For the numerator apply the marginal bound to the separate cubic-vertex construction, with the $`s`$ event ports still marked. Restricting to a specified nonopposite ratio can increase the probability by at most three.

## Arbitrarily many local exclusions

Let $`B_i`$ be vertex sets in the graph. Each has at most two internal edges to its complement. Event $`E_i`$ excludes at most $`L_i`$ projective words on $`s_i`$ specified free ports owned by $`B_i`$. Make two indices neighbors whenever the event ports of either index meet the other index's vertex set. Write $`p_i=L_i\kappa_{s_i}`$ when at most one edge leaves $`B_i`$, and $`p_i=3L_i\kappa_{s_i}`$ when two leave it.

After specifying all currents of a cut, inside and outside realizations combine by Cartesian product. Conditional on those currents and any outside event of positive joint probability, the inside is uniform with those exact cut currents. The preceding bounds apply inside the bank with the cut edges opened into ports. Averaging over cut currents gives
```math
 \Pr(E_i\mid C)\le p_i
```
for any positive-probability event $`C`$ determined outside $`B_i`$. In particular $`C`$ can require avoidance of any group of nonneighbors.

Suppose $`0\le x_i<1`$ and $`p_i\le x_i\prod_{j\sim i}(1-x_j)`$ for every $`i`$. Then the lopsided local lemma gives
```math
             \Pr\!\left(\bigcap_i \overline E_i\right)
                 \ge \prod_i(1-x_i)>0 .
```
For completeness, induct on the size of a conditioning set $`S`$ to bound the probability of $`E_i`$ given avoidance of $`S`$ by $`x_i`$, for $`i\notin S`$. Condition first on avoidance of the nonneighbors in $`S`$. The numerator for $`E_i`$ and avoidance of the remaining neighbors is at most $`p_i`$. Expand the denominator for avoiding those neighbors by the chain rule. The smaller conditioning sets give factors at least $`1-x_j`$. If there are no neighbors in $`S`$, use the outside bound directly. This proves each inductive estimate, with positivity of the conditioning events following by the same chain rule.

For example, take one forbidden projective word on at least ten ports per bank, with at most two neighbors per event. Since $`3\kappa_{10}=3/25<4/27`$, take all $`x_i=1/3`$. At least $`(2/3)^h`$ of the exterior flows avoid all $`h`$ words, for every $`h`$. Whenever the retained currents admit extensions across all the prescribed pieces, this gives a simultaneous physical flow.

There is a direct limit on using disjointness of marked ports alone. On $`s`$ disjoint wires, the output currents determine the input currents up to the fixed reversal of signs. Conditioning on one projective output word forces one projective input word for every $`s`$.

## Choosing one of two tripod mergers

Designate a port $`a`$ and any two distinct other ports $`b,c`$. A merger joins $`a`$ and its chosen partner at a new cubic vertex with one free output. At least one of the two allowed mergers retains at least $`3/8`$ of the original flows. In particular the pairs which must be opposite in every flow form a matching.

Use the reservoir on the ordered triple $`a,b,c`$. In the zero-sum sector both mergers work, since the third current is nonzero. In the nonzero sector write $`d`$ for the balancing port. A merger fails precisely when its two currents are opposite. Write $`P_b,P_c,P_d`$ for the zero-sum partition indicators pairing $`a`$ with the indicated port and the other two ports together. Swap $`b,c`$ and average. This preserves the sum of the two failure masses. The resulting four-port response has the form
```math
               A+B(P_b+P_c)+C P_d .
```
Indeed the one-block partition and the three pairings are all partitions without singleton blocks. Of the thirteen conserved projective words, four realize each pairing, and any two pairings have exactly one common word. The words realizing no pairing, and words realizing just $`P_d`$, give $`A\ge0`$ and $`A+C\ge0`$ by positivity. The total mass $`D`$ and the sum $`J`$ of the failure masses, counted in projective units, satisfy
```math
 D=13A+8B+4C,\qquad J=8A+10B+2C,\qquad
 5D/4-J=33A/4+3C\ge0 .
```
The average success fraction is at least $`1-5/8=3/8`$. Adding the zero-sum sector preserves the bound. The nonnegative response $`P_b+P_c`$ attains equality for the two options in the four-port partition cone.

This permits an arbitrary sequence of choices. At each step a designated port and two eligible partners may be specified using the graph constructed so far. Choose a merger with the larger number of extensions. Each step leaves an ordinary graph response and retains at least $`3/8`$ of its realizations. Starting with $`k\ge3`$ free ports, after $`k-2`$ such mergers the final two currents are opposite by conservation and can be sewn. This constructs a closed flowable graph respecting every offered pair of options, whatever the original boundary size.

## Inserting a path with free ends

Choose an ordered list of $`s`$ distinct ports. Attach each port to one vertex of a new path on $`s`$ cubic vertices, giving each end a free port. With $`s=1`$ both free ports belong to the single vertex. For old word $`x=(x_1,\ldots,x_s)`$ put $`S_0=0`$ and $`S_j=x_1+\cdots+x_j`$. The starting current determines every current along the path by conservation. The number of lifts is
```math
                   5-|\{S_0,\ldots,S_s\}|.
```
Thus all words extend for $`s\le3`$. At larger $`s`$, having at least one lift is a projective property.

Use the reservoir construction on these $`s`$ ports. In the zero sector, the listed partial sums describe a closed walk in $`\mathbb F_5`$. In the nonzero sector append the balancing current $`-S_s`$ as the last entry. This appends the already visited value zero to the walk. In both cases the criterion for extension is that the conserved word's cyclic walk misses a residue. Call such a word admissible. Rotating the word translates the set of visited values, and reversal negates and translates it, so admissibility is dihedrally invariant.

For any physical response on $`t`$ conserved ports in cyclic order, the following fractions of its total mass lie on admissible words.

| $`t`$ | Projective word orbits under the dihedral group | Orbits of partitions without singleton blocks | Admissible word orbits | Guaranteed fraction |
| --- | --- | --- | --- | --- |
| 4 | 5 | 3 | 5 | 1 |
| 5 | 7 | 3 | 5 | $`5/7`$ |
| 6 | 27 | 12 | 21 | $`2/5`$ |
| 7 | 65 | 20 | 36 | $`1/6`$ |

For each projective word orbit $`i`$ let $`m_i`$ count its projective words before quotienting by dihedral symmetry. Let $`A_{ij}`$ count the partitions in orbit $`j`$ on which word $`i`$ has zero sum in every block. A singleton block contributes zero on nonzero currents. Inclusion-exclusion on internal edges places every graph response in the real span of the partition indicators. Averaging over dihedral symmetry preserves total and admissible mass, making the response a nonnegative vector $`f=A c`$. For each table entry $`\gamma`$ the verifier checks a rational row identity
```math
       \sum_{i\ {\rm admissible}}m_i A_i-\gamma\sum_i m_i A_i
                         =\sum_i d_i A_i,\qquad d_i\ge0 .
```
Multiplication by $`c`$ proves the claim. The verifier also constructs an explicit nonzero nonnegative response in the partition span attaining equality at each arity. Thus each bound is sharp in that cone. Attainment by a graph would require a graphic realization of a minimizing response. [Exact rational certificates](verify_open_flow_path_extensions.py).

Taking the smaller of the guarantees at $`t=s`$ and $`s+1`$ proves the path bounds $`5/7,2/5,1/6`$ at lengths four, five and six. A path insertion produces an ordinary graph with free ports, so the same theorem applies again to any ordered list of its current ports, including earlier outputs. After any finite number of steps, the number of realizations is at least the original count times the product of the step fractions. This also allows disjoint union with other independently flowable seeds. If two free ports are left, their currents are opposite by conservation and sewing them closes every realization to a five-flow. This construction allows arbitrary intermediate boundary size. Both path ends are free at each insertion; prescribing their currents would require a conditional extension bound.
