# Prescribed half-flow pairs from odd-factor cut conditions

**A related existence theorem.** [Nikolay Ulyanov, *Graph Puzzles V.6-preview*, Theorem 1.1](https://hexagonmath.org/pdf/2612.09768v1#page=2) reports a nowhere-zero 5-flow for every bridgeless cubic graph of weak oddness at most four. This means some spanning even factor has at most four odd-order components, counting isolates. Existence of a flow does not specify a half-flow pair compatible with a given factor.

**Status.** Restricted theorem for the half-flow-pair approach to Tutte's 5-flow conjecture. Direct written audit only; no independent mathematical review, formal verification, or priority claim. This does not improve the best edge-connectivity threshold for the ordinary 5-flow statement.

## Theorem

Let $`G`$ be a finite cubic graph with a prescribed 2-factor $`\mathcal F`$ having $`r`$ odd cycles. If $`r=0`$ a compatible half-flow pair exists. If $`r>0`$, assume that every cut separating some whole odd cycle of $`\mathcal F`$ from another whole odd cycle of $`\mathcal F`$ has size at least $`5r/2-1`$. Then $`G`$ admits a half-flow pair whose 2-flow support is precisely $`\mathcal F`$. In particular a cyclically $`k`$-edge-connected bridgeless cubic graph admits a half-flow pair whenever $`k\ge 5\omega(G)/2-1`$, where $`\omega(G)`$ is its oddness. The local form of the condition uses only cuts separating two prescribed odd cycles, so does not require a global connectivity assumption.

## A simultaneous routing proof

The number $`r`$ is even: a cubic graph has even order and the sum of factor-cycle lengths equals its order. Select one vertex of each odd factor cycle. Pair the selected vertices arbitrarily and add one virtual edge for each pair. Give original matching edges the group value $`(0,1)`$ in the Klein group, and give virtual edges the same value. Along each factor cycle alternate $`(1,0)`$ and $`(1,1)`$, choosing the unique equal consecutive pair of signs at the selected vertex of each odd cycle. At every ordinary factor vertex the two factor edges sum to $`(0,1)`$; at each selected vertex their sum is zero and the matching plus virtual edges also sum to zero. Thus we obtain a flow in the Klein group, using involutions so the reference edge direction does not affect this check.

The support of each coordinate is even, so orient its constituent circuits and replace each group-coordinate one by a signed unit. This gives integer 2-flows $`\alpha,\gamma`$ on the augmented graph, with $`\alpha`$ supported precisely on $`\mathcal F`$. Put $`\beta_0=2\gamma`$ and orient each of the virtual edges in the sign of its $`\gamma`$. Removing the virtual edges leaves $`\beta_0`$ to be corrected: send two additional units from each virtual tail to a virtual head, with correspondence between tails and heads unrestricted. As $`\alpha`$ vanishes on virtual edges it is already a flow on the original graph.

In a directed correction network, every factor edge has both darts available with capacity one. Every matching edge has just the dart in the direction of $`\gamma`$, with capacity one. This is safe: a factor edge starts with value $`0`$ or $`\pm2`$, and its net correction is at most one in absolute value; a matching edge starts at $`\pm2`$ and can only increase its absolute value to at most three. If both darts of one factor edge are used, their corrections cancel. Unit integral capacities will give integer corrected values.

For a set $`X`$ of vertices, let $`d`$ be the number of virtual darts leaving $`X`$ minus the number entering, so the demanded net correction out of $`X`$ is $`2d`$. Let $`f`$ be the number of factor edges crossing the cut, $`s`$ the outward signed sum of $`\gamma`$ on these edges, and $`m_+,m_-`$ the counts of real matching darts in the respective outward and inward directions. Conservation of $`\gamma`$ in the augmented graph gives
```math
s+m_+-m_-+d=0,\qquad |s|\le f .
```
Write $`c=f+m_++m_-`$ for the size of the original cut. Its outward correction capacity is
```math
f+m_+=\frac{c+f-d-s}{2}\ge \frac{c-d}{2}.
```
Only positive $`d`$ matters.

If one side contains no whole odd factor cycle, each selected vertex on that side lies in a different odd cycle meeting both sides. The number $`f`$ of factor edges crossing is at least twice the number of those vertices, hence $`f\ge2|d|`$. The factor darts alone suffice. Otherwise two prescribed odd cycles are separated. The hypothesis gives $`c\ge5r/2-1\ge5d-1`$ since $`d\le r/2`$. The above capacity, an integer, is then at least $`2d`$ by rounding upward. This proves every directed supply cut condition. Integral max flow, with an extra source and sink to represent the two units of each terminal supply or demand, finds the simultaneous correction. Add it to $`\beta_0`$ on original edges. The resulting $`\beta`$ is conserved and has $`|\beta|\le3`$; on matching edges its magnitude is at least two. Therefore $`(\alpha,\beta)`$ is a compatible half-flow pair. When $`r=0`$ omit virtual edges and the correction entirely.

## A sharper instance-specific certificate

For the particular augmented orientation, the necessary and sufficient condition for this correction scheme is $`f+m_+\ge2d`$ at every cut with $`d>0`$. This is an exact max-flow test, not a necessary condition for all half-flow pairs. A sufficient certificate using fewer details of $`\gamma`$ is: at each cut with $`d>0`$, either $`f\ge2d`$ or $`c\ge5d-1`$. One can vary the chosen marked vertices, the arbitrary pairing, and the Eulerian orientation of the $`\gamma`$-support. Finding choices that always pass such a test is not established.

## Full residual capacities, including other rational pair parameters

The unit correction uses only a conservative residual network. More generally for $`t=p/q`$, start with $`q\gamma`$. On a factor dart of sign $`\gamma(d)\in\{-1,0,1\}`$ give outward capacity $`p+q-q\gamma(d)`$. These are the exact capacities under the interval $`[-(p+q),p+q]`$, and simultaneous use of both darts merely subtracts their uses when forming the final edge value. On each original matching edge keep its initial sign and permit an increase of at most $`p`$ in that direction. Deleting a virtual edge now demands $`q`$ units of correction instead of two. We are not allowing matching-edge sign reversals in this residual test.

With the previous cut notation, the exact outgoing capacity is
```math
p(f+m_+)+q(f-s)=\frac p2(c-d)+\left(\frac p2+q\right)(f-s).
```
By integral max flow, this fixed-orientation correction exists exactly when
```math
p\,c+(p+2q)(f-s)\ \ge\ (p+2q)d
```
for every cut with positive $`d`$. In particular for a half-flow pair this is $`c+5(f-s)\ge 5d`$. The $`f-s`$ term is nonnegative, and tracks the factor darts that were partially unused or ran against the demand. It can be used in place of a uniform connectivity bound; applying only the coarser unit capacities gives the simple theorem above. This is an exact certificate for the chosen baseline and no-matching-sign-reversal restriction, not a characterization of all pairs.

## Research context

- [Gáborik, New approaches to nowhere-zero flow problems, Chapter 5, Theorem 5.1](https://www.dcs.fmph.uniba.sk/diplomovky/registracia/getfile.php/New_approaches_to_nowhere_zero_flow_problems.pdf?fid=996&id=546&type=application%2Fpdf#page=39). There the one-virtual-edge, two-dart correction proves existence for oddness two. The new step here is simultaneous multi-terminal routing for arbitrarily many odd cycles, with an exact supply-cut criterion and a uniform connectivity consequence for the stronger half-flow pair.
- [Steffen, Tutte's 5-flow conjecture for highly cyclically connected cubic graphs](https://doi.org/10.1016/j.disc.2009.03.014) obtains ordinary nowhere-zero 5-flows under the weaker journal threshold $`5\omega/2-3`$. [Mazzuoccolo and Steffen](https://arxiv.org/abs/1412.5398) prove an additional ordinary 5-flow result at oddness four. The present theorem is not claimed as an improvement of either ordinary 5-flow theorem.
- [The half-flow-pair paper](https://arxiv.org/html/2510.22234) and [Rajník's workshop statement](https://arxiv.org/html/2511.02892#S6) give the stronger conjecture and its implication. Primary-source searches for a general oddness/connectivity half-pair theorem found the oddness-two thesis result, but no matching multi-terminal statement. No priority guarantee.
