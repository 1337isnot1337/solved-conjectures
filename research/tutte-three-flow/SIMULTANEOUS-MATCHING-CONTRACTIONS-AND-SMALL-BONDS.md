# Lifting simultaneous matching contractions across sparse bonds

Let $`G`$ be a loopless four-edge-connected quintic multigraph, let $`M`$ be a matching of at most $`m`$ edges, and let $`2\le r<3`$. Set $`\delta=3/r-1`$. If no two edges of $`M`$ lie on a common physical bond of width at most

```math
                      W=\lceil4m/\delta\rceil+5m,              \tag{MC1}
```

then a circular $`r`$-flow on $`G/M`$ implies a nowhere-zero three-flow on $`G`$. The proof may change the currents on edges of the quotient. More generally, the attainable endpoint outdegrees factor exactly over groups of matched edges linked by relatively small bonds. This gives an all-size lifting criterion and a stronger width bound for existence alone.

## Combining the endpoint prescriptions

Write $`H=G-M`$, assume initially that $`H`$ is connected, and put $`Q=G/M`$. Retain loops of $`Q`$ with their original incidences distinguished. The [circular rounding argument](NESTED-CUTS-FROM-CONTRACTING-A-TWO-EDGE-PATH.md#rounding-the-circular-flow) supplies a modulo-three orientation $`D`$ of $`Q`$ with at least $`\delta`$ times the width of every cut directed each way. In particular it is strongly connected. Give $`H`$ the same directions, and write $`b^0`$ for its integer outdegrees. Fix the quotient integer outdegrees from now on. At an edge $`i=u_iv_i\in M`$, write $`q_i=b^0(u_i)+b^0(v_i)`$. An assignment $`b`$ keeps this pair total and leaves every unmatched vertex unchanged. Its coordinate at $`i`$ is $`b(u_i)`$. Call an assignment attainable if some orientation of $`H`$ has exactly these outdegrees.

The total of $`b`$ is $`|E(H)|`$. The integer orientation criterion is $`b(S)\ge |E(H[S])|`$ for every $`S`$, where $`b(S)=\sum_{x\in S}b(x)`$. Indeed each edge must be assigned one tail slot at an endpoint, and these are exactly the Hall inequalities for that assignment. A failure can be witnessed with both shores connected in $`H`$. First take a violating connected component of $`S`$. Put $`f(Y)=b(Y)-|E(H[Y])|`$. Then $`f(Y)+f(V\setminus Y)=|\partial_HY|`$. Since $`f`$ adds over distinct components, some complementary component $`C`$ has $`f(C)>|\partial_H C|`$. Its complement violates and is connected, as each other complementary component meets the connected original shore by an edge. Thus $`B=\partial_G(V\setminus C)`$ is also a bond in $`G`$.

Take a violating bond shore $`S`$ constructed this way. Write $`k=|B\cap M|`$, and for each split pair let $`a_i`$ be its endpoint in $`S`$. Only these pairs change the sum of outdegrees on $`S`$. The unfolded orientation has outgoing cut count

```math
 o_D(S)=b^0(S)-|E(H[S])|<\sum_{i\in B\cap M}(b^0(a_i)-b(a_i)).
```

Remove all $`a_i`$ from $`S`$ to obtain a shore $`S'`$ consisting of whole pairs and unmatched vertices. Removing $`a_i`$ increases the outgoing count by at most its indegree $`4-b^0(a_i)`$ in $`H`$. Consequently $`o_D(S')<\sum_i(4-b(a_i))\le4k`$. On the quotient the rounding inequality now gives $`|\partial_Q S'|<4k/\delta`$; the same comparison holds if $`S'`$ is empty. Returning the $`k`$ quintic vertices changes physical width by at most $`5k`$. In particular

```math
                         |B|<(4/\delta+5)k.                    \tag{MC2}
```

Here and below candidate coordinates are taken from actual projections, so their individual outdegrees lie between zero and four.

Form an auxiliary graph on $`M`$ by joining any two members of $`B\cap M`$ whenever the original bond $`B`$ satisfies (MC2). The entire attainable relation is the Cartesian product of its projections onto the connected components of this auxiliary graph. Indeed, choose independently one actually attained tuple on each component and combine them into $`b`$. If the combined tuple fails, its witnessing bond satisfies (MC2). All of its split pairs belong to one component. An orientation witnessing the chosen projection on that component has exactly the proposed sum of outdegrees on the shore, as every other matched pair contributes either its fixed total or zero. This contradicts the violation. If the bond splits no pair the baseline already passes the test. This proves equality in the product statement, including components of arbitrary order.

Under (MC1) every component is a singleton. Also $`H`$ is connected automatically. Otherwise $`M`$ contains a bond of $`G`$, and four-edge connectivity gives at least four matched edges on that bond of width at most $`m`$. Thus all individually attainable coordinates combine. Each coordinate takes every integer between its extreme attained values. To see this, compare any two orientations with these quotient outdegrees. Their difference decomposes into edge-disjoint directed cycles of the first quotient orientation. Reversing these one at a time changes a specified split coordinate by at most one, including reversal of a loop formed by contraction.

Each interval has more than one value. A physical $`u_i`$–$`v_i`$ path in $`H`$ becomes a closed trail in $`Q`$ and has nonzero unfolded divergence at $`u_i`$. Since directed cycles of a strongly connected orientation span its real cycle space, one directed simple cycle has nonzero unfolded divergence there. Reversing it changes the coordinate by one while keeping every quotient outdegree. [Cycle reversal and the single-edge case](CYCLE-REVERSALS-AND-FOUR-EDGE-CONNECTED-REWIRINGS.md#the-affine-span-at-prescribed-outdegrees).

At a degree-four endpoint in $`H`$, zero ternary divergence occurs exactly at outdegree two. Choose any individually attainable outdegree different from two at each specified endpoint. The product gives an orientation realizing them all. Each partner has the opposite nonzero ternary divergence because the quotient vertex is balanced. The unique nonzero current on each deleted matching edge restores both endpoint equations. This proves (MC1).

Given the auxiliary components, the product also gives a constructive test for a lift with these fixed quotient outdegrees. To test one tuple on a component, contract the other marked pairs in $`H`$, impose their fixed totals on the contracted vertices, and use the edge-to-tail matching test on this partially contracted graph. Each quotient loop uses one slot at its vertex, and its original incidences can be oriented either way on unfolding. For a component of size $`t`$ there are at most $`4^t`$ tuples with nonzero ternary divergence at every marked endpoint. Test these independently on each component. If each has a successful tuple, the product theorem and one last edge-to-tail matching on $`H`$ construct the physical orientation. This tests the fixed quotient outdegrees; a different quotient orientation may give a different test.

One can run the test without listing bonds or knowing the components. Begin with singleton groups and find a realizable good tuple on each group, contracting all other pairs for that test. If a group has none, the fixed-outdegree lift is impossible. Otherwise combine the group tuples and apply the full matching test. On failure a minimum cut in the slot assignment network gives a violating vertex set; the component operation above makes it a bond. Its split pairs must meet at least two current groups, since a single group's witness would satisfy the cut. Merge all groups it meets at split pairs and repeat. By (MC2) each merge stays within one true auxiliary component, and each failure strictly reduces the number of groups. If the largest auxiliary component has size $`t`$, caching unaffected group tests requires fewer than $`2|M|4^t`$ partial-profile matching tests and at most $`|M|`$ full tests when $`M`$ is nonempty. The same bound uses the smaller components defined by (MC3) below.

## A sharper threshold for a physical obstruction

For the same candidate $`b`$, put $`\Psi(S)=f(S)-\delta|\partial_H S|`$. It is nonnegative on every union of whole pairs and unmatched vertices, because $`f`$ there equals the outgoing cut count of $`D`$. At a violating shore it is at most $`-1-\delta(|B|-k)`$. For each split pair write $`a`$ for its inside and $`c`$ for its outside endpoint. We can make this pair whole either by removing $`a`$ or adding $`c`$. If the moved vertex has $`l`$ ordinary edges into the other vertices of the current shore, the change of $`\Psi`$ under removal is $`(1-2\delta)l-b(a)+4\delta`$, at most $`4-b(a)-4\delta`$. Under addition it is $`b(c)-4\delta-(1-2\delta)l`$, at most $`b(c)-4\delta`$. Here $`0<\delta\le1/2`$. Each bound holds regardless of earlier moves. Using the cheaper move at each pair proves

```math
 \delta |B|\le\sum_{ac\in B\cap M}\min\{4-b(a),b(c)\}-1-3\delta k . \tag{MC3}
```

Thus the product theorem still holds if the auxiliary graph uses only bonds with $`|B|\le(4k-1)/\delta-3k`$. For lifting alone the coefficient four can be replaced by three. The modulo-three equation at the degree-eight quotient vertex gives $`q_i\in\{1,4,7\}`$. At total four, the nonsingleton coordinate interval in $`[0,4]`$ contains one or three. Choose such a value, so both endpoints are good and the summand in (MC3) is at most three whichever end lies inside. At total one or seven both endpoints are automatically good and the summand is at most one. A violation involving at most one split pair is impossible by individual attainability. We conclude that a matching of **any cardinality** lifts a circular $`r`$-flow in existence whenever every physical bond with $`k=|B\cap M|\ge2`$ satisfies

```math
                            |B|>(3k-1)/\delta-3k.               \tag{MC4}
```

This condition also ensures connectivity of $`H`$: a bond lying in $`M`$ would have $`|B|=k\ge4`$, and $`(3k-1)/\delta-3k\ge3k-2\ge k`$. For $`|M|\le m`$ the sufficient uniform conflict width for existence is therefore $`\lfloor(3m-1)/\delta-3m\rfloor`$.

## A linear family of simultaneous contractions in a minimum

Let $`G`$ now be quintic of order $`n`$ and globally vertex-minimum among four-edge-connected multigraphs without a three-flow. Fix $`m\ge1`$ and $`0<\varepsilon\le1`$, put $`r=3-\varepsilon`$ and use $`\delta=\varepsilon/(3-\varepsilon)`$ in (MC1). Make two physical edges conflict when they share a vertex or lie on a common bond of width at most $`W`$. By the [bounded terminal-bond theorem](BOUNDED-CONTRACTION-MINORS-FOR-TERMINAL-BONDS.md), each edge belongs to at most $`B_W`$ such bonds by taking its endpoints as terminals. It conflicts with at most $`d=8+(W-1)B_W`$ other edges. A greedy choice gives a matching of at least $`5n/[2(d+1)]`$ edges. For **every** nonempty subset $`F`$ of this matching with $`|F|\le m`$,

```math
                        3-\varepsilon<\phi_c(G/F)\le3 .        \tag{MC5}
```

The lower bound follows from (MC1) since $`G`$ has no three-flow. The circular minimum is attained by compactness for each of the finitely many possible orientations. The quotient is smaller and remains four-edge-connected, so global minimality supplies the upper bound after discarding and then restoring any loops. Among all $`m`$-edge subsets, at most $`O_{m,\varepsilon}(n^{m-1})`$ contain a conflicting pair: choose one of $`O(n)`$ such pairs and then the other $`m-2`$ edges. Every other subset and every nonempty part of it obey (MC5). For $`m=1`$ the single-edge contraction theorem gives equality at three. For $`m>1`$ (MC5) gives a lower bound at each fixed $`\varepsilon`$ for the matching constructed at that $`\varepsilon`$.

## The perfect-matching specialization and its limitation

If $`M`$ is a perfect matching, $`G/M`$ is Eulerian and has a circular two-flow. Thus $`\delta=1/2`$ and (MC4) says that a failed lift needs a physical bond with $`|B|\le3|M\cap B|-2`$. Equivalently, $`3|M\cap B|\le |B|+1`$ on every bond suffices. The extra one drops out by parity because $`G-M`$ is four-regular. Every cut is the edge-disjoint union of bonds: remove a bond contained in the cut and use symmetric difference to obtain a smaller cut, iterating until empty. Thus requiring this inequality on bonds is equivalent to requiring $`3|M\cap \partial S|\le|\partial S|`$ on every cut.

The [earlier theorem on opposite signs at every pair](INDEPENDENT-PAIRS-OF-QUINTIC-DIVERGENCE-SIGNS.md#2-an-exact-condition-when-the-pairs-cover-the-graph) identifies this condition with extension of **every** paired divergence choice. More explicitly, choose signs $`\sigma=\pm1`$ opposite at the endpoints of each matching edge. Direct each such edge from positive to negative and require ordinary outdegree $`2+\sigma(v)`$ in $`G-M`$. The orientation criterion for this specific choice is exactly

```math
                 2\left|\sum_{v\in S}\sigma(v)\right|
                   \le |\partial_G S|-|M\cap\partial_G S|
                   \qquad(S\subseteq V(G)).                  \tag{MC6}
```

Indeed the required ordinary divergence is $`2\sigma(v)`$, and the missing matching incidence adds $`\sigma(v)`$ to give a ternary orientation. The largest absolute sign sum on a given shore is its number of crossing matching edges. Thus the uniform cut criterion guarantees (MC6) simultaneously for every choice, even with the stated directions of the matched edges. The vector assigning weight $`1/5`$ to every edge is a fractional perfect matching: its vertex sums are one, and every odd cut of a four-edge-connected quintic graph has odd width at least five. Finding a single integral matching satisfying all the cut upper bounds requires more than these fractional conditions.

Indeed every perfect matching in a simple quintic graph of girth at least five has a physical bond with $`k\ge1`$ and $`|B|\le(3-2/15)k`$. Contract the matching. The resulting eight-regular graph is simple: parallel edges would form a triangle or a quadrilateral in the original graph. Its $`2n`$ edges have a greedy matching of size $`s\ge2n/15`$, since an edge excludes at most fifteen edges including itself. Select one endpoint of each original matched pair. For two contracted vertices joined by a greedy matching edge, couple the two uniform selections so that the corresponding original edge does not cross the selected cut. Make the choices independent between these blocks and at the remaining vertices. Every other ordinary edge crosses with probability one half, since the quotient is simple. All $`n/2`$ original matching edges cross, so some cut has width at most $`3n/2-s/2\le(3-2/15)n/2`$. Its disjoint bond decomposition contains a bond with at least one matching edge and the claimed ratio. This quantifies the limitation of demanding success for all signs. A single choice satisfying (MC6) still suffices.

## Endpoints of higher degree and connected blocks

The product argument only uses degrees of the matched endpoints. If their residual degrees in $`H`$ are at most $`d`$, inequality (MC2) becomes $`|B|<(d/\delta+d+1)k`$. The circular rounding, connected-shore reduction and directed cycle reversal are unchanged. For residual degree $`h`$, the bad outdegrees form just the residue class $`2b\equiv h\pmod3`$. A directed simple cycle changing the coordinate by one escapes this class. Thus, for any connected $`H`$, absence of a physical bond splitting two or more pairs at the indicated relative width again gives a nowhere-zero three-flow; arbitrary degrees away from the matched endpoints are allowed.

There is a corresponding product theorem for arbitrary disjoint connected vertex blocks $`K_i`$. Contract them to form $`Q`$, remove their internal edges to form $`H`$ on the original vertices, and assume $`H`$ is connected. Fix the integer outdegrees of a quotient orientation with both directions at least $`\delta`$ times every cut width. The coordinate at a block is now its entire vector of ordinary outdegrees, with fixed total. For a physical bond $`B=\partial_G S`$ that splits $`K_i`$ let

```math
 t_i(S)=\min\left\{\sum_{x\in S\cap K_i}\deg_G(x),
                     \sum_{x\in K_i\setminus S}\deg_G(x)\right\}.
```

Join the split blocks in one auxiliary component whenever $`|B|<(1+1/\delta)\sum_i t_i(S)`$, summing over the split blocks. The attainable joint outdegree vectors are exactly the product of their projections on these components. To see this, let $`A_i=S\cap K_i`$ at a violating bond shore in $`H`$, also a bond shore in $`G`$. The baseline outgoing count is strictly less than $`\sum_i(b^0(A_i)-b(A_i))`$. If we remove $`A_i`$ the increase in outgoing count is at most its sum of ordinary indegrees. Combined with this block's baseline difference the contribution is at most $`\sum_{x\in A_i}(\deg_H(x)-b(x))`$. If we add $`K_i\setminus A_i`$ instead, the increase is at most its sum of ordinary outdegrees; the fixed block total bounds the combined contribution by $`b(K_i\setminus A_i)`$. For each block move the side with smaller physical degree sum. On the resulting union of whole blocks and unmatched vertices, the outgoing count is strictly below $`\sum_i t_i(S)`$, and returning the moved vertices changes physical width by at most the same sum. Applying the quotient cut inequality proves the displayed threshold. The projection argument of (MC2) gives the product. Extending a chosen block profile through its internal edges is a separate local condition; for matched pairs the preceding cycle reversal supplies such profiles.
