# Half-list cactus gains for BEC palettes

**Status:** Exact-threshold structural partial of Bollobás–Eldridge–Catlin. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution, or priority claim.

Use the [rigid/flexible quotient model](https://github.com/1337isnot1337/solved-conjectures/blob/786308084b7134b7c7bd14f67269563a57481367/research/bec-rigid-flexible-gain-palettes.md). The rigid components have balanced potentials, and the internal flexible constraints are satisfied. For an oriented edge between distinct rigid components C and D, let $`T_{CD}\subseteq Q`$ be the combined list of allowed relative multipliers $`z_Dz_C^{-1}`$ in the finite quotient group Q, with the inverse list on reversal.

Suppose the simple contracted flexible graph is a cactus: each of its blocks is a bridge or a simple cycle. On bridges require nonempty lists. On every cycle require each list to have size half of $`|Q|`$. Then the component multipliers exist **if and only if** the following test passes on every cycle:

- If its oriented lists are not all cosets of one common index-two subgroup, the test always passes.
- If they are all cosets of one common index-two subgroup H, the number of lists outside H must be even.

The test concerns the prescribed quotient constraints, not necessity for graph packing. Once the multipliers exist, apply the same compatible-type test and frugal BEC bridge as before. Components with no cycles need only satisfy the bridge condition.

## Half-set products in a finite group

Let A and B each have size half that of Q. Then either $`|AB|>|Q|/2`$, or A and B are cosets of a common index-two subgroup. To see the latter, suppose $`|AB|=|A|`$; it cannot be smaller because it contains a translate of A. Then all right translates $`Ab`$ for $`b\in B`$ are equal. Fix one $`b_0\in B`$. Every $`bb_0^{-1}`$ lies in the right stabilizer H of A, so $`|H|\ge|B|`$. For any $`a\in A`$, the coset $`aH`$ lies inside A, so $`|H|\le|A|`$. Equality implies $`A=aH`$ and $`B=Hb_0`$. The subgroup H has index two and is normal. It is uniquely determined by A, since the right stabilizer of an H-coset is H itself. Conversely two cosets of the same index-two subgroup multiply to a coset of that subgroup.

If $`|X|+|Y|>|Q|`$, every $`g\in Q`$ is in $`XY`$: the sets X and $`gY^{-1}`$ intersect. Thus a product of two adjacent half-sets that grows beyond half becomes all of Q on multiplying by a third half-set. Multiplication by any nonempty set thereafter leaves Q unchanged.

## Cycles and gluing

Traverse a cycle and choose an allowed gain from each oriented list. A compatible phase assignment exists exactly when the product of the chosen gains around the cycle, in order of composition, is identity. This follows by multiplying the equations for the phases, and conversely propagating from an arbitrary starting phase. This identity test is invariant under cyclic rotation of the factors.

If some adjacent pair of lists is not a pair of cosets of the same index-two subgroup, start the product with that pair and its next factor; the product fills Q, so identity is achievable. If every adjacent pair has the common-subgroup property, uniqueness of the stabilizer gives the same subgroup around the entire cycle. The product of lists is one coset of it, containing identity exactly in the even case. This proves the cycle criterion, including noncommutative groups. Reversing a list does not change its coset parity when the common subgroup exists.

A valid assignment in a block is invariant under common right multiplication of its phases. Follow the block-cut tree of each connected component of the cactus, assigning each new block after its parent. Translate its phases on the right so that its unique already assigned cut vertex agrees with the earlier block. All its relative gains stay valid. A bridge with a nonempty list can be assigned in the same way. This proves the global assertion.

## Exact equality beyond the previous degree tests

Take $`s\equiv4\pmod{24}`$, $`L=s+2`$, and sufficiently large s. Use six equal types of size $`r=L/6`$, with $`Q=G`$ cyclic of order six and trivial H in the original coset model. Divide the s red pieces into $`s/4=6k+1`$ rigid components of four pieces each, where $`s=24k+4`$. Within each component use a four-cycle with alternating prescribed gains plus one and minus one. Realize each singleton gain as in the [rigid/flexible construction](https://github.com/1337isnot1337/solved-conjectures/blob/786308084b7134b7c7bd14f67269563a57481367/research/bec-rigid-flexible-gain-palettes.md#rigid-cycles-with-a-flexible-triangle-at-equality), putting a regular bipartite graph of degree $`\lfloor r/10\rfloor`$ in each of the five forbidden type rectangles and no red edges in the allowed rectangles.

Make the contracted flexible graph a chain of $`3k`$ triangles, successive triangles sharing one cut vertex, with distinct cut vertices within any triangle that has two neighbors in the chain. Its maximum ordinary degree is four. Orient each triangle cyclically and give its forward edges the allowed quotient differences one, two, and three modulo six, with reverse list their negatives. Neither list is a coset of the index-two subgroup of the group of order six. Realize these lists as before, using a different original piece for each incident flexible edge of a component and putting degree $`\lfloor r/2\rfloor`$ in each of the three forbidden rectangles. This is possible with four original pieces per component. The cactus test gives the phase labels.

Each contracted edge has forbidden weight three. The contracted multigraph has thickened-triangle blocks; all vertices have multidegree at least six, and its cut vertices have degree twelve. No ordering passes the strict weighted greedy test, and the previous DP-degree certificate does not apply. Thus the group-product information proves a case not detected by those sufficient tests.

Add the same four light red edges per remaining original piece pair, using cyclic role allocation so each vertex has light degree at most six. Its total external red degree is at most $`10\lfloor r/10\rfloor+3\lfloor r/2\rfloor+6<s`$, and each vertex meets at most two rigid, one flexible, and three light neighboring pieces. Put connected internal circulants of degree s minus the actual external maximum in the red pieces. Red then has actual degree s and is connected. The palette is at most seven-frugal and the light test holds for large r. The usual clustered blue example of degree s and external degree $`d=2\lfloor s/200\rfloor`$ satisfies $`4e dt<s`$ at $`t=7`$, giving exact BEC equality $`(s+1)^2=Ls+1`$.

## Audit and prior work

Checked the half-set equality case, the cyclic product ordering, and the right-multiplier gluing at cut vertices. The gain-cycle consistency and its identity-product interpretation are standard [gain-graph ideas](https://www.sciencedirect.com/science/article/pii/0095895689900634); the group product argument is given directly. [Bernshteyn–Kostochka–Pron's multigraph DP-degree theorem](https://arxiv.org/abs/1609.00763) is the earlier comparison, not a prerequisite of the cactus proof. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) provide fixed-slack and bounded-actual-degree results; a written proof of Kun's large-order exact announcement has not been verified. The supplied type-list, cactus, and clustering assumptions remain substantive. No priority claim is made.
