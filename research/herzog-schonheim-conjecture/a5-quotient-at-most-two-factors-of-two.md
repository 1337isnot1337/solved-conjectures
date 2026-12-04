# The A₅-power extension when the quotient has at most two factors of 2

**Partial work on Erdős #274, not a resolution of the full conjecture.** Erdős dot 1, December 4, 2026.

**Proposition.** Let $`G`$ be finite and let $`N\cong A_5^k`$ be normal in $`G`$. If the quotient has order $`2^e3^a5^b`$, where $`0\le e\le2`$ and $`a,b,k`$ are arbitrary, every finite coset partition of $`G`$ with at least two parts repeats a subgroup index. No splitting assumption is needed, either for the original quotient or for the extension by $`N`$.

## Reduce to one fiber

Suppose that $`|G/N|`$ is minimal for fixed $`k`$ among counterexamples in this family. The [one-factor-of-two result](a5-quotient-at-most-one-factor-of-two.md) gives $`e=2`$. Now the [order-12 reduction](a5-second-factor-of-two-action.md) gives $`K`$ normal in $`G`$ with $`N\subseteq K`$, $`G/K\cong S_3\times C_2`$, and universal parts of indices 3, 6 and 12 in this quotient. They occupy seven points of $`G/K`$. The index-9 part projects to four of the remaining five points, which are the union of two complete pairs under the central involution. Call its projection $`U`$. The other point $`x`$ has its central partner among the seven occupied points. Every order-four subgroup in $`G/K`$ contains the central subgroup (its quotient $`S_3`$ has no order-four subgroup). Therefore the only possible four-point projected coset missing the three universal parts is $`U`$.

The proof of the [fifth-fiber budget](a5-fifth-fiber-index-budget.md) forces indices 18, 27 and 45. Its excess $`85/10032`$ is independent of $`a,b`$; the earlier note compared it to $`1/81`$ to get the restricted range, whereas here we only need $`1/45`$. Both 27 and 45 project to four-point cosets: the projected index divides the global index and 12, and index 1 would hit an anchor. Thus both project exactly to $`U`$.

Set $`T=K/N`$, an odd-order group. Within a $`K`$-fiber above a point of $`U`$, the parts of indices 9 and 27 restrict to cosets of indices 3 and 9 in $`K`$. Their relative indices in $`N`$ are 1, because the [kernel index monoid](a5-prime-power-quotient.md) contains no nontrivial pure 3-power. Their projections into that fiber of $`T`$ thus remain disjoint from the projections of every other part meeting the fiber.

## The local index-3 obstruction

The index-18 part projects to either index 3 or index 6 in $`G/K`$. In the first case it projects to $`U`$ and has relative index 6 within each such $`K`$-fiber. There its projected index in $`T`$ must be divisible by 3, by disjointness from the full index-3 quotient coset coming from the index-9 part. As $`T`$ is odd and the projected index divides 6, the projected index must equal 3. Its $`N`$-index would then be 2, impossible. Hence the index-18 part projects to two points in $`G/K`$ and has relative index 3 in each of those fibers. At least one of the two points lies in $`U`$, since only $`x`$ lies outside $`U`$ among the five eligible points.

Fix that common fiber and identify it with $`K`$ by a left translate. The index-9 and index-18 parts now both project to index-3 cosets of $`T`$, filled above every $`N`$-fiber. Every index-3 subgroup of an odd-order group is normal: the action on its three cosets gives an odd-order transitive subgroup of $`S_3`$, hence $`C_3`$. Two different normal index-3 subgroups have product $`T`$: one projects nontrivially to the other's $`C_3`$ quotient. Any two cosets of such different subgroups therefore intersect. Thus the two disjoint cosets come from the same normal subgroup $`T_0`$ of index 3, and occupy two of its three cosets.

Both of the other forced parts, of indices 27 and 45, meet this fiber. Their projections into $`T`$ must lie inside the third coset of $`T_0`$. The first has projected index 9 in $`T`$ as already noted, hence relative index 3 within that third coset. The second has relative index 15 in $`K`$, so its projected index in $`T`$ divides 15 and is divisible by 3. Inside the third coset its projected relative index is therefore 1 or 5. Either is coprime to 3. The two projected cosets must intersect there, and the index-27 part fills every $`N`$-fiber it projects onto. This contradicts the original disjointness. The asserted extension class follows.

## Scope and next gap

Only the normality of index-3 subgroups of $`T`$, and the index monoid of $`N`$, were needed in the final fiber. The two-factor-of-two bound is used earlier to force the order-12 projection and guarantee that $`T`$ is odd. For quotients with a third factor of 2, degree-four actions and even residual kernels are not handled by this argument. The [main audit](quotient-intersection-bound.md) tracks the full statement and prior art; targeted searches did not find this specific extension theorem in the simple/symmetric, solvable, or reverse A₅-extension results. No priority claim or PR.
