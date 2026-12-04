# Indices 96 and 81 are mandatory in the pure-three branch

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-2-part-32 pure-three branch with a normal $`A_5^k`$, both 96 and 81 are mandatory at unrestricted odd parts. This strengthens the anchor reduction but does not close the full branch.

Use the [mandatory 36 and missing $`18\cdot5^j`$ family](a5-fifth-factor-of-two-pure-three-force36.md). The [checker](check_pure_three_32_force96_81.js) uses the following two refinements inside the top edge $`U`$.

1. Two slices of a part projecting to the whole edge $`U`$ have cosets of the same subgroup in the next degree-three action, by using charts in the index-9 anchor coset. Their projected indices must be equal. In the nonnormal case they in fact share an edge class when both are edges: label the four open points $`0,1,2,3`$, so $`\{0,2\}`$ and $`\{1,3\}`$ correspond to the original index-3 subgroup, and each remaining edge comes from a different subgroup. The second test requires this class agreement. Independent square symmetries in that test are restricted to preserve each class.
2. The nonnormal degree-three action has image $`S_3`$. Its kernel has 2-part at most 8 in the quotient over $`A_5^k`$, not 16. Thus dividing a $`T`$-index $`t`$ by the projected index $`h`$ in that action must leave $`v_2(t/h)\le3`$. The second test also propagates the 2-part bound through each recursive universal-index split: subtract the 2-valuation of the quotient image order, which is 2 or 6 for a half/complement-square and the actual image order for an index-4 action.

If 96 is absent, charge $`1/96`$. With cutoffs through 1,300 and full tail credit, normal/nonnormal counts are 1,940 and 53,073 for the one-eighth exterior, and 849 and 15,789 for the two-sixteenth exterior. This first test only needs refinement 1's equality of indices, not the edge classes.

With 96 mandatory, the [remaining exterior is one sixteenth](a5-fifth-factor-of-two-pure-three-present96.md), and the $`96\cdot5^j`$ family is absent. Suppose 81 absent and charge $`1/81`$. The second test uses both refinements, keeps the full tail above 1,100 and closes in 519 nodes for the normal action and 15,322 for the nonnormal action. Hence 81 is mandatory as well. Neither calculation caps odd exponents. No reservation or PR.
