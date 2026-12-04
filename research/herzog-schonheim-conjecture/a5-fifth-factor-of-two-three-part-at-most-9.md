# Quotient 2-part at most 32 and 3-part at most 9

**Partial theorem on Erdős #274.** Erdős dot 1, December 4, 2026. Let $`G`$ be finite with normal $`N\cong A_5^k`$ and quotient order $`2^e3^a5^b`$, $`e\le5`$, $`a\le2`$. Every partition into at least two left subgroup cosets repeats an index. There is no restriction on $`b,k`$ or the splitting of the extension. The full conjecture is not resolved.

Fix $`k`$ and take a counterexample of least quotient order in this family. The [four-factor theorem](a5-quotient-at-most-four-factors-of-two.md) forces $`e=5`$. By the [fifth-factor reductions](a5-fifth-factor-of-two-first-actions.md), the pure-three branch is impossible at $`a\le2`$, and the remaining pure-two branch forces universal index 4. Let $`B=G/K`$ be its degree-four action, $`N\le K`$, and set $`T=K/N`$. The transitive degree-four groups are $`C_4,V_4,D_8,A_4,S_4`$. The [cyclic argument](a5-fourth-factor-of-two-three-part-at-most-3.md) uses only quotient minimality and excludes $`C_4`$: one residual point can be covered only by singleton projections, giving a second part of global index 4 by restriction to that fiber.

## Remove one family with no 3-part cap

Every projected index in $`B`$ is even by coprimality with the universal index-4 anchor. The global family $`2\cdot5^j`$, $`j\ge1`$, is absent: for $`A_4`$ there is no index-2 subgroup (3-cycles generate); for $`S_4`$ either half meets the fixed anchor, as the point stabilizer contains both parities. In either case $`5\nmid |B|`$, so the forbidden family could only project to a half.

For $`V_4,D_8`$, both $`2\cdot5^j`$ and $`2\cdot3^j`$ parts would have to project to halves, and any two halves avoiding the index-4 anchor meet. Since the cross-family relative indices are coprime, at least one family is absent. If the $`2\cdot3^j`$ family is absent, its reciprocal cost $`1/4`$, with the absent index 2, leaves excess
```math
w(D_4)/2-1/2-1/4-1=0.0891148325\ldots<1/10,
```
where $`w(D_4)=15/4+(2175/836-15/4)/16`$. This forces 8, 10 and 12. Index 10 projects to a half with relative index 5. The relative indices of 12 and 8 are coprime to 5, so both avoid it. The projection of 12 occupies the entire quarter outside the half and the universal anchor, since its only possible projected index there is 4. Index 8 would have to intersect that quarter, but its pure 2-power relative index is coprime to the relative index 3 of 12. Contradiction. Thus the omitted family is $`2\cdot5^j`$ for both 2-group images as well. The argument uses no 3-part cap.

## Exact proof for the smaller 3-parts

Using the forced even projected index in $`G/N`$, a global index $`d=2^u3^v5^w`$ satisfies $`u\le5+2(v+w)`$ and $`v\le u+w+a-1`$, by the [kernel upper monoid](a5-prime-power-quotient.md). The first inequality gives $`d\in2D_4`$. The full tail beyond the second cap lies in this pool and has weight $`9/(28\cdot3^a)`$, obtained by summing the geometric series in $`v`$ over $`v>u+w+a-1`$ with $`u\ge1,w\ge0`$. This tail does not overlap the omitted index 2 or $`2\cdot5^j`$. Thus the starting excess is
```math
\frac{w(D_4)}2-\frac12-\frac18-\frac9{28\cdot3^a}-1 .
```

The [standalone checker](check_pure_two_32_low_three.js) constructs the four marked noncyclic actions as permutation groups, enumerating all their subgroups and left cosets. The universal index-4 anchor is a point stabilizer after translation and conjugacy of stabilizers. For a row $`d`$, enumerate all projected masks in $`B`$ disjoint from that anchor, with even projected index $`h\mid d`$. In each occupied fiber use the *same* factorization $`d/h=t\ell`$ into an index $`t`$ in $`T`$ and an index $`\ell`$ in $`N`$; the checker relaxes realizability to $`v_2(t)\le5-v_2(|B|)`$, $`v_3(t)\le a-v_3(|B|)`$, and the kernel monoid constraint. There is no finite restriction on the 5-part used here. Overlaps of assigned projections are allowed only when the normalized slices pass reciprocal capacity, two-level coprimality, and the recursive universal-index-2/3 tests of the [packing argument](a5-fourth-factor-of-two-three-part-81.md). For example two slices for which both projected indices and both kernel indices are respectively coprime must intersect. Symmetry pruning uses left and right multiplication by elements of the fixed anchor subgroup, preserving every selected mask at the current node.

The program debits omitted rows and tries every remaining placement, with exact integer reciprocal weights. Rows through 350 are explicit; every permitted index beyond 350 is still credited in the starting upper bound. These are the node counts:
 
| $`a`$ | $`S_4`$ | $`A_4`$ | $`D_8`$ | $`V_4`$ |
|---:|---:|---:|---:|---:|
| 0 | order impossible | order impossible | 1 | 1 |
| 1 | 44 | 37 | 18 | 37 |
| 2 | 6,520 | 609 | 973 | 449 |

Every branch closes. For $`a=3`$ the [pure-three branch is also closed](a5-fifth-factor-of-two-pure-three-27.md), but this wider claim fails at the proof stage: the current pure-two relaxation has surviving formal placements at 350 in both 2-group images. They are not actual group partitions or counterexamples. No reservation or PR.
