# Close the S₄ action at 3-part 27

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. With $`N\cong A_5^k`$ normal, quotient order $`16\cdot27\cdot5^b`$, and an index-4 action image $`S_4`$ in the pure-2 branch, both shapes of index 8 are impossible. This extends the [previous exact result](a5-fourth-factor-of-two-s4-low-three-part.md) from quotient 3-part 9 to 27. There is no bound on $`b,k`$; larger 3-parts and other action images are not addressed.

Use the [same mass bound and projected index pool](a5-fourth-factor-of-two-s4-action.md). In particular indices 4,6,8 occur, and the three-part exponent tail is subtracted from the infinite pool. The new [standalone checker](check_s4_three_part_27.js) reasons about indices at most 800, but no part of the infinite reciprocal envelope above 800 is removed. It still checks projected subgroups, coprimality in common fibers, and local mass, using integer arithmetic. The only new rejection rule is the following.

## An index-2 slice gives a stronger coprimality test

If a coset of a subgroup of index 2 occupies half of a fiber, its complement is the other coset of the same normal subgroup. All other slices in that fiber lie in the complement. Their original relative indices $`r`$ are even, and after translation into the index-2 subgroup their new indices are $`r/2`$. Thus any two further slices of relative indices $`r,s`$ cannot have $`\gcd(r/2,s/2)=1`$. This holds for actual slices in $`K`$, the inverse image of the kernel of the $`S_4`$ action, not merely for projections to $`K/N`$. No statement about other index-2 subgroups of $`K`$ is needed.

The checker applies the rule whether it has just encountered the half or already has it at a point. It verifies the same necessary constraints as the previous checker and uses the same exact branch accounting: a row with no compatible placements is absent; a row whose reciprocal exceeds the remaining excess is mandatory; otherwise both omission and every retained placement are tried. A branch that exhausts candidate rows without a contradiction raises an error.

The calculation need only fix one index-4 subgroup in $`S_4`$ by translation and conjugacy. Every subgroup of order six has a unique Sylow 3-subgroup. A nontrivial element of that 3-subgroup is a 3-cycle, whose unique fixed point is also fixed by the normalizer of the Sylow subgroup. Hence a subgroup of order six is the entire point stabilizer, and all four point stabilizers are conjugate. The checker generates them and uses one representative.

The exact run visited 7,927 nodes for the index-8 part projecting to index 4, and 9,514 for it projecting to index 8. Both searches closed, with maximum depth eight. The elementary complementary-half obstruction is enough beyond the previous pairwise checks; no assumption on the distribution of factors of 5 across the quotient is necessary.

**Next gap.** At 3-part 81 the initial finite-tail saving is smaller. The same search rules have not closed that case. The $`A_4`$ and 2-group action images still need separate arguments. See the [main audit](quotient-intersection-bound.md). No full conjecture resolution, reservation, or PR.
