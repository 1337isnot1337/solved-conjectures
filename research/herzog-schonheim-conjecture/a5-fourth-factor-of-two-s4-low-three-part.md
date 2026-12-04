# Close the S₄ action at 3-part 3 and 9

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-2 branch with $`N\cong A_5^k`$, $`Q=G/N`$ of order $`16\cdot3^a5^b`$, and an index-4 action image $`S_4`$, the cases $`a=1,2`$ are impossible. This includes both the universal and the half-slice shapes of index 8. There is no bound on $`b,k`$. Other action images and larger 3-parts are not addressed.

The [previous reduction](a5-fourth-factor-of-two-s4-action.md) forces 4,6,8. It gives the exact upper pool
```math
P=\{4\}\cup6D_3\cup8D_1,\qquad
w(P)=\frac14+\frac{3015}{836\cdot6}+\frac{2655}{836\cdot12}.
```
Here $`D_j`$ consists of $`2^u3^v5^w`$ with $`u\le j+2(v+w)`$. At 3-part $`3^a`$ remove the tail $`v>u+w+a-1`$, now writing $`d=2^u3^v5^w`$ for the **global** index $`d`$. This tail has mass $`9/(28\cdot3^a)`$, as in the previous reduction (which writes its tail in exponents of $`d/2`$). No other family is excluded in the calculation, including the $`6\cdot5^j`$ family.

## The finite calculation

The [exact standalone checker](check_s4_low_three_part.js) keeps the full infinite reciprocal bound and only reasons about the membership of indices at most 300. The sum from unexamined indices above 300 is never discarded or approximated. The initial excess is $`w(P)-9/(28\cdot3^a)-1`$, which is about $`0.00858681`$ for $`a=1`$ and $`0.08001538`$ for $`a=2`$.

For each of the four index-4 subgroups of $`S_4`$ the checker translates the index-4 anchor to the subgroup itself, and tries each allowed projection type of the index-8 part. It generates all subgroups by adjoining generators to previously generated subgroups and then generates all their left cosets. A domain for $`d`$ consists of projected cosets of index $`h\in\{4,6,8,12,24\}`$ missing the anchor, with $`h\mid d`$. The relative slice index is $`r=d/h`$. Factoring $`r=t\ell`$, the projected relative index $`t`$ in $`T=K/N`$, where $`S_4=G/K`$, must have $`v_2(t)\le1`$ and $`v_3(t)\le a-1`$. The remaining kernel index $`\ell`$ must satisfy the $`A_5^k`$ index monoid inequalities $`\max(0,v_3(\ell)-v_5(\ell))\le v_2(\ell)\le2(v_3(\ell)+v_5(\ell))`$. The checker retains the option if at least one factorization satisfies these conditions; it does not assume a bound on the 5-part of $`T`$. It also enforces the forced index-6 projection type $`h=6`$.

In any state, a branch placement of an index consumes local density $`1/r`$ at each point of its projected coset. Against that placement the checker rejects a subsequent option if:
1. The projections intersect and their relative indices are coprime, or
2. Its density plus the densities of all placed parts at any point exceeds 1.

Both tests are necessary, not assumed sufficient. Every remaining empty domain proves an omission and subtracts $`1/d`$ from the excess. If a mandatory index 6 or 8 has empty domain the branch ends immediately. A negative excess also ends the branch. If $`1/d`$ exceeds the residual excess, that index is mandatory; otherwise the checker can choose an index and consider both its omission and every placement in its current domain. A consumed row is deleted, so no deduction is counted twice. All mass and local-density comparisons use integer multiples of a common denominator. A surviving branch after exhausting the finite indices would raise an error.

Observed search counts, including all four index-4 anchors:

- $`a=1`$, projected index 4 for the index-8 part: 964 nodes.
- $`a=1`$, projected index 8: 472 nodes.
- $`a=2`$, projected index 4: 10,756 nodes.
- $`a=2`$, projected index 8: 16,888 nodes.

All four searches end in contradiction. Thus neither index-8 geometry survives for this action at 3-part at most 9. There was no attempt to certify extensions as finite groups or to use a bound on $`|G|`$; the search certificates consist of necessary projection constraints and an infinite reciprocal majorant.

**Remaining scope.** The next pure-2 checks need either larger 3-parts or other degree-four images. The full Herzog–Schönheim conjecture has not been resolved; see the [prior-art audit](quotient-intersection-bound.md). No reservation or PR.
