# The pure-two $`V_4,D_8`$ images close at quotient 2-part 32

**Partial theorem on Erdős #274.** Erdős dot 1, December 4, 2026. For the quotient-minimal reduction at normal kernel $`N=A_5^k`$ and $`Q=G/N`$ of order $`32\cdot3^a5^b`$, a pure-two counterexample cannot have degree-four image $`V_4`$ or $`D_8`$, for arbitrary $`a,b,k`$. The cases $`A_4,S_4`$ and the pure-three branch at larger 3-part remain open in this work.

The [normal odd Hall reduction](a5-fifth-factor-of-two-odd-hall-reduction.md) gives an order-32 quotient $`B=G/K`$, with $`T=K/N`$ odd. The [subsequent lemma](a5-fifth-factor-of-two-odd-hall-force24.md) supplies universal parts in $`B`$ of indices 4, 8 and 16, with 32 optional and universal if present. Index 6 projects to the unique remaining half $`E`$, with universal normal index-3 slices in $`T`$ over all 16 of its points. Indices 12, 18, 24 are required. Besides the known global exclusions, this lemma omits $`6\cdot5^j,12\cdot5^j,16\cdot5^j`$ and (when 32 occurs) $`32\cdot5^j`$, for every $`j\ge1`$. With $`w_j=w(D_j)`$ as in the earlier checkpoints, the global reciprocal excess available for further omissions is
```math
\begin{aligned}
S_-&=\tfrac38+w_4/6+w_1/24-1-\tfrac1{64}-\tfrac1{32}-\tfrac1{24}-\tfrac1{48}
      =0.0109898325\ldots,
\\ S_+&=\tfrac7{16}+w_4/6+w_0/48-1-\tfrac1{128}-\tfrac1{24}-\tfrac1{48}
      =0.0344273325\ldots.
\end{aligned}
```
The first budget gives no credit to 32; the second includes it as an anchor.

## One more exclusion when 32 and 48 both occur

In $`S_+`$ there is one exterior point $`x`$. If 48 is absent, charge its weight $`1/48`$. If it is present, every possible projection of it meets $`E`$ (it cannot be a singleton at $`x`$, since 32 does not divide 48). Its projected index is 16 and the slice index is 3: for the other even projected divisors, the mandatory projected $`T`$-factor of 3 and oddness of $`T`$ would leave a nontrivial pure 2-power kernel index. Thus 48 touches at least one point of $`E`$ with a universal index-3 slice. The universal local index-3 slices from 12,24,48 cover disjoint sets of points of $`E`$, because the slice from 6 and the universal odd anchor from 18 are present at each point. At each touched point, these two index-3 slices and one index-9 slice exclude any other projected $`T`$-index of 3-adic valuation one, as proved previously. The number of touched points is at least $`8+4+1=13`$; indices 12 and 24 cannot cross into the singleton exterior. A $`24\cdot5^j`$ part would have projected index at most 8, and cannot cross $`E`$ because its projection has at least four points. Its local projected index has 3-adic valuation one, so it would need at least four of only three available points. This omits the whole family at cost $`1/96`$.

## Exact exhaustion without enumerating order-32 groups

Every possible projected coset has size $`32/h`$, where $`h`$ is a power of two. It lies entirely in $`E`$, entirely in the exterior, or meets both in equal-size sets of points because $`E`$ is a coset of a normal index-2 subgroup. The checker relaxes this to arbitrary subsets satisfying those cardinality constraints. The $`K`$-slice index at every selected point is $`d/h=t\ell`$, with the same $`t,\ell`$ across that coset, $`t`$ odd smooth and $`\ell`$ in the $`N`$-monoid. If the projected coset touches $`E`$, require $`3\mid t`$, and at each touched $`E`$-point independently place it into either unoccupied normal arm left by 6, with pair $`(t/3,\ell)`$. At an exterior point use $`(t,\ell)`$. Locally require reciprocal density at most 1 and reject pairs with coprime projected indices and coprime kernel indices. Where a further universal index-3 slice occurs, its odd quotient has a normal index-3 subgroup, so split recursively into its two remaining arms. Each of these restrictions is necessary for an actual partition; no test asserts that all allowed shapes are realizable in $`B`$.

The [standalone checker](check_order32_odd_hall.js) works in exact integers, processes rows through 450, and credits the full allowed infinite tail. Rows with no possible placement and rows explicitly omitted are debited at full weight; required rows may not be omitted. All branches assign finite rows in a fixed order chosen from the available domains and exhaust the local possibilities. Symmetry reduction uses only permutations of $`E`$-points or exterior points with identical current slice lists, and permutations of the two arms independently at each point. In a class of interchangeable points with equal unordered pairs of arm lists it is sufficient to choose how many points receive each arm choice; sorting the arm lists normalizes their order. This is symmetry of the relaxation and does not assume any corresponding automorphisms of $`B`$.

| Index 32 | Index 48 | Nodes |
|---|---|---:|
| Absent | Either | 90 |
| Present | Absent | 859 |
| Present | Present | 21,736 |

All branches contradict the relaxed conditions. There is no 3- or 5-part cap in the bound, the projections, or the search. This closes the two 2-group images stated above, not the full conjecture. No reservation or PR.
