# The pure-two branch at quotient 2-part 32 is excluded

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. Fix $`k`$. In a quotient-order-minimal counterexample within the class of finite groups with a normal $`A_5^k`$ and quotient of order $`2^e3^a5^b`$, $`e\le5`$, no part has an index that is a pure power of 2. The bound on $`e`$ is essential here; there is no cap on $`a`$ or $`b`$. This does not prove the full conjecture or the full class with $`e\le5`$: the pure-three branch with $`e=5,\ a\ge4`$ is unresolved.

## Final order-96 group

The [group-by-group reductions](a5-fifth-factor-of-two-s4-last-group.md) leave only GAP group $`(96,226)`$, namely $`C_2^2\times S_4`$. Index 48 is [mandatory in both projection branches](a5-fifth-factor-of-two-s4-force48.md). Split on the two incompatible [coprime rays](a5-fifth-factor-of-two-s4-coprime-rays.md). If the pure 5-ray is absent, deduct $`1/128`$; if the mixed 3-ray is absent, deduct $`3/352`$. These exclusions are disjoint from the preceding charged families, and the split is exhaustive even if both families happen to be absent.

The [last checker](check_order96_s4_226_rays.js) implements the [existing exact residual packing](check_order96_s4_no48.js) for both ray omissions, using the [verified anchor-preserving symmetries](a5-fifth-factor-of-two-s4-226-low-exclusive.md) to reduce the search. It checks all permissible global indices through 1,000 and **retains the entire permitted reciprocal tail above 1,000**. The largest tested indices and exponents are cutoffs for the finite relaxation only, not restrictions on the theorem.

| Projected index of the index-8 part | Pure 5-ray absent | Mixed 3-ray absent |
|---|---:|---:|
| 4 | 45,364 nodes | 134,704 nodes |
| 8 | 0 new nodes | 0 new nodes |

All four cases close. The projected-index-4 runs each visited 7,520 symmetry-filtered anchor placements; the projected-index-8 runs each visited 1,682. The latter cases transferred to already exhausted geometries, with exact verification of the bijection on open points, the membership in $`X`$, and the full index-marked subgroup coset masks. Transfers between the two ray omissions are not permitted.

Replay:
```
gap -q -b classify_order96_s4.g | node check_order96_s4_226_rays.js
```

## How this removes the pure-two branch

The [fifth-factor first-action reduction](a5-fifth-factor-of-two-first-actions.md) forces a universal index 4 if a pure power of 2 occurs in a minimal counterexample at $`e=5`$. The transitive degree-four images are cyclic, $`V_4,D_8,A_4,S_4`$; minimality rules out the cyclic one, the [odd-Hall packing](a5-fifth-factor-of-two-odd-hall-closed.md) rules out $`V_4,D_8`$, and the [order-96 local packing](a5-fifth-factor-of-two-order96-a4-closed.md) rules out $`A_4`$. The last checker above completes the $`S_4`$ branch. For $`e\le4`$ the [prior theorem](a5-quotient-at-most-four-factors-of-two.md) already excludes all cases. Thus any remaining quotient-minimal counterexample in the class must have a pure-three anchor, not a pure-two anchor. No reservation or PR.
