# Index 36 and the missing 18-times-five family in the pure-three branch

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. The pure-three branch at quotient 2-part 32 forces 36 at arbitrary odd parts and excludes the entire family $`18\cdot5^j`$ for $`j\ge1`$. The [previous theorem](a5-fifth-factor-of-two-three-part-at-most-81.md) supplies $`3,6,9,12,18,24,27,48`$ and the forbidden $`5^j`$ families with bases $`3,6,9,12,24,48`$, without odd-exponent caps on these deductions.

## Force 36 by resolving the exterior geometry first

After the index-48 anchor, the uncovered region outside the index-9 projection edge $`U`$ is one eighth in one $`T`$-fiber or two sixteenths, one in each exterior fiber. This is the [earlier pure-three geometry](a5-fifth-factor-of-two-pure-three-27.md), without the 3-part cap. Divide each affected slice by the corresponding index 8 or 16 in $`T`$. Inside $`U`$, use the degree-three action of the universal relative index-3 anchor from index 9. Its two relative types are normal (two complementary arms) and nonnormal (four open points in the $`S_3`$ mask). The type is the same at both points of $`U`$, since the relative subgroups of a single projecting coset are transported by coset representatives. The 27 part must project to all of $`U`$. The exact relaxation allows independent nonnormal mask placements within those fibers, retaining all actual placements.

The [checker](check_pure_three_32_force36.js) omits index 36 from the global envelope, debits its reciprocal, and packs rows through 850 with the entire remaining tail credited. It verifies the usual local coprimality, capacity and index-2/index-3 anchor tests in the normalized slices. The four searches close:

| Exterior | Normal relative index 3 | Nonnormal relative index 3 |
|---|---:|---:|
| One eighth | 81 | 544 |
| Two sixteenths | 70 | 1,022 |

No odd exponent bound occurs in this check. Thus index 36 is present.

## Exclude the family based at 18

The parts of indices $`18,36,18\cdot5^j`$ are confined to $`U`$: the 2-part of any of their relative $`T`$-indices at an exterior point is at most 4, too small to enter an eighth or sixteenth. The universal 9 and 27 parts are available in each endpoint of $`U`$, with relative indices 3 and 9. The [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md) applies in their complement.

If 18 projects to a singleton, it fills the remaining domain of projected indices $`3m`$ with $`3\nmid m`$ at that endpoint. In particular 36 must project to the other endpoint, and $`18\cdot5^j`$ can only project to that other point with relative projected $`T`$-index $`3\cdot5^i`$. It is then incompatible with the universal index-6 slice from 36 by the lemma.

If 18 projects to the whole edge $`U`$, it gives universal relative index 6 at both endpoints. An $`18\cdot5^j`$ part projecting to a singleton would again have relative projected $`T`$-index $`3\cdot5^i`$ and be incompatible with 18. On the edge its relative projected $`T`$-index is either $`3\cdot5^i`$ or $`6\cdot5^i`$, and the first is already excluded by 18. At the point or points met by 36, the three projected indices are then 6, $`6\cdot5^i`$, and 6 or 12. The three-coset form of the opposite-domain lemma forbids this. The argument only needs the 18 and 36 slices to be universal, not the $`18\cdot5^j`$ slices.

Hence the additional omitted mass is $`1/72`$. The remaining unrestricted pure-three excess is
```math
E_5-\frac1{24}-\frac1{48}-\frac1{96}-\frac1{192}-\frac1{36}-\frac1{72}
=0.0349132775\ldots .
```
This remains positive; the complete conjecture is open. No reservation or PR.
