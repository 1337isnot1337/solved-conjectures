# Two necessary odd anchors in the pure-two next-index omissions

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-two branch at quotient 2-part 128, if global 64 is missing in the Klein-four image, or global 32 is missing in the dihedral image, then 12 and some higher pure-even index (2\cdot3^s, s\ge2), must occur. This is not a proof that 64 or 32 is mandatory.

Use the [previous pure-two checker and index-16 result](a5-seventh-factor-of-two-pure-two-force16.md), including actual 32 in the Klein-four case and the [uniform ray exclusions](a5-regular-pure-two-uniform-exterior.md) for the known anchors (8, 16 and 32 in the Klein-four case; 8 and 16 in dihedral).

The [conditional checker](check_pure_two_128_next_anchor_conditional.js) processes indices through 750 with the same local criteria and credits the full infinite tail. It retains the old upper envelope `{4} ∪ 6D_6 ∪ 8D_4`. It subtracts the next-index omission and the correct known five-ray debits. In the no-12 experiment it subtracts 1/12 and omits row 12. In the experiment with 12 present but no higher pure-even row, it subtracts the same reciprocal mass 1/12 for the whole tail of (2\cdot3^s) from (s=2) onward and omits all those rows.

| Image | Next index absent | No 12 | No higher pure-even row |
|---|---:|---:|---:|
| Klein four | 64 | 22 nodes | 64 nodes |
| Dihedral | 32 | 15 nodes | 69 nodes |

These four experiments exhaust the necessary local options. The unresolved mode has both 12 and a higher pure-even row, which is suitable for invoking the opposite-domain argument for F6; the experiments here do not dispose of that mode.
