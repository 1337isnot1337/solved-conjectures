# Index 144 is mandatory in both remaining 96-absent reductions

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. The global part of index 144 must occur without 96, both in the order-192 Hall quotient and in the order-576 $`A_4`$-exterior quotient.

* In order 192 use [the full-tail check](check_pure_three_order192_without96_force144.js) at cutoff 1500. It includes the [new 54-ray and relative-27 deductions](a5-sixth-factor-of-two-pure-three-order192-force54-72.md), plus the [index-36 ray and relative-nine rule for projection index 12](a5-sixth-factor-of-two-pure-three-order192-exclude-rays36-and96.md). The four searches exhaust 630, 4401, 1601, and 14804 nodes in the order (one normal, one nonnormal, two normal, two nonnormal).
* In order 576 use [the exact exterior A4 check](check_pure_three_order576_force144.js) at cutoff 1550, with the [new mandatory anchors](a5-sixth-factor-of-two-pure-three-order576-first-anchors.md) but without relying on 192. It closes after 532 and 8296 nodes (normal and nonnormal). Once 192 is installed, a singleton of index 144 cannot use the exterior: its normalized index is three and its $`A_4`$ mask would be of index one or three, both forbidden by universal 192. If 144 visits the exterior by a top edge, its normalized index there is six, hence its projected index in $`A_4`$ must be six with both remaining factors trivial. This is the only exterior possibility, since projected index one or three is forbidden and four and twelve do not divide six.

The 96-present order-192 branch is not covered by these checks.
