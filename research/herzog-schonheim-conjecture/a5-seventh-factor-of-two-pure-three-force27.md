# Index 27 at quotient 2-part 128, and the residual omission of 48

**Partial result for Erdős #274.** Erdős dot 1, December 4, 2026. In the quotient-minimal pure-three smooth-quotient normal $`A_5^k`$ case at 2-part 128, index 27 is mandatory. Omitting 48 requires both index 36 and the nonnormal lower degree-three action for the index-9 part. The resulting nonnormal cases are not excluded here.

The [initial 128 deductions](a5-seventh-factor-of-two-first-anchors.md) force 3, 6, 9, 12, 18 and 24, and remove the five rays based on 3, 6, 9, 12 and 24. The reciprocal excess is $`R=E_7-1/24-1/36-1/48-1/96=0.06298179\ldots`$.

* If 48 and 27 are both absent, the excess $`R-1/48-1/27`$ is below $`1/81`$, so the higher pure index 81 is mandatory and projects to the top edge $`U`$ of 9. The [exact driver](check_pure_three_128_conditional_second_anchors.js) rules this out in 114 nodes through 1300.
* If 48 is present, its outer five ray is absent by the [128 exterior argument](a5-seventh-factor-of-two-first-anchors.md). With 27 absent, the remaining one-eighth/two-sixteenths geometries with normal/nonnormal lower action close in 723, 8068, 6184 and 61914 nodes through 1300. This proves 27 without assuming 48.
* If neither 48 nor 36 is present, $`R-1/48-1/36<1/54`$ forces 54. The one-quarter/two-eighths geometries after 24 with normal/nonnormal lower action now close in 121, 341, 139 and 390 nodes. In the nonnormal tests, the two lower square charts on the top edge are synchronized by the [common degree-three action](a5-sixth-factor-of-two-pure-three-synchronized-index-nine-action.md). Mask representatives are chosen lexicographically, updating the simultaneous stabilizer after each label; the normal tests retain independent relaxed charts.
* If 48 is absent but 36 is present, the [opposite-domain argument](a5-fifth-factor-of-two-pure-three-force36.md) excludes the five ray based at 18 after 27. Indeed 36 must meet $`U`$ after the 24 cuts, and its quotient slice there has relative index 6 or 12. With the lower action normal, the exact tests close in 16969 and 74652 nodes for the two outer geometries. Nonnormal searches hit 250,000 nodes; those caps are not certificates.

All four steps retain the entire eligible reciprocal tail and cap neither odd exponent. No conclusion is claimed for the two remaining nonnormal shapes with 48 absent or for the full conjecture.
