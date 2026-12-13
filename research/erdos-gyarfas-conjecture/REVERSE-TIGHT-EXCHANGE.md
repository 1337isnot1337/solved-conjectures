# Reverse two-step returns expose longer tight ears

Erdős–Gyárfás research follow-up to [short-ear promotion](SHORT-EAR-PROMOTION.md). Conditional structural argument, self-audited, with no independent review, Lean verification or priority claim. This does not resolve the conjecture.

Let G be a finite simple cubic bipartite graph without dyadic cycles. Among conformal odd K₃,₃ subdivisions of G take a minimum-order one, H. Among all such minimum-order cores with the same nine arm lengths up to branch relabeling, and all their exterior perfect matchings, choose H and M to minimize the total number of alternating three-edge same-arm ears. (Equivalently, one may minimize over all minimum-order cores if the selected one has the stated arm lengths.) Assume every arm length is at least three. The refinement can be made within a fixed arm-length profile because every replacement below preserves it. An alternating ear is **tight** if its length equals the length of its old arm segment.

Consider two short ears A and B on one arm, at starts 0 and 4 after translating coordinates, oriented with the right-colored port earlier (reverse the arm if necessary, keeping the color names). Suppose there is a directed exterior two-arc path B→X→A, where X is a different matching block. The two original ears use positions (0,3) and (4,7). Then:
1. There is no own short ear at start −2 or start 6.
2. At least one of the intervals [−2,7], [0,9] admits a tight nine-edge alternating exterior ear. If the short ear at start 2 exists, there is a tight eleven-edge alternating ear on [−2,9].
A start or interval outside the available arm positions is simply unavailable. The conclusion applies to the raw graph at the old witness.

## The seven-edge exchange

Let the old arm vertices be v_t. The return through X gives the tight seven-edge path
```text
v₀ — L_A — R_A — L_X — R_X — L_B — R_B — v₇.
```
It uses the two nonmatching edges of the reverse excursion in physical reverse order, and the three whole matched pairs. Replacing the old segment [0,7] preserves the arm profile and minimum order. In the new complement the matched pairs are P=(v₁,v₂), Q=(v₃,v₄), R=(v₅,v₆), together with the unaffected old matching. The ranks 1,…,6 on the new arm belong to the six listed exterior vertices. The old pair Q gives a new short ear at start 2: R_A—v₃—v₄—L_B.

The short-ear independence result shows that X cannot already have been an own short-ear block on any arm: it has an edge to A and an edge to B. A and B are private to the arm being switched. Thus no old own short ear on another arm is lost via disappearance of these three blocks. Nor can a new own short ear on another arm arise from P or R: it would require two old chord attachments from the two endpoints of that pair to the other arm. For a nonincident arm this is impossible by the long-corner comparison. For an incident arm, one of the two displaced vertices is opposite in color to the shared branch yet is at least two edges from it; that chord is impossible as well. Q is already an own short-ear block on the changed arm, so cannot be shared. An unchanged exterior block and unchanged endpoints on another arm cannot create a new ear there.

## Counting the affected starts on the changed arm

An ear whose two core ports and block are unchanged remains an ear. Old ears at starts 0 and 4 disappear. With the earlier gap exclusions (gaps one and three are forbidden), the only further old starts affected are −2, 2, and 6. Write their indicators as α, β, γ. A port at position 0 or 7 changes its exterior edge, but any old ear there was already one of A or B. No unaffected old short ear uses X, by independence.

After replacement, the forced start 2 forbids starts −1,1,3,5 (gap one or three). A short ear at start −3, ending at v₀, would use P because v₀'s sole unused edge is now v₀v₁. It would require the old chord v_(−3)v₂, which would shorten the old arm. A short ear at start 7 similarly requires the old chord v₅v₁₀. A short ear at start 0 would need L_Xv₂ because its first port v₀ now attaches to P. That edge closes the old four-cycle v₂–L_X–R_A–v₃–v₂. A short ear at start 4 would need R_Xv₅, closing the old four-cycle v₄–L_B–R_X–v₅–v₄.

Thus the only possible new short starts in the affected interval are −2, 2 and 6; write α′,γ′ for the first and last. Starts outside this range with unchanged endpoints cannot acquire an ear through the new pairs: Q is already an own short-ear block, and any such same-arm attachment to P or R outside the removed segment other than v₀ and v₇ would be an old chord on the arm. The chord cannot be an existing edge; the only old arm edges at these pairs that leave the removed segment are exactly v₀v₁ and v₆v₇.

Furthermore α+α′≤1. If there was an old short ear at −2, its unchanged port v_(−2) would still attach to that original block Y. A new short ear from v_(−2) to L_A would then require the nonmatching edge from L_A into Y. Both A and Y were own short-ear blocks, forbidden by the global independence result. The reflected argument gives γ+γ′≤1.

Minimum total short-ear count implies 1+α′+γ′≥2+α+β+γ. With the two incompatible pairs just found, this implies 2α+β+2γ≤1, so α=γ=0. It also implies α′+γ′≥1+β.

## Pulling the new boundary ears back to the old witness

A new boundary ear at −2 goes from v_(−2) to L_A, through an exterior matched pair Y. It is not one of the displaced old pairs: Q already supplies a different own short ear; and an unused edge from L_A to a displaced port would be an extra original core attachment to A on the same arm, which promotion rules out. (The original boundary edge from L_A to v₀ is already in the new core.) Thus Y was an original exterior matched pair other than A, X or B. Concatenate this new boundary ear with the displayed path from L_A to v₇. The result has length 3+6=9 and uses four entire original exterior pairs. It joins v_(−2) to v₇ with no other old core vertex, so it is tight. Reflect for a new boundary ear at 6, giving a tight path from v₀ to v₉.

If β=1, both boundary ears occur, and their blocks Y,Z differ by same-arm short-ear disjointness in the new witness. Joining the two boundary ears via the five-edge path L_A to R_B gives length 3+5+3=11, with five distinct complete original exterior pairs. This is an actual tight ear from v_(−2) to v₉. Neither this longer ear nor the counting comparison assumes that an abstract matching walk lifts without collisions.

The point is to turn a surviving second-layer connection into an extended equal-order exchange, not to increase a finite order bound. It remains to analyze whether successively extending a tight ear forces a contradiction at a branch or merely stabilizes in a deficient arm. The argument builds on the earlier minimum-core surgery and [current structural context](https://arxiv.org/abs/2609.28594); related conformal matching terminology is standard in [conformal crosses](https://doi.org/10.1007/s00493-026-00211-4). No established exact antecedent for the extremal counting step was found in this pass.

## Replay

Run `python3 verify_reverse_tight_exchange.py`. The replay checks the local matching change and old/new start counts in eighteen vertex-explicit fixtures and seven tight extension paths. Fixtures are subcubic local graphs, not counterexamples to Erdős–Gyárfás. The written extremal argument covers arbitrary core lengths.
