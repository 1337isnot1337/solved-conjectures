# A common direction for short returns across several arms

Erdős–Gyárfás research follow-up to [the ladder return theorem](SATURATED-STRIP-RETURN-EXCLUSION.md) and [the protected-strip routing count](PROTECTED-STRIP-ROUTING.md). Conditional structural result, self-audited; no independent review, Lean verification, or priority claim. It does not resolve the conjecture.

Let G be a finite simple cubic bipartite graph without dyadic cycles. Fix a minimum conformal odd K₃,₃ subdivision H and an exterior matching M. Select any number of **whole saturated arms**, each of odd length w≥6B+15 for an integer B≥1. For nonincident pairs of selected arms require the two cross-corner arms to have lengths greater than 2B+3. Order each arm from its left branch to its right branch: in a saturated whole arm each short ear has a right port of position p odd and a left port of position p+3. All selected blocks form a disjoint set by the earlier saturation result. An excursion uses at most B directed exterior arcs, with no selected strip block internally. Intermediate blocks are all distinct; the route is a simple directed path, or a simple directed cycle if it starts and ends at the same block.

Call a short-ear block left-near if its right port is within 2B+3 of its left branch, and right-near if its left port is within 2B+3 of its right branch; the remaining blocks are middle. These two end zones are disjoint, and along one arm the ordered zones are left-near, middle, right-near. Give those zones ranks 0,1,2.

**Conclusion.** Excursions between different selected arms strictly decrease the zone rank. Excursions on the same arm do not increase rank, and at equal rank any change of block decreases its start position. Consequently no simple directed cycle meeting at least two selected blocks can have all its successive excursions of length at most B. This condition is on the individual excursions, not the total cycle length. In particular cycles of length at most B meeting the selected family are odd and meet it exactly once. Unlike the protected-strip argument, this does not require trimming the near-branch ears.

## Cap closure at an incident branch

First consider two arms A and C at the same left branch. A directed excursion of r arcs goes from block at start i on A to block at start j on C. The minimum-core incident comparison gives j≤2r+3: the full alternating ear runs from the left port i+3 to the right port j, uses all the matching edges, and has 2r+3 edges. The short path from the right port i to the left port j+3 omits the two endpoint matching edges, so it has 2r+1 edges. It need not be alternating and is used only for forming a cycle.

Suppose in addition that i≤2B+3, so both blocks are left-near. At start i, the rung just after the ear joins old positions i+2 and i+3. Replace it by the two-track cap over q subsequent faces and its far rung, of length 4q+1. This gives a simple path from the shared branch to the left port i+3 of length i+3+4q, for any q from zero through h_A, where h_A is the number of ears after start i. Its extra matching blocks are strictly later than the starting block. A similar choice on C reaches j+3, with bound h_C. On the arm with the right port use only the original prefix to that port. At each closure their internal old vertices lie on separate arms; the caps use no exterior block of the excursion because its internal blocks are outside the selected strips and its two end blocks are not used by either cap. Thus both families consist of actual simple cycles, of lengths
```text
T + 4q   for 0 ≤ q ≤ h_C,    T = 2r+i+j+4,
T+2+4q  for 0 ≤ q ≤ h_A.
```
In particular exactly one family starts at a multiple of four. Given the observed caps one can use this as an exact span test without a uniform width hypothesis. In the present long-arm case each cap has room after its near start: 4h_A=2(w_A−4−i) and similarly for C. Since i,j≤2B+3 and r≤B, each of these gains is at least 2(6B+15−4−(2B+3))=8B+16, which exceeds (T+2)−4≤6B+8. For the family starting at a multiple of four, this contains the least power of two at or above the base (which is at most twice the base minus four). Contradiction. Hence at a shared left branch the starting block was not left-near, while the ending block must be left-near.

For a shared right branch, reverse the arm numbering and interchange the color names. The directed excursion is reversed, and its starting positions in the new convention are the old left ports counted from the right branch. The just-proved argument says that in the old orientation the start is right-near and the destination is not right-near. This also strictly decreases the zone rank. For nonincident arms the 2r+3 minimum-core comparison excludes an excursion across the long cross corners. These arguments allow unequal w because ranks are zones, not a comparison of absolute positions on different arms.

## Closing a directed cycle

Each selected arm has (w−3)/2≥3B+6 short ears. The earlier ladder theorem applies to within-arm returns at all depths r≤B. Any return between distinct selected blocks on the same arm is to its predecessor and hence cannot increase rank. In a directed cycle split at each selected block, all ranks would have to be constant. Then no transition can change arms and each distinct transition within an arm would strictly decrease the start coordinate, which is impossible around the cycle. A cycle meeting a single block is subject to the odd-return test when its length is at most B.

## Flow cost without central trimming

Assume B≥12 and decompose the residual network into simple directed terminal paths and cycles after deleting the two terminal arcs associated with each chosen short ear. As in the earlier routing count, each chosen block is visited once, every unselected block at most twice. For a transition with r arcs between two distinct consecutive chosen blocks, write Δρ for final zone rank minus initial zone rank. The transition consumes r−1 unselected visits, and
```text
r−1 ≥ 4+4Δρ.
```
For r≤B and r≥5, this follows from Δρ≤0. For r<5 a transition between distinct blocks cannot stay on the same arm (the first four depths are excluded), so Δρ≤−1. For r>B, the rank increase is at most two and r−1≥B≥12.

Let S be the number of chosen blocks, P the number of terminal paths that meet them, Δ the sum of last rank minus first rank on those paths, C₃ the number of directed three-cycles that meet the chosen family, and N the number of unselected exterior blocks. Sum the inequality over all successive transitions on the paths and on cycles with at least two chosen blocks. The rank term telescopes to Δ (zero on cycles). A singleton cycle uses at least four other blocks except at length three, when it uses two (lengths two and four are excluded). As each unselected block counts at most twice, the resulting bound is
```text
N ≥ 2(S−P)+2Δ−C₃ ≥ 2S−6P−C₃.
```
The three-cycles again supply possible seven-edge alternatives, by the earlier argument. This is a tradeoff on the entire selected long arms rather than only central strips. It is not a proof that such saturated arms exist in a minimal counterexample; the high-defect alternative remains open.

## Replay

Run `python3 verify_cross_arm_zone_drop.py` beside the earlier strip verifier, used only for its cap constructor. The replay materializes both branch closures and checked 8,996 simple dyadic cycles (4,501 choosing the receiving-arm cap) on finite unequal-arm fixtures. The written proof, not the range of these fixtures, gives the result for arbitrary B.
