# Path filters for a planar block and a confined Little witness

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Research checkpoint; no independent review, priority claim, or solution.

Work in the two-block, fully supported three-track case, with no ordinary 4-, 8-, or 16-cycle in the original graph. Here the three marked return edges each represent a path of length three with disjoint interiors, and the unmarked seam consists of three actual edges. Assume the odd signature regime of [the confined Little witness](TWO-BLOCK-CONFINED-PFAFFIAN-WITNESS.md). A planar allowed block, if present, is a literal $C_6$: the [planar classification](THREE-MARK-PLANAR-COMPONENTS.md) allows a theta, but its all-port deletion leaves two isolated vertices and cannot realize the full crossing matching.

## 1. Short port-path lengths forbidden in the other block

If the planar block is $C_6$, its three even-position ports connect to one seam and its three odd-position ports to the other. Paths between distinct ports of the same color in $C_6$ have lengths two and four. Opposite-color ports have lengths one and five if adjacent, and two alternatives of length three if antipodal. Joining any such path to a path in the other block and to the corresponding two physical seam paths gives a simple cycle, since blocks and seam interiors are disjoint.

Consequently the **other** block must obey all of these length exclusions:

| Two terminals in the other block | Excluded positive path lengths in that block |
| --- | --- |
| Both on the unmarked seam | 2, 4, 10, 12 |
| Both on the marked seam | 6, 8 |
| One on each seam, corresponding ports adjacent in the $C_6$ | 3, 7, 11 |
| One on each seam, corresponding ports antipodal in the $C_6$ | 1, 9 |

The first row follows by subtracting seam length two and planar-path length two/four from eight or sixteen. The second uses seam length six, so neither subtraction from eight is positive, and sixteen gives six/eight. The last two rows use seam length four. This is only an exact obstruction table; it is not asserted that available path residues alone force one of the forbidden lengths.

## 2. The minimum number of interface edges in the Little witness is four

For any conformal odd subdivision of $K_{3,3}$ supplied by the sign argument, place its branch vertices on the two shores and let $U$ be a shore with at most three branches. A bundle between opposite shores must cross oddly; one whose ends share a shore crosses evenly. Recall the witness sign parity excludes live marked positions all lying in a base star, and excludes zero/one live positions or two adjacent live positions. This sharpens the cut-count table of [the confined witness](TWO-BLOCK-CONFINED-PFAFFIAN-WITNESS.md):

- **No branch in $U$.** Two crossings would force both into one excursion of a single same-shore bundle. This cannot carry two independent live marked positions. Thus there are four or six crossings. With four, exactly two excursions on distinct, disjoint base bundles occur, each containing a live mark. One bundle with two excursions is excluded for the same reason.
- **One branch in $U$.** With three crossings only its three incident bundles could meet the interface; their live marked positions form a star or subset, impossible. Thus there are five crossings. The extra two passages are on a bundle with both ends outside $U$: if they were on any of the three incident bundles, the entire live set would still be in a star. At least one marked edge lies on this extra excursion, and at least one lies on an incident bundle independent of its base edge.
- **Two opposite-color branches and four crossings.** The crossing bundles form two vertex-disjoint two-edge stars. Both stars must contain a live mark, since otherwise there are at most two adjacent live positions. With six crossings this restriction on the minimum crossing structure does not discharge the extra excursion.
- **Three branches, split two and one.** Exactly five bundles cross, once each. Their base graph is a two-by-two rectangle plus an edge whose endpoints are disjoint from the rectangle. If three live marks lie on the rectangle, they form a three-edge path, and the middle bundle must be unselected in the exceptional pattern. If one lies on the isolated edge, the other two determine the adjacent-pair-plus-edge or the matching case of the witness theorem.
- **Two same-color branches.** Exactly six bundles cross, once each, as before; the path and adjacent-pair alternatives remain.

Thus the complete list of possible numbers of interface edges used is four, five, six; this does not claim each listed pattern is realizable or excludes all four-crossing witnesses.

## 3. Specializing a witness to its planar shore

If there is a planar $C_6$ shore, there is at most one cut edge at each of its vertices. The restriction of the witness to that circle is either the entire circle or a union of disjoint nontrivial paths. Isolated touched vertices are impossible because a subdivision vertex has degree at least two and would have only the single cut incidence available.

If the entire circle is used, the number of branch vertices in the circle equals its used cut incidences. The circle is itself a cycle in the odd subdivision, so it contains exactly four or six branch vertices. If four, it consists of three single-edge bundles and one length-three bundle internal to the planar shore, since all four bundle lengths are odd and sum to six. If six, every circle edge is a base bundle.

If the restriction is a proper collection of $p$ paths and has $q$ branch vertices, its cut incidence count is $2p+q$: every path endpoint must use its external edge; an internal vertex uses it exactly when it is a branch. In particular, if the planar shore contains exactly one branch, it has two local paths and five interface edges by §2. If it contains exactly three branches, it has one such path and five interface edges; the three branch vertices are consecutive along that path. Indeed the path has length at most five in the $C_6$ and needs one edge before the first branch and one after the last; between consecutive branches the whole bundle is odd, so these two internal distances must both be one. These restrictions localize further analysis to paths of one explicitly identified planar block, without enumerating candidate counterexamples by graph order.
