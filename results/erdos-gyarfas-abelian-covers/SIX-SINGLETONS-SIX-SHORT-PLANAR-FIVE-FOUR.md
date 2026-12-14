# Zero-deletion five-interleaver frame with four long faces

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). Scoped planar exclusion, self-audited only. No independent review, formal verification, priority claim or general resolution.

The [three-long-face bounds](SIX-SINGLETONS-SIX-SHORT-PLANAR-HIGH-THREE.md) already require at least four long faces if there are five interleavers. At zero deletions and five interleavers total excess is five. With four long faces the virtual lengths are 14,10,10,10. The fourteen-face has at most four switches, since five would compress it to a square with five distinct switched vertices. The decagons have at most three each. At least eleven switches are required by the five interleavers and the one noninterleaver. Therefore the complete admissible switch words (fourteen-face first, then the three decagons ordered by switch count) are 2333, 3332, 3333, 4331, 4322, 4332, 4333. Up to color exchange the interleavers split 2+3.

The [oriented long-face replay](verify_six_short_planar_five_four.js) enumerates all seven words using the same coverage principles as the [four-decagon proof](SIX-SINGLETONS-SIX-SHORT-PLANAR-FOUR-DECAGONS.md). Root multiplicities, proper pairwise face intersections, degree, cyclic slot order, the obligation that any adjacency of interleavers sees two long faces, and actual short physical cycles are checked. The unique surviving word is 4332, with 48 signed local records after the long constraints. The [extension replay](verify_six_short_planar_five_four_extension.js) supplies the forced short switched sectors with common vertex names and exact physical slots. After every added square it checks degree and proper intersections and walks only simple physical cycles. Every one of the 48 records is eliminated; no state hit the search cap.

Reproduce from this directory:
```sh
for profile in 2333 3332 3333 4331 4322 4332 4333; do
  node verify_six_short_planar_five_four.js 2 "$profile"
done
node verify_six_short_planar_five_four.js 2 4332 --stream > layouts.jsonl
node verify_six_short_planar_five_four_extension.js layouts.jsonl
```

A zero-deletion simple planar frame with five interleavers must therefore have **five virtual decagons**. Six-interleaver cases with four or more long faces, and positive deletion cases, are not covered here.
