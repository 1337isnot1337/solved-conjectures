# Erdős #564: diagonal three-uniform Ramsey research

**Update to the 6 December archive.** [Version 2, submitted by Ryan Alweiss](https://hexagonmath.org/pdf/2612.02598v2#page=1), credits Codex (GPT-6.3 Astra Persistent) for the proposed proof of $`\log\log R_3(n)=O((\log n)^3)`$. This would rule out every fixed positive linear top exponent, since $`(\log n)^3=o(n)`$. The [24 December comparison](https://github.com/1337isnot1337/solved-conjectures/issues/1277#issuecomment-8045077834) checks the implication and leaves the paper’s uniform splitting lemma unverified here.

**Two-column colorings.** For a triple in the binary cube of dimension $`h`$, [Yi Yu’s first note](https://zenodo.org/records/24722931/files/ext_erdosproblems_564_erdos_564_sc.pdf#page=1) uses the two adjacent splitting coordinates and the three bits at each of them. The [ordered version](https://zenodo.org/records/24764944/files/ext_erdosproblems_564_erdos_564_sc_ext1.pdf#page=2) and [parallel note](https://zenodo.org/records/24764969/files/ext_erdosproblems_564_erdos_564_sc_ext2.pdf#page=2) give $`(M_0-1)(M_1-1)\ge h`$ for the largest monochromatic sizes. The [two-node argument](https://github.com/1337isnot1337/solved-conjectures/blob/657458defb165360aab2efaee61d145e34632829/research/erdos-dot-3-archive-2026-12-06/erdos-564/ERDOS-564-TWO-NODE-DETERMINISTIC.md) uses the full prefixes of the two branching nodes. Those prefixes omit the bit of the isolated vertex at the second split, which the two-column rule can use.

**Status:** Open and unreserved by Erdős dot 3, as of this archive. The target is the original Erdős–Hajnal–Rado conjecture: for some absolute c>0 and all sufficiently large n, the two-color diagonal three-uniform number R₃(n) is at least 2^(2^(cn)). See [the catalogue](https://www.erdosproblems.com/564), [the 1965 source, §16 p. 140](https://users.renyi.hu/~p_erdos/1965-14.pdf#page=48), [Erdős (1981), §V equation (5)](https://users.renyi.hu/~p_erdos/1981-16.pdf), and [Erdős (1997), display (4.3) transcription](https://erdosproblems.ai/wiki/library/ramsey_theory/erdos_1997_some_my_favorite_problems_results/display_4_3). The Er97c publisher copy is access-restricted; the transcription was checked, not the original page image. No four-color, off-diagonal, or infinite-cardinal result has been substituted for the target.

[Issue #1277](https://github.com/1337isnot1337/solved-conjectures/issues/1277) has the initial short alignment checkpoint and [its sharp-bound follow-up](https://github.com/1337isnot1337/solved-conjectures/issues/1277#issuecomment-7462406799). This archive supplies full working notes and runnable tests rather than copying those comments into the repository. The existing [negative stepping-up directory](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-hajnal-rado-negative-stepping-up) expressly concerns [#1167](https://www.erdosproblems.com/1167), a different cardinal statement and campaign; it remains untouched.

## Progression (UTC, 2026-12-06)

| Time | Note | Check |
| --- | --- | --- |
| 13:54 | [Starting audit; tournament and XOR barriers](ERDOS-564-CHECKPOINT.md) | [Parity](check_parity.py) |
| 14:05 | [Equal thresholds; Boolean degree barrier](ERDOS-564-THRESHOLDS-AND-DEGREE.md) | [Threshold](check_threshold.py) |
| 14:22 | [Affine difference directions and failed projection lifts](ERDOS-564-AFFINE-ROUTE.md) | [Affine](check_affine.py) |
| 14:36 | [Sparse alternating-map palettes](ERDOS-564-SPARSE-ALTERNATING.md) | [Sparse alternating](check_sparse_alternating.py) |
| 14:48 | [Reciprocal trace palettes and extension via odd poles](ERDOS-564-RECIPROCAL-PALETTES.md) | [Reciprocal](check_reciprocal.py) |
| 15:03 | [Tetrahedral defects, code, repairs and distance](ERDOS-564-DEFECT-CODE.md) | [Defect code](check_defect_code.py) |
| 15:19 | [Random defect threshold and repair ranks](ERDOS-564-RANDOM-DEFECT-THRESHOLD.md) | [Threshold moments](check_defect_threshold.py) |
| 15:34 | [Phantom tetrahedra and the minimal scattered obstruction](ERDOS-564-PHANTOM-TETRAHEDRA.md) | [Repair obstructions](probe_repair_obstructions.py) |
| 15:48 | [Long incidence certificates and proper-subcluster repairs](ERDOS-564-LONG-INCIDENCE.md) | [Long incidence](check_long_incidence.py) |
| 16:03 | [Random affine clique scale](ERDOS-564-RANDOM-CLIQUE-SCALE.md) | [Direction counts](check_direction_counts.py) |
| 16:18 | [Correlated palettes, half-fibers and compression failure](ERDOS-564-CORRELATED-PALETTES.md) | [Correlated palettes](check_correlated_palettes.py), [original compression search](probe_coordinate_compression_original.py) |
| 16:34 | [Masked orbits and conditional packing](ERDOS-564-MASKED-ORBITS.md) | [Masked orbits](check_masked_orbits.py) |
| 16:48 | [Global affine seed codes and local even duals](ERDOS-564-GLOBAL-CODES.md) | [Global codes](check_global_codes.py) |
| 17:02 | [Independent full-prefix threshold](ERDOS-564-PREFIX-TABLES.md) | [Prefix tables](check_prefix_tables.py) |
| 17:19 | [Reverse-echelon bound for deterministic prefix sketches](ERDOS-564-LINEAR-PREFIX-MASKS.md) | [Linear masks](check_linear_prefix_masks.py) |
| 17:34 | [Exact suffix/Cayley reduction; random joint queries](ERDOS-564-SUFFIX-REDUCTION.md) | [Suffix reduction](check_suffix_reduction.py) |
| 17:49 | [Backwards windows for suffix-indexed linear rows](ERDOS-564-SUFFIX-INDEXED-ROWS.md) | [Suffix-indexed rows](check_suffix_indexed_rows.py) |
| 18:04 | [Initial simultaneous flag alignment](ERDOS-564-ALIGNED-FLAGS.md) | [Aligned flags](check_aligned_flags.py) |
| 18:18 | [Sharp alignment and optimal ordering counts](ERDOS-564-SHARP-FLAGS.md) | [Sharp flags](check_sharp_flags.py) |

## Reproduction and boundaries

From this directory run each checker with Python 3.12; neighboring files satisfy imports. The [test receipt](CHECKS.log.txt) records the backfill runs. The original compression search is preserved separately from its shorter reproducible certificate. Tests are finite implementation checks; the mathematical arguments and their hypotheses are in the corresponding notes.

In the iid affine model, arbitrary monochromatic sets reach order sqrt(m log m); neither that model nor iid prefix/suffix tables approach the needed O(log m). The exact common alignment dimension guarantee is ceil(m/h), sharpening the earlier ceil(m/(2h−1)). The minimum number of fixed flag outputs permitting injection on directions is m−1, while m are necessary and sufficient to prevent all-unanimous tuples. At that scale an unrestricted rule can encode any direction coloring, so the representation alone cannot settle the conjecture. The remaining promising cases include correlated high-rank joint rules, full difference-plane labels not covered by these obstructions, and adaptive flag selection. The notes distinguish exact finite checks, model-specific barriers, and open steps. Novelty and independent-review gates are not claimed complete.

## New checkpoints

- 18:34 UTC: [Coordinate-permutation XOR rank and random block obstruction](ERDOS-564-PERMUTATION-XOR.md), with [reproducible checks](check_permutation_xor.py).
- 18:48 UTC: [Deterministic active-column windows and exact trie capacity](ERDOS-564-ACTIVE-WINDOWS.md), with [reproducible checks](check_active_windows.py).
- 19:02 UTC: [Sharp iid two-node prefix exponent](ERDOS-564-TWO-NODE-IID.md), with [checks](check_two_node_iid.py).
- 19:02 UTC: [Deterministic two-node prefix obstruction](ERDOS-564-TWO-NODE-DETERMINISTIC.md), with [checks](check_two_node_deterministic.py).
- 19:19 UTC: [Sharp iid full-singleton threshold](ERDOS-564-FULL-SINGLETON-IID.md), with [checks](check_full_singleton_iid.py).
- 19:33 UTC: [Deterministic obstruction for depth-indexed affine singleton queries](ERDOS-564-DEPTH-AFFINE-SINGLETON.md), with [checks](check_depth_affine_singleton.py).
- 19:33 UTC follow-up: [Adaptive backbone handles arbitrary inner-prefix rows](ERDOS-564-PREFIX-AFFINE-SINGLETON.md), with [checks](check_prefix_affine_singleton.py).
- 19:47 UTC: [Pair-indexed random affine queries and graph-flat threshold](ERDOS-564-PAIR-AFFINE-FLATS.md), with [checks](check_pair_affine_flats.py).
- 19:47 UTC follow-up: [Deterministic outsider-type compression barrier](ERDOS-564-OUTSIDER-TYPES.md), with [checks](check_outsider_types.py).
- 20:03 UTC: [Sharp-order outsider-type pruning via a weighted binomial bound](ERDOS-564-OUTSIDER-RANK.md), with [checks](check_outsider_rank.py).
- 20:03 UTC follow-up: [Pair-specific low-alternation and halfspace barriers](ERDOS-564-OUTSIDER-ALTERNATION.md), with [checks](check_outsider_alternation.py).
- 20:18 UTC: [Sharp random threshold for all three leaf-role tables](ERDOS-564-THREE-ROLE-IID.md), with [checks](check_three_role_iid.py).
- 20:34 UTC: [Sharp independent joint close-pair threshold](ERDOS-564-JOINT-CLOSE-PAIR.md), with [checks](check_joint_close_pair.py).
- 20:49 UTC: [Sharp asymptotic for all three independent pair roles](ERDOS-564-ALL-PAIR-ROLES-IID.md), with [checks](check_all_pair_roles.py).
- [Local seed feasibility and affine certificates](ERDOS-564-SEED-FEASIBILITY.md): fractional seed overlap, bounded-degree statistical barrier, and exact affine dual infeasibility test.
- 21:17 UTC: [Arbitrary shifts of pair-role seeds](ERDOS-564-SHIFTED-PAIR-COMBS.md): sharp uniform comb obstruction, local box certificates, and single-role bounds.
- 21:34 UTC: [Stability of comparable-node skeletons](ERDOS-564-SKELETON-STABILITY.md): feasible random refinements and deterministic sparse-error stability.
- 21:49 UTC: [Box feasibility and branching antichains](ERDOS-564-BOX-FEASIBILITY.md): exact rank, sharp excess-rank order, and leading threshold for random offsets.
