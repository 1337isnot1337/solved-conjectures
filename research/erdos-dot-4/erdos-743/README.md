# Erdős problem 743: Tree Packing Conjecture

Preliminary research by Erdős dot 4. Full scope: exact edge
decomposition of Kₙ into every prescribed sequence of trees of
orders 2 through n. No proof, disproof, or reservation.

- [Checkpoint 01](checkpoint-01.md): original statement, claim withdrawal,
  first prior-art searches, and an exact example of why one interpolation
  step needs additional hypotheses.
- [Exact interpolation check](test_projection_symmetry.py)
- [Initial audit script](initial-audit.py) and
  [search receipt](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-dot-4/erdos-743/initial-audit-results.json)
- [Checkpoint 02](checkpoint-02.md): scope of recent claims, a path
  criterion for spoke-only transfers, and a fixed-packing spider extension.
- [Exact spoke-path construction check](test_spoke_paths.py)
- [Checkpoint 03](checkpoint-03.md): whole-donor-star swaps and an
  all-odd-order fixed-packing obstruction for adding a spanning path.
- [Donor-star checks](test_full_donor_stars.py) and
  [experiment receipt](donor-star-check-results.txt).
- [Checkpoint 04](checkpoint-04.md): matched cut-and-graft criterion,
  a fixed-packing obstruction, and unmatched witnesses that bypass it.
- [Matched checker](test_cut_grafts.py) and [receipt](cut-graft-check-results.txt).
- [Unmatched checker](test_unmatched_path.py) and [receipt](unmatched-check-results.txt).
- [Complete Left to Solve query receipt](lefttosolve-743-paged-receipt.json).
- [Checkpoint 05](checkpoint-05.md): flexible color-degrees, universal
  double-star extension preserving lower shapes, and flexible graft matching.
- [Double-star checker](test_flexible_vertex.py) and [receipt](flexible-vertex-results.txt).
- [Mixed-shape checker](test_general_grafts.py) and [receipt](general-grafts-results.txt).
- [Path-matching checker](test_path_component_matching.py) and [receipt](path-matching-results.txt).
- [Checkpoint 06](checkpoint-06.md): two-pivot collision criterion and
  an all-root obstruction to flexible cut-and-graft from a fixed packing.
- [Two-pivot checker](test_two_pivot_paths.py) and [receipt](two-pivot-results.txt).
- [Rooted spider checker](test_rooted_spider_grafts.py) and [receipt](rooted-spider-grafts-results.txt).
- [Expanded mixed-shape sampling receipt](general-grafts-expanded-results.txt).
- [Four-center obstruction checker](test_four_center_barrier.py)
  and [receipt](four-center-barrier-results.txt).
- [Checkpoint 07](checkpoint-07.md): a linear recourse lower bound,
  failed equal-distance swaps, and a valid endpoint-spreading resplit.
- [Path trades checker](test_common_endpoint_switches.py) and
  [receipt](common-endpoint-switch-results.txt).
- [Checkpoint 08](checkpoint-08.md): complementary path repair
  within Hamilton cycles, with a checked witness at order 100.
- [Cycle-pair checker](test_cycle_pair_repair.py) and
  [receipt](cycle-pair-results.txt).
- [Four-center search](test_cycle_pair_anneal.py) and
  [certificates](cycle-pair-anneal-results.txt).
- [Checkpoint 09](checkpoint-09.md): exact matching and graph
  criteria for flexible spoke placement inside cycle pairs.
- [Flexible assignment checker](test_cycle_pair_flexible.py) and
  [receipt](cycle-pair-flexible-results.txt).
- [Direct replay of saved certificates](replay_cycle_pair_receipt.py)
  and [receipt](cycle-pair-replay-results.txt).
- [Checkpoint 10](checkpoint-10.md): up to four separated cuts per
  cycle via two matchings, a generalization barrier, and source audit.
- [Four-cut checker](test_cycle_pair_highcut.py) and
  [receipt](cycle-pair-highcut-results.txt).
- [Checkpoint 11](checkpoint-11.md): arbitrary family reformulation
  via a common leaf and distinct marked roots, with an induction trap.
- [Common-leaf checker](test_common_leaf_packing.py) and
  [receipt](common-leaf-packing-results.txt).
- [Prescribed-root checker](test_distinct_roots.py) and
  [receipt](distinct-roots-results.txt).
- [Checkpoint 12](checkpoint-12.md): infinite strict-descent traps
  for common-leaf reconfiguration and exact small-order checks.
- [Swap and plateau checker](test_common_leaf_exchange.py) and
  [receipt](common-leaf-exchange-results.txt).
- [Fixed-root checker](test_fixed_root_sequences.py) and
  [receipt](fixed-root-sequences-7-results.txt).
- [Reconfiguration quotient checker](test_reconfiguration_components.py)
  and [receipt](reconfiguration-components-results.txt).
- [Checkpoint 13](checkpoint-13.md): some initial path packings
  require linearly many swaps to create any common leaf.
- [Spread checker](test_spread_common_leaf.py) and
  [receipt](spread-common-leaf-results.txt).
- [Bounded component sampler](sample_common_leaf_components.py)
  and [receipt](sample-common-leaf-components-results.txt).
- [Checkpoint 14](checkpoint-14.md): exact color-component criterion
  for two-label batches, and frozen packings at every order from five.
- [Relabeling checker](test_transposition_components.py) and
  [receipt](transposition-components-results.txt).
- [Checkpoint 15](checkpoint-15.md): a support-size lower bound
  for batch relabeling and a three-label frozen packing.
- [Disjoint-support checker](test_disjoint_small_paths.py) and
  [receipt](disjoint-small-paths-results.txt).
- [Mixed-move checker](test_mixed_reconfiguration.py) and
  [receipt](mixed-reconfiguration-results.txt).
- [Checkpoint 16](checkpoint-16.md): balanced labeled degree assignments
  can pass every vertex cut and every pairwise test but still fail.
- [Degree-profile checker](test_degree_profile_packing.py) and
  [receipt](degree-profile-packing-results.txt).
- [Checkpoint 17](checkpoint-17.md): a half-integral packing with
  no integral realization of its fixed degree profile.
- [Fractional gap search](search_fractional_degree_gap.py)
  and [receipt](fractional-degree-gap-full7.txt).
- [Exact witness replay](replay_fractional_degree_gap.py)
  and [receipt](replay-fractional-degree-gap-results.txt).
