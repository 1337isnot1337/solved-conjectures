# Verification record

## Mathematical checks

- A partially filled group still determines a unique label. If any whole group is empty, the loss is at least the independence number of a copy. Otherwise every mark in the selected copy encounters a represented group and so every vertex in that copy is excluded.
- Fix one proposed target before computing the thinning law. Within each other copy the marks and retention bits are independent across vertices. The proof takes a union bound over targets before choosing one. Events for separate copies use disjoint variables. The probability estimate is averaged over markings only to select a fixed graph before subsequent sampling.
- The recurrence pays separately for the absence of a required slot label. The ratio estimate counts every replicated vertex. The final padding preserves the maximum and fixes the independence ratio exactly, as required for the partition statement.
- A set sampled uniformly from all subsets is the fair product law. Containing any maximum independent set suffices. No common fixed set is required to survive.

## Finite checks

Run `python3 results/afkk-random-induced-subgraphs/verify.py` from the publication root, or `python3 verify.py` inside this package. The standard-library script verifies the finite-difference arithmetic, all 2,016 two-vertex thinning outcomes for a small parameter choice, the exact compatible label tuples and branch-and-bound independent-set tests on graphs of orders 44, 88, 96 and 208. The counts of feasible targeted deletions checked were 4, 6, 8 and 8 respectively. The asymptotic proof stands on its own.

The author performed these checks on homelab and reviewed the proof. There has been no independent mathematical review or peer review. The [Lean formalization](FORMALIZATION.md), completed later, covers the theorem, the three conjectures and the regular version. The [owner's temporary instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permitted submission of the written proof without independent review through 18 December 2026 at 19:46 UTC.
