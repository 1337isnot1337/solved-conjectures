# Brown–Mol's conjecture

An infinite family of trees of diameter four disproves the translated-annulus conjecture. Their subtree polynomials have roots strictly inside the conjectured forbidden disk.

**Further work.** [Haobo Ma and Wenlin Zhang](https://zenodo.org/records/25420737/files/note-v2.pdf#page=1) credit the [21 November disproof](https://github.com/1337isnot1337/solved-conjectures/commit/7982d9f30025124dda76e183707ed521d1f372b0). Their 19 December note varies the stars to obtain accumulation throughout the closed disk $`|1+z|\le1`$. They also address Brown and Mol’s separate closure question by exhibiting an open disk in the annulus that contains no subtree roots.

**Sharp threshold in this family.** The [written supplement](THRESHOLD.md)
shows that a forbidden root occurs exactly for branch counts of 41 or more.
The first tree has 206 vertices, matching the single certified witness at 41
branches in trureturing. The [exact checker](threshold.py) and
[regression tests](test_threshold.py) support the boundary estimates.
Contributed by [@orda-aska](https://github.com/orda-aska) in
[PR #1668](https://github.com/1337isnot1337/solved-conjectures/pull/1668) and reviewed by a
repository agent with an exact replay of the checks;
there is no independent human review or Lean formalization of it.

## Files

- [Complete proof](PROOF.md): the tree construction, local analytic zero argument, and a separate exact finite certificate.
- [Exact checker](check.py): standard-library integer and rational verification, including independent connected-set enumeration for three small trees and a Rouché certificate for a 1,001-vertex tree.
- [Recorded checker output](check-output.json).
- [Independent mathematical review](ANALYSIS_REVIEW.md) of the proof and finite certificate.
- [Root mathematical review](ROOT_REVIEW.md), including the full source statement and a separate derivation of the analytic argument.
- [Independent source and prior-resolution audit](ALGEBRA_PRIOR_AUDIT.md), including the exact scope of the earlier double-star theorem and the subsequent full-content archive checks.
- [Primary references and statement locations](SOURCES.md).

Run the exact checks with `python check.py`.

The assertion disproved is Brown–Mol's Conjecture 4.2 (2018 preprint; 2020 publication), repeated as Conjecture 5.1 by Jin, Ma, and Wang in arXiv:2608.07898v2 (2026). Their theorem for the disk centered at zero is a distinct, established result.

An earlier ArtificialZeng archive result was checked and concerns trees of diameter at most three only. Its full arbitrary-tree problem is explicitly left open. The present counterfamily has diameter four for every parameter at least two. No claim is made about the conjecture's separate outer radius inequality.

Repository coordination: [issue #210](https://github.com/1337isnot1337/solved-conjectures/issues/210). Independent mathematical, root, and documented priority reviews passed. Lean checks the actual 1001-vertex counterexample and proves that all sufficiently large trees in the construction have diameter four and a nonzero subtree root in the forbidden disk, counting their actual connected induced vertex sets. Standalone strict source, axiom audit and kernel replay passed; the combined gate is pending. The current audit found no earlier full resolution within its documented coverage.

## Prove2Me submissions

- [Nonzero inner-disk roots at every sufficiently large order 5r+1](../../integrations/prove2me/missions/brown-mol/goal.lean) · [Lean port](../../integrations/mission-proofs/live/brown-mol.lean) · [@vincentmele](https://prove2.me/submissions/84d8557f-bb08-48d0-aab5-06848e1661a5) · 2026-12-20. Port of [the Lean proof at 63769c62](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/BrownMolInfiniteFamily.lean).

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
