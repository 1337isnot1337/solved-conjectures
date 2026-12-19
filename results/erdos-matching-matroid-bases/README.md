# Erdős Matching Conjecture for matroid bases and covers

**Lean status:** none. Written proofs with finite checks. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2470#issuecomment-7718646157) reviewed all three extensions on 15 December 2026. No external refereeing.

**Partial result.** The Erdős formula holds for every rank and matching size on matroid basis families. It also gives the sharp upper bound on the smallest number of bases among matroids of the same rank on the same ground set with no disjoint choice of one basis from each.

More generally, cover a family of uniform sets by conditions of the form “take at least t elements of U”. Each condition costs the size of U divided by t, rounded down. The Erdős bound holds when these costs sum to less than the forbidden matching size. The cores may overlap. This includes unions of matroid basis families when their matching numbers add up to less than the forbidden size.

If the cores form a chain under inclusion, or if there are only two of them, the total cost restriction can be dropped. In those cases it suffices that the entire union of tests avoid a matching of the forbidden size.

1. [The matroid reduction](PROOF.md) gives a list of threshold families by Edmonds’ matroid union theorem.
2. [The endpoint comparison](ENDPOINTS.md) proves the maximum is always attained by the star or the clique. It completes the comparison left open in [the first result](https://github.com/1337isnot1337/solved-conjectures/pull/2358).
3. [The cover theorem](COVERS.md) bounds the sum of all the non-star terms and then restores the stars. The last section exhibits an intersecting family for which the cost hypothesis fails.
4. [The chain argument](NESTED.md) transfers capacity between adjacent thresholds. It includes the nonbases of every Schubert matroid and gives the two-core conclusion by a separate reduction.

The [general conjecture](https://www.erdosproblems.com/1020) remains open. [Issue 2357](https://github.com/1337isnot1337/solved-conjectures/issues/2357) tracks the campaign. The [endpoint](check_endpoints.py), [cover](check_covers.py) and [chain](check_nested.py) scripts check finite instances of the written proofs.
