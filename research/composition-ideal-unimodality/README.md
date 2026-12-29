# Unimodality of composition ideals

**Source update, 29 December 2026.** [Baris Ari’s 22 December paper](https://hexagonmath.org/pdf/2612.05927v1#page=1) reports a proof of Vatter’s Conjecture 2.6 for **every finite composition**. The [Lean statement](https://github.com/barislabs/vatter-unimodality/blob/c80f5add42c1dacda49ad869366b3fa64190de61/lean/VatterResult.lean#L40-L81) counts distinct words by weight, as in our search. The [project credits](https://github.com/barislabs/vatter-unimodality/blob/c80f5add42c1dacda49ad869366b3fa64190de61/README.md) describe the role of Codex in the proof and formalization. We compared the statement without rebuilding it. Our November computation covers only the hosts tested.

**November search.** An integer recurrence counts distinct subcompositions by rank, with direct enumeration controls and reproducible bounded searches for a rank dip.

Research candidate from the [original shortlist](https://github.com/farilyaz/MathProofs/blob/07600ed6035d86ac04d043bdd81d83029eed8ea0/catalog/FINITE_COUNTEREXAMPLE_SHORTLIST.md).


See the [exact counterexample search](SEARCH_REPORT.md) for the method, coverage, and reproducible results.
A composition is a finite word of positive integers. Write `u<=w` if `u` embeds as a subsequence of `w`, with each entry at most its matched entry. Count **distinct words** `u`, not embeddings, by their weight `sum(u_i)`. Is the resulting rank sequence always unimodal? The unrestricted conjecture was still open in [Lizhong Chen's October 2026 revision](https://ssrn.com/abstract=7385218), which proves the case of at most six parts.

**Original search plan.** Start with at least seven parts. Explore alternating small/large entries, asymmetric peaks, and several separated peaks. Use canonical sets of words or a deduplicating automaton. Optimize for a strict drop followed later by a strict rise in the rank sequence. Reduce any candidate by deleting or decreasing entries while retaining failure.

**Certificate:** the host word, its complete rank coefficient list, and reproducible distinct-subword enumeration showing the drop and later rise. A visible failure in a prefix of the sequence is already enough once the affected coefficients are exact.

**Assessment:** particularly attractive for searching many shapes rather than extending one numerical sequence. Known partial theorems should prune the search. A newly surfaced [November manuscript](https://arxiv.org/abs/2611.28619) reports additional one-descent and bitonic cases; inspect its current text before treating those families as untreated.

## Contribution and review

Adapted from [MathProofs](https://github.com/farilyaz/MathProofs/tree/07600ed6035d86ac04d043bdd81d83029eed8ea0/conjectures/composition-ideal-unimodality) by Farzeen Ilyas Zargar (@farilyaz) with AI assistance. See the [MIT license](LICENSE).

Please check that the first eligible position in the recurrence counts each subcomposition once. The finite search found no dip in either grid or its samples.
