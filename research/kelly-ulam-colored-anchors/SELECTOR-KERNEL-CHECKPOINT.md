# Kelly–Ulam: parity-selector kernel barriers and remaining gap

**2026-12-17 · Issue #1643 · Consolidated research checkpoint.** The ordinary conjecture remains open. The results here concern a particular near-full-overlap mechanism: a recoverable bare graph core, distinct loads, and matching leaf cards forced by even port permutations along active chains. They do not prove that an arbitrary reconstruction pair has this structure and do not handle shared core-deletion cards.

## Strongest core bound in a combined kernel class

Let a b-vertex core have t≥10 invariant ports with exact alternating group on them. Suppose its port kernel is K×P, both factors normal in the core group, with P a direct product of nonabelian finite simple groups. Assume the induced homomorphism A_t→Out(K) is trivial. Then

    b ≥ (1/2) binom(t, floor(t/2)).

Here K can be nonabelian and does not need to act centrally. No restrictions are imposed on its correlations with P in the vertex action. If K is solvable the factors in the stated direct decomposition are characteristic: K is the solvable radical and P is the final term of the derived series. Normality in the core group is then automatic.

Proof. Conjugation on K has a well-defined outer action of A_t: an element of K×P induces inner conjugation because P commutes with K. For any lift e of any given port permutation, triviality of this outer action supplies k∈K inducing the same conjugation on K. Hence k⁻¹e centralizes K and has the same port image. The subgroup C_E(K) therefore still projects onto A_t, and its port kernel is Z(K)×P, with Z(K) central in this subgroup. Its original vertex action is faithful. The [central plus simple-product proof](CENTRAL-SIMPLE-PRODUCT-BARRIER.md) applies to this subgroup: the proof uses only the invariance of the given graph, not equality of the subgroup with the full automorphism group. If b were smaller, it would supply an odd port action in the subgroup's 2-closure, and thus an odd graph automorphism of the original core. The exact alternating image excludes this. In particular the two-factor condition does not assert that the original extension splits.

This includes K with solvable Out(K), and nilpotent K with the generator bounds in the [inner-action criterion](INNER-KERNEL-SELECTOR-BARRIER.md). It includes all K with trivial outer action when P=1, and all direct products of nonabelian simple factors when K=1. For restricted even actions on an active chain, use the bound on that chain's preimage and fix all other ports as singleton orbits. The [overlap counting argument](SPLIT-SELECTOR-OVERLAP-BARRIER.md) then proves the established sharp first two terms for this architecture: if n is the parent order, L=log₂ n, and D is the number of unmatched cards, then

    D ≥ n/L + (3/2)n log₂ L/L² − O(n/L²).

## Proof map

- [Middle-layer construction](MIDDLE-LAYER-SELECTOR.md): near-full overlap with the matching first two terms. [Exact separator extension](DUMMY-PORT-EXACT-SEPARATOR.md): every port-count residue class has a compact construction with an explicit ordinary induced-subgraph separator.
- [Split selector bound](SPLIT-SELECTOR-OVERLAP-BARRIER.md): active chains force alternating quotients, and the small-index theorem rules out smaller split cores.
- [Central nonsplit orbit bound](CENTRAL-NONSPLIT-ORBIT-BOUND.md): a surviving Schur central involution forces a large orbit by testing four-letter Klein subgroups, including the equal-block index exception.
- [Simple-product bound](SEMISIMPLE-KERNEL-OVERLAP.md): all factor types and orders; the marked-factor index and small-index theorem make the actual vertex supports automatic. The [Mathieu example](MATHIEU-PAIR-NONSPLIT-TEST.md) shows why abstract nonsplitting alone is not graph parity.
- [Cyclic fiber bound](CYCLIC-FIBER-SELECTOR-BARRIER.md): a different restricted route treats some noncentral abelian kernels via compatible prime-power transports, under the stated point/pair support assumptions.
- [Earlier claimed-proof screen](ORDERED-FEATURE-PRIOR-ART-SCREEN.md), [linear compressed-deck obstruction](LINEAR-WIDTH-COMPRESSED-DECK-BARRIER.md), [anchor alignment](COMPRESSED-DECK-ANCHOR-ALIGNMENT.md), and [bounded-cover probe description](ROW-PROFILE-HOM-EQUIVALENCE.md): independent information-loss results for a compressed deck, not counterexamples to the ordinary conjecture.

## Remaining gate

The main group-theoretic case still outside the sweep is a nonsplit extension with genuinely nontrivial outer action on noncyclic abelian or more general solvable layers. Even if the abstract action extends to all symmetric port permutations, it may not extend compatibly to the original vertices and their mixed pair orbits. A proof here needs a new gluing argument or an example demonstrating a real obstruction. Separately, the assumption of no common core-deletion cards is not removed by improving the parity-core size bound. These are actual restrictions; the body of work is not a full proof or counterexample. Keep it on research rather than treating an individual barrier as a catalogue result.

The duplicate-load parity mechanism is credited to [Ivanov](https://arxiv.org/abs/2608.11930v1) for his separate strong-overlap work. The extension machinery is classical [Gross–Kovács](https://archives.maths.anu.edu.au/people/Kovacs/K051.pdf); general nonsplit permutation-degree estimates are due to [Babai and Guralnick–Liebeck](https://arxiv.org/abs/1710.10838). The statements above describe written self-audited research only. No independent review, formal verification, priority claim, or ordinary Kelly–Ulam resolution.
