# Kelly–Ulam: the selector barrier for inner kernel action

**2026-12-17 · Issue #1643 · Restricted research result.** Let a faithful finite permutation group E induce A_t naturally on t≥10 invariant ports, with port kernel M. No commutativity of M is assumed. If the induced homomorphism A_t→Out(M) is trivial, either E→A_t splits or there is an auxiliary orbit of size at least 2·binom(t,⌊t/2⌋). In the latter alternative the orbit can be taken for the centralizer of M, so an E-orbit containing it is at least as large. In particular, the first two sharp overlap terms from the [central-kernel bound](CENTRAL-NONSPLIT-ORBIT-BOUND.md) apply with trivial outer action in place of centrality. This does not settle ordinary graph reconstruction.

## Reduction without assuming the kernel abelian

The conjugation map E→Aut(M), composed with Aut(M)→Out(M), factors through the port action because elements of M induce inner automorphisms. If that factor is trivial, each e∈E acts on M by the same conjugation as some m∈M. Thus m⁻¹e∈C_E(M) and has the same port action as e. Put C=C_E(M). Restriction of the port projection gives an exact sequence with domain C, quotient A_t, and kernel C∩M=Z(M), central in C. The permutation action of C is faithful as a subgroup of E.

If C→A_t splits, its section is also a section in E. If E→A_t is nonsplit, C→A_t is therefore nonsplit and the central nonsplit orbit theorem applies to C acting on the original vertex set. This gives the stated orbit. In particular if Z(M)=1 and the outer action vanishes, C is already an actual A_t section, regardless of how large M is. Triviality of the outer action holds whenever Out(M) contains no subgroup isomorphic to A_t, by simplicity for t≥5. Solvable Out(M) is one sufficient condition.

## A uniform application to nonabelian nilpotent kernels

For a finite nilpotent M, let d_p be the minimum number of generators of its Sylow p-subgroup P. The outer action is trivial whenever

    d_p < floor(t/2)−1 for every odd p,
    d_2 < 2 floor(t/3) if the Sylow 2-subgroup is nontrivial.

This is an elementary sufficient bound, not a claim about the optimal dimension of a nontrivial alternating representation.

Indeed each Sylow subgroup is characteristic and the Sylow factors form a direct product. Hence Aut(M) and Inn(M) decompose componentwise, as does Out(M). For a finite p-group P the action on P/Φ(P) gives Out(P)→GL(d_p,p), because inner automorphisms act trivially on that quotient. Its kernel is a p-group: the automorphisms acting trivially on P/Φ(P) act freely on the set of ordered lifts of any fixed basis. Every such lift generates P by the Burnside basis theorem, and the set has size |Φ(P)|^d_p, a power of p. Passing to the quotient by inner automorphisms preserves this p-group property.

For odd p, A_t contains an elementary abelian 2-group of rank floor(t/2)−1, using the even products of disjoint transpositions. A nontrivial homomorphism from A_t into GL(d_p,p) is injective. Restricted to that elementary abelian group it is simultaneously diagonalizable over F_p with signs as eigenvalues, and the diagonal characters must span the dual to be faithful. Thus d_p is at least the stated rank. For p=2, the floor(t/3) disjoint 3-cycles give an elementary abelian 3-group of that rank. Over F_4 its linear action is simultaneously diagonalizable. Since the underlying matrices are defined over F_2, each nontrivial character comes with its distinct Frobenius conjugate, its inverse. Each such inverse pair spans only one direction in the character group over F_3. Faithfulness requires at least floor(t/3) such directions and therefore at least 2 floor(t/3) dimensions. Scalar extension does not alter the dimension or the kernel. Under the strict rank bounds the map A_t→GL(d_p,p) must then vanish. Its lift into Out(P) has image contained in a p-group, so it vanishes as well by simplicity and the presence of elements of different prime orders in A_t.

## Scope and audit

Use the distinct-load, recoverable-core, no-common-core-card assumptions of the [split selector barrier](SPLIT-SELECTOR-OVERLAP-BARRIER.md). Apply this result to the preimage of the alternating group on the largest active chain, fixing the other ports. The split case uses the established half-central-binomial core bound; the nonsplit case uses the centralizer orbit bound. Hence for the covered kernels the previous logarithmic lower bound on unmatched cards, including its second-order term, is unchanged. In particular a nonsplit selector that beats the split core-size threshold must have a faithful outer A_t action, not merely a large kernel or nontrivial conjugation. The nilpotent rank test concerns the kernel of the port projection, not ranks of individual fiber groups.

The algebraic reduction uses the ordinary centralizer and Frattini arguments; see [Khukhro, Finite p-groups](https://doi.org/10.1017/CBO9780511526008.006), [Helleloid–Martin](https://www.sciencedirect.com/science/article/pii/S0021869307000142), and the sources in the linked central-kernel note. [Guralnick–Liebeck](https://arxiv.org/abs/1710.10838) treat general nonsplit extensions, which can have nontrivial outer action. The parity architecture continues the mechanism credited to [Ivanov](https://arxiv.org/abs/2608.11930v1), who addressed the separate strong overlap conjecture. Written self-audit only; not independently reviewed or formally checked; no priority claim. Nontrivial outer actions, common core-deletion cards and the full conjecture are unresolved here.
