# Kelly–Ulam: a central nonsplit port lift needs a middle-layer orbit

**2026-12-17 · Issue #1643 · Restricted research result.** Suppose a finite group E acts faithfully on the vertices of a core with an invariant set of t≥10 ports and induces the natural A_t there. If the port kernel M is central and E→A_t does not split, then there is a single auxiliary vertex orbit of length at least

    2 binom(t, floor(t/2)).

In particular the entire core has at least t plus that many vertices. This improves the order-2^(t/4) [four-block bound](SCHUR-COVER-SELECTOR-BARRIER.md) when the whole port kernel is central. It does not assume the fibers are cyclic or admit prescribed labels. For central port kernels the split/nonsplit distinction thus no longer loses the sharp asymptotic overlap terms in this selector architecture.

## Proof

Let z be the central involution of the universal central extension 2.A_t, and let z_E be its image under the universal homomorphism to E over A_t. The extension is nonsplit, so z_E is not the identity: otherwise the universal map would factor through A_t to give a section. Choose a vertex x moved by z_E, using faithfulness. It cannot be a port.

Let F=Mx, let N be the stabilizer of x in M, and put H=Stab_(A_t)(F), using the induced action on M-orbits. Centrality makes F a regular M/N-set, and N fixes the entire E-orbit of x. The number of M-fibers in Ex is [A_t:H], so

    |Ex| = [A_t:H] · |M/N|.

The factor |M/N| is even because z_E has order two and is not in N. In E/N, the central extension splits over H: the image of E_x has trivial intersection with M/N and maps onto H. Surjectivity follows by correcting any lift of h∈H with an element of M to fix x.

No subgroup on any four letters consisting of the identity and the three double transpositions can therefore lie in H. Indeed, on four letters its preimage in 2.A_t is quaternion; two lifts of distinct nonidentity elements have commutator z. In E/N their commutator remains z_E N, which is nonidentity. Every other pair of lifts of the same elements has the same commutator because M/N is central. A section over H would give commuting lifts, a contradiction. This argument works regardless of whether z_E has square roots in M/N.

Set r=floor(t/2) and suppose [A_t:H] is strictly less than binom(t,r). In [Dixon–Mortimer, Theorem 5.2A](https://doi.org/10.1007/978-1-4612-0731-3), the sporadic cases are excluded by t≥10. In the first case H contains the alternating group on the complement of a set of size less than r, which contains the forbidden four-letter subgroup. In the imprimitive exception t=2r, H is contained in the even stabilizer of a partition into two r-sets and has the same index, half of binom(t,r). Hence H equals that stabilizer and contains the forbidden subgroup on four letters inside one r-set, since r≥5. These exhaust the strict-inequality alternatives. Thus [A_t:H]≥binom(t,r), and the orbit formula gives the result. The t ports are not in Ex because M fixes them.

## Selector consequence

Use the hypotheses and notation of the [split selector barrier](SPLIT-SELECTOR-OVERLAP-BARRIER.md), including recoverability, distinct loads and no common cards from core deletions. Restrict the core automorphisms to the preimage of the alternating action on a largest active chain of length ℓ, with all outside ports fixed. Assume the port kernel of that preimage is central; this includes the case where the full core-to-port kernel is central in the core automorphism group.

If this restricted projection splits, the existing bound b≥(1/2)binom(ℓ,floor(ℓ/2)) applies for ℓ≥10. If it is nonsplit, the orbit proof applies with t replaced by ℓ and yields b≥ℓ+2binom(ℓ,floor(ℓ/2)). Thus in both cases the same unmatched-card calculation, with L=log₂ n, proves

    D ≥ n/L + (3/2)n log₂(L)/L² − O(n/L²).

The bounded-ℓ case is already linear by the path count. The existing [middle-layer construction](MIDDLE-LAYER-SELECTOR.md) matches those first two terms within the architecture. The nonsplit inequality above is a core-size floor, not a construction, and no sharpness for nonsplit core size is asserted.

## Audit and attribution

The use of the Schur cover and the small-index theorem is classical: see [Fayers and Morotti](https://link.springer.com/article/10.1007/s00209-024-03646-x), [Brinkman](https://doi.org/10.1017/S0013091500023014), and [Dixon and Mortimer](https://doi.org/10.1007/978-1-4612-0731-3). The equal-block exception is checked explicitly rather than discarded at its half-binomial index. The parity/deletion motivation follows [Ivanov's earlier strong-overlap work](https://arxiv.org/abs/2608.11930v1), about a different conjecture. [Guralnick–Liebeck](https://arxiv.org/abs/1710.10838) address faithful degrees of general nonsplit extensions; their low-degree examples do not imply a central port kernel. This is a written self-audit only; no independent or formal verification and no priority claim. Noncentral kernels and common core-deletion cards are not covered. Ordinary Kelly–Ulam remains open.
