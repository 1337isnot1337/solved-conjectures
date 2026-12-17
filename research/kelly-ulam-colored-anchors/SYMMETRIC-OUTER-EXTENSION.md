# Kelly–Ulam: small factor supports allow a symmetric extension

**2026-12-17 · Issue #1643 · Restricted research result.** Let E→A_t, t≥10, have kernel M a finite direct product of nonabelian simple groups. Suppose each orbit on the simple factors has size strictly less than half the central binomial coefficient. Then E is the preimage of A_t in an extension W→S_t with the same kernel M. In the natural separate-fiber actions described below, W lies in the 2-closure of E. This goes beyond the [Mathieu pair example](MATHIEU-PAIR-NONSPLIT-TEST.md), but says nothing about 2-closure for arbitrary permutation representations of E.

## Extend the factor action and its outer arrows

Write A=A_t and S=S_t. In one factor orbit choose a representative i_0, write T for its simple factor and H for its stabilizer in A, and identify the factors with copies of T. The induced outer action consists of the factor permutation and outer arrows c(q,i) in Out(T) from i to q i, satisfying c(qr,i)=c(q,r i)c(r,i). In particular χ(h)=c(h,i_0) is a homomorphism on H.

Apply [Dixon–Mortimer, Theorem 5.2A](https://doi.org/10.1007/978-1-4612-0731-3) at r=floor(t/2). The strict half-binomial bound excludes the equal-block exception, and t≥10 excludes the sporadic exceptions. There is a support B with |B|<r such that H contains the alternating group on C=[t] minus B and preserves B setwise. The local homomorphism χ kills the alternating group on C: that group is perfect (|C|≥6), whereas Out(T) is solvable by Schreier's theorem. Thus χ factors through K, the image of H on B, since the kernel of restriction to B is exactly the alternating group on C.

Form J=K×S(C) within S. Then J∩A=H and S=A J, since J has an odd permutation. Extend the factor-label action from A/H to S/J using the bijection of coset spaces given by inclusion. Extend χ to χ⁺ on J by restriction to B. In particular χ⁺ is trivial on all permutations supported in C.

For each factor i take g_i∈A sending i_0 to i and put v_i=c(g_i,i_0). For q∈S prescribe the outer arrow

    c⁺(q,i) = v_(q i) χ⁺(g_(q i)⁻¹ q g_i) v_i⁻¹.

The middle element belongs to J. For q even this is exactly the original arrow by the cocycle law. The arrows compose by canceling the middle v and multiplying the two associated elements of J. Do this independently across factor orbits. This extends the homomorphism A→Out(M) to S→Out(M). By the centerless pullback description in the [factor criterion](SIMPLE-FACTOR-LIFT-BARRIER.md), the pullback W through Aut(M) has kernel M and contains E as exactly the preimage of A. No splitting is presumed.

## Natural fiber actions and the 2-closure

For each factor orbit, choose a faithful permutation action of Aut(T) on a common set F and put a copy of F over each factor; use left multiplication on Aut(T) itself if desired. Add the natural t ports. An element of W carries fiber i to q i by its actual Aut(T) arrow. This is a faithful action, since the ports identify q and faithfulness on F detects each remaining arrow.

Give each vertex over i support g_iB, well defined because H preserves B. A symmetric permutation fixing this support pointwise fixes i and has trivial outer arrow there: in the formula its conjugate by g_i belongs to S(C). Thus port permutations agreeing on that support induce the same destination fiber and outer arrow. This assertion does not say that arbitrary lifts have the same actual arrow.

Take w∈W and two vertices. Include a one-letter support for a port and the above support for a fiber vertex. Their support union leaves at least two spare ports. Choose α∈A agreeing with the port action of w on that union. For each involved fiber, its destination and its outer arrow are the same for α and for w. Inside the pullback we may choose any actual automorphism representing the prescribed outer arrow, independently for each factor: two such choices differ by an arbitrary tuple of inner automorphisms, precisely the kernel M. Choose the arrows of w on the involved fibers, and any consistent representatives elsewhere. The resulting element of E agrees with w on the two vertices. This proves the 2-closure assertion, including two vertices in the same fiber. Therefore no graph invariant under this separate-fiber action can enforce even-only port symmetry.

## Scope and attribution

The induced extension and local complement mechanisms are classical: [Gross–Kovács (1984), §§3–6](https://archives.maths.anu.edu.au/people/Kovacs/K051.pdf), including their prior nonsplit extensions by powers of A6. The small-support argument uses Dixon–Mortimer and Schreier's theorem (see [Nikolov–Segal](https://arxiv.org/abs/1102.3037)). The application comes from the parity selector architecture related to [Ivanov's strong-overlap construction](https://arxiv.org/abs/2608.11930v1). The actual graph-vertex action could couple multiple factors or fail to extend to W; the natural fiber test does not remove that possibility. The threshold deliberately excludes large supports and the equal-block boundary. Written self-audit only; no priority claim or ordinary Kelly–Ulam resolution.
