# Kelly–Ulam: combining central and simple-product port kernels

**2026-12-17 · Issue #1643 · Restricted research result.** Let a b-vertex graph have t≥10 invariant ports with exact alternating port action. Suppose the port kernel is M=Z×P, with Z central in the graph automorphism group and P a direct product of finite nonabelian simple groups. Then

    b ≥ (1/2) binom(t, floor(t/2)).

Neither the order nor the rank of Z is bounded, the simple factors can be mixed, and the vertex stabilizers can correlate the central and simple coordinates. This is a parity-selector bound, not an ordinary graph reconstruction theorem.

## 1. Small supports and neutral lifts

Write E for the automorphism group and A=A_t. The factors P=[M,M] and Z=Z(M) are characteristic in M. Suppose b is below the stated threshold. Apply the factor-marking argument of the [simple-product bound](SEMISIMPLE-KERNEL-OVERLAP.md) to the faithful restriction to P. A vertex marked by m simple factors, namely the factors not lying in its stabilizer, has P-orbit size at least 5^m. Summing by P-orbits shows there are at most b simple factors, so all factor orbits satisfy the [symmetric outer-extension bound](SYMMETRIC-OUTER-EXTENSION.md) for E/Z→A. Give each simple factor the resulting equivariant support.

For each E-orbit choose a vertex x, write L=E_x, and use Dixon–Mortimer on the projected stabilizer H≤A (whose index is at most b) to choose a support B of size less than floor(t/2). The group H preserves B and contains the alternating group A_C on the complementary letters C. The marked factors at x are H-invariant. Their supports are contained in B: otherwise the orbit of a protruding support under A_C gives at least |C| marked factors and demands at least 5^|C|>b vertices, exactly as in the simple-product argument.

Let L_0 be the part of L over A_C. Its arrows on marked factors are inner. Let R be the image of its marked arrows in the marked product and N the image of L∩M there. Then R/N is a homomorphic image of the simple group A_C, and

    [R:N] ≤ [M:L∩M] ≤ b.

The first inequality follows by projecting M onto the marked product and comparing indices there, not by requiring L∩M to split as a product. As in the simple-product bound, |A_C|>b, so R=N. Thus the subgroup L_1 of L_0 with identity arrows on the marked factors maps onto A_C: correct any lift by an element of L∩M with matching arrows. Write P_0 for the product of unmarked simple factors. It lies in L_1. Also L_1∩M=(L∩Z)×P_0, because any element in this intersection has trivial marked coordinates and its unmarked coordinates can be peeled off inside L.

## 2. The central quotient splits globally

The group E/P is a central extension of A by Z. The image of L_1 in E/P, modulo Z_x=L∩Z, maps isomorphically onto A_C: surjectivity is above, and the kernel in Z is exactly Z_x by the formula for L_1∩M. Hence E/P modulo Z_x splits over A_C.

Let z be the central involution in the universal central extension of A; its image in E/P lies in Z. Outside B there are at least four spare letters. The lifted commutator of the four-letter Klein group there is z, as in the [central nonsplit orbit proof](CENTRAL-NONSPLIT-ORBIT-BOUND.md). A section on A_C after quotienting by Z_x forces that image of z into Z_x. This applies to every vertex orbit representative. Because Z is central, an element fixing a representative fixes its full E-orbit. Faithfulness therefore makes the intersection of all Z_x trivial. The universal map factors through A, and E/P is the split central extension Z×A.

The original E is the pullback of E/P and E/Z over A. Indeed the natural map is injective because Z∩P=1, and surjective since any two lifts of the same port action differ by an element of M=Z×P, whose two coordinates can be adjusted independently. Thus E identifies with Z×(E/Z). Enlarge the second factor to the symmetric outer extension W_0 of the simple-product note, and set W=Z×W_0. Its alternating preimage is E.

## 3. Extend the actual vertex action, including correlations

Return to x and B. The newly available central coordinate is a homomorphism on L_1. Modulo Z_x it factors through A_C, by the description of L_1∩M above. It is therefore trivial, since A_C is perfect and Z/Z_x is abelian. So every q in A_C has a lift in L with identity marked arrows and identity central coordinate, obtained by correcting the central coordinate by an element of Z_x. Any other such lift differs by an element of P_0 and also lies in L.

In W take U to consist of elements fixing B pointwise, with identity marked arrows and identity central coordinate. As in the [coupled-factor proof](COUPLED-FACTOR-SUPPORT-BARRIER.md), L normalizes U because its port image preserves B and its factor permutation preserves the marked set. The extra central-coordinate requirement is also conjugation-invariant. We have U∩E≤L by the preceding paragraph. The subgroup U contains an odd lift by choosing a transposition off B, identity arrows on marked factors and identity central coordinate. Therefore E/L identifies with W/(LU), extending the actual orbit action. Use the natural action of W on the ports.

For two vertices, an odd transposition outside the union of their transported supports exists. Choose its W lift with identity arrows on the union of the two marked sets, and identity central coordinate. It fixes both vertices in the extended action. Composing any odd lift on the right by such a fixer matches its two-vertex move with an even lift. Hence W lies in the 2-closure on the actual vertices, and an odd port action preserves adjacency. This contradicts the exact port group and proves the bound.

## Scope and audit

The [overlap calculation](SPLIT-SELECTOR-OVERLAP-BARRIER.md) now applies to this mixed class under its distinct-load, recoverable-core, no-common-core-card assumptions; restrict to the largest active chain and fix outside ports as before. The centrality in E of Z is essential here: the proof does not address arbitrary actions on abelian kernel factors, or kernels assembled by nonsplit extensions of a solvable group and a simple product. The argument combines the classical [Schur-cover facts](https://link.springer.com/article/10.1007/s00209-024-03646-x) and [induced extensions](https://archives.maths.anu.edu.au/people/Kovacs/K051.pdf), in an architecture related to [Ivanov's strong-overlap work](https://arxiv.org/abs/2608.11930v1). No priority claim. Written self-audit only; no independent or formal review. Ordinary Kelly–Ulam remains open.
