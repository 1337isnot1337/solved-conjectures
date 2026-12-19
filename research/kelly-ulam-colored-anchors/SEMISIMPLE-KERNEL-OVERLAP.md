# Kelly–Ulam: sharp selector bound for all simple-product port kernels

**2026-12-17 · Issue #1643 · Restricted research result.** Let a b-vertex graph have an invariant set of t≥10 ports with exact alternating port action, and suppose the port kernel is any direct product of finite nonabelian simple groups. The factors can have different types and unbounded orders. Then

    b ≥ (1/2) binom(t, floor(t/2)).

This removes both the fixed-type and fixed-order assumptions of the [homogeneous bound](HOMOGENEOUS-SIMPLE-KERNEL-OVERLAP.md), including for nonsplit actions and arbitrary correlations in the given vertex action. It does not cover all radical-free groups: the hypothesis is that the entire port kernel is a direct product of simple groups.

## 1. Factor-marking index for mixed types

Write M for the port kernel. A factor is marked at x if it is not contained in M_x. Discard the unmarked full factors inside M_x, leaving a subgroup D of the marked product with no full coordinate factor. Partition the marked coordinates into F, on which D projects onto the whole simple group, and P, on which it projects properly. Write G_F and G_P for the products of the original coordinate groups, and D_F and D_P for the projected subgroups.

Scott's lemma makes D_F a product of full diagonal simple blocks within F. A block consists of isomorphic factors, but different blocks need not be isomorphic. By Goursat's lemma, D is the fiber product of D_F and D_P over a common quotient Q, so

    [G_F × G_P : D] = [G_F:D_F] [G_P:D_P] |Q|.

Every singleton block in F survives in Q. If it were in the kernel of the projection to Q, it would lie in D with its P-coordinate equal to 1, contradicting that it is marked. A normal subgroup in a direct product of centerless simple groups is the product of some factors: a nontrivial projection yields a nontrivial commutator in that factor and normality yields the full factor. Thus |Q| pays the product of the orders of all singleton blocks, regardless of which larger proper projections could also supply their simple quotients.

A block of size j≥2 contributes |T|^(j−1) to [G_F:D_F], at least 5^j since |T|≥60 and j−1≥j/2. The Q contribution pays at least 5 per singleton, and each of the proper projections in P costs at least 5 in index (otherwise T embeds in the solvable S_4 via its nontrivial coset action). Multiplying gives [M:M_x]≥5^m with m the number of marked factors. This works for mixed types even though the Goursat quotient need not be trivial. The same counting by M-orbits as in the homogeneous bound gives at most b factors total: each M-orbit has a constant marked set of cardinality at most its own size, and faithfulness marks every factor somewhere.

## 2. Small graph degree makes the stabilizer supports automatic

Put r=floor(t/2), and suppose b is strictly below half the central binomial coefficient. The [symmetric outer extension](SYMMETRIC-OUTER-EXTENSION.md) applies, since each factor orbit has size at most b. For a vertex x, the index of the port image H of E_x is the number of M-orbits in Ex and is also at most b. The Dixon–Mortimer small-index theorem puts H between the pointwise alternating fixer and the setwise stabilizer of a set D_x of size less than r. Let C be its complement. The marked set is H-invariant. If a marked factor's small support meets C, it meets C in a nonempty proper subset. Alternating permutations in C carry that subset over all subsets of the same cardinality, giving at least |C| distinct marked factors. Then the kernel orbit has size at least 5^|C|>2^t, contrary to b. Thus every marked factor support is contained in D_x.

## 3. The degree bound also rules out the large local quotient

In the [coupled-factor criterion](COUPLED-FACTOR-SUPPORT-BARRIER.md), the order restriction was only used to force P_x/N_x=1, where P_x is the image on marked inner arrows of the part of E_x lying over A_C, and N_x is the image of M_x on those arrows. That quotient is an image of A_C. Here the restriction follows instead from the orbit size, with no bound on individual simple orders: M_x includes every unmarked factor, so [M:M_x] is exactly the index of N_x in the product of marked factors. It is therefore at least [P_x:N_x]. If the latter is nontrivial, it equals |A_C| by simplicity, forcing b≥|A_C|.

But |A_C|≥(t−r+1)!/2 > half the central binomial coefficient for all t≥10. For 10 through 13 this follows directly from factorials 6!, 7!, 7!, 8! and central binomial coefficients 252, 462, 924, 1716. At t=14 and t=15 the factorial (t−r+1)! is greater than 2^t. Thereafter, increasing t by two multiplies the factorial by at least 9, while 2^t multiplies by 4. Thus the local quotient vanishes. The rest of the coupled-factor argument supplies an odd port action in the 2-closure of E on the original vertex set, hence an odd port graph automorphism. This contradicts the claimed exact port group, completing the bound.

## Consequence and audit

The [split selector proof](SPLIT-SELECTOR-OVERLAP-BARRIER.md) reduces the common-card calculation to a largest active alternating chain. Applying this result to its preimage (fixing all outside ports) gives the same sharp first two unmatched-card terms for simple-product kernels, with distinct loads, recoverable cores and no common core-deletion cards as before. The new lower bound is independent of the types and orders of the simple factors. It does not handle kernels that are not direct products of nonabelian simples or the ordinary reconstruction conjecture.

Prior tools are Scott's lemma as cited by [Baddeley–Praeger–Schneider](https://www.ams.org/tran/2006-358-04/S0002-9947-05-03750-5/S0002-9947-05-03750-5.pdf), the Goursat rule stated by [Bauer–Sen–Zvengrowski](https://arxiv.org/abs/1109.0024), and [Gross–Kovács](https://archives.maths.anu.edu.au/people/Kovacs/K051.pdf) for induced extensions. The parity mechanism is related to [Ivanov's strong-overlap work](https://arxiv.org/abs/2608.11930v1). Written self-audit only; no priority claim, independent review or formal check.
