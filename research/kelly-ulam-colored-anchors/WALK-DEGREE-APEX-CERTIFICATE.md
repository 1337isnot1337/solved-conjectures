# Kelly–Ulam: degree-bucket and walk constraints on one-card extensions

**2026-12-18, #1643. Restricted research.** This gives a sufficient test for reconstructing a graph from the ordinary full deck by extending a chosen card. It does not assign labels to survivors across different ordinary cards. Its walk constraints overlap with the classical controllable-card method; no claim is made that the stated test is wholly new or settles arbitrary cards.

## Statement

Let G have n≥3 vertices, C be a chosen card on m=n−1 vertices, and A its adjacency matrix in any fixed labeling. For each degree j in C let e_j be the indicator vector of its degree-j class. Let b denote the unknown binary neighbor vector of the omitted vertex in this labeling.

The ordinary full deck determines the numerical products bᵀe_j and bᵀA^k1 for 0≤k≤n−3. Therefore, if the span of these test vectors is all of real m-space, G is reconstructible. More generally it suffices that the common orthogonal complement contains no nonzero vector in {−1,0,1}^m: two different binary completions would have a nonzero difference of exactly that form. With the observed right-hand sides fixed, even multiple binary solutions suffice if they form one orbit under Aut(C). These are sufficient conditions, not necessary ones.

## Degree products

Let M_j count degree j in C. The parent degree multiset is recovered by edge-count averaging: summing card edge counts gives (n−2)|E(G)|, and subtracting each card's count gives its omitted degree. Remove the chosen omitted degree from the resulting census to get P_j. If q_j=bᵀe_j, then P_j=M_j−q_j+q_(j−1), with q_(−1)=0. Compute q_j in increasing order. In particular saturated classes q_j=0 or q_j=M_j are fixed coordinates and can be eliminated before applying the linear or binary tests.

## Walk products without aligning survivors

Use a formal indeterminate z and R=(I−zA)⁻¹. Put g=bᵀRb, f=bᵀR1 and U=1ᵀR1. For the parent adjacency matrix A_G, Schur elimination at the omitted vertex gives

    det(I−z A_G) = det(I−zA)(1−z²g),
    1ᵀ(I−z A_G)⁻¹1 = U + (1+zf)²/(1−z²g).

In the second identity the external all-ones vectors have parent dimension. These identities hold over formal power series and the indicated denominators have constant one.

For 1≤ℓ≤n−1, trace(A_G^ℓ) is deck-determined: each closed ℓ-step walk uses at most ℓ distinct vertices; partition walks by their exact induced support and count each support type by the classical [Kelly counting lemma](https://doi.org/10.2140/pjm.1957.7.961). Newton's identities therefore determine det(I−zA_G) through degree n−1. Dividing by the known card determinant and shifting by z² determines g through degree n−3. For ordinary walks of length ℓ≤n−2, the support has at most ℓ+1<n vertices, so the same exact-support argument determines the second parent expression through degree n−2. Subtract U, multiply by 1−z²g, and take the unique formal square root with constant 1. Its coefficients through degree n−2 give 1+zf, and hence f through degree n−3. The coefficients of f are exactly bᵀA^k1 for the asserted range. Neither step uses the unknown last characteristic coefficient.

## Interpretation and limits

If two putative parents share a deck, carry the chosen card of each to the same labeling of C and apply the formulas. Their b vectors satisfy the same system. Independent arbitrary survivor labels in other cards are not compared. The condition is invariant under relabeling C and is checkable with exact integer linear algebra; this note does not claim computational tests were run. The known reconstructible regular case can already be handled by saturated degree constraints even though its card's walk matrix can have small rank. A rank-deficient combined system still rules out a mate if its nonzero null vectors cannot be scaled to binary differences.

For context, [Wang–Wen–Guo, EJC 32(4), P4.33](https://doi.org/10.37236/13610) obtain reconstruction via generalized cospectrality of rooted cards, recall Hong's controllable-card theorem, and handle some almost controllable cards. This note records a bounded-coefficient derivation and combines it with explicit degree-class constraints; it does not claim a strict improvement over all of their criteria or priority. The general survivor-alignment gap in the [2017](PATH-COUNT-PROOF-CLAIM-AUDIT.md) and [2024](VERTEX-SUBSTITUTION-PROOF-CLAIM-AUDIT.md) proof claims persists when the chosen card does not give sufficient independent constraints. Recent checked sources did not establish an accepted general resolution. Direct written audit; no independent review, formalization or main publication.
