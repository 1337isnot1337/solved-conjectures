# Kelly–Ulam: higher missing-row tensors from proper trees

**2026-12-15.** Restricted continuation of [proper-walk parity filters](DECK-WALK-PARITY-FILTERS.md). When the fixed card is regular, the ordinary deck supplies higher moment tensors even if the complete rooted spectral measurements agree. Direct written proof and audit; no unrestricted resolution, independent review, formal verification or priority claim.

## Recovery theorem

Let C be a regular fixed card with adjacency A, and r the binary missing row of a parent G. If proper induced subgraph counts in G are given through order q, then for integers p≥1 and i_1,…,i_p≥0 the data recover

    M(i_1,…,i_p) = sum_{x in C} ∏_j (A^(i_j) r)_x

whenever p+i_1+…+i_p+1 ≤ q. In a compatible colored deck the same conclusion holds summed over a single color class if the card's color partition is equitable, with the root's color known. In that case the only additional weights needed on the test tree are indicators of its central vertex's class. A merely conjectured coloring of C does not supply colored data.

For the proof, write R_C(t)=(I−tA)⁻¹, a(t)=R_C(t)e, b(t)=R_C(t)r and α(t) for the root coordinate of R_G(t)e. By the [block inversion formula](DECK-WALK-PARITY-FILTERS.md) the restriction of R_G(t)e to C is a(t)+t α(t)b(t), and α(t)=D(t)(1+t W_e(t)) has constant one. The previous proper-count argument determines the needed coefficients of α(t) through t^(q−1).

Take a tree formed by attaching p ordered paths of prescribed lengths to one center. Arms may have length zero. For formal arm lengths, the homomorphism generating series is the sum over central images of the product of the arm walk series, with an optional factor for membership of the center in a marked class. The coefficient at arm lengths (l_1,…,l_p) is a vertex-map count for a tree of 1+∑l_j vertices, so proper induced counts determine it whenever ∑l_j≤q−1. In the uncolored regular case each a(t) is constant as a function of the central image x in C. In the colored equitable case it is constant on the selected class: the adjacency matrix sends class-constant vectors to class-constant vectors.

Now remove the known root-center term (the product of the α's, included when the root passes the center mark). Expand the remaining product over vertices in C. For a subset T of arms whose walk series use b instead of a, its term is

    (∏_{j in T} t_j α(t_j))
    (∏_{j not in T} a_class(t_j))
    (sum_{x in the class} ∏_{j in T} b(t_j)_x).

For the empty subset this is known from the class size and card. Induct on p, subtracting all smaller-subset terms. Each subordinate tensor needed lies within its own proper budget: after removal of the mandatory one edge per selected arm, the desired indices satisfy |T|+∑_{j in T}i_j≤q−1. What remains is the full tensor series multiplied by ∏ t_j α(t_j). Divide by the product of the t_j, and invert the unit series ∏ α(t_j); within the truncated range this recovers exactly the stated coefficients. This is a formal series calculation, not an assumption that the individual arm images are disjoint. The tree hom count includes repeated images; it is recovered by grouping homomorphisms by their proper induced image.

## Genuine switched pair missed by all spectral walk measurements

Take the eight-vertex card C_0 on B=K4 identified with product-positive sign triples, and four exterior vertices a+,a−,b+,b−. The a vertices see the B pairs with the indicated first signs, the b vertices with the indicated second signs. The only exterior edges are a+b+ and a−b−. Write A_0 for its adjacency. Let r_0 include the two points of B with third sign positive and a+,b+. Let s_0 include the two points of B with third sign negative and a−,b−. The regular orthogonal matrix Q obtained by switching B and simultaneously permuting a+↔a− and b+↔b− commutes with A_0 and sends r_0 to s_0: the permutation restores the cross rows and exchanges the two exterior edges. This is the fixed-card form of the [first four-clique example](FOUR-SWITCH-CLIQUE-TEST.md).

Make a regular card with two eight-vertex layers, using adjacency

    A = [ A_0       J−A_0 ]
        [ J−A_0     A_0   ].

The diagonal blocks are simple adjacency matrices and the off-diagonal block lies between distinct layers, so its diagonal entries are ordinary cross-layer edges. Each vertex has degree eight. Put r=(r_0,0) and s=(s_0,0). Applying Q on both layers gives a regular orthogonal matrix commuting with A (because Q fixes J) and taking r to s. Appended as the identity on the new vertex this gives orthogonal conjugation of the two full parent adjacency matrices, fixing their all-ones vectors. Thus adjacency and complement spectra match and so do all linear and quadratic walk measurements rᵀA^j e and rᵀA^j r, for every j. The two-layer operation consists of standard simultaneous switching on the two copies of B followed by the layerwise permutations: the B-to-B cross block is the identity and the two B cells are equitable; each outside-to-cell row has exactly two entries.

Nevertheless the proper tree test sees a difference. For the base card the sorted multiplicities of A_0 r_0 and A_0 s_0 are

    A_0 r_0: three 1s, two 2s, three 3s;
    A_0 s_0: two 1s, five 2s, one 4.

In B, the first configuration gives (3,3,3,1) and the second (2,2,2,4) in the order (+++),(+−−),(−+−),(−−+). In the exterior both give two 1s and two 2s: each exterior vertex sees one of the two selected B vertices, and the selected matching edge supplies the extra neighbor. The doubled walk vector pairs each base entry x with 4−x because the missing row has weight four. Thus the centered fourth moments sum_x ((Ar)_x−2)^4 and sum_x ((As)_x−2)^4 are respectively 12 and 36. Mean, second moment and centered third moment agree (the third cancels inside every complementary pair). The raw fourth moments therefore differ by 24 as well. Taking p=4 and i_j=1 in the theorem uses tree counts of order at most nine, proper for the 17-vertex parents. It rejects the false completion despite agreement of every linear and quadratic spectral walk measurement. This example does not claim that a smaller different motif cannot separate them.

## Sources and audit

The block inversion approach is the previous [proper-walk checkpoint](DECK-WALK-PARITY-FILTERS.md). [Dell, Grohe and Rattan, Lovász Meets Weisfeiler and Leman](https://arxiv.org/abs/1802.08876) establish classical connections between tree homomorphism counts and color refinement; these are related background, not a claim that the tensor extraction is the full characterization. The orthogonal switch is from [Godsil and McKay (1982), §2](https://cs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf). The example's regularity and compensation across layers were checked without treating cross-layer diagonal entries as loops. The proof uses p variables, so distinct arm orders are separately encoded; the degree budget is checked before dividing by the mandatory p powers of the series variables. Next: characterize which finite multiset of multistep walk profiles these tensors separate among genuine switch mates, and whether stronger examples can make all these profiles agree.
