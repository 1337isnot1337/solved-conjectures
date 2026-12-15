# Kelly–Ulam: sparse-polynomial bound from multiple column views

**2026-12-15 | Status:** Restricted graph reconstruction theorem, self-audited but not independently reviewed. Exact priority unverified. The unrestricted conjecture is not solved.

## Criterion

In the aligned skeleton setting of [TWO-SIDED-SKELETON-MARGINS.md](TWO-SIDED-SKELETON-MARGINS.md), suppose the known opposite-side packet gives the full labelled-array orbit marginal after deleting each of k distinct columns. Let W be the deck-visible set of labelled row-weight tables, for any fixed invariant partition of the cross coordinates into masks as in [ORBIT-RESOLVED-INTERFACE-WEIGHTS.md](ORBIT-RESOLVED-INTERFACE-WEIGHTS.md).

**If |W|<=k, the colored deck determines the graph.** No bound on the skeleton symmetry group and no confusion-graph separability hypothesis are required. It is enough to use the scalar row weights, or one can use masks if desired. The usual unique-asymmetric-anchor reduction transfers this sufficient condition to the ordinary deck.

## Proof

Assume two distinct candidate orbits have the same full deck. Let f be their difference of uniform orbit measures on the binary cross arrays with labels in the common skeleton. The equal decks make the full marginal of f deleting each of the selected k columns equal to zero. Fix all columns outside those k to a pattern for which the restriction of f is nonzero. Inside this slice, each of the k one-column marginals remains zero: fixing the outside pattern is a restriction on coordinates retained by every one of those projections.

The table w of an array is the sum of a constant outside contribution and of the k individual column contributions v_i. For each selected column the map from its bit vector to v_i is injective: it places each bit in the coordinate of its row and the mask of that position. Choose a nonnegative integer linear functional L injective on all possible tables and all individual-column contributions, for example by encoding their integer coordinates as digits in a sufficiently large base. Since the number of columns bounds each digit in a table, a base larger than that number suffices. Write a_i=L(v_i) for the injective nonnegative integer encoding of the i-th column value.

In the fixed outside slice, form the polynomial

    F(z_1,...,z_k) = sum over arrays in the slice of f(x) product_i z_i^a_i(x).

It is nonzero since distinct column tuples give distinct exponent tuples. The zero i-deleted marginal says exactly that substituting z_i=1 makes F identically zero: terms aggregate by the other k-1 column encodings. Therefore F is divisible by each (z_i-1), and hence by their product, since these are distinct irreducibles in the polynomial ring.

Choose distinct positive real numbers u_1,...,u_k such that P(t)=F(u_1 t,...,u_k t) is not identically zero. This is possible: a nonzero homogeneous component of F, evaluated at u, is a nonzero polynomial in u, so it does not vanish throughout the open set of positive distinct tuples. Now P has the k distinct positive roots 1/u_i. Each term's exponent of t is

    sum_i a_i(x) = L(w(x)) minus the constant L(outside contribution).

Thus P has at most |W| nonzero terms; coalescing homogeneous terms cannot increase that number. A nonzero real polynomial with s terms has at most s-1 distinct positive roots. For completeness, divide out its smallest power of t; the derivative of the resulting polynomial has at most s-1 terms, and induction with Rolle's theorem proves the bound. Therefore |W|>=k+1, a contradiction.

## Example beyond one or two column tests

Take H a monochromatic cycle of length m>=6 divisible by three, B=H, and take R to be an independent set of n>=m vertices of one separate color. The erased skeleton permits all dihedral cycle symmetries and all R permutations. Deleting a cycle vertex leaves a path whose endpoints identify the missing neighbors, so those card isomorphisms lift. Every R card is liftable on the erased skeleton since those vertices are isolated.

Choose arbitrary attachments whose scalar row degrees repeat (1,1,2) around the cycle. The labelled degree vectors form three possible patterns: rotations move the unique residue class of degree-two rows, and reflections add no new pattern. The one-mask confusion graph is complete on these three tables for every deleted column, since differences are coordinatewise at most one. Thus there is no isolated table and the preceding *bipartite confusion* test does not apply. The effective group order 2m n! also exceeds the earlier group-size threshold. Taking any three columns in the new criterion reconstructs all these graphs. This is an unbounded family of attachments; no special choice of the actual 1 or 2 neighbors in each row is made.

## Method limit and audit

- The lower bound of k+1 additive values for a nonzero k-coordinate zero-marginal trade is sharp as an abstract claim: on {0,1}^k put f(x)=(-1)^(sum x_i) and encode each column by its bit. The total takes the k+1 possible values 0 through k. Even with constant total edge count one can use column vectors (1,0) and (0,1), so the labelled two-row weight vectors vary along a segment with k+1 values while each column contains one 1. This is a signed-product example, not a pair of equal graph decks or necessarily an orbit of feasible weight tables for a fixed skeleton.
- In the slice argument the fixed outside columns survive each of the k projections. The injective exponents encode **whole columns**, not merely scalar column degrees. The diagonal specialization is chosen generically; taking every u_i equal to 1 could annihilate the polynomial and would not separate the roots.
- The projection need not preserve individual table slices. The proof uses only the joint support of the weight table and the vanishing of the full projected arrays. An inequality with k+1 instead of k is not claimed.
- [Hajdu and Tijdeman's algebraic discrete tomography](https://math.unideb.hu/sites/default/files/inline-files/dtbook.pdf) is primary prior art for the polynomial formulation of zero marginal sums and switching configurations. The root count is the classical sparse consequence of Descartes' rule (see [Baker and Lorscheid](https://www.sciencedirect.com/science/article/am/pii/S0021869320305500)); the short Rolle proof above suffices. [Radcliffe and Scott](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903) supply related orbit-deck context. The application here charges the number of deck-visible weight tables by using a positive specialization with one distinct root per observable deleted column; exact priority for that graph criterion is unverified.
