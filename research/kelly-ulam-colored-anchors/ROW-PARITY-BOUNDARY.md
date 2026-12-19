# Kelly–Ulam: classify the boundary of the one-row skeleton test

**2026-12-14 | Status:** Exact limitation and boundary certificate for a restricted deck-extraction method. Self-audited; no independent review or priority claim. No same-full-deck counterexample is claimed.

## Boundary theorem

In the setting of [EXTENDIBLE-SKELETON-INTERFACES.md](EXTENDIBLE-SKELETON-INTERFACES.md), let m be the number of deletable rows and A the effective skeleton group on the cross array. Suppose |A|=2^(m-1) and two different array orbits have the same extracted one-row deck. Then:

1. Both orbits are free A-orbits of size 2^(m-1).
2. On each row there are exactly two row values across the union of the two orbits, and that union is the full Cartesian product of the pairs.
3. After naming the two values in each row by 0 and 1, the two orbits are the two parity halves of that m-dimensional cube.

Consequently at equality the previous reconstruction test still succeeds if A has an element of order greater than 2m; in particular if A is cyclic of order 2^(m-1) and m>=5. In general at equality the test cannot always succeed: the example below realizes exactly this parity obstruction in the extracted graph cards.

## Zero-marginal lemma

Let f be a real signed function on a product of m finite sets (the alphabets are entire rows). Suppose every marginal formed by summing out one coordinate is zero and f is not identically zero. Then its support has size at least 2^m. At equality there are two values in each coordinate, and f takes alternating values of equal nonzero magnitude on their Cartesian product.

Proof by induction. For m=1 the sum of the nonzero entries is zero, so the smallest support has two opposite values. For m>1 slice by the first coordinate. Each nonzero slice has all one-coordinate marginals zero in the remaining product, by the hypotheses for coordinates other than the first. At least two slices are nonzero because their pointwise sum is zero. Apply induction to each, giving support size at least 2 times 2^(m-1). At equality there are just two slices, each of minimum support. Their pointwise sum forces the second slice to be the negative of the first, so it shares its product support and reverses the sign. This proves the alternating cube description. No assumption of binary row alphabets is used before the equality conclusion.

Apply the lemma to the difference of uniform orbit measures of the two candidate arrays on their fixed common skeleton. The proper-row test computes the probability of every exact pattern on all rows except one: prescribe all entries of the retained rows and use the one-row averaging formula. Thus the signed difference has zero one-coordinate marginals. The two supports are disjoint and have sizes at most |A|, yielding equality in the lemma when |A|=2^(m-1). It follows that each orbit is free, and the sign identifies its parity half.

To see the element-order consequence, A acts faithfully on the full cube because it acts freely on each half. Each group element permutes the row coordinates and maps each row's two allowed values bijectively to the corresponding pair in the target row, so it is a signed coordinate permutation. A has order a power of two. For any g in A its row permutation thus has cycles of power-of-two lengths and order at most m, namely the largest cycle length. The corresponding power of g acts by value flips on fixed rows and has order at most two. Hence the order of g is at most 2m. A group with an element of greater order cannot support the obstruction.

## Sharp graph example for the extracted B-deck

For m>=2 take H to be m disjoint edges b_i t_i. All b_i share one color, and each t_i has its own singleton color, disjoint from the others. B is the full b-color degree-one class in H. In H-b_i the unique isolated singleton t_i specifies the omitted row; every isomorphism between such cards lifts, and H itself is color-rigid.

On the R side, for each i put two vertices u_(i,0),u_(i,1) in a distinct color of their own pair. Add one vertex w_s, in a common additional color, for each even-parity vector s in {0,1}^m. Its edges are precisely to the m vertices u_(i,s_i). No other R edges are present. Pair color names force any automorphism to have a bit-flip vector p on the pairs; adjacency to the w_s forces permutation of their neighborhoods by shift by p. This extends if and only if p is even, and then uniquely. This is the classical even-parity gadget of Cai, Fürer and Immerman, used here as one side of the erased skeleton. Because H is color-rigid, the effective A has order exactly 2^(m-1) and acts by these even flips.

For any x in {0,1}^m form G_x by adding b_i u_(i,x_i) for all i. Two such parents are color-isomorphic exactly when the parities of x agree. Yet for a fixed missing b_j, any x,y (including opposite parities) yield isomorphic colored cards: choose the pair flips p_i=x_i+y_i for i different from j; choose p_j to make p even. This fixes H-b_j and transports every surviving cross edge. The erased row decks therefore agree for an even and an odd parent, and all proper-row tests agree. Their two orbits are exactly the alternating parity cube from the lemma.

**The full colored decks are different.** Compare cards deleting one w_s, identified by its missing named color. The surviving H and all cross edges require the pair flips to be x+y, which is odd for the two parents in question. Translating the retained even w-labels by an odd vector would send each to an odd label, which the other card does not contain. There is at least one surviving w-label because m>=2. Hence no cards deleting from that color can match across the two parents. There is no counterexample here to colored or ordinary reconstruction.

## Audit and attribution

- The lemma concerns exact signed marginals on *whole* rows; the previous skeleton theorem lifts these from group-averaged proper-row indicators, not from coordinate-wise means alone. Stabilizer cardinalities are accounted for by comparing probability measures on full orbits.
- At equality each orbit has |A| points, forcing trivial stabilizers. The action on distinct allowed row values is consequently faithful at the cube level, even if an element's action on columns is nontrivial.
- [Cai, Fürer and Immerman, An Optimal Lower Bound on the Number of Variables for Graph Identification](https://people.cs.umass.edu/~immerman/pub/opt.pdf) is the source of the parity gadget, not a graph reconstruction claim. [Alon, Caro, Krasikov and Roditty](https://www.sciencedirect.com/science/article/pii/0095895689900166) and [Radcliffe and Scott](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903) are prior art for group-action decks. The signed-product support argument is included in full; no claim is made that the abstract minimum-support lemma is new. The particular graph reduction and equality diagnostic are research checkpoints, with priority unverified.
