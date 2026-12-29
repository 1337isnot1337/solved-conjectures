# Poset balance: golden partitions at chain-star seams

**Theorem.** A chain-star seam with a half-balanced comparison in either side satisfies Peczarski's Golden Partition requirement. Without a half-balanced side, the same conclusion holds whenever the seam is crossed with probability at least one half. Neither the Golden Partition Conjecture nor the 1/3–2/3 conjecture is resolved here. This follows directly from the published balanced-triple criterion and the seam insertion count; no independent review or claim of priority.

**Closure under substitution.** [Dolores-Cuenca, Guzmán-Sáenz and Kim, Theorem 3](https://arxiv.org/pdf/2410.12494v2#page=6) show that replacing one point of an arbitrary finite poset by a finite poset satisfying the gold partition conjecture preserves the property. In that construction each outside point has the same relation to every member of the inserted poset. The argument here uses the specified comparisons across the seam and a half-balanced pair.

Use the notation of the [chain-star seam result](CHAIN-STAR-SEAM.md). Across the cut only x is incomparable with the chain y_1<...<y_s. Put p_j=Pr(y_j precedes x), p_(s+1)=0, and rho=p_1. The consecutive decrements are at most 1−rho. Let N be the number of full linear extensions. A golden partition means that an initial comparison and an adaptive second comparison can be chosen so that for each outcome the number of extensions after the first plus that after the second is at most N.

## Crossing with probability at least one half

At rho equal to one half, the comparison of x and y_1 halves the number of possibilities, and every possible second comparison satisfies the required sum. If rho is greater than one half, choose adjacent chain elements y_j and y_(j+1) with p_j≥1/2 and p_(j+1)≤1/2. Such a pair exists because p_1>1/2 while p_s≤1−rho<1/2. For the ordered triple (y_j,x,y_(j+1)), the probability x lies between the two chain elements is p_j−p_(j+1). The two exterior probabilities are 1−p_j and p_(j+1), each at most one half. Crucially, the middle probability is at most 1−rho, which is at most the first exterior probability 1−p_j. This is exactly the balanced-triple criterion of [Peczarski, Comments on the Golden Partition Conjecture, Fact 1](https://cdm.ucalgary.ca/article/download/62349/46785/178291), so a golden partition follows.

In fact the same argument works for any external element x against a chain of incomparable elements if the crossing sequence straddles one half at adjacent elements and that adjacent decrement is at most one third; no seam model is needed once those probability conditions hold.

## Moderate crossing and a balanced side

If rho lies between one-third and one half and one induced side contains a half-balanced pair, first compare x with y_1. In the no-cross branch all elements of L precede all of R, so the two side extensions are independent and uniform. Use the half-balanced side comparison as the second step there. The remaining counts for that path are (1−rho)N and (1−rho)N/2, which sum to at most N. The cross branch has at most N/2 extensions after the first step, so any second comparison cannot violate the required sum. This again gives a golden partition.

## Low crossing and a balanced side

If rho is less than one-third and one induced side has a half-balanced pair, reverse the order of the two decisions: compare the half-balanced pair first, then compare x with y_1. Within either possible outcome of the first comparison, the no-cross subbranch has total mass A=(1−rho)/2, because that order is independent and half-balanced conditional on no crossing. The cross subbranch has some mass b between zero and rho. Since rho is less than one-third, b≤rho≤A. The two remaining extension counts are therefore at most (A+b)N and AN, whose sum is (1−rho+b)N≤N. This establishes the low-crossing case.

Combining the regimes proves the stated theorem. Nothing is asserted in the general low-crossing case without a half-balanced side.

[Immutable research checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/85fd941582758ce525e99fb05dd1f89e1f9ec652/research/one-third-two-thirds-seam-gold-partition.md).
