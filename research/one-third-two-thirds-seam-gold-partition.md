# Poset balance: golden partitions at chain-star seams

**Scope.** Two sufficient conditions for Peczarski's stronger two-comparison requirement on the chain-star seam class. Neither the Golden Partition Conjecture nor the 1/3–2/3 conjecture is resolved here. This follows directly from the published balanced-triple criterion and the seam insertion count; no independent review or claim of priority.

Use the notation of the [chain-star seam result](https://github.com/1337isnot1337/solved-conjectures/blob/fdb6d7ac01d2b939a6e278de3d5d9c66/research/one-third-two-thirds-chain-star-seam.md). Across the cut only x is incomparable with the chain y_1<...<y_s. Put p_j=Pr(y_j precedes x), p_(s+1)=0, and rho=p_1. The consecutive decrements are at most 1−rho. Let N be the number of full linear extensions. A golden partition means that an initial comparison and an adaptive second comparison can be chosen so that for each outcome the number of extensions after the first plus that after the second is at most N.

## High crossing

If rho is at least two-thirds, choose adjacent chain elements y_j and y_(j+1) with p_j≥1/2 and p_(j+1)≤1/2. Such a pair exists because p_1≥2/3 while p_s≤1−rho≤1/3. For the ordered triple (y_j,x,y_(j+1)), the probability x lies between the two chain elements is p_j−p_(j+1)≤1−rho≤1/3. The two exterior probabilities are 1−p_j and p_(j+1), each at most one half. At least one exterior probability is at least the middle probability, since they sum to one minus the middle probability and the latter is at most one-third. This is exactly the balanced-triple criterion of [Peczarski, Comments on the Golden Partition Conjecture, Fact 1](https://cdm.ucalgary.ca/article/download/62349/46785/178291), so a golden partition follows.

In fact the same argument works for any external element x against a chain of incomparable elements if the crossing sequence straddles one half at adjacent elements and that adjacent decrement is at most one third; no seam model is needed once those probability conditions hold.

## Moderate crossing and a balanced side

If rho lies between one-third and one half and one induced side contains a half-balanced pair, first compare x with y_1. In the no-cross branch all elements of L precede all of R, so the two side extensions are independent and uniform. Use the half-balanced side comparison as the second step there. The remaining counts for that path are (1−rho)N and (1−rho)N/2, which sum to at most N. The cross branch has at most N/2 extensions after the first step, so any second comparison cannot violate the required sum. This again gives a golden partition.

These conditions deliberately leave the low-crossing regime and parts of the remaining intermediate range open. The chain-star theorem supplies a single balanced comparison in more cases, which is not by itself a proof of the stronger two-comparison inequality.
