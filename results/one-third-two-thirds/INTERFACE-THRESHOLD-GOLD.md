# Poset balance: exact golden criteria at interface thresholds

**Scope and review.** Direct written self-audit; no independent mathematical review, formalization, or priority claim. The crossing event of a two-chain interface need not cover the right certificate. Choosing a smaller threshold event gives a golden partition under explicit exposed-chain conditions. This is an all-size sufficient condition, not an unrestricted resolution.

## An adaptive comparison lemma

Let C be the event of one direction of some comparison, with probability rho at most one half in the uniform extension measure. Suppose a second comparison is exactly half-balanced conditional on the complement of C. Then the full poset has a golden partition. If rho is at least one third, ask the comparison for C first. The C branch already has mass at most one half and the other branch is halved by the second comparison; the corresponding sums of remaining masses are at most one. If rho is below one third, ask the conditionally fair comparison first. Either outcome contains complement mass a=(1−rho)/2 and C mass b≤rho≤a. The comparison for C next leaves worst mass a, so the required sum is 2a+b≤1. If the first comparison already determines the second on some branch, the same mass argument applies when that second comparison is retained as a redundant query.

## Exposed-suffix and exposed-prefix tests

In a two-chain interface use the notation and exact shuffle weights from the [interface correlation theorem](INTERFACE-FKG.md). Write p for the size of the left interface chain. For a left interface vertex a_i, let C be the event that b_1 precedes a_i. In the complement, at most p−i left interface vertices occur after the first B element. Thus the required terminal exposure length t is at most p−i. Conditional on any interface shuffle with that length, its L order is uniform among L extensions ending with the prescribed t-element interface suffix, by the product count. Consequently if a specified comparison in L is half-balanced under each of those suffix conditions for t=0 through p−i, it remains half-balanced conditional on the complement of C. If rho≤1/2, the adaptive lemma applies.

Dually, for the event C that b_j precedes a_p, the complement requires that the number h of B labels preceding a_p is at most j−1. A comparison in R that is half-balanced given each of the exposed initial prefixes of lengths from zero to j−1 then gives the same certificate whenever this threshold event has probability at most one half.

In either rule one can bound rho by the probability of its backward interface comparison in the uniform bare two-chain shuffle, via the previously proved forward stochastic dominance. In particular eligibility at a single index can be checked from bare grid counts plus side-specific conditional comparisons, without counting extensions of the full poset.

## The first-row sweep removes the threshold assumption

There is also an unconditional result when the first-row crossing probability, that b_1 precedes a_1, is at least one half. For j from 1 to s let r_j=Pr(b_j precedes a_1), and set r_(s+1)=0. In the interface shuffle, every occurrence of b_j preceding a_1 preceding b_(j+1) has b_j immediately before a_1: no other A label can precede a_1 and no B label lies between consecutive B labels. Swap b_j and a_1 in the projected shuffle. This maps injectively into the event a_1 precedes b_j, and the new shuffle is legal since their original inversion certifies incomparability and no other pair is changed.

The weight of the new shuffle is no smaller. Moving the first A element one position before a B can only decrease the required A suffix length, and it decreases the required B prefix length if the moved A is also the last A; otherwise it leaves that prefix length unchanged. Both survival factors are nonincreasing in the required lengths. Consequently

```math
r_j-r_{j+1}\le 1-r_j .
```

This argument also holds for j=s, using the event that b_s precedes a_1; hence r_s≤1/2. If some current r_j equals one half, its comparison is already a golden partition. Otherwise, if r_1>1/2, choose a real adjacent pair r_j>1/2>r_(j+1). The triple (b_j,a_1,b_(j+1)) has exterior masses 1−r_j and r_(j+1), both at most one half, and the middle mass is at most the first exterior mass by the injection. Thus it is a balanced triple in Peczarski's sense and supplies a golden partition. Both the interface swap and its weighted count are needed: there is no assertion that the unprojected positions of b_j and a_1 are literally adjacent in a full extension.

It follows that if a comparison in L remains half-balanced under every **proper** A-suffix exposure, for t=0 through p−1, the two-chain seam has a golden partition with no hypothesis on its crossing probability. When r_1 is at most one half, apply the previous adaptive lemma with i=1; when it is at least one half, use the sweep. This includes the case where the last p−1 interface elements are forced to occupy the last p−1 positions of L and L has a half-balanced comparison. The order-dual assertion applies to proper initial B exposures in R.

## Full exposed-chain sweep

If every full L extension ends with all of A, then any total crossing probability at least one-third guarantees a balanced **cross** comparison, and a total crossing probability at least one half guarantees a golden partition. This includes the case that A is an ordinal final chain of L, with every other element of L below every element of A. The order-dual result holds when every R extension starts with all of B.

For the proof let q_i be the probability that b_1 occurs after exactly i A labels, for i from zero to p. For 1≤i≤p−1, move b_1 one position earlier in the projected interface order. The element it crosses is an A label, and all A labels are incomparable with b_1: each is incomparable with some B label and b_1 is the first of the B chain. Thus the move is legal and injects the q_i event into the q_(i−1) event. The L-side survival factor is identically one by the full exposure hypothesis. The number of B labels before the last A does not change, since the move is past an A label other than a_p. The R-side factor and hence the projected weight are unchanged. This proves q_0≥q_1≥...≥q_(p−1); q_p need not satisfy that chain.

Let u_i=Pr(b_1 precedes a_i), for i from one through p. These are increasing from u_1=q_0 to u_p=rho, with increments u_(i+1)−u_i=q_i≤q_0. If q_0 lies between one-third and two-thirds, the first comparison works. If q_0 exceeds two-thirds, the first-row sweep gives a balanced cross triple. If q_0 is below one-third and rho is at least one-third, the increments are smaller than one-third, so the first u_i reaching one-third is at most two-thirds. This proves the cross claim.

For the golden-partition claim, u_1≥1/2 is handled by the first-row sweep. Otherwise, if some u_i is one half, its comparison halves the possibilities. If not, pick adjacent labels with u_i<1/2<u_(i+1). In the triple (a_i,b_1,a_(i+1)) the two exterior masses are u_i and 1−u_(i+1), at most one half, and the middle mass is q_i≤q_0≤u_i, so Peczarski's balanced-triple criterion applies. The same conclusions hold whenever the initial-run masses q_0 through q_(p−1) are nonincreasing by some other argument. Together with the low-crossing adaptive lemma, full exposure and a half-balanced side therefore give a golden partition at every crossing probability.

This explains the [crossing-only obstruction family](CROSSING-OBSTRUCTION.md): total crossing exceeds two-thirds there, but the threshold b_1 preceding a_1 has probability 9/31. In the other branch only the forced last element a_2 can need exposure, so the fair comparison in L survives. No general poset claim or priority assertion is made. The two-comparison requirement is [Peczarski's](https://cdm.ucalgary.ca/article/download/62349/46785/178291).


## When the internal comparison is only approximately fair

The exact fairness requirement can be relaxed when the available comparison comes with a joint count. Write a_Y for the total mass of outcome Y of the internal comparison outside C, and b_Y for its mass in C. If rho is at most one third, asking the internal comparison first and the threshold second works **if and only if**, for both outcomes Y,

```math
2a_Y+b_Y\le 1.
```

Indeed, the worst sum on this branch is the larger of 2a_Y+b_Y and a_Y+2b_Y. For the second quantity, if b_Y dominates a_Y, it is at most 3b_Y≤1, and if a_Y dominates b_Y, it is bounded by the first quantity. Zero-mass branches impose no extra condition. Equivalently, if a_Y is the larger outside-C outcome, twice its excess over (1−rho)/2 may be as large as the crossing mass of the *opposite* outcome. The other inequality holds automatically for the smaller outside-C outcome. This explains why a near-half conditional probability alone does not establish the low-crossing case: the sign of its bias and the allocation of the crossing mass matter.

For rho between one third and one half, asking C first and the internal comparison second works exactly when both outside-C masses a_Y are at most rho. In conditional probability terms the allowed deviation from one half is (3rho−1)/(2(1−rho)). By the exposure mixture in the proof, it suffices in this regime that each relevant suffix or prefix conditional probability lies within that distance of one half. This gives a pointwise side test without requiring exact conditional ties. Neither criterion is necessary for the existence of a golden partition using other comparisons.

## Audit and scope relative to prior work

Peczarski’s balanced-triple criterion is also immediate here: if both exterior cells have mass at most one half and the larger exterior cell dominates the middle cell, ask the comparison that isolates the larger exterior. The other branch then splits into the two remaining cells, both no larger than the isolated cell. The two fixed comparisons therefore satisfy the required sum. The weighted swap used above changes only one adjacent cross relation in the projected order, not a relation in a presumed contiguous block of the original extension.

[Aires–Chan–Pak–Panova, v2](https://arxiv.org/abs/2609.30888v2) improve the general lower bound but leave 1/3–2/3 open. [Dolores-Cuenca, Guzmán-Sáenz and Kim](https://arxiv.org/abs/2410.12494) address lexicographic sums; the cross relation here is a general legal shuffle of two exposed chains. The [December width-three preprint](https://hexagonmath.org/2612.00793v1) claims gold partitions for width at most three using a computer-assisted proof; its result already covers any overlap with that width class. The present hypotheses bound the interface structure, not the widths of the bulk sides. This is a bounded source comparison, not an independent review or an assertion of priority.

[Immutable draft](https://github.com/1337isnot1337/solved-conjectures/blob/b59c31da98cc5750d54dc8725d330ab56d297dc5/research/one-third-two-thirds-interface-threshold-gold.md) · [Supplemental finite replay](https://github.com/1337isnot1337/solved-conjectures/blob/51a1d48daaab767028e02d99f4e970ed035e7eda/research/check_poset_interface_threshold.py). The replay is not a premise and predates the approximate-fairness observation.
