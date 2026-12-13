# Exact BEC for paired blue size perturbations against arbitrary red

**Status.** Completed written structural partial result, directly self-audited. No independent mathematical review, Lean formalization, priority claim, or unrestricted Bollobás–Eldridge–Catlin resolution.

Let w≥1, B≥5 and A≥100wB³ be integers. Let red R and blue F on AB−1 vertices have maximum degrees at most B−1 and A−1 respectively. Suppose F partitions into B mutually anticomplete parts. One designated part has order A−1; among the other parts, every nonzero signed size deviation from A comes in opposite pairs +d,−d, where 1≤d≤w. Then R and F pack for **arbitrary red R**. Neither a red partition nor a condition on red components or cuts is needed. In contrast to the [unit-deviation theorem](https://github.com/1337isnot1337/solved-conjectures/blob/67d48eac0e83d9e178636cade5fb5798a95364c8/research/bec-unit-blue-deviations-arbitrary-red.md), a pair of blue parts may need several simultaneous transfers. The signed pairing and cap-separation hypotheses are substantive, and do not follow from the order condition alone.

## Boards that can transfer up to w vertices

Use [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619) to equitably colour R with B colours. Put the short red class in the designated short blue part, leaving B−1 full classes of order A. Define C=4w(B+1), and call the board between two full red classes light if its total red edge count is at most 2A−C.

A light board supports a transfer of any d≤w labels in either orientation. In the donor class at least C/2 labels have at most one neighbor in the recipient class, since every other label accounts for at least two edges. Choose d such labels successively with no repeated sole recipient neighbor: an already selected sole neighbor excludes at most B−1 donor candidates and an already selected label excludes one. The bound C/2> wB leaves ample room. The donor labels are independent since they came from one red colour. In the overfull blue part of order A+d its complement has minimum degree at least d by the A−1 cap, and hence has d disjoint nonedges. Indeed, if a maximum matching has fewer than d edges, two unmatched vertices have total degree at least 2d into the covered vertices; an augmenting path would exist unless their incidences into each matching edge total at most two, a contradiction. Place each donor label and its sole recipient neighbor on a prepared nonedge; when a donor has no recipient neighbor, use one endpoint and leave the mate free. Original recipient labels are independent. This fills the paired blue parts with no conflict, and no other blue part interacts with them.

Thus we need a near-perfect matching of full red classes into pairs which can support up to w transfers, possibly after an equitable recolouring in a narrowly forced case. Use as many pairs as the blue signed profile needs, leave the short class unchanged, and use remaining full classes for the nominal blue parts.

## Matching almost always holds immediately

Let G join the full red classes on light boards. Each bad board contributes at least 2A−C+1 red edges out of a class, while its total incident edge budget is at most A(B−1).

If B=2k, then no full class has k bad partners, since k(C−1)<A. Thus on 2k−1 classes the minimum degree of G is at least k−1, which gives a near-perfect matching (add a universal vertex and use the even-order half-degree matching bound). If B=2k+1, then no class has k+1 bad partners since (k+1)(C−1)<2A. Thus G on 2k classes has minimum degree at least k−1. If it has no perfect matching, [Tutte's theorem](https://doi.org/10.1112/jlms/s1-22.2.107) gives exactly the two shapes isolated in the unit proof. Indeed a barrier of size s has at least s+2 odd components, each of order at least k−s. Then s≤k−1 and s(k−s−1)≤0. Thus s=0 gives two odd k-cliques, or s=k−1 leaves an independent set I of k+1 classes.

In either shape, a class incident to k bad boards spends at least k(2A−C+1) of its 2kA degree budget on them. All its other boards together therefore have at most H=k(C−1) edges. We use H≤3wB² and A≥100wB³ to ensure many labels immune to the small leakage. Unlike the exact saturation in the unit proof, these classes need not be red-isolated.

## Repair I: two odd clique collections

All cross boards between the two collections are bad. Thus every class in either collection has at most H red edges to its own collection and the short class combined. Call a label clean if it is incident with no red edge within its own collection; at most H labels per class are not clean.

Choose distinct full classes X and X' in one collection and a donor class Z in the other. Here k is odd and at least three. Choose w labels z in Z with no neighbor among the unclean labels of X. This excludes at most H(B−1) labels of Z, because each unclean label has red degree at most B−1. With A≥100wB³, at least w candidates remain. Every neighbor of these selected donors in X is clean, and there are at most w(B−1) such neighbors in all. Exchange this whole neighbor set with an equally sized set of clean labels from X' that avoid the w donors. In X' at most H labels fail cleanliness and at most w(B−1) are adjacent to the chosen donors, so there are ample candidates. Exchanging labels clean on their common collection preserves both red-independent classes and creates no new red edge on any within-collection board.

Now the modified X is entirely nonadjacent to the w chosen donor labels in Z. Thus Z→X allows up to w transfers at their pair, by the nonedge placement above (or simply place the nonadjacent imports). The remaining full classes pair inside their own collections: there are even numbers on each side, and all their boards are still light. In particular the other modified class X' does not spoil any such pair.

## Repair II: an independent set of k+1 classes

Let I be the independent set and S the remaining k−1 classes (S nonempty). All boards inside I are bad, so each I class has at most H red edges to S and the short class. Pick X,Z distinct in I and Y in S. Call labels of X clean if they have no red neighbor in any S class; at most H are unclean. As in Repair I, choose w labels from Z avoiding all unclean vertices in X and let U be their entire neighbor set in X. Then |U|≤w(B−1), and U consists of clean labels. Exchange U with equally many labels V from Y that have no neighbor in the whole original X and none among the w selected donors. At most H labels of Y meet X, because e_R(X,Y)≤H; the donor exclusion costs at most w(B−1) more. The exchange is proper: U was independent and avoids all of Y, and V was independent and avoids all of X.

Now modified X avoids the w chosen donor labels from Z. Pair these two classes with Z as donor. The remaining I classes can be paired arbitrarily with S. The only modified S class acquired at most w(B−1) labels, each of degree at most B−1, so any such board costs at most H+w(B−1)²≤2A−C. Other boards remain at most H. Hence these pairs are light and transfer in either orientation.

In both repairs the final pairing retains all class sizes exactly. Apply the transfer construction on the pairs selected by the blue signed profile. This proves exact packing, with no condition on red other than its degree bound.

## Scope and sources

The cap separation is a simple sufficient inequality for excluding labels touched by the O(wB²) leakage and for proving the near-half-degree partner bound. It is not claimed sharp. The theorem uses the ability to pair signed blue deviations of equal magnitude and absence of blue exterior edges; it does not settle unequal defect profiles or unrestricted BEC. [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin are credited for BEC, and Hajnal–Szemerédi and Tutte for the respective colouring and matching inputs. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) gives the general asymptotic bound and exact bounded-smaller-cap regime; here B may also grow. No priority is asserted for the paired-perturbation scope.
