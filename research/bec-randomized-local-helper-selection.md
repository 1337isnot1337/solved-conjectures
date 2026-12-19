# Random local helper selection for dense BEC piece quotients

**Scope:** An exact-product partial theorem for hosts admitting the attached-island transfer. Direct written self-audit only. No independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Statement

Use the [ordered piece model](bec-weighted-degeneracy-island-prepacking.md). The capped source H and target F have order n with (a+1)(b+1)≤n+1. The exceptional target is partitioned into p ordered pieces Vᵢ. For j<i let wᵢⱼ=wⱼᵢ be a nonnegative integer upper bound on both maximum degrees in the bipartite target graph between the two pieces. Put Dᵢ equal to the sum of wᵢⱼ over j<i, D equal to the maximum Dᵢ, and qⱼ equal to the number of later pieces with positive weight to j. For Dᵢ>0 set Qᵢ equal to the maximum of wᵢⱼ qⱼ over j<i with positive weight. Assume 4p≤a, D=o(b), and
~~~math
 \max_{i:D_i>0}\frac{Q_i}{D_i}\log(2p)=o(b).
~~~
An empty maximum is zero. If |Vᵢ|≤b+1−32Dᵢ for every i, all pieces admit legal prepacking. In particular it suffices that max qⱼ times log(2p) is o(b), in addition to D=o(b). This replaces the weighted product of past and future degrees in the [deterministic local budget](bec-local-helper-budgets.md).

## Construction up to the first overload

Fix the independent classes Cᵢ of order b+1 by the previous greedy weighted reservation: the sum of wᵢⱼ e_H(Cᵢ,Cⱼ) over j<i is at most 2(b+1)Dᵢ. Let A be their union. At stage i let the helper load be
~~~math
 Z_i=\sum_{j\lt i} w_{ij}\sum_{x\in\mathcal H_j}|N_H(x)\cap C_i|,
~~~
where the earlier helpers in piece j form the set ℋⱼ. Abort if Zᵢ>bDᵢ. If not, the forbidden board relative to all prior pieces has at most 2(b+1)Dᵢ+Zᵢ≤4bDᵢ entries for large b. Thus at most 32Dᵢ rows and at most 32Dᵢ columns have defect above b/8.

For each such bad column x, choose its helper uniformly from the eligible source labels. A helper must be outside A, unused, legal at x relative to all earlier placements, nonadjacent to already chosen helpers in the current piece, and have at most one H-neighbor in Cᵢ. Additionally, for EVERY future linked piece ℓ, require at most 100qᵢ H-neighbors in Cℓ. There is no extra requirement if qᵢ=0.

These requirements leave at least n/5 candidates, uniformly over all histories prior to any abort, for large b. The reserved set costs at most n/4; having at least two Cᵢ neighbors costs at most n/2. When qᵢ>0, the union bound on the qᵢ future pools excludes at most n/100 labels, since each pool has at most a(b+1) incident source degree and the cutoff is 100qᵢ. Conflicts at x exclude at most aDᵢ labels. The current helper neighborhoods and all previously used helpers cost at most 32(a+1)Dᵢ+32pD additional labels. These latter losses are o(n) by p≤a/4, D=o(b) and n≥a(b+1). Earlier nonhelper labels are already in A.

After preassigning the helpers in Vᵢ, delete the bad rows and all neighbors in Cᵢ of the new helpers. Each new helper costs at most one reserved row and replaces one target slot, so the size deficit is paid only by the number of bad rows, at most 32Dᵢ. If there are M remaining slots and Q surviving labels, use greedy assignment for M≤Q−b/8. Otherwise M>b/4 and a square board on any M surviving labels has row and column defects at most b/8 each, hence a perfect matching by Hall. Fix a deterministic rule for this nonhelper assignment. All assigned labels inside Vᵢ are independent and there are no earlier edge conflicts. This defines the procedure through the first overload.

## The probability of any overload tends to zero

Fix i with Dᵢ>0. In each earlier piece j pad the number of helper draws to exactly 32Dⱼ slots with zero increments. In particular fill all remaining slots with zeros following an abort. Whether a slot is a real draw or a dummy is determined by its preceding history. We bound the sum of its increments toward piece i. For a real draw from j with wᵢⱼ>0, the increment Y=wᵢⱼ times the number of its H-neighbors in Cᵢ is at most 100wᵢⱼ qⱼ≤100Qᵢ. Its conditional expectation, even given the complete history including earlier placements, is at most 5wᵢⱼ, since the eligible set has size at least n/5 and the sum of Cᵢ degrees over all source labels is at most a(b+1)≤n. The same bounds apply to dummies and to zero weights. Write Rᵢ=100Qᵢ; this is positive if Dᵢ>0, since any positive incoming weight makes j count i among its future linked pieces. On 0≤Y≤Rᵢ use the chord bound exp(Y/Rᵢ)≤1+(exp(1)−1)Y/Rᵢ. Iterating conditional expectations over the fixed slots gives for the stopped-process sum Ẑᵢ
~~~math
 \mathbb E \exp(\widehat Z_i/R_i)
 \le \exp\left(\frac{160(e-1)}{R_i}\sum_{j\lt i}w_{ij}D_j\right).
~~~
Since the sum is at most DDᵢ and D=o(b), Markov's inequality gives
~~~math
 \mathbb P(\widehat Z_i>bD_i)\le
 \exp\left(-\frac{bD_i}{200Q_i}\right)
~~~
for all sufficiently large b. If i is the first overload, every earlier piece has finished and Ẑᵢ equals Zᵢ. Pieces with Dᵢ=0 never overload. By the hypothesis and a union bound the probability of any first overload is o(1), so a legal prepack exists. No independence across helper draws is assumed.

## A complete quotient at the exact product

Use the post-prepacking [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md) with all its core, interface and cut bounds. Apply prepacking to the maximally augmented source before the post-prepacking step.

For a witness let even a=b, n=b²+2b, r=floor(b^(3/4)), t=floor(b/20), s=64r. Each of the r original islands is a disjoint union of two cliques of orders b+1−s and t+s. Between every pair of original islands put perfect matchings between their corresponding large pieces and between their corresponding small pieces. The piece quotient is two disjoint complete graphs of order r, with weights 1 on their edges. In any order D=r−1, max qᵢ≤r−1 and 32Dᵢ≤s; the random helper lemma applies. But in either copy, indexed by its own induced order, a piece with j earlier vertices has Dᵢ=j and qᵢ=r−1−j. Its final piece has deterministic local load ratio
~~~math
 \frac{1}{r-1}\sum_{j=0}^{r-2}j(r-1-j)=\frac{r(r-2)}{6},
~~~
which grows faster than b. This defeats the deterministic local criterion in every order, not just in a poor choice of order.

Attach every island vertex to h=s−(r−1) core vertices by [shifted injections](bec-balanced-clique-piece-slack.md#transfer-and-an-exact-degree-witness), and use the core circulant with degree the largest even integer at most b−h. The largest clique vertices have degree b−s+(r−1)+h=b; all others obey the cap. The core has small spectral norm after centering by its mean, sparse neighborhoods and degrees at least b/2, as in the balanced witness. Here h=o(b) and island-union size L=O(b^(7/4))=o(n/log⁶ n), so the same degree-centered cut estimate applies. An a-regular source shows both actual maximum degree caps can be attained and (a+1)(b+1)=n+1. The packing conclusion holds for all sources within cap a.

## Audit

Checked the distinction between per-pool truncation and total future degree, candidate count uniformly over histories, padding of random draws after an abort, conditional first moments, use of only the first overload and the ordered complete-quotient lower bound. The argument does not give independent mathematical review, remove the attached-island core conditions, or resolve unrestricted BEC. It uses the earlier transfer and [Kim–Liu's rotation](https://arxiv.org/html/2612.10346v1); no novelty or priority claim beyond the recorded derivation.
