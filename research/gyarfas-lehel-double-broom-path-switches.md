# Gyárfás–Lehel tree packing: largest double brooms and leaf switches

14 December 2026. All orders, with an arbitrary largest double broom and all smaller trees paths. This is a structural case of Gyárfás’s arbitrary-largest/remaining-paths question, and of the unrestricted tree packing conjecture. No independent review, formal verification, or priority claim; direct written self-audit only.

## The theorem and the switch

A double broom is obtained from a path on r≥2 spine vertices by appending a nonempty bunch of leaves to each endpoint and no leaves to the interior spine vertices. Single brooms, stars, and paths are also covered by the [companion packing](gyarfas-lehel-nested-label-packing.md). If T_n is any double broom, K_n decomposes into T_n and one path on i vertices for every 2≤i<n.

Start from a packing whose largest tree is a broom with donor endpoint c. Let L be its leaves attached to c that are eligible to move, and let u be a different vertex of the largest tree, outside L. Suppose a smaller path contains u and does not contain c, and its one or two neighbors of u lie in L. Replace u by c in that path. At the same time reattach just those neighboring leaves in the largest tree from c to u. This exchanges exactly the same pairs of host edges, so preserves the decomposition and preserves the smaller path. Such switches can be performed on several original paths, even with different recipient vertices, if the paths and transferred leaves are both distinct. It is important to move both incident edges of an interior path vertex.

## The broom packing has enough switchable leaves

Take an initial broom with r≥2 nonleaf spine vertices, one leaf w at the first spine vertex u₀, and q≥1 leaves at c at the far end. Then n=r+q+1. Use the [nested-label packing](gyarfas-lehel-nested-label-packing.md), with bits b(i,j)=(j−2) mod 2 for every smaller path, where 2≤j<i<n. For the largest broom use the same alternating bits for j≤r, followed by the constant bit (r−1) mod 2 from j=r+1 to n−1. Its first run starts from an edge with u₀ as the left endpoint and w as the right endpoint. Each of the first r−1 bits adds the next spine vertex by alternating extremes, and the last q bits add leaves to c at the fixed opposite endpoint. The companion theorem proves that all these labeled trees pack.

We show that for any recipient vertex u in the largest broom outside the donor leaf interval and distinct from c, **at least q−1 donor leaves lie in disjoint switch groups of size one or two**. A group is the set of neighbors of u on one smaller path used for a switch; different groups here use different original paths.

First, every smaller path that contains a donor leaf avoids c. Among indices 2,…,n−1 the comparison order of the companion proof is increasing odd indices followed by decreasing even indices. If r is even, c=n−1 and the donor leaves are 0,…,q−1. The largest row is before exactly the even indices i≤r. For odd i the translation is zero and the interval ends at i−1≤n−2. For even i>r the shift is n−i−1 and the interval ends at n−2. For even i≤r the shift is n−i but the interval starts at n−i≥q+1, so those paths contain no donor leaf. If r is odd, c=0 and the donor leaves are r+1,…,n−1. The largest row is after exactly the odd indices i≤r. Those paths start at zero but end at i−1≤r−1. All other odd paths have shift one, and every even path has shift n−i≥1. So again paths containing donor leaves avoid c.

Second, the possible neighbors of one vertex on any smaller path are consecutive labels on the opposite side of its pivot, whenever it has two neighbors. Indeed, in smaller row i with translation s_i, put P=s_i+floor(i/2). Its edge of difference d has endpoints
```
P−ceil(d/2), P+floor(d/2).
```
This follows by counting the odd indices j from d+1 to i−1 in its alternating profile. If a vertex is a left endpoint, it cannot also occur as a right endpoint, because the left endpoints are at most P−1 while the right endpoints are at least P. At a left endpoint its possible differences are two consecutive integers, and likewise at a right endpoint. This yields consecutive labels for its two possible neighbors, with truncation at a path endpoint.

For each donor leaf v, the edge uv is not in the largest tree because v has unique neighbor c. So it belongs to one smaller path, which avoids c as just shown. It is switchable unless that path’s other neighbor of u exists and lies outside the donor interval. With consecutive labels, this can happen at at most one donor leaf: the interval touches one end of the full host labeling, so only its inward boundary is exceptional. Hence at least q−1 leaves are partitioned into whole usable groups of sizes one and two. Given any even p≤q−1, select groups of total size p: take p/2 pairs if possible; otherwise take all pairs and the necessary singletons.

## Realizing every double broom

Let the requested r-vertex spine have left and right leaf counts l and t, both positive.

- If l is odd, take the initial broom on r spine vertices with q=l+t−1 leaves at c and one leaf at u₀. Move p=l−1 of c’s leaves to u₀. Then p is even and p≤q−1 because t≥1. The spine stays unchanged, and the final leaf counts are l,t.
- If l is even and r≥3, take the initial broom on r−1 spine vertices with q=l+t leaves at c and one leaf w at u₀. Move p=l leaves to w. It is an even number at most q−1. This promotes w into a new spine endpoint; u₀ becomes an internal spine vertex, and c retains t leaves. There are now r spine vertices.
- If l is even and r=2, start instead from the largest star at c=0 with the same alternating smaller-path labels. The largest row has all comparison bits zero, so it precedes all other rows. Smaller odd rows have translation one and smaller even rows have translation n−i≥1, so every smaller path avoids c. Keep vertex w=1 adjacent to c and regard 2,…,n−1 as donor leaves. All neighbors of w on these paths are eligible because c is absent. The groups of size one or two partition those n−2 leaves. Move the even number l of them to w, retaining t at c, to obtain the required double star.

These cases cover every double broom without a parity restriction on either endpoint.

## A further nonuniform corollary

Start with the same r-vertex-spine broom of donor size q. Prescribe nonnegative even additions p_u at any of its original spine vertices except c, and let B=sum p_u. If q≥4B+1, all those additions can be realized simultaneously while keeping every smaller tree a path. For each recipient the preceding argument supplies at least q−1 usable leaves before exclusions. After L leaves have been moved, at most L original paths have been used. Excluding groups touching a used leaf removes at most 2L leaves from the current recipient’s groups, and excluding used paths removes at most another 2L. Hence at least q−1−4L≥p_u remain when it is this recipient’s turn, since L+p_u≤B. Choose groups summing to p_u as above. This lemma uses the original labeled packing to choose all groups, so it never reuses a path that has already changed. The final largest tree has the prescribed additions and still has q−B leaves at c. This gives a family with arbitrarily many branching locations, under the stated dominant-end condition.

## Prior work and scope

[Gyárfás’s 2023 survey, Conjecture 3.1](https://doi.org/10.1016/j.ejc.2023.103695) asks for arbitrary largest tree and smaller paths. The [1976 Gyárfás–Lehel paper](https://www.renyi.hu/~gyarfas/Cikkek/10_GyarfasLehel_PackingTreesOfDifferentOrderIntoKn.pdf) gives the earlier star/path case, while [Janzer–Montgomery](https://arxiv.org/abs/2403.10515) study packing a linear number of the largest trees, not these full size sequences. Classical low-diameter results do not by themselves give the arbitrary-spine double broom with every smaller path prescribed. The companion’s literal nested-placement theorem only yields largest single brooms for this path sequence; the path switches here are deliberately not restricted to interval translations. Priority for these structural cases remains unestablished. Arbitrary largest trees and the unrestricted Gyárfás–Lehel conjecture remain open.
