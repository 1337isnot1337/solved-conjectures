# Gyárfás–Lehel tree packing: largest double brooms and spiders

14 December 2026. All orders, with an arbitrary largest double broom or spider and all smaller trees paths. A spider is a tree with at most one vertex of degree greater than two. This is a structural case of Gyárfás’s arbitrary-largest/remaining-paths question, and of the unrestricted tree packing conjecture. No independent review, formal verification, or priority claim; direct written self-audit only.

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

## Largest spiders from a star

There is a second direct application of the same swap, this time starting from a star at host label 0. Write m=n−1. The edges on the other host labels 1,…,m have a useful explicit partition: place an edge xy in the path of pivot p=ceil((x+y)/2). For 2≤p≤m this path starts
```
p, p−1, p+1, p−2, p+2, …
```
and stops before the first entry outside 1,…,m. Consecutive edges alternate sums 2p−1 and 2p. Conversely the edges with either sum are exactly the steps of this sequence: the endpoint below p and the endpoint at or above p determine the alternating steps uniquely. Its number of edges is min(2(p−1),2(m−p)+1), by the lower and upper interval endpoints. These lengths, as p ranges from 2 to m, are precisely 1,…,m−1 once each: the increasing even and decreasing odd branches meet at the largest length without duplication (for an even length s take p=s/2+1; for an odd length s take p=m−(s−1)/2). Thus this star and path system is an exact decomposition.

For the requested spider, put its branching vertex at 0 and split 1,…,m into consecutive intervals of its desired arm lengths. On each interval, attach its largest label to 0 and let the arm decrease through the interval by one at each step. For each intended edge u–(u−1) within an interval, replace endpoint u by 0 in the smaller path of pivot u. That path starts at u with next vertex u−1 and avoids 0. Exchange its edge u–(u−1) with the largest star edge 0–(u−1). The pivots are all distinct because each u is used at most once; the labels u−1 are all distinct as well. Hence the switches are compatible and give exactly the required spider, retaining all path orders. Arms of length one require no switch. Stars and paths are included, and orders below three are immediate.

## A further nonuniform corollary

Start with the same r-vertex-spine broom of donor size q. Prescribe nonnegative even additions p_u at its original spine vertices other than c. Put B=sum p_u and let h be the number of nonzero additions. If q≥B+h, all additions can be realized simultaneously, leaving at least h leaves at the donor when h≥1. This extends the construction to arbitrarily many branching locations.

Order the recipients by increasing host label. Allocate consecutive pairs of donor labels in the same increasing order, p_u/2 pairs per recipient u. If the donor lies at the lower end of the host interval, a pair v−1,v is aligned when u and v have the same parity; both edges from u then have the same pivot (u+v)/2 in the path formula. If the donor lies at the upper end, a pair v,v+1 is aligned when v−u is odd; both edges have pivot (u+v+1)/2. At the start of each recipient’s block, skip at most one unused donor label to align the parity. Successive pairs in that block stay aligned. The B+h budget guarantees that all allocated pairs lie inside the donor interval.

Each allocated edge u–v lies in a smaller path because it is not a largest-tree edge. Its pivot formula forces every other path neighbor of u, if any, to be the other member of that same pair. Hence an allocated pair can be switched using one path or two paths, and no switch wants any leaf outside its pair. Both paths avoid c. Different allocated pairs have distinct pivot values: within a block the pair coordinate increases by two, and between blocks the pair coordinate still increases by at least two while the recipient label increases. A path has one fixed pivot, so no path is used for different pairs. The switches now apply simultaneously, reattaching exactly the prescribed number at every recipient. The proof does not require the zigzag path system to realize every arbitrary leaf redistribution.

## Prior work and scope

[Gyárfás’s 2023 survey, Conjecture 3.1](https://doi.org/10.1016/j.ejc.2023.103695) asks for arbitrary largest tree and smaller paths. The [1976 Gyárfás–Lehel paper](https://www.renyi.hu/~gyarfas/Cikkek/10_GyarfasLehel_PackingTreesOfDifferentOrderIntoKn.pdf) gives the earlier star/path case, while [Janzer–Montgomery](https://arxiv.org/abs/2403.10515) study packing a linear number of the largest trees, not these full size sequences. Classical low-diameter results do not by themselves give the arbitrary-spine double broom or the arbitrary-arm spider with every smaller path prescribed. The zigzag sum partition used for the spider starts from the familiar star/path setting; the claim here is its endpoint-switch transfer. The companion’s literal nested-placement theorem only yields largest single brooms for this path sequence; the path switches here are deliberately not restricted to interval translations. Priority for these structural cases remains unestablished. Arbitrary largest trees and the unrestricted Gyárfás–Lehel conjecture remain open.
