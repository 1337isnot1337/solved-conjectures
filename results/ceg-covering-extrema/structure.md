# The form of all maximizers for large orders

Use [the main notation](README.md). Say two points are neighbours when some edge contains both. Call a set separated if no two of its points are neighbours. Independence only prohibits an entire edge.

## Classification at the first residue

**Theorem.** Suppose n = qr+h, r ≥ 3, h ≥ 3 and the transversal number is k = (q−1)r+1. Then ρ = q+h if and only if the following construction gives the system.

- Split the vertices into a core B of size qr and a set J of h further points. Choose an (r−1)-set X in B.
- For each point j of J include exactly one edge through it, namely X together with j.
- Inside B include every r-set that does not contain X. When q ≥ 2 include any selection of the r-sets that contain X. When q = 1 include B itself, as required to avoid an isolate.

Indeed, in the construction every set of r+h points contains an edge. With at least r+1 core points it contains a core edge missing a point of X. With just r core points it contains their edge or an attached edge. There is an independent set of r+h−1 points, obtained from J by adding an (r−1)-set different from X. Thus the transversal number is k. All h attached edges are forced and they leave (q−1)r+1 core points, requiring q more edges. The [general bound](README.md) proves equality.

For necessity, every matching of q edges leaves a separated h-set. Otherwise one further edge covers two of its points, and the remaining h−2 can be covered individually. Every matching of fewer than q edges extends to one of size q by the independence number r+h−1.

When q = 1 any two edges meet in at least r−1 points, by this separation. Fix two distinct edges. Every further edge either contains their intersection or lies in their union. Some edge leaves this union since h ≥ 3 and there are no isolates. It contains their intersection and forces every edge to contain it. This gives the construction.

Assume q ≥ 2. For any separated h-set J let B be its complement. A **link of j** is an (r−1)-set in B which forms an edge with j. Every j in J has a link. For every r-set S of B, either S is an edge or it contains a link, by applying the independence bound to S together with J.

## Choosing the separated set

We claim that J can be chosen so that links of distinct points always intersect.

First suppose there is a separated set A of h+1 points. Every (r−1)-set in its complement D is a link of at least one point of A, by applying the independence bound with A. In particular all pairs in D are neighbours.

Make a graph on A by joining two points when they have disjoint links. Every vertex has a neighbour in this graph. For if a point a had none, take a link of a. Each disjoint (r−1)-set would have a as its sole label. The graph of disjointness on (r−1)-sets of D is connected since |D| = qr−1 ≥ 2(r−1)+1. Indeed two sets differing by one exchange have a common disjoint partner. Propagating gives a as the only label everywhere, leaving the other points of A isolated in the original system.

Any edge ab of the graph on A supplies two disjoint hyperedges. Extend them to a matching of q. Exactly one point w of D is left. There is at least one since two points of A were used, and at most one by separation. Hence the only points of A that could be neighbours of w are a and b. For two graph edges the corresponding points w may coincide. In either case choose an (r−1)-set of D containing both. Its label belongs to both graph edges. Thus graph edges meet pairwise. Since there are at least four vertices and no isolates, they form a star. Remove its centre from A to get the required J. The remaining links are unchanged since A was separated.

Now assume no separated (h+1)-set exists. Start with the h-set I missed by a matching of q edges. If two of its points u,v have disjoint links, extend the corresponding edges to a matching of q. At most two points outside I can be left. Indeed three pairwise non-neighbours outside I could be enlarged outside I to an r-set, which could neither be an edge nor contain a link. Exactly two are therefore left, say x,y. With W equal to I minus u,v we now have two separated sets
```math
I=W\cup\{u,v\},\qquad I'=W\cup\{x,y\}.
```

Choose t in W and an edge through it. The edge avoids u,v,x,y. Take those four points, W and r−2 further points outside both separated sets and the chosen edge. There are enough since qr−2−(r−1) ≥ r−2. The resulting r+h points contain an edge. It must use a point of each of the pairs u,v and x,y, since a point of W precludes all other points of their union with W. Relabel to make these points u,x.

Extend the last edge and the edge through t to a matching of q. Applying the same two-point bound to both I and I′ shows that the leftover points are precisely W minus t, together with v,y and one point z outside both sets. In particular J consisting of W together with v,y is separated. Among J the only possible neighbours of u,x,z respectively are y,v,t. Each of those three neighbours is present since J cannot be enlarged.

If two points of J had disjoint links, the matching extension would leave two points a,b outside J and all but two members of J. Choose one of u,x,z whose unique neighbour in J is left. This chosen point is distinct from a,b by separation. Enlarge the three points to an r-set in B. It is missing as an edge since a,b are non-neighbours. Any link contained in it must contain the chosen point and at least one of a,b. Its label must be the chosen point's unique neighbour in J, which cannot be a neighbour of either a or b. This is impossible, proving the claim.

## The common link

Use the J just obtained. Suppose points i,j of J have different links X,Y respectively. Put T equal to B minus their union. Its size is at most (q−1)r. No link can lie in T, since it would be disjoint from a link with a different label. Every r-set of T is therefore an edge.

If T has at least r points, cover it with at most q−1 such edges. Adding the edges through i,j and one for each remaining point of J gives ρ ≤ q+h−1, impossible. For q ≥ 3 this settles the question since T has at least (q−2)r+2 points.

It remains to consider q = 2. Choose X,Y of different labels, distinct as sets, maximizing the intersection size c. Write P for X minus Y and Q for Y minus X. Thus
```math
|P|=|Q|=r-1-c,\qquad |T|=c+2< r.
```
In particular P and Q each have at least two points. No edge can contain T, since we could then cover with h+1 edges. More generally, if we use an edge containing all but one point of T, no link with a third label can contain the omitted point. Otherwise use that link for its label, X and Y for i and j, and one link for each other label. Both observations hold for any chosen pair of links with distinct labels.

For any p in P, the r-set T together with P minus p is disjoint from Y. It is missing as an edge, hence contains a link, necessarily of j since links of different labels meet. The link must omit a point t of T. Similarly for any b in Q obtain a link of i omitting s in T. Denote these links by
```math
Z=(T\setminus\{t\})\cup(P\setminus\{p\}),\qquad
L=(T\setminus\{s\})\cup(Q\setminus\{b\}).
```
They are distinct, so s and t differ by maximality of c. In particular Z and L cover T together.

Every link K of a third label avoids P and Q. If it contained p, use L for i, Y for j and K for its own label. The extra edge from Z now covers the rest of B, contradicting ρ = h+2. The argument for b uses X and Z with L as the extra edge. Thus for **any** maximizing pair the third labels avoid its symmetric difference.

Fix a third label and link K, possible since h ≥ 3. It contains some z in T since c is less than r−1. Also z differs from t by the observation about omitted points. Consider the r-set B minus X and z. It contains everything outside X and K, so it is missing as an edge. It contains a link M of i since it avoids X. The one point M omits from this r-set must be outside X and K, or M would suffice to finish a cover using X and K. This omitted point belongs to no link of j by the same observation, now for the pair X,K. Outside X the links Y,Z together miss only t. Hence
```math
M=Q\cup(T\setminus\{z,t\}).
```
Now M and Z are different links of different labels with intersection size c. But K contains z, which belongs to Z and not M. This contradicts the symmetric difference conclusion.

All links must therefore be a single common set X. The r-set condition in B forces precisely the core edges asserted in the theorem.

## Consequence for large n

Here is an explicit sufficient range. Write N = n−r+1. For
```math
N\ge\max(74,2r^2)
```
**all** maximizers have the form above. The allowed q are exactly those positive integers with (q−1)r+1 ≤ N−3 maximizing
```math
((q-1)r+1)(N-(q-1)r-1+q).
```
This is a concave quadratic, so one need only compare the integers on either side of its real maximum within the range.

Indeed the ordinary constructions have best product at least
```math
\frac{rN^2}{4(r-1)}-\frac14
```
by taking k nearest to the peak of k(N−k+k/r). This exceeds N(N/r+3) since the difference in quadratic coefficients is (r−2)²/(4r(r−1)) ≥ 1/24. Hence h ≤ 2 cannot compete, by using the complete case at h = 0, the one-unit bound at h = 1 and the [exact bound](all-matchings.md) at h = 2.

For h ≥ 3 use the [exact edge-cover bound](all-matchings.md), so the product at k is at most kb with b = q+h, attainable. Suppose a winning k has d ≥ 1. Comparison with k−1 gives k ≤ b+1, and comparison with k+1 gives b ≤ k+1. In particular k ≥ N/2 ≥ r² and h ≥ k−1−q ≥ r. Put Δ = r−d. The ordinary construction at k+Δ is available and improves the product by
```math
(k+\Delta)(b+1-\Delta)-kb
\ge k-\Delta^2>0.
```
This contradiction proves d = 0 and gives the claimed classification.

## Counting the maximizers

For simple hypergraphs the construction gives an exact count in this range. For each winning q there are k+1 isomorphism classes and
```math
\binom nh \binom{qr}{r-1}2^k
```
labelled systems, where k = (q−1)r+1 and h = n−qr. Add the counts if two values of q tie.

Indeed q ≥ 2 by the lower bound on k just proved. The h points of J are exactly the points of degree one. A point of X belongs to all h attached edges. Any other core point belongs to all but at most one of the core r-sets through it, hence at least two edges. Consequently J, X and q can all be recovered from the system. The k optional edges correspond to the k points of B outside X, and a permutation of those points takes any choice of a given size to any other.

For example, at n = 80 and r = 3 the quadratic is (3q−2)(80−2q). Its unique integer maximum occurs at q = 20. The maximum product is 58 × 40 = 2,320, with 59 isomorphism classes.
