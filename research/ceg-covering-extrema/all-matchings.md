# The exact edge-cover bound away from the boundary

Use the [notation and one-unit interval](README.md). In particular n = qr+d+h and τ = (q−1)r+d+1, with 0 ≤ d ≤ r−1 and r ≥ 3.

**Theorem.** For h ≥ 2 the greatest possible ρ at prescribed τ is q+h.

The complete core construction attains it. It suffices to rule out ρ = q+h+1 when d ≥ 1. Call this equality exceptional. We induct on q. The [block argument](README.md#excluding-the-exceptional-case-when-q--1-and-h--2) proves the case q = 1.

Two points are neighbours if some edge contains both. A point is universal if it is a neighbour of every other point. We use these terms within a specified hypergraph. A pair having no common edge in an induced hypergraph may have one in the original hypergraph.

## A lemma on the boundary h = 1

Let J have no isolates and be exceptional with parameters m, d, 1, where m takes the place of q. Thus its order is mr+d+1, its independence number is r and its edge cover number is m+2. Write L for the set of points which can be left as the only uncovered point by m+1 edges.

1. Either every pair are neighbours or there is just one non-neighbouring pair. The second possibility requires d = r−1.
2. At least two universal points belong to L. If m = 1 and there is a non-neighbouring pair, **all** universal points belong to L.

To see that L contains at least two points, start with any edge. Extend to m disjoint edges as in the greedy argument and cover at least d more vertices with one edge. Exactly one point is left, since J is exceptional. Restart with an edge through that point.

Suppose a and b have no common edge. Write O for the points other than a and b. Colour each (r−1)-set T of O by each of a, b that completes it to an edge. Every T has at least one colour since T together with a,b has r+1 points. Both colours occur because neither point is isolated. All pairs in O are neighbours since r ≥ 3.

If m = 1 and d ≤ r−2, describe each T by its d-element complement in O. Disjoint d-sets must have the same unique colour. Otherwise their complementary sets with the two different colours cover J in two edges. As the size of O is r+d−1 ≥ 2d+1, the disjointness graph on these d-sets is connected by one-point exchanges and common disjoint partners. This is impossible.

If m ≥ 2, O has at least 2(r−1)+1 points. The same connectivity argument gives two disjoint (r−1)-sets with distinct colours available. The corresponding edges are disjoint. Extend them to m disjoint edges using independence number r. The d+1 remaining points lie in O. If d ≤ r−2, they are contained in a coloured (r−1)-set, giving a forbidden cover. Thus d = r−1. Omitting any one of the r remaining points leaves a coloured set. Hence all r remaining points belong to L.

In this last case each of a,b is a neighbour of every point of O. Indeed, suppose c in O is not a neighbour of a. Start with an edge through a. It avoids b,c. Choose m−1 further disjoint edges avoiding b,c. Before the last selection there are 2r−2 ≥ r+1 available vertices. The r points still uncovered include b,c. The r+1 points obtained by adding a have to contain an edge. That edge must omit a and so covers all the remaining points, a contradiction. The argument for b is identical.

It remains to check m = 1 and d = r−1. Complementary (r−1)-sets of O have the same unique colour, or two edges would cover J. Each colour therefore reaches every point of O, proving uniqueness of the non-neighbouring pair. For any v in O, there are differently coloured sets X,Y differing by one exchange such that Y minus X is the singleton v. Otherwise exchanging v with any other point would preserve all colours. These transpositions generate every permutation of O, contradicting the use of both colours. The edges from X and the complement of Y cover all but v. This proves the lemma.

## Deleting matching edges

Assume q ≥ 2 and take an exceptional example with h ≥ 2. Delete the vertices of any j disjoint edges, 1 ≤ j ≤ q−1. Call the remaining isolates P and the remaining nonisolated vertex set R. The induced system on R has parameters

```math
m=q-j,\qquad d,\qquad i=h-|P| .
```

Here and below the displayed parameters specify, in order, the quotient, the residue and the excess order. To verify this, the remaining transversal number is at least (m−1)r+d+1 since adding all jr deleted vertices to a transversal gives an original transversal. If it were larger, the independence number on all remaining vertices would be at most r+h−2. Choose m more disjoint edges. Their unused d+h points together with r−d−1 used points would contain an edge, covering at least d+1 new points. Covering the last at most h−1 individually would contradict exceptionality. This proves equality of transversal numbers. As the support R has at least the transversal number plus r−1 vertices, i ≥ 0.

Any cover of R can be supplemented with the j deleted edges and at most one original edge per point of P. Thus R needs at least m+i+1 edges. The one-unit bound and induction give just two possibilities.

- If i = 0, R is complete on mr+d points.
- If i = 1, R is an exceptional boundary system as in the lemma.

In the first case m+1 edges cover R. In the second case m+1 edges cover all but any chosen member of L in R. After restoring the deleted edges, each such choice gives q+1 edges missing exactly h points. **Any h points missed by q+1 edges are pairwise non-neighbours in the original graph.** Otherwise one edge covers two of them and the remaining h−2 can be covered individually. Consequently P is pairwise non-neighbouring, and in the second case no member of P can be a neighbour of any member of L, even in the original graph.

## No deletion of a single edge can have i = 1

Fix a deleted edge E. Use P,R for this deletion. There is a point p of P since h ≥ 2. Choose an original edge G through p, and put X equal to its intersection with R. The edge G contains no other point of P.

We have |X| ≤ d−1. Indeed, any prescribed d points of R can be avoided by q−1 disjoint edges in R. Its size is (q−1)r+d+i and its independence number is r−1+i, so greedy selection works through the last edge. Avoiding d points of X would let G add at least d+1 points after those q−1 edges and E, a contradiction.

Now suppose i = 1. By the lemma choose two distinct universal members u,v of L in R. Neither belongs to X.

If |X| = d−1, choose a matching F of q−1 edges in R avoiding X and u. It leaves precisely X, u and one further point w in R. Together with E and G it leaves h points including u,w. Those two are neighbours in R, impossible.

If |X| ≤ d−2, choose F avoiding X,u,v. Delete F instead of E, and write P′,R′ for the resulting isolates and support. This time m = 1. Both E and G survive, so p belongs to R′. The two points u,v are non-neighbours of p in the original graph. They cannot both lie in R′, by the lemma and the complete alternative. They cannot both lie in P′ since they are neighbours. Say u belongs to P′ and v to R′. The only non-neighbouring pair of R′ is then p,v, and d = r−1. Every other point of R′ belongs to its set L by the m = 1 part of the lemma.

The set R′ contains E, of size r, and at most one point of P since P is pairwise non-neighbouring and p already has v as its unique non-neighbour in R′. Thus at least d points of R′ belong to R. As d = r−1 ≥ 2, one of these is different from v. It belongs to the new L and is a neighbour of u in R. This contradicts the non-neighbour property for P′.

## The complete alternative also fails

Every single-edge deletion therefore leaves a complete support R of size (q−1)r+d and h isolates P. As above, for any p in P an edge G through p has at most d−1 points in R. Choose an edge F of R disjoint from G. After deleting F the complete support contains both E and G, in particular p and all of E. So replacing any one point of E by p gives an edge.

Let E′ be such a replacement. The old R remains entirely supported after deleting E′, so by its size it is still the complete support. Choose a second point of the old P, possible since h ≥ 2. It is isolated after deleting E′. Apply the replacement assertion to E′ and this second point, replacing a point other than p. The new edge contains two points of the old P, a contradiction. This finishes the induction.
