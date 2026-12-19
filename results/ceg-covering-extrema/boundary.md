# Which exceptional systems can affect the product?

Continue with the [parameters of the covering problem](README.md). The [induction](all-matchings.md) leaves h = 1, so n = k+r and k = (q−1)r+d+1, where k is the transversal number. We need only d ≥ 1. Here **exceptional** means ρ = q+2. The independence number is r.

## Cutting down the parameter range

Let B be the best product among the complete r-graph and the complete cores with attached points. For this order,

```math
B=\max\left( (k+1)\lceil n/r\rceil,
    \max_{1\le j\le k} j(k+1-j+\lceil j/r\rceil) \right).
```

The exceptional product k(q+2) need only be considered when it is at least B, including ties. Taking the best integer j for the lower estimate j(k+2−j) gives B ≥ ⌊(k+2)²/4⌋. Thus k ≤ 4q+3. In particular q = 1 needs only k ≤ 7.

Now let q ≥ 2. Taking j = ⌈k/2⌉ gives

```math
B \ge (k^2-1)/4 + k/2 + k^2/(4r).
```

It follows that k(1+1/r) ≤ 4q+6+1/k. Substituting k ≥ (q−1)r+2 gives (q−1)(r−3) ≤ 8+1/k−2/r, strictly less than 8. For r ≥ 4 it suffices to consider q ≤ 8 and r ≤ 10. For r = 3 take the nearest integer to 3(k+1)/4. The quadratic j(k+1−2j/3) gives B ≥ 3(k+1)²/8−1/6. Since q ≤ (k+1)/3, k²−38k+5 ≤ 0 and q ≤ 12.

Evaluating the displayed integer maximum on this small rectangle gives the following complete list for q ≥ 2. Each row includes the endpoints.

| d | r | q |
| --- | --- | --- |
| 1 | 3 | 2 through 9 |
| 1 | 4 | 2 through 4 |
| 1 | 5 | 2 through 3 |
| 1 | 6 through 9 | 2 |
| 2 | 3 | 2 through 6 |
| 2 | 4 | 2 through 3 |
| 2 | 5 through 7 | 2 |
| 3 | 4 or 5 | 2 |

Here is a direct way to reproduce these comparisons.

```python
for q in range(2, 13):
    for r in range(3, 11):
        for d in range(1, r):
            k = (q-1)*r+d+1
            best = (k+1)*((k+2*r-1)//r)
            for j in range(1, k+1):
                best = max(best, j*(k+1-j+(j+r-1)//r))
            if k*(q+2) >= best:
                print(d, r, q)
```

## The divisibility obstruction giving examples

If d = r−1, then n = (q+1)r. Fix three distinguished points and take the r-sets meeting them in an even number of points. No point is isolated. Every (r+1)-set contains an edge by deleting a distinguished point in the odd case or an ordinary point in the even case. Some r-set is missing. A cover in q+1 edges would have to be a partition, impossible by parity. Thus all these cases are exceptional, including q = 1.

## The one-edge deletion rule

For q ≥ 2, delete any edge E and all its points. Exactly as in [the matching deletion argument](all-matchings.md#deleting-matching-edges), the residual transversal number is (q−2)r+d+1. There are two alternatives.

- **Complete.** There is one isolate p and a complete support C on (q−1)r+d vertices.
- **Exceptional.** There are no isolates and the residual graph is exceptional with quotient q−1 and the same d.

In the complete case an edge G through p has at most d−1 points in C. Otherwise q−1 disjoint edges in C could avoid d of these points. Along with E and G they would cover the entire graph. In particular one can choose an edge F in C disjoint from G.

If every deletion is complete and q ≥ 3, deleting F leaves a complete support containing E and G. Its size is at least 2r. It contains an edge through p disjoint from E, contradicting the choice of p.

## Two matching edges with complete deletions

Suppose q = 2 and every deletion is complete. For any E the argument with F shows that E together with p spans a complete (r+1)-set D. Its complement C is complete on r+d vertices.

If d ≥ 2, delete any edge of C. The residual complete support contains D and at least one further point c of C. Hence there is an edge G consisting of c and r−1 points of D. Deleting G leaves all of C except c supported. To reach size r+d the complete support must also include a point z of D. This makes an edge consisting of z and r−1 points of C. But deleting the edge D minus z already leaves the whole of C supported, exhausting the allowed size r+d. This contradiction rules out d ≥ 2.

For d = 1 put w = r+1. The complete w-sets come in complementary pairs. Each edge belongs to just one such set. Indeed its completion by p is forced, since if an extra vertex c from C were also possible, deleting C minus c would leave both completions supported on more than w vertices. Disjoint edges must therefore belong to complementary w-sets. Two distinct noncomplementary complete w-sets meet in at least three points, or one could delete one point from each to get disjoint edges. By complementation they also meet in at most w−3 points.

Consequently the radius-one balls around these complete sets in the Johnson graph on the w-subsets of a 2w-set are disjoint. Here one step exchanges a single point. They cover all w-sets because each contains an edge. Hence 1+w² divides the central binomial coefficient. For w from 4 to 10 the remainders are respectively 2, 18, 36, 32, 0, 76 and 27. At w = 8 there would be 198 centres, with each point in 99 centres by complementation. For two fixed points let z count centres containing both. Their balls each contain 49 sets containing both points. A centre containing exactly one contributes 7 such sets, and a centre containing neither contributes none. This gives

```math
3003=\binom{14}{6}=49z+7(198-2z),
```

which has no integral solution. This excludes all needed d = 1 cases with complete deletions.

## The Fano case

The only additional two-edge case needed below is q = 2, r = 4, d = 2, on 11 points. Here a noncomplete deletion is an exceptional system on seven points. Its complementary triples cover every pair, meet pairwise, and have empty total intersection. They must form a Steiner triple system.

Indeed no two points can meet all the triples. Otherwise every pair of the other five points extends by one of the two colours. Disjoint pairs must have the same unique colour, hence all pairs have one colour by connectivity. A triple avoiding this colour would have to meet every pair of the other five points. This would require at least four points. If two triples shared two points a,b, take a third triple avoiding a,b. It must use the two distinct tips and one of the other three points. The two points still unused must extend by a or b, giving a disjoint triple. Thus each pair occurs once.

There are seven triples, each point occurs three times and any two distinct complementary edges meet in exactly two points. Fix an edge E of this four-uniform system. Its three outside points index the three distinct perfect matchings of E. For each outside pair, the two edges containing that pair cut out a perfect matching on E. To see this, the omitted outside point occurs in exactly two triples besides the triple outside E. Their other pairs partition E, and no pair can repeat.

In the 11-point system suppose first that **every** deletion has this seven-point form. Two edges meeting in three points have a common disjoint edge, since the other six points contain an edge by independence number four. Deleting it gives a contradiction. Thus each triple lies in at most one edge, so there are at most 165/4 edges. But every five-set contains an edge and each edge lies in seven five-sets, requiring at least 462/7 edges.

There is therefore a complete deletion, with edge E, isolate p and complete six-set C. Take G through p. It meets C in at most one point. If some four-set F of C disjoint from G gives a complete deletion, then D consisting of E and p is complete. Otherwise deleting any such F gives the seven-point form. Since G meets E in two points in this form, G contains a point c of C. For every other point u of C, deleting C minus c,u gives the seven-point form with outside points p,c,u relative to E. Thus each pair p,u with u in C occurs with some pair of E in an edge. If **any** deletion of a four-set in C is complete, it therefore supports p as well as E, again making D complete. In the remaining situation, every two distinct points u,v of C give the seven-point form after deleting C minus u,v. The pairs p,u and p,v then cut out different perfect matchings of E. These matchings depend only on the edges on E and the specified pair, so this would require six distinct perfect matchings on four points.

Once D is complete, deleting any four-set of C leaves D, forcing the complete alternative since the seven-point form has no edges meeting in three points. As before, this produces an edge G with one point c of C and three points of D. Deleting G leaves the complete five-set C minus c, again forcing the complete alternative. It supplies an edge with one point z of D and three points of C, impossible after deleting D minus z. This finishes the Fano case.

## Reading the table

For q = 1 the complementary blocks have size d+1. They are intersecting, have empty common intersection, and cover all d-sets. We need three small boundary tests for the q ≥ 2 table.

- For d = 1 and r ≥ 3, intersecting pairs with no common point form a triangle and cannot cover all points.
- For d = 2 and r ≥ 5, the complementary triples cannot exist. Fix a triple T. Every pair outside T extends by a colour in T. As there are at least five points outside T, disjoint pairs force the same unique colour, say x, throughout. A triple avoiding x has to meet every outside pair, hence contains at least four outside points, impossible.
- For d = 3, r = 5, four-sets on nine points are excluded by the [four-case recursion](finite.md#the-nine-point-check).

Thus for each fixed r,d in the table with d less than r−1, start at q = 1. If that case is excluded, every deletion for q = 2 must be complete and the two-edge argument applies. The seven-point case instead needs the Fano argument just given. Increasing q one at a time, exclusion at q−1 forces complete deletions and hence exclusion at q. In particular the only contributing exceptional systems in the table have d = r−1.
