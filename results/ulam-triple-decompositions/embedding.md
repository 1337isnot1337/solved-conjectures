# A graph embedding with disjoint label sets

This is the probabilistic step in [the triple-system argument](overlap.md). The two graphs can have very different orders and degree distributions. The labels allow us to reserve a different third vertex for every triple extracted from a projection.

Write L = log n, using natural logarithms. Throughout this lemma
```math
 n^{1/3-1/1000}\le t\le (nL)^{1/3},\qquad
 1\le z\le L^4,\qquad
 D=1+\log(nL/t^3),\qquad W=D+2\log z .
```

**Lemma.** Fix positive constants a and A. Let Q be a simple graph with at most AtL vertices and at least at² edges. Let R be a bipartite graph with two parts of at most n vertices each and at least ant²/z² edges. Each edge of R carries a set of at most L⁴ labels, possibly empty. At each vertex a given label occurs on at most L⁴ incident edges.

There is a subgraph of Q with at least
```math
 c\,tL/W
```
edges and an injective embedding of it into R under which the label sets of the image edges are pairwise disjoint. The conclusion holds for sufficiently large n, with c positive depending only on a,A.

## Preparing the graphs

Reduce a if necessary so that a ≤ 1/16. Trim Q to the ceiling of at² edges. At most (2a+o(1))t vertices have degree above t. The edges with both endpoints among them number at most (2a²+o(1))t². Each remaining edge has an endpoint of degree at most t. Randomly bipartition the vertices into X,Y. For each such edge keep it if a designated low degree endpoint lies in Y and the other endpoint in X. The probability is 1/4. Thus some choice retains a constant times t² edges. Delete vertices of Y with degree less than bt/L, choosing the positive constant b small enough in terms of a,A. This costs at most Abt² edges. The retained bipartite graph has
```math
 bt/L\le d_y\le t\quad (y\in Y),\qquad
 \sum_{y\in Y} d_y\ge b t^2
```
after decreasing b if necessary. We use only this graph inside Q.

Pad R with isolates to n rows and n columns. Trim its edge count to E, the ceiling of ant²/z². Put δ = 1/100 and let s be the floor of n to the power 1−δ.

## When one side is concentrated

Suppose some s rows, or some s columns, meet at least E/4 edges. Take these s vertices and the whole opposite side, and map X and Y by independent uniform injections to the two sides of this rectangle, X to columns and Y to rows. The expected number of image edges in R is at least
```math
 \frac{bt^2 E}{4sn}\ \gg\ \frac{t^4}{s z^2}\ \gg\ t L .
```
Here t³ ≥ n to the power 1−3/1000, which suffices even with z = L⁴.

Condition on the images of the two endpoints of an edge that has landed in R. For any other edge, expose one endpoint if necessary, leaving a fresh endpoint with at least s−1 possible locations, uniform among them. At most L⁸ choices can give an edge sharing a label with the first one. This also applies to two edges sharing an endpoint. The union bound over the other edges gives probability O(t²L⁸/s) = o(1) of any collision with the first. Count only edges having no collision. Their expectation still gives the claim.

## Finding many possible rows

We may now delete the s highest degree rows and the s highest degree columns, leaving at least E/2 edges and maximum degree at most E/s. Keep the deleted vertices as isolates. There are at least a constant times $`n^{1-\delta}`$ rows of degree at least E/(4n), since all lower degrees together contribute at most E/4. For each of those rows retain a designated set of exactly K neighbours, where K is the floor of E/(4n).

Inject X uniformly into the n columns. Fix y in Y, put d = d_y, and let S be the image of its neighbourhood, a uniform d-set. Set
```math
 r=\left\lceil\eta\frac{Ld}{Wt}\right\rceil
```
for a sufficiently small positive constant η. A candidate row has at least r designated neighbours in S. We first show that each row with a designated set is a candidate with probability at least n to the power −δ.

The number H of hits has mean μ = dK/n and variance at most μ by sampling without replacement. If r = 1 the probability is at least
```math
 1-e^{-\mu},\qquad \mu\gg\frac{t^3}{n L z^2}\ge n^{-3/1000} L^{-9}.
```
If r ≥ 2 and μ ≥ 2r the probability is bounded below by a positive constant, since Cauchy–Schwarz gives
```math
 \Pr(H\ge\mu/2)\ge\frac{\mu^2}{4(\mu^2+\mu)}.
```

Finally take r ≥ 2 and μ below 2r. In this range r ≤ 2ηLd/(Wt), and r is at most both d and K/2 for all sufficiently large n. Writing falling factorials with a subscript, we have
```math
 \Pr(H=r)=\binom dr \frac{(K)_r(n-K)_{d-r}}{(n)_d}
 \ge \left(\frac{\mu}{2r}\right)^r e^{-4\mu}.
```
Indeed the binomial coefficient is at least (d/r) to the power r, the first r factors give at least (K/(2n)) to the power r, and the other factors are each at least 1−(K+d)/n. Use d ≤ K and K = o(n). Since η ≤ 1,
```math
 \frac{2r}{\mu}\ll \frac{nL z^2}{t^3}=e^{W-1}.
```
The negative logarithm of the probability is therefore at most a constant times rW, hence at most a constant times ηL. The constants are independent of η. Choosing η sufficiently small proves the probability bound in all cases.

Let Z count the candidate rows for y. Its expectation is at least a constant times $`n^{1-2\delta}`$. For two designated sets P and Q′, the covariance of the two candidate indicators is at most
```math
 d\,|P\cap Q'|/n .
```
In fact for disjoint sets the covariance is nonpositive. Conditional on the number sampled from the first set, the chance of at least r hits in the second decreases as that number increases. Removing the intersection from the first set makes the sets disjoint and changes its indicator only if the sample meets the intersection. This gives the displayed bound.

Summing intersections column by column, using the maximum degree, gives
```math
 \mathrm{Var} Z \le n+d(E/s)^2
 \le n^{5/3+2\delta+o(1)}=o((\mathbb E Z)^2).
```
Consequently with probability tending to one there are at least $`2n^{0.95}`$ candidate rows.

## Avoiding collisions

For each row, at most nL⁸ pairs of incident edges share a label. The chance that S contains the columns of a given such pair is at most (d/n)². The expected number of rows with any internal collision on S is therefore at most d²L⁸, which is o($`n^{0.95}`$). By Markov's inequality, with probability tending to one y has at least $`n^{0.95}`$ candidate rows with no internal collision. Call y good in that event.

All probability estimates are uniform in y. By linearity of expectation we can fix the injection of X so that the sum of d_y over good y is at least bt²/2. We need no simultaneous concentration over the different neighbourhoods.

Process just the good y in any order, selecting a fresh candidate row and exactly r of its hits each time. There are O(tL) steps, each taking O(L) edges with O(L⁴) labels each. A previously used label and a fixed column together rule out at most L⁴ rows. Even checking every used label against every column in the image of X rules out only O(t²L¹¹) rows. This and the number of already selected rows are both o($`n^{0.95}`$). A fresh row with no collision is always available. Finally the edge count is at least
```math
 \sum_{y\ {\rm good}}\eta \frac{L d_y}{Wt}\ge \frac{b\eta t L}{2W}.
```
This proves the lemma.
