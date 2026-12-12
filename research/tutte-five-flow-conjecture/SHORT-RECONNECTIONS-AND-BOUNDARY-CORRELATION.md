# Short reconnections force boundary-support correlation

**Reviewed partial theorem, December 1, 2026.** Keep the original
vertex-minimum bridgeless cubic five-flow counterexample. On one cut,
histogram-preserving reconnections can force a quantitative overlap of
its two projective boundary supports, even though those supports are
disjoint under the original wiring. The new input is a literal short
cycle in an equal-order comparison graph. This differs from the
[strictly smaller-shore argument](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md#splicing-two-arbitrary-shores-of-different-sizes).

The path-pair hypotheses below are not proved for every large
counterexample. No isoperimetric peak or graph-order bound follows yet.

## 1. The original source and the equal-order return

Let $G$ be a smallest bridgeless cubic graph with no nowhere-zero
$\mathbb F_5$-flow, and let $U,W$ be complementary nonempty shores.
Use one fixed nowhere-zero $\mathbb Z_6$-flow as in IP. Label the
$p$ cut edges and express both boundary tuples in the outward
convention of $U$, negating the outward values on $W$.

For $`c\in\{1,2,3,4,5\}`$ let $I_c$ be the labels with six-flow value
$c$, and let $h_c=|I_c|$. Write $P,Q$ for the two complete
projective five-flow supports, retaining all nonzero internal-edge
conditions. Thus $P\cap Q=\varnothing$. The group
$\mathcal H=\prod_c S_{I_c}$ preserves the fixed six-flow histogram.
For any subgroup $\mathcal K\le\mathcal H$, let $\Omega$ range over
its orbits on the projective nonzero zero-sum five-flow port tuples.
Put
```math
 \mathcal C_{\mathcal K}(P,Q)
 =\sum_\Omega\frac{|P\cap\Omega|\,|Q\cap\Omega|}{|\Omega|}
 =\mathbb E_{\pi\in\mathcal K}|P\cap\pi Q|.                 \tag{SR1}
```
The second equality follows because a uniform group element sends
each point uniformly over its orbit. No independence of individual
port coordinates is asserted.

Glue fresh copies of $G[U]$ and $G[W]$ using any
$\pi\in\mathcal H$. This graph $G_\pi$ is loopless and cubic,
keeps all original vertices and internal edges, and has the restricted
six-flow as a nowhere-zero flow. It is therefore bridgeless.
If it is disconnected, every component has fewer vertices than $G$,
so every component has a five-flow by the original minimum.

If $G_\pi$ is connected and has a cycle of length at most ten,
it too must have a five-flow. Otherwise it would itself be a minimum
counterexample, contradicting the uniform girth-at-least-eleven
theorem in the [actual source statement](README.md#target-and-sources).
Parallel edges count as a cycle of length two. We use this uniform
minimum-counterexample theorem, not the possibly larger girth of the
particular graph $G$. Consequently
```math
 \mathcal C_{\mathcal K}(P,Q)
 \ge \Pr_{\pi\in\mathcal K}
       [\,G_\pi\text{ has a cycle of length at most ten}\,].
                                                               \tag{SR2}
```
Flow existence is equivalent to $P\cap\pi Q\ne\varnothing$,
after choosing either consistent convention for permutation images.
The inverse convention gives the same uniform probabilities.

## 2. Disjoint short port pairs in one color class

Fix a color class $I_c$ of size $h\ge2$. Choose a matching
$\mathcal M_U$ of $r\ge1$ unordered pairs of its labels and a
matching $\mathcal M_W$ of $s\ge1$ such pairs. Here matching
means that no port label occurs in two chosen pairs on that side.

Assume every pair of $\mathcal M_U$ has its physical ends joined
by a simple path inside $G[U]$ of length at most $a$, and every
pair of $\mathcal M_W$ has such a path inside $G[W]$ of length
at most $b$, where
```math
                         a+b+2\le10.                           \tag{SR3}
```
A path may have length zero if its two ports share an endpoint.
Paths for DIFFERENT pairs may share vertices or edges. Only port
labels are required to be disjoint.

Take $\mathcal K=S_{I_c}$, fixing all other labels. If one
chosen near pair is matched to one chosen far pair, their two
connecting edges and the two internal paths form a literal simple
cycle of length at most $a+b+2$. This includes zero-length paths:
the two shores are disjoint, and the two joining edges are distinct.

Let $X$ count these matched pairs for a uniform permutation.
With $N=\binom h2$,
```math
 \mu=\mathbb E X=\frac{rs}{N},\qquad
 \nu=\mathbb E[X(X-1)]
 =\frac{r(r-1)s(s-1)}
        {\binom h2\binom{h-2}2}\quad(h\ge4).                    \tag{SR4}
```
For $h=2,3$ define $\nu=0$. Then $r,s\le1$, so this is
the actual factorial moment and no zero denominator is used.

For the first moment, each fixed near pair has probability $s/N$
of being a far pair. For the second moment, two ordered distinct near
pairs are disjoint. Their first image is a prescribed far pair with
probability $1/N$, and the second image, conditional on it, is a
prescribed disjoint far pair with probability $1/\binom{h-2}2$.
There are $r(r-1)s(s-1)$ choices. This proves SR4.

Cauchy--Schwarz applied to $`X1_{\{X>0\}}`$ gives
$\Pr(X>0)\ge(\mathbb E X)^2/\mathbb E X^2$. Hence
```math
 \boxed{\mathcal C_{S_{I_c}}(P,Q)
             \ge\frac{\mu^2}{\mu+\nu}>0.}                       \tag{SR5}
```
This lower bound concerns the supports of the SAME original cut.

For $h\ge4$,
```math
 \frac{\nu}{\mu}
 =\frac{(r-1)(s-1)}{\binom{h-2}2}
 \le\frac{h-2}{2(h-3)}\le1.
```
The cases $h=2,3$ have $\nu=0$. Thus in all cases
$\mathcal C_{S_{I_c}}(P,Q)\ge rs/[h(h-1)]$.
If $h\ge4$ is even and both matchings are perfect, the sharper
bound is
```math
 \frac{\mu^2}{\mu+\nu}
 =\frac{h(h-3)}{(h-1)(3h-8)}\ge\frac13.                         \tag{SR6}
```
For $h=2$ it is one.

There is also a cardinality consequence when at least one port lies
outside $I_c$. Such a port is fixed and has nonzero value, so a
permutation of $I_c$ cannot be identified with a nontrivial
global scalar. Every non-singleton orbit therefore has size at least
$h$: for a nonconstant class tuple, the positions occupied by any
one value of multiplicity $1\le t<h$ already give
$\binom ht\ge h$ possibilities. A singleton orbit cannot meet
both $P,Q$, since they are disjoint. Therefore
```math
 |P|\,|Q|\ge
       h\,\mathcal C_{S_{I_c}}(P,Q)
       \ge h\,\frac{\mu^2}{\mu+\nu}.                            \tag{SR7}
```
For perfect even matchings this gives $|P||Q|\ge h/3$.
The fixed outside port is an explicit hypothesis of SR7.

## 3. Pairs using two different six-flow colors

Let $c\ne d$, with $h_c,h_d\ge1$. Choose matchings of $r,s\ge1$
label pairs on the two shores, each pair containing one label of each
color, with the same path hypothesis SR3. Use
$\mathcal K=S_{I_c}\times S_{I_d}$, fixing all other labels.
The two independent permutations give
```math
 \mu=\frac{rs}{h_ch_d},\qquad
 \nu=\frac{r(r-1)s(s-1)}
 {h_c(h_c-1)h_d(h_d-1)}\quad(h_c,h_d\ge2).                      \tag{SR8}
```
If either class has size one, then $r,s\le1$ and define $\nu=0$.
The proof again counts ordered disjoint image pairs. SR2 and the same
second-moment argument give
```math
 \boxed{\mathcal C_{S_{I_c}\times S_{I_d}}(P,Q)
                  \ge\frac{\mu^2}{\mu+\nu}
                  \ge\frac{rs}{2h_ch_d}>0.}                    \tag{SR9}
```
Indeed $\nu/\mu\le1$. If $h_c=h_d=h\ge2$ and both pair
matchings are perfect, then $\mu=\nu=1$, giving a lower bound
of $1/2$. For $h=1$ the probability and lower bound from the
exact moment formula are one.

## 4. Metric exclusion and the maximum-cut gate

In particular, if $P,Q$ have disjoint orbit profiles under
$\mathcal H$, no shared unordered pair of six-flow colors can have
internal port distances $a,b$ on the two sides with $a+b+2\le10$.
The one-pair cases of SR5 and SR9 prove this without a density
assumption. Equivalently, whenever both minimum distances are finite,
their sum must be at least nine. Distances zero and repeated colors
are included. This is a necessary geometric condition on an
orbit-disjoint candidate; ordinary disjointness $P\cap Q=\varnothing$
alone is not substituted for orbit disjointness.

A maximum vertex cut of a cubic graph has at most one internal
incidence at each vertex: flipping a vertex with at least two
internal incidences would increase the cut. Thus each induced
shore is a disjoint union of isolated vertices and edges. Ports
in the same component have internal distance at most one.
Every shared color-pair matching in these components therefore
satisfies SR3, with $a,b\le1$.

This does not force large matchings of the SAME color-pair on
both sides. The following exact local ledger shows the gap if one
uses only these component types and equality of the five color totals.
On the near side take nine four-port components of type $1245$ and
three of type $2334$. On the far side take four three-port
components of type $222$, four of type $444$, three four-port
components of type $1113$, and three of type $3555$. Both totals,
in color order $1,2,3,4,5$, are
```math
                            (9,12,6,12,9).                       \tag{SR10}
```
Every three-port type sums to zero modulo six. Each four-port type
is a valid two-vertex six-flow fragment: the partitions
$12|45$, $23|34$, $11|13$, and $35|55$, respectively, have
opposite nonzero sums, so the connecting internal edge is nonzero.

Yet the multiset intersection of ANY near component type with ANY
far component type has cardinality at most one. No unordered
color-pair occurs in components on both sides, so every corresponding
product $rs$ is zero. This is a finite port ledger, not a claimed
realization as a maximum cut of an original critical graph.
It does not establish absence, original minimum, girth, or global
maximum-cut optimality. It shows exactly why the local matching
condition plus histogram balance cannot by itself force the desired
linear pair-event count.

The proved correlation and metric exclusion retain all actual
internal flow constraints and the original minimum. For a profile
or core bound, one must still force enough shared short pairs on
some original cut, use longer reconnection patterns, or supply a
further restriction on its boundary supports.

## 5. A common pairing on every even cut

Consider an even cut of size $`p=2m`$ in the original minimum with at least two vertices on each side. There is a single perfect matching of the **physical ports** such that completing each shore separately by joining its matched endpoints produces two bridgeless cubic graphs. The same matching is used on both shores, without any relabeling of the original cut. This is an application of Tibor Jordán's simultaneous splitting theorem for even connectivity requirements. [Jordán, Theorem 5.2, pp. 17–18](https://www.brics.dk/RS/99/37/BRICS-RS-99-37.pdf#page=20).

Here are the hypotheses for applying the theorem even when several ports have the same endpoint, or the shore vertex counts differ. Use a common ground set consisting of all original vertices together with one new vertex $`t_i`$ for each port. In each of the two graphs use exactly the same cap edges $`st_i`$. In the first graph keep the internal edges of the first shore. Attach each $`t_i`$ to its physical endpoint in that shore by two parallel edges. Attach every unused original vertex of the other shore to a fixed vertex of the first by two parallel edges. In the second graph do the reverse construction. In each model these added edges form connected clusters, one per retained original vertex. A cut splitting a cluster costs at least two. A nontrivial cut between unions of clusters, putting the cap on either side, is precisely a cut in the original graph with the whole other shore on the side of the cap. Thus each model is two-edge-connected between the common ground vertices. The star is identical and has even degree. Jordán's theorem with both connectivity targets two supplies simultaneous complete splitting at the cap.

Contract the clusters in each completed model. The edges between retained vertices are precisely the internal edges and the new edges of the common port matching. Their graph is connected and bridgeless by the cut test under contraction. Restore any loops from pairs at a common physical endpoint when counting degrees, so the result is cubic. In fact such a loop cannot occur in a connected bridgeless cubic graph on at least two vertices, because the remaining edge incident to its vertex would be a bridge. Both graphs are smaller than the original and therefore have nowhere-zero five-flows.

Order the two ports of each pair once, using the same physical order on both shores. Assign the first port its outward boundary current in a common sign convention. The other port in its pair has the opposite value. Each completed shore thus has a nonempty projective response set in a space of just
```math
                  4^{m-1}=4^{p/2-1}                                  \tag{SR11}
```
states. The two sets are disjoint, since a common state would glue on the original wiring. For any state on each side, partition the pairs by whether their magnitudes agree in $`\mathbb F_5^\times/\{1,-1\}`$. Rescaling one side by two exchanges agreement and disagreement. At most $`\lfloor m/2\rfloor`$ pairs then have different magnitudes. All other currents can be matched by choosing whether to swap the two physical attachments in each of those pairs. Repair on the original wiring still requires equality of whole projective states. The smaller alphabet in SR11 applies to this paired section. It does not replace the complete support alphabet in the isoperimetric bound IP1.

There is also a bound with the original physical wiring kept throughout. For the $`m`$ matched pairs, write $`a_j,b_j\in\mathbb F_5^\times`$ for the two chosen flows at the first port, in the same sign convention. Some scalar $`t\in\mathbb F_5^\times`$ occurs at least $`\lceil m/4\rceil`$ times among the ratios $`a_j/b_j`$. Rescale the second flow by $`t`$ and use the original cut edges with the values prescribed on the first side. At each disagreeing pair the two endpoint errors on the second shore are opposite nonzero values. Add a single edge between those two endpoints and give it the value canceling the errors. If the endpoints coincide the errors already cancel. All existing edges keep a nonzero value. Thus the original graph becomes five-flowable after adding at most
```math
                           m-\lceil m/4\rceil                         \tag{SR12}
```
edges on one chosen shore, each joining the endpoints of a distinct pair of the common matching. The construction works on either shore by exchanging them. In particular for a four-edge cut a single such extra edge suffices. This repair uses the same two smaller flowable graphs produced by SR11.

## Review status

The author read the complete written proof, recomputed both factorial
moments and the cardinality bound, and checked every entry of SR10.
The equal-order return uses the uniform minimum-counterexample
girth-eleven input already recorded in the source statement.
Two independent readers checked the entire saved SR1--SR10 proof at
SHA-256 9d3a3cc2585a693b413c81d3b613c1a6b9be0f55d4a7b97ebde114bcf943b8a5,
including the original-source return, both moment calculations, the
projective orbit bound and the full component ledger. These reads do
not claim a new audit of the external girth theorem's proof. No
numerical graph census, formal verification, uniform pair-packing
bound or graph-order bound is claimed.

An independent reader checked the simultaneous-splitting construction against
Jordán's exact common-ground-set and even-connectivity assumptions, including
the contractions, cubic degrees, possible loops and the projective state
count. SR12 follows by the four possible nonzero scalar ratios and correcting
the two signed errors of each unmatched pair.
