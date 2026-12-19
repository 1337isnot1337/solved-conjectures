# A degree bound on the larger side of a bipartite remainder

12 December 2026, eg13. Partial written argument for [Erdős #64](https://www.erdosproblems.com/64), tracked in [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Self-audit only. No formalization or priority claim. See the [source and overlap log](SOURCES.md).

Assume a counterexample exists. Choose $G$ of least order $n$ and then fewest edges. Thus $G$ is simple, has minimum degree at least three, and has no simple cycle of length $2^k$ for $k\ge 2$. No two vertices of degree at least four are adjacent, since we could delete their edge.

**Proposition.** Suppose $A$ is an independent set of size $m$ whose neighborhood $X$ has size $m+1$. If at most two vertices of $X$ have more than three neighbors in $A$, then every vertex of $A$ has degree at most four.

**Application.** Suppose $`G-\{x,y\}`$ is bipartite with parts $A,B$ where $a=\lvert A\rvert\ge b=\lvert B\rvert$. Then $a-b\le 1$. If $a=b+1$ and every vertex of $B$ has at most three neighbors in $A$, the proposition bounds every degree in $A$ by four. The two deleted vertices can have arbitrarily many neighbors. In fact the hypothesis only needs at most two exceptions in $`B\cup\{x,y\}`$ altogether. This leaves equal sides and the case of more exceptions open. Even in the unequal case it does not exclude all counterexamples.

## The one-defect argument

Pick disjoint branch vertices and midpoints in $G$. At each used midpoint choose two distinct neighboring branches and project the two-edge path to an edge. A parallel pair gives a square in $G$, and a simple cycle in the projection lifts to a simple cycle of twice the length in $G$.

Call a branch defective if its projected degree is one or two. Every nonempty projection has at least two defects. Indeed, discard isolates and suppose at most one of the $r$ remaining vertices is defective. We have $r\ge4$ by simplicity, and at least $(3r-2)/2$ distinct midpoints. Hence $2r-1\lt n$. If the exceptional vertex is a leaf, delete it first. This leaves a graph of minimum degree at least two, with at most one vertex of degree two. At minimum degree three we already have a smaller counterexample. Otherwise identify the two degree-two vertices in two disjoint copies. All cycles stay within single copies, again contradicting minimality.

At each midpoint of an independent set choose any three neighbors and give the three incidences bits $u,v,u+v$ over the binary field, using fresh variables at each midpoint. A nonzero assignment defines a nonempty projection on the neighborhood. At a branch with incident bits $w_i$, set

```math
g(w)=1+\sum_i w_i+\sum_{i\lt j}w_iw_j .
```

This is one at weight zero and zero at weights one and two. The product over every branch except one is therefore the indicator of the zero assignment. In $2m$ variables that indicator has degree $2m$ after multilinearization. This proves that every nonempty independent set of size $m$ has at least $m+1$ neighbors, as in [Prixkuri, section 6.8](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md). It also gives the part-size assertion and $`X=B\cup\{x,y\}`$ in the unequal case.

## Freeing two branches

Here is a useful consequence for any tight pair $A,X$ as in the proposition, **without** the hypothesis on the degrees in $X$. Omit two distinct branches $x,y$ from the product. The assignments on which the remaining product is one include zero. The degree is at most $2m-2$, so the number of such assignments is even and their sum as binary vectors is zero. Indeed the sum over all inputs of a polynomial of degree below the number of variables vanishes in the binary field. This applies also after multiplying by any one incidence bit.

Every nonzero such assignment has defects precisely at $x,y$. All nonisolated vertices belong to one component, since otherwise some component would have at most one defect. At either exceptional branch adjoin a dummy coordinate equal to the parity of the incidence bits. Each nonzero assignment now gives an unordered pair of coordinates there. The multigraph of pairs has all degrees even and an odd number of edges. In particular it contains an odd cycle. This observation uses only the accepted assignments, without assuming that the quadratic test accepts every healthy degree.

Now choose $x,y$ to include all the exceptions in the proposition. Write $`B=X-\{x,y\}`$. The test at each $b\in B$ accepts exactly equality of its three bits, padding missing incidences by zeros. There are $2m-2$ linear equations on $2m$ variables. Their common kernel has dimension at least two. Every nonzero solution has augmented weight two at each of $x,y$, so projection onto either block is injective. A binary vector space whose nonzero words all have weight two has dimension at most two. Two distinct such words have intersecting supports since their sum also has weight two. The resulting three pairs form a triangle, and no further pair meets all three unless it is already in that triangle. Thus the kernel has dimension exactly two, and the three nonzero assignments give a triangle at each exceptional branch.

## Varying a midpoint of degree at least five

Suppose $h\in A$ has degree $d\ge5$. Keep the selected triples everywhere else. Allow any even bit vector $p$ on all $d$ incidences of $h$, still imposing the linear tests at $B$. We use this relaxation only for linear algebra. An actual projection can use $h$ at most once.

The resulting space $K$ has dimension at least $d-1$. For a triple $D$ of positions at $h$, the subspace with $p$ supported on $D$ has dimension exactly two by the preceding section. Let $l$ be the dimension at $p=0$. The image in the even space on $d$ coordinates has codimension at most $l$ and meets every even triple space in dimension $2-l$. In particular $l$ is zero, one or two.

- For $l=1$ the image must be a hyperplane of the even space. Among $d$ binary coefficients of a defining equation three are equal, and that entire even triple space is contained in the hyperplane, a contradiction.
- For $l=2$ no pair belongs to the image. Yet at most two additional binary equations define it inside the even space, so two of the $d$ positions have identical columns. Their pair belongs to the image.

Consequently $l=0$, and projection maps $K$ bijectively to the even space on the $d$ positions. At $p=0$, the $2m-2$ equations on the $2m-2$ other variables are nonsingular. They therefore have a unique solution for **every** prescribed $p$, including odd vectors.

For $p$ a pair, its two responses at $x,y$ have augmented weight two. At a given branch different pairs give different responses. To see this for disjoint pairs, injectivity on triples alone would not suffice. Instead use that all the pairs through a fixed position give distinct, pairwise intersecting pairs by the triangle property. There are $d-1\ge4$ of them, so they form a star. Indeed, a pair missing the center of two intersecting pairs would complete a triangle and preclude a fourth. By linearity the remaining pairs join the corresponding leaves. Thus at each branch there are $d$ distinct coordinates labeled by the positions at $h$, and every even input gives precisely its copy in those coordinates. In particular both branches have degree at least $d-1\ge4$ and neither is adjacent to $h$.

## The odd inputs

Identify the $d$ distinguished positions at each branch with $`I=\{1,\ldots,d\}`$. The augmented responses are linear, so on odd inputs $J\subseteq I$ they have the form

```math
(J\mathbin{\triangle} U,\ J\mathbin{\triangle} V)
```

for fixed odd masks $U,V$ in the two respective coordinate sets. Here the triangle symbol means symmetric difference. The masks may contain positions outside $I$.

For every singleton or triple $J$, at least one response has weight two. Otherwise delete one of the active incidences at $h$. Its branch is in $B$ and had all three bits set, so it retains degree two. Every other midpoint now has zero or two selected incidences, and all other branches are healthy or absent. This is a nonempty one-defect projection, which is impossible.

For clarity, a mask of weight one covers a singleton exactly when it misses it, and covers a triple exactly when its position belongs to the triple. A mask of weight three covers its own singletons and the triples meeting it in two positions. A mask of weight five covers just the triples contained in it. Larger masks cover nothing.

Two weight-one masks miss some triple. For weights one and three, the weight-one position, if distinguished, must belong to the other mask to cover its singleton. Among the remaining distinguished positions there are at least two outside the weight-three mask, and a third position can be chosen, giving an uncovered triple. For two weight-three masks, covering all singletons requires their union to contain $I$. One of them is wholly in $I$ and meets the other in at most one position. Its triple is uncovered. A weight-three mask with a larger mask cannot cover all singletons.

The only remaining possibility, after exchanging the branches, is

```math
d=5,\qquad U=\{t\},\quad t\notin I,\qquad V=I .
```

Indeed the weight-one position must be outside $I$, and the larger mask must cover all triples. We will exclude this last possibility by summing equations in the graph.

## A parity obstruction at five

For each $`a\in A-\{h\}`$ set $p=0$ and require odd parity at $a$ instead of even, leaving the other midpoint parities even. This affine change is made on the chosen triple at $a$, and the same nonsingular system gives a unique solution. Let its two augmented responses be the label $L(a)$. All responses depend linearly on the vector of prescribed parities and on $p$.

Write $L(a)=(P,Q)$. For every empty set or pair $J\subset I$, at least one of $P\mathbin{\triangle}J$ and $Q\mathbin{\triangle}J$ has weight two. Otherwise drop one selected incidence at the odd midpoint $a$. This would give at most one defect. If the projection became empty, the dropped incidence alone would have given weight two after augmentation at an exceptional branch, since a branch in $B$ cannot have had just one active bit. This too is impossible.

It follows that every label has one of these forms.

1. One block is empty and the other has size two.
2. A label of type $S$ has first block $`\{i,s\}`$ and second block $`I-\{i\}`$ with $i\in I$ and $s\notin I$.
3. A label of type $T$ is the reverse of type $S$.

Indeed the empty input forces one block, say $P$, to have size two. Every pair inside $I-P$ must be covered by $Q$. There are at least three positions there, so $Q$ cannot have size two, since no set meets all three pairs of a triangle in exactly one point. A nonempty $Q$ must then have size four and contain $I-P$. This excludes $P$ disjoint from $I$. If $P\subset I$, taking $J=P$ forces $Q$ also to contain $P$, which is impossible. This proves the list.

**Addition rule.** Every zero sum of three labels on the list has an even number of type $S$. Three of type $S$ have nonzero sum in the second block, since three omitted positions cannot cover $I$. To get a single $S$ from two labels of other types, two labels of the first form cannot give both a nonempty first block and a second block of size four. One first-form label plus one $T$ either has second block of size two or first block of size four. Two $T$ labels have their first blocks inside $I$. These alternatives exhaust the list.

If a selected incidence at $a$ leads to $x$ or $y$, setting just that bit solves the system defining $L(a)$, so its label is of the first form. At any $b\in B$ with three retained incidences and no edge to $h$, activating just those three incidences shows that the three incident labels sum to zero. If $b$ meets $h$ at position $i$, all three incidences at $b$ are retained, since the response to $`p=\{i\}`$ must have equal bits there. Activating just the three incidences shows that the other two labels sum to the response at $`p=\{i\}`$, namely $`(\{i,t\}, I-\{i\})`$, itself of type $S$. Thus exactly one of those two labels is of type $S$.

Finally take the solution with $`p=\{1\}`$ and all other midpoint parities even. Sum the parity equations over the midpoints with labels of type $S$. There is no contribution from $x,y$. Incompletely retained branches of $B$ have all bits zero, and the fully retained ones away from $h$ contribute an even number by the addition rule. Of the branches meeting $h$ only the first is active and it contributes exactly one. This contradicts the sum being zero and proves the proposition.

## Local cross-check

Run [check_labels.py](check_labels.py) with Python 3.12. For five distinguished positions it finds one odd covering pair up to order and outside names. With six extra positions per block it finds 170 possible even labels and 2,880 ordered zero-sum triples, all obeying the addition rule. The six extra positions suffice since each of three blocks of weight at most four must use every outside coordinate in the sum an even number of times collectively. This checks the local mask calculation. The projection, rank argument and graph parity step are written proofs.
