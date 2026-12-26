# Review of the finite linear space bound

## Which question the bound answers

The source is P. Erdős, J. C. Fowler, V. T. Sós and R. M. Wilson, *On 2-designs*, Journal of Combinatorial Theory, Series A **38** (1985), 131–142, <https://doi.org/10.1016/0097-3165(85)90064-0>. Write $`n`$ for their $`p`$ and $`v=n^2+n+1`$.

* **Definition.** Pairs have unique lines and line sizes exceed one. We require $`b\ge 2`$. The pair axiom in isolation admits one full line, a counterexample at every order. Page 132 invokes $`b>1`$ in the minimum-line discussion, and Lemma 1 calls the one-line case degenerate. See <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=1>, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=5>.
* **Problem 1.** Page 141 asks for a bounded additive error at $`n^2+3n`$ with the hypotheses of Theorem 4, p. 133. Theorem 4 excludes a near pencil, a plane and any replacement of one plane line by a linear space on those same points. Only Theorem 3 restricts the replacement to a near pencil or plane at its particular line count. See <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=3>. The proof gives $`b\ge v+2n`$ for every integer $`n\ge3`$. A one-line replacement can still produce counts below this bound. In a plane of order three, replacing a four-point line by its six pairs gives $`13-1+6=18`$ lines.
* **Problem 5.** Page 142 asks for the minimum or an improved estimate with two disjoint lines of size $`n+1`$, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=12>. The question refers to Lemma 6. The disjoint-line argument appears in Lemma 5 on p. 136, <https://real.mtak.hu/110565/1/1-s2.0-0097316585900640-main.pdf#page=6>. The two specified lines need not be longest. The three excluded families cannot contain such a pair. This gives the improved estimate for $`n\ge3`$. The classification for $`n\ge5`$ gives the exact minimum $`v+2n`$ when a plane of order $`n+1`$ exists and the lower bound $`v+2n+1`$ otherwise. It gives no exact higher minimum.

## Earlier statements and examples

In *Problems and results on block designs and set systems*, Congressus Numerantium **35** (1982), 3–16, Erdős sets aside the one-block design on p. 3, <https://users.renyi.hu/~p_erdos/1982-23.pdf#page=1>. On pp. 9–10 he assumes the existence of a plane of order $`n`$, takes $`b>v`$ and suggests $`c=1`$ in $`b>n^2+(2+c)n`$ outside one-line replacements. See <https://users.renyi.hu/~p_erdos/1982-23.pdf#page=7> and <https://users.renyi.hu/~p_erdos/1982-23.pdf#page=8>. The integer bound proved here implies that proposal for $`n\ge3`$. The 1985 formulation drops the plane-existence assumption.

The earlier gap $`v\lt b\lt v+n`$ is already ruled out by Theorem 2 on p. 132 of the 1985 paper. The associated question at <https://www.erdosproblems.com/903> concerns that smaller interval. Totten's classification of restricted spaces assumes $`(b-v)^2\le v`$, which here implies $`b-v\le n`$, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DC8ABEBF93ADAB218DF0541369BD29FB/S0008414X00020125a.pdf/classification-of-restricted-linear-spaces.pdf#page=1>. Theorem 4 of the 1985 paper gives $`b>n^2+(2+0.147899)n`$ with the structural exclusions.

Joel C. Fowler's 1984 Caltech thesis *Topics in Linear Spaces and Projective Planes*, <https://doi.org/10.7907/d8gp-ka37>, gives a related conjecture just after Theorem 2.10, p. 47, <https://thesis.caltech.edu/11254/2/Fowler_JC_1984.pdf#page=51>. For sufficiently large $`n`$ the stated range is

```math
n^2-n+2\le v\le n^2+n+1,\qquad b-v\le 2n-2.
```

Fowler allows deletion of affine points and a possibly degenerate linear space at infinity. At $`v=n^2+n+1`$ this requires all $`n^2`$ affine points and all $`n+1`$ directions, giving a plane or a one-line break. The near pencil must be allowed separately, since it has $`b=v`$ and a line of size $`v-1`$. With that exception Theorem 1 of this note gives the description at the upper point count through $`b-v\le 2n-1`$. It makes no assertion about smaller point counts in Fowler's interval.

A. Blokhuis, R. J. M. Schmitt and H. A. Wilbrink studied this point count in *On the number of lines in a linear space on $`p^2+p+1`$ points*, Combinatorics ’88, vol. 1 (1991), starting on p. 201. See item 42 at <https://aartb.win.tue.nl/papers/node1.html> and the publication record at <https://research.tue.nl/p/en/research-outputs/on-the-number-of-lines-in-a-linear-space-on-p2p1-points>.

K. Metsch, *Linear Spaces with Few Lines*, Lecture Notes in Mathematics **1490** (1991), Section 9, pp. 86–93, <https://doi.org/10.1007/BFb0083254>, discusses the sharper cutoff. His account credits Blokhuis, Schmitt and Wilbrink with a square-root error. Theorem 9.1 also has a square-root loss for large orders. Page 86 already records the two examples using planes of orders $`n`$ and $`n+1`$. These are the two breaks and the affine deletion in Section 1 of the proof. The comparison uses the chapter preview, pp. 86–87. The proof here needs no estimate from either work.

The 1985 paper uses the Stanton–Kalbfleisch longest-line bound in Lemma 1 and orthogonal projections in the proofs of Theorems 2 and 3, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=5>, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=6>, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=7> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=8>. Its projection acts on the space indexed by all lines. Section 4 of the present proof works on points and uses columns of a selected intersecting family. The equality case of de Bruijn and Erdős, <https://www.renyi.hu/~p_erdos/1948-01.pdf#page=1>, and the completion theorem of S. S. Shrikhande, <https://www.renyi.hu/~mweiner/shrikhande.pdf#page=3>, are classical. Sections 2 and 8 give the needed arguments.

## What the embedding theorems already give

Write $`q=n+1`$ and $`m=q^2+q+1-b`$, so $`v=q^2-q+1`$ and $`b-v=2q-m`$. At equality $`m=2`$. Apart from the two-break case, Section 6 forces all but at most two points to have degree $`q+1`$. There is either one point of degree $`q-1`$, one point of degree $`q`$, or two points of degree $`q`$.

For $`q\ge6`$ these conclusions meet the hypotheses of L. M. Batten, *A dual approach to embedding the complement of two lines in a finite projective plane* (1991), theorem on p. 428, <https://doi.org/10.1017/S1446788700034595>. Her theorem gives the embedding in a plane of order $`q`$ when at most $`m`$ points have degree different from $`q+1`$ in this range. With just one exceptional point, J. Totten, *Embedding the complement of two lines in a finite projective plane* (1976), theorem on p. 28, already suffices, <https://doi.org/10.1017/S1446788700013331>.

In such an embedding $`2q`$ points are deleted. Exactly two plane lines have at most one point left, since every other line contributes a distinct trace. Their union has $`2q+1`$ points. If their intersection survives it is the only survivor in the union. Otherwise one or two points survive there, with one exterior deletion precisely in the two-survivor case. In the dual plane take the line corresponding to the intersection as the line at infinity. The two plane lines become the two unused directions. The surviving points on them away from their intersection become the specified affine lines, and an exterior deletion removes a group entry. This gives B when the intersection survives and C otherwise.

Below equality the count alone cannot supply Batten's hypothesis. For $`m\ge3`$ the line bound in Section 3 forces maximum length at most $`q`$. The number $`R`$ of points of degree $`q`$ then satisfies

```math
R\ge v-\frac{q(b-v)}{2}=1+\frac{q(m-2)}{2},
\qquad R-m\ge \frac{(q-2)(m-2)}2-1>0
```

for $`q\ge6`$. All these points count as exceptions in Batten's theorem. The lower bound needs the separate rank and reconstruction arguments of Sections 4 and 5.

## Mathematical review

Two separate OpenAI Codex reviews on 26 December 2026 examined the lower-bound argument and the equality argument in the source manuscript. The proof here incorporates their counting simplifications. Two additional independent OpenAI Codex reviews checked the assembled manuscript at SHA-256 `a2db21743262cc02fcab412dd0274a4741ec365cd2153ffcf43036db60048b1e`. One covered Sections 1–5 and the other the equality and disjoint-line arguments. The subsequent edits make explicit the zero-deficiency case, the count for a short group and which lines through a point are used. These are written mathematical checks. No external referee report is claimed. The theorems are also [proved in Lean](FORMALIZATION.md).

### Lower bound

The first review checked the integer endpoint in the longest-line estimate, the incidence rank and the reconstruction. The following checks isolate the hypotheses used at each step.

1. A line of size $`n+2`$ forces at least $`n^2+3n-2/n`$ **other** lines to meet it. This rounds up to $`n^2+3n`$. Consequently such a line is impossible below equality and must meet every other line at equality.
2. With $`q=n+1`$, the selected $`q`$-lines intersect pairwise. For two disjoint ones the matrix of inner products under $`(nI+J)^{-1}`$ would have diagonal one and off-diagonal $`-1/n`$, hence eigenvalue $`1+1/n`$. Including them would invalidate the projection argument. In the affine deletion example precisely one point has degree $`q`$, illustrating why equality requires a separate analysis.
3. The bounds on the number $`F`$ of points of degree above $`q`$ use the strictly positive diagonal correction to a positive semidefinite matrix on the principal block of high-degree points and the moments of the selected incidences. At $`n=3`$ below equality, the two possible deficiencies $`D=3,4`$ beyond the desired range would require respectively $`F\ge9,10`$ and $`F\le8,9`$.
4. For $`D=2`$ there is a second way to see the two cliques. At a point with $`s_x=1`$, every selected line avoiding it intersects its $`n`$ selected lines in distinct points. Only one place remains on that line for a missing neighbor. Thus no selected line contains two missing neighbors of this point. The resulting clique has $`q`$ points and includes the unique point with $`s=2`$. All its other vertices exhaust their missing neighbors there. The remaining $`n`$ vertices must form a second clique with the same shared point. In each clique a single replacement line would make its private points regular.

### Equality

The second review checked both maximum line sizes, the reconstruction of the rows and their completion.

1. With a line of size $`q+1`$, the selected columns omit that line. Their residual matrix $`W`$ on the centers of the minimum partitions has diagonal two and off-diagonal one. Checking this block is essential because the diagonal correction vanishes there. Its positive definiteness yields $`h(n-1)\le2n`$ for the number $`h`$ of centers and forces $`h=2`$ in the stated range.
2. With two marks there is one short group. Each point of an intact group is on exactly one row missing the short group. Each mark likewise has exactly one such row among its incident lines. Inserting the new entry therefore preserves both cross-group pairs and the pairwise disjointness of the rows from each mark.
3. The graph on rows has degree $`2(q-1)`$, with $`q-2`$ common neighbors for an edge and two for a nonedge. The local counting argument needs $`q>4`$ and is used only for $`q\ge6`$. Every prescribed family of $`q`$ disjoint rows is a forced clique. Two prescribed families meet in the row from the join of their marks, so they lie in different added directions.
4. Construction A leaves all its $`q`$-lines mutually intersecting. B has no line of that size. C has at least $`n-1`$ disjoint intact groups of that size. This distinction accounts for the different plane-existence criteria in the two problems.

## Scope of the source search

The search compared the 1985 questions with subsequent work on restricted linear spaces, inflated affine planes, line replacements and bounds for pairwise balanced designs. It covered the cited papers, bibliographic and citation searches, preprint and public proof catalogues, and the repository's result and issue records. The search found no earlier proof of the full structural bound in the records checked. Some comparisons used previews or bibliographic records. This is a bounded search and makes no claim of priority.
