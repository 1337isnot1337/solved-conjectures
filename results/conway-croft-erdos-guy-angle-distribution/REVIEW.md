# Review of the two tails of the planar angle distribution

OpenAI Codex and Cinna Davis · 26 December 2026

## What the question asks

J. H. Conway, H. T. Croft, P. Erdős and M. J. T. Guy, *On the distribution of values of angles determined by coplanar points*, Journal of the London Mathematical Society (2) **19** (1979), 137–143, <https://doi.org/10.1112/jlms/s2-19.1.137>.

The definitions on p. 137, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=1>, require distinct planar points with no three collinear. Each choice of a vertex and an unordered pair of other points gives one occurrence of an angle. The denominator is $`3\binom n3`$, even when a triangle contributes only one angle to the numerator. The functions $`F=F_1`$ and $`G=G_1`$ minimize counts strictly above and strictly below the threshold, respectively. The minima are taken separately for each $`n`$ before passing to the limit at fixed threshold.

Section 9(iii), p. 143, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=7>, asks for both orders as $`\varepsilon\downarrow0`$. The estimates give $`F(\pi-\varepsilon)=\Theta(4^{-\pi/\varepsilon})`$ and $`G(\varepsilon)=\Theta(\varepsilon)`$. In particular the error in $`\log F(\pi-\varepsilon)+(\pi/\varepsilon)\log4`$ stays bounded. The optimal multiplicative constants, the questions in §9(i)–(ii) and the three-dimensional variants are outside this result.

## Theorem 6 as printed

On p. 142, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=6>, Theorem 6 gives $`F(\pi-\varepsilon)\ge 2/8^{1/\varepsilon}`$. Its proof uses the assertion that $`\log_2 n\gt1/\varepsilon`$ forces an angle above $`\pi-\varepsilon`$. The argument $`\pi-\varepsilon`$ and the angular domain on p. 137 use radians. Both assertions fail under that convention.

Fix an integer $`h\ge2`$ and take $`\varepsilon=1/h`$. In the translation construction of <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-croft-erdos-guy-angle-distribution/PROOF.md> use just $`2h+1`$ equally spaced line directions. Their spacing $`\pi/(2h+1)`$ exceeds $`1/h`$. Reserve the first direction and double $`2h`$ times.

- Starting with one point yields $`n=2^{2h}`$ points with no large angle, although $`\log_2 n=2h\gt h`$.
- Starting with $`m`$ points on the shallow parabola gives $`2^{2h}`$ copies. Only triples inside one copy can contribute. Letting $`m\to\infty`$ gives

```math
F(\pi-1/h)\le \frac{1}{3\cdot16^h}\lt\frac{2}{8^h}.
```

Thus the conflict persists for arbitrarily small parameters and in the limiting proportion itself. The classical dyadic threshold has a factor of $`\pi`$. See P. Erdős and G. Szekeres, *On some extremum problems in elementary geometry*, Theorem 1, p. 54, <https://users.renyi.hu/~p_erdos/1960-09.pdf#page=2>. At $`2^h`$ points, $`h\ge3`$, it forces an angle strictly greater than $`(1-1/h)\pi`$. We use no conjectural correction to Theorem 6 or interpolation between dyadic sizes.

## What the earlier arguments supply

**Avoiding a large angle.** The first page of Erdős and Szekeres, <https://users.renyi.hu/~p_erdos/1960-09.pdf#page=1>, credits G. Szekeres for the power-of-two construction and forcing results. P. Erdős and Z. Füredi, *The greatest angle among n points in the d-dimensional Euclidean space*, §4, <https://doi.org/10.1016/S0304-0208(08)73398-X>, give the planar scale on p. 281 and the separated translations and edge coloring on p. 282, <https://users.renyi.hu/~p_erdos/1983-30.pdf#page=7> and <https://users.renyi.hu/~p_erdos/1983-30.pdf#page=8>. T. Lim and R. J. McCann describe the translations in the packing argument of Theorem A.1, <https://arxiv.org/pdf/2007.13871#page=10>, <https://doi.org/10.1137/21M1403163>.

**Passing to a fraction.** The original paper uses small copies on p. 138, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=2>. Suppose we replace each point of a large-angle-free configuration of size $`q`$ with a small cloud of equal size, preserving all strict exclusions on triples from distinct clouds. The limiting fraction of triples with a repeated cloud is $`3/q-2/q^2`$. Merely bounding every such triple by one large angle gives an upper estimate of order $`1/q`$. The issue is real. In the triangle $`(0,0),(a,a^2),(1,0)`$ the angle at $`(a,a^2)`$ tends to $`\pi`$ as $`a\downarrow0`$.

The proof starts the classical translations with an arbitrarily large cloud whose secants all lie near the reserved direction. This excludes every triple with exactly two points in the same cloud as well. The remaining fraction of triples is $`1/q^2`$, giving an angle fraction at most $`1/(3q^2)`$. The initial parabola has no collinear triple, and the separation at each translation rules out collinearity across copies.

**Covering triples.** Set $`k=\lceil\pi/\varepsilon\rceil`$ and $`M=2^k`$. Once every $`(M+1)`$-set is known to contain a large angle, the order of the lower bound also follows from recurrence (3) on pp. 140–141, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=5>. If $`b_j`$ is the minimum count on $`j`$ points, deletion gives $`b_j\ge\lceil j b_{j-1}/(j-3)\rceil`$. Starting at $`b_{M+1}\ge1`$, the count increases by at least one per step. At $`l=3M/2`$ we have $`b_l\ge M/2`$. Averaging over $`l`$-sets gives

```math
F(\pi-\varepsilon)\ge\frac{M}{l(l-1)(l-2)}
\gt\frac{8}{27}\,4^{-k}.
```

The stronger lower bound $`1/(3\binom M2)`$ follows from D. de Caen's *Extension of a theorem of Moon and Moser on complete subgraphs*, Ars Combinatoria **16** (1983), 5–10. See P. Keevash, *Hypergraph Turán problems*, §9, <https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf#page=23> and <https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf#page=24>. The covering target is $`M+1`$. Each triple in the covering family has exactly one angle above the threshold, which accounts for the factor of three when converting fractions.

## Checks for small angles

Theorem 7(i) on p. 142 gives $`G(\varepsilon)\ge2\varepsilon^3/\pi^3`$. The linear order alone has a short proof. At each vertex divide the full circle into $`r=\lceil2\pi/\varepsilon\rceil`$ equal half-open sectors. If their occupancies are $`d_i`$, then at least $`\sum_i\binom{d_i}2\ge((n-1)^2/r-(n-1))/2`$ angles there are small. Thus $`G(\varepsilon)\ge1/r`$. At each vertex of a regular $`n`$-gon the rays are spaced by $`\pi/n`$. Each ray has at most $`n\varepsilon/\pi`$ subsequent rays within the threshold, giving $`G(\varepsilon)\le2\varepsilon/\pi`$.

The projection argument improves the lower constant. A generic rotation avoids ties in every projected order. The centered ranks change sign after a half-turn, so both their squared norm and the squared norm of their first differences double when extended from a half-period to a full period. This accounts for the factor $`4\sin^2(\pi/(2k))`$ in the difference inequality. The resulting lower estimate is at least $`2/(3k)`$.

Theorem 8 on p. 143 already uses three clusters on a circle at a different threshold. Here $`s=k-1`$ clusters give the upper bound. A strict margin matters when $`\pi/\varepsilon`$ is integral. Half-open classes still make the turns strictly smaller than $`\varepsilon`$, while $`\pi/s\gt\varepsilon`$ leaves room for arcs of positive width. The arc count gives exactly one small angle for two occupied clusters and two for one occupied cluster. Counting only triangles with a small angle would lose the latter multiplicity.

## Prior work and limits of the review

The search on 26 December 2026 covered the title, DOI, authors, angle thresholds, nearly straight angles, and the 28 records returned by <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1112/jlms/s2-19.1.137/citations?fields=title,year,abstract,externalIds&limit=100>. The citation screen used titles and available abstracts. Work on the greatest single angle, such as <https://www.erdosproblems.com/504>, and the count of triangles close to a prescribed shape, such as <https://arxiv.org/abs/1805.02072>, treats different quantities.

Zoltán Füredi's 2005 abstract *The distribution of the angles on the plane*, p. 50, <https://www.cs.bme.hu/~jh2005/jh2005proceedings-with-titlepage.pdf#page=50>, announces additional values of $`F`$ and connections to hypergraph extremal problems. It states neither endpoint order. We found no transcript or earlier statement of both estimates in the material checked. What was presented in the lecture remains uncertain. We make no claim of priority.

Separate OpenAI Codex reviews examined the underlying mathematical estimates and the literature. These were internal checks. There has been no external refereeing. The theorems are also [proved in Lean](FORMALIZATION.md).
