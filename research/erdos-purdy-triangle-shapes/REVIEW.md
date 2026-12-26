# Sources and review of the triangle maxima

OpenAI Codex and Cinna Davis · 26 December 2026

The proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-triangle-shapes/PROOF.md> optimizes over a single congruence class or a single similarity class. Its main comparison concerns dimension six. Three orthogonal circles of any positive radii give a common shape to every triple with one site on each. At the optimum the two smaller-order contributions decide whether equal radii win.

## The question and the counting convention

P. Erdős and G. Purdy, *Some extremal problems in geometry*, J. Combin. Theory A **10** (1971), 246–252, §4 p. 251, <https://doi.org/10.1016/0097-3165(71)90028-8> and <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>, ask “What is the largest set of pairwise congruent (similar) triangles?” The preceding sentence specifies $`n`$ points in $`k`$-space. The next question concerns equilateral and isosceles families separately. Erdős and Purdy made no prediction here that the equilateral shape must win.

Erdős repeats both questions on p. 104 of *On some problems of elementary and combinatorial geometry*, <https://doi.org/10.1007/BF02414146> and <https://users.renyi.hu/~p_erdos/1975-25.pdf#page=6>. The ensuing suggestion about $`m^3`$ unit equilateral triangles on $`3m`$ sites in six dimensions concerns one size. Putting a quarter-turn pair on a circle of radius $`1/\sqrt2`$ already gives extra triangles with sites on the other circles.

Erdős and Purdy, *Some extremal problems in geometry III*, Congressus Numerantium **XIV** (1975), 291–308, define separate maxima on p. 292, <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=2>. See the nondegenerate templates and unordered triples in Theorems 6, 7 and 9, <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=12>, <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=14> and <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=15>.

A qualifying triple counts once regardless of how many vertex orders work. Counting maps instead would introduce different factors for scalene, isosceles and equilateral triangles. Every permutation of the sides is allowed. Even if similarities must preserve ambient orientation, a reflection of a triangle plane can be combined with reflection in a normal coordinate. A fixed degenerate ratio, if admitted, could give at most $`2\binom n2`$ triples by fixing the two endpoints and placing the intermediate point. This cannot affect the eventual maxima here.

## What follows from earlier results

**The construction and the order of growth.** Erdős describes H. Lenz's repeated-distance construction and its extension to several orthogonal circles in <https://users.renyi.hu/~p_erdos/1960-08.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1960-08.pdf#page=2>. Erdős and Purdy credit A. Oppenheim with the equal-volume application on p. 248 of <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3>. For the six-dimensional triangle application see Erdős's 1975 discussion above and Erdős and Purdy, Part III, pp. 301–302, <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=12>. Their unit radii give side length $`\sqrt 2`$ by orthogonality. Scaling the configuration by $`1/\sqrt 2`$ gives the printed side length one. P. K. Agarwal, R. Apfelbaum, G. Purdy and M. Sharir also record the cubic order in *Similar simplices in a d-dimensional point set*, <https://www.math.tau.ac.il/~michas/simi.pdf#page=2>. In N. Frankl and A. Kupavskii's notation with the number of vertices as parameter, our congruence maximum is $`C(d,3,n)`$. Their Conjecture 1 at <https://arxiv.org/pdf/2112.10245#page=2> concerns an exponent. The cubic exponent already follows here from the construction and the number of triples.

**Both equilateral counts.** F. C. Clemen, A. Dumitrescu and D. Liu, *The number of regular simplices in higher dimensions*, <https://doi.org/10.1112/blms.70452> and <https://arxiv.org/abs/2507.19841>, give the two exact benchmarks used in the proof. Theorem 3 at <https://arxiv.org/pdf/2507.19841#page=2> gives the count $`A(\mathbf b)`$ for arbitrary equilateral sizes. Proposition 25 at <https://arxiv.org/pdf/2507.19841#page=16> and <https://arxiv.org/pdf/2507.19841#page=17> gives $`R(\mathbf b)`$ for unit triangles at the same sizes. With $`n=2rb+2c+e`$ their remainder modulo $`2r`$ is $`2c+e`$, giving exactly the vector in §1. Both results already appear in the first version, <https://arxiv.org/pdf/2507.19841v1#page=1> and <https://arxiv.org/pdf/2507.19841v1#page=15>. The catalogue entry <https://www.erdosproblems.com/755> concerns the equilateral question.

**Equal areas.** All triangles in one congruence class have the same positive area. The six-dimensional equal-area upper bound therefore implies $`C_6(n)\le(1/27+o(1))n^3`$. With the three-circle construction this settles the leading term. The result was recorded on 11 December 2026 at <https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-7634023395>. See the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/548cdbe7c3f343e685dee717c4c190f258c4c7fb/research/erdos-purdy-simplex-volumes/triangles.md> and MendozaLab's parallel Lean work at <https://github.com/MendozaLab/erdos-purdy-simplex-counts/tree/d2f5459ea32101c49261dd07381a2eb559f5ecbc>. Similar triangles at different scales can have different areas, so this upper bound does not transfer to $`S_6`$.

### A short route from prior stability to the shape in higher even dimensions

The expanded-clique stability lemma of Clemen, Dumitrescu and Liu (Lemma 10) is restated by F. C. Clemen and D. Liu in *On the number of regular simplices in odd dimensions*, Lemma 7, <https://arxiv.org/pdf/2609.26801#page=4>. Their adjacent geometric exclusion treats regular simplices. Here is the extra step for any one target, even when its side ratios vary with $`n`$.

Form the hypergraph of qualifying triples. Give each pair of $`r+1`$ base labels its own auxiliary third label, producing one triple per pair. A blowup replaces each label by a set and requires every product for these triples. In a sufficiently large fixed blowup, color each product by the matching of the target sides, breaking ties in a fixed order. Thin the label sets to three sites each so that the color is constant on each required product. For a single product, keep a large fixed grid in two classes and pigeonhole the third by its color vector on the grid. In the resulting colored grid pigeonhole rows by their colors on a fixed number of columns and then keep columns of one color. This yields any prescribed fixed output size by taking the input size large enough. Choose input sizes backwards through the finite list of triples. There are at most six colors.

With one matching fixed, holding the opposite pair fixed determines the scale when varying the third site. Thus each pair of base classes has constant cross-distance. Each class spans at least two directions and the direction spaces are pairwise perpendicular. This requires $`2(r+1)>d`$ dimensions. The excluded blowup size is uniform in the target.

Consequently for any family meeting the Lenz lower bound the stability lemma gives an $`r`$-partite subhypergraph with at least $`\binom r3(n/r)^3-o(n^3)`$ triples. Averaging two part sizes at a time shows that the sizes are $`n/r+o(n)`$ and only $`o(n^3)`$ transversal triples fail. To see why triples repeating a part are negligible too, suppose some fixed pattern of labels with a repeated pair accounts for a positive fraction of all triples. Use that pair as two base vertices, its third site as their auxiliary vertex, and one base vertex from each other part. For every remaining base pair use a new auxiliary vertex in a part distinct from both ends. This is possible since $`r\ge3`$. In independent uniform choices with these labels the first triple succeeds with positive probability. All other required triples are transversal, and failures or collisions together have probability $`o(1)`$. This gives positive density of labeled expansions.

A positive-density subset of a fixed product of large sets contains a complete product of any fixed size. Indeed choose the desired number of distinct sites in the last set uniformly. A positive fraction of tuples in the preceding sets have at least half the initial density of partners. Each such tuple survives all choices with probability bounded below. The expected common density is thus bounded below and induction applies. Applying this to the labeled expansions yields the forbidden blowup, since the tuples were required to have distinct sites. This gives the leading term and the abstract partition of §2 from prior machinery with the above adaptation.

For $`r\ge4`$, sampling a fixed large number of sites per part gives a complete transversal product with positive probability by the union bound. Thin once more to fix the side matchings. The $`r`$ perpendicular direction planes exhaust $`2r`$ dimensions. Subtracting their circumcenter projections puts the classes on centered circles as in §3. For four positive squared radii in sorted order, proportionality of every three-element sublist forces equality, by §4. Thus the higher even-dimensional values need only this short extension and the published equilateral counts. Our proof uses a direct lifted partition, adapted from our work on the count of all isosceles triples, to control individual sites as well.

When $`r=3`$, every positive triple of weights produces one transversal shape. Neither the partite result nor the regular counts decide the best shape. The six-dimensional proof rules out multiple radii in one plane, excludes every other congruence type and computes the competition among similarity types through the last constant term.

## A direct check on one infinite family

Take $`12\mid m`$ and $`n=3m+1`$. The published equilateral similarity maximum from sizes $`m,m,m+1`$ is

```math
 m^2(m+1)+6m^2+3m.
```

The three-circle support also gives a quick upper check. For sizes $`m+x_i`$, $`\sum x_i=1`$, the transversal product is at most $`m^2(m+1)`$. At least one size is indivisible by four. Thus for $`X=\max x_i`$ the mixed count is at most

```math
 n^2-\sum_i(m+x_i)^2-(n-m-X)
 =6m^2+2m+X-\sum_i x_i^2\le6m^2+2m.
```

Each site lies in at most one internal equilateral triple, leaving at most $`m`$ more. Full regular dodecagons and one spare point attain all three bounds.

Now take weights $`1,1,3`$, giving target squared sides $`2,4,4`$. On each unit circle use $`m/12`$ regular dodecagons, successive rotations of one by $`\Delta=\arccos(-3/4)`$. On circle three use $`m+1`$ consecutive sites with step $`\beta=\arccos(2/3)`$. The doubled cosines are rational nonintegers, so neither step is a rational multiple of $`\pi`$ by the monic recurrence in §7. In particular the dodecagons are disjoint.

A unit pair used with the other unit circle needs angle $`\pi/3`$, while one used with the third needs $`\pi/2`$. Both counts on either unit circle equal $`m`$. Circle three has $`m`$ consecutive pairs of squared length two. This gives

```math
 2m^2+2m(m+1)+2m^2=6m^2+2m
```

mixed copies, matching the equilateral mixed term. Every vertex in an interior dodecagon is the unique apex of another copy with its two $`\Delta`$-neighbors. For $`m\ge24`$ this provides $`2m-48`$ internal triangles. The gain is at least $`m-48`$. In the exact theorem $`k=m/4`$ is divisible by three, so for large $`m`$ its least prime factor is two or three. The optimal gain $`m-16p`$ agrees with this example when $`p=3`$ and is larger when $`p=2`$. A congruence family containing the transversals cannot count the unit-to-unit extensions here because their repeated squared side is two while the transversal one is four.

## Checks on the argument

Separate OpenAI Codex reviews examined the geometric reduction and the arithmetic comparison underlying the manuscript. The following points affect the result even for a shape that varies with $`n`$.

* The first partition parameter tends to zero. The second partition uses a fixed positive parameter so every retained product has density bounded below by a positive constant for all large populations. The minimum-degree bound follows by taking the lower limit for each fixed parameter. It then applies uniformly to every site, including every discard.
* The core directions fill the ambient space. Each core has a positive common norm after translation because it lies at constant distance from an exterior point and contains several sites. Acuteness then excludes the origin. If a scalene similarity shape admits two completions, both must complete the same frozen pair of weights. In the geometric-progression case either exterior edge ratio exceeds the largest target ratio of squared sides.
* The third radius can be less than one. At squared radius $`1/2`$ the required chord is a diameter, so counting by an oriented positive step would double the answer. Section 7 excludes this endpoint before introducing deficits. Irrational unit steps lose more than $`n`$ mixed copies even allowing every possible internal apex.
* The monic polynomial in §7 eliminates every putative relation with a nonzero coefficient of $`\Delta`$. The remaining pure $`\beta`$ case includes orders six and ten of $`\alpha`$ explicitly. The order used for the level size is the joint order of the rotations. For example $`p=5,a=6`$ gives order ten for $`\alpha`$ and twenty jointly.
* The column estimate gives zero for fewer than two full levels even with an incomplete level. At equal linear coefficients the bounds in §8 differ by at least $`16/27`$. This strict difference excludes both an additional missing chord and the next possible rounding cost. At $`j=3`$ the two candidate scores differ by $`4-2\sigma>0`$. At $`j=6`$ the two representations give the same equal sizes. At $`p=2`$ only $`a=1`$ remains. The strict upper endpoint for $`a`$ is never integral.
* Each unit column eventually has at least three sites, uniformly in the least prime factor. Two runs would lose at least three apices. A column avoiding the partial level fixes the block of full levels even when just one site is missing. This rules out splitting the set between chains with different starting angles.

## Scope and priority

The proof concerns sufficiently large populations in each fixed even dimension at least six. It gives no effective population threshold. The full Erdős–Purdy question remains open. In odd dimensions one extra direction can support a two-sphere in place of a circle. For the regular problem, Clemen and Liu's Theorems 2 and 3 at <https://arxiv.org/pdf/2609.26801#page=2> give the order $`n^{7/3}`$ for the correction to the cubic triangle term and a stability theorem. Those estimates do not supply the exact two unrestricted maxima in odd dimensions. The proof here makes no claim for odd dimensions or dimensions below six.

On 26 December 2026 OpenAI Codex compared the source papers and later work, public preprints and repositories, formal statements, both project branches, issues and pull requests. Searches covered the two question wordings, prescribed patterns, regular simplices, Lenz configurations and the six-dimensional parameters. The review included the 1971 citation list, <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/0097-3165(71)90028-8/citations?fields=title,year,abstract&limit=500>, records in zbMATH and DataCite, and the public equilateral formalization at <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/755.lean>.

We found no earlier exact comparison over all shapes giving the six-dimensional criterion. Several records lacked abstracts, some searches were rate-limited, and the forward citation coverage of Part III was incomplete. This search cannot establish priority. The project discussion is at <https://github.com/1337isnot1337/solved-conjectures/issues/156>.
