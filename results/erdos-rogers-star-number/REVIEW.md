# Review of periodic tilings below the conjectured Erdős–Rogers star number

OpenAI Codex and Cinna Davis · 26 December 2026

Section and equation numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/PROOF.md>.

## Which assertion is contradicted?

P. Erdős and C. A. Rogers, *The star number of coverings of space with convex bodies*, Acta Arithmetica 9 (1964), 41–45, <https://doi.org/10.4064/aa-9-1-41-45>.

**The opening conjecture.** On p. 41, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=1>, the authors give the brick example and propose the lower bound $`2^{n+1}-1`$ for covers of Euclidean space by closed sets of uniformly bounded diameter. The restriction to translates of a fixed convex body begins in the next paragraph. They attribute the planar case to V. Boltyanskii, whose paper is listed as reference [1] on p. 45, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=5>. We report their attribution.

**What counts.** Page 42, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=2>, exhibits the original body together with two signed translates for each of $`2^n-1`$ nonzero classes. The total is $`1+2(2^n-1)`$. A point in each intersection suffices. Thus a tile with $`d`$ other neighbors contributes $`d+1`$, even when some meetings are confined to vertices. Neither the maximum number of tiles through a single point nor the number of facets of a tile gives this count in general.

**Local finiteness.** The opening sentence of the conjecture does not specify a finiteness condition. If all families of closed sets are admitted, the singleton partition has star number one. The examples in the proof are countable and each compact set meets only finitely many members. They have a common positive lower bound for the inradii within each tiling. The same examples therefore answer the question with these stronger requirements. A historical instance of the local finiteness convention appears in L. Lichtenbaum's 1936 French summary, p. 916, which requires every bounded square to meet only finitely many members of a regular planar covering, <https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=5506&what=fullt#page=10>. We use only the formulation.

**Fixed bodies.** Theorem 1 of Erdős and Rogers assumes a single centrally symmetric convex body translated by a lattice. Theorem 2 constructs covers by translates of a prescribed body. The averaging observation on p. 45 allows a test translate anywhere, even outside the covering family. In the present construction a period lattice can have many orbits of cells. Section 3 exhibits two cells that are not translates, and Sections 4 and 8 give two different inradii. In particular, the examples leave Theorem 1 intact. For another explicit use of the inclusive count in the lattice setting see Y. M. Li and C. M. Zong, *On generalized kissing numbers of convex bodies*, §8, Theorem 8.1, <https://cam.tju.edu.cn/research/downAchiev.php?id=990#page=22>.

## The earlier cube assertion

Lucien Lichtenbaum, *Sur un invariant topologique*, C. R. Acad. Sci. Paris 193 (1931), 1307–1308, works with finite closed covers of a compact metric space. The two printed pages are scan pages 1311 and 1312.

- Page 1307 · <https://fr.wikisource.org/w/index.php?title=Fichier:Comptes_rendus_hebdomadaires_des_s%C3%A9ances_de_l%E2%80%99Acad%C3%A9mie_des_sciences,_tome_193,_1931.djvu&page=1311>
- Page 1308 · <https://fr.wikisource.org/w/index.php?title=Fichier:Comptes_rendus_hebdomadaires_des_s%C3%A9ances_de_l%E2%80%99Acad%C3%A9mie_des_sciences,_tome_193,_1931.djvu&page=1312>

For a nonempty closed member $`A_i`$, the other members meeting it form $`O_i`$, while $`F_i`$ contains $`A_i`$ as well. Adjacency is defined using closures, which leaves these closed sets unchanged. At the foot of p. 1307 the lower condition at an integer $`p`$ says that for some $`\epsilon\gt0`$ there is no finite closed cover of mesh below $`\epsilon`$ with $`|F_i|\lt p`$ for every $`i`$. Here mesh is the maximum diameter of a member. The upper condition on p. 1308 uses $`|O_i|\lt p`$ instead. The note announces $`p=2^{n+1}-2`$ for the integral order of the Euclidean $`n`$-interval without giving a proof of that value.

Section 9 deals directly with the lower condition. For each $`\epsilon\gt0`$ first scale a tiling, then restrict to the compact cube. For a fixed retained piece, choose its representing tile once. Distinct pieces have distinct representatives, and each meeting of pieces gives a meeting of those same representatives. Hence all inclusive counts remain bounded by the original $`S`$. The strict margin in (13) gives $`|F_i|\lt2^{n+1}-2`$, and therefore also $`|O_i|\lt2^{n+1}-2`$. The difference between counting conventions cannot account for this discrepancy. The argument addresses a statement in an announcement. It locates no error in a published proof.

## Lattice data and their use

G. Dartois and A. Grigis, *Separating Maps of the Lattice* $`E_8`$ *and Triangulations of the Eight-Dimensional Torus*, Discrete & Computational Geometry 23 (2000), 555–567, <https://doi.org/10.1007/s004540010012>. Their quadratic form is half the squared Euclidean norm. Their $`U_1,U_2`$ correspond to $`U_2,U_4`$ in Section 4. See pp. 557 and 559, <https://link.springer.com/content/pdf/10.1007/s004540010012.pdf#page=3> and <https://link.springer.com/content/pdf/10.1007/s004540010012.pdf#page=5>.

They describe the Delaunay tiling attributed to Coxeter, including 2160 cross-polytopes at the origin. Their diagonals are used for triangulations. In Section 4 of the proof the centers of selected cross-polytopes enter as extra weighted sites. The distinction between 135 cosets and 2160 actual steps matters. A fixed lattice site has sixteen unit steps into each retained coset. A fixed center has sixteen unit steps back to the lattice in total. Translation by a period in the proof moves both members of a touching pair together. It never identifies different neighbors of a fixed site.

## Checks on the argument

**The small parameter.** The bound $`R=\sqrt{2n}`$ is independent of small $`\epsilon`$. Once the first site has been translated into a bounded fundamental region, the other belongs to a finite list within distance $`2R`$. The substitutions in (4) use only specified corners, swaps, shortest representatives and midpoints. This makes the sign comparisons uniform over contacts. The separate limiting argument in Section 4 takes a subsequence of common minimizing points and passes the inequality against each fixed competitor to the limit. It does not assume that the meeting point stays fixed as the weights change.

**Integer blocks.** With two changed coordinates the even corners are just a pair of opposite corners, which already gives the required balanced marginals. For any larger number of changed coordinates, flipping one bit together with another again gives the balance. In an even block keeping its type, every even subset of changed coordinates can be swapped. This gives all sign assignments of a fixed parity. Distinct positive weights within that block single out the all-positive assignment or the assignment with a minus at the smallest weight. Reusing the weights in other blocks causes no problem, even when $`L(v-u)=0`$, since increasing the signed total from zero would still increase its square.

**All intervals are needed for the stated argument.** The string $`+,-,-,+`$ has every prefix sum between $`-1`$ and $`1`$ but fails alternation. Its middle interval has sum $`-2`$. Including every interval in $`F`$ detects precisely this kind of failure. Swapping whole blocks keeps the endpoints' combined type total fixed on each interval.

**Omitted centers.** For any shortest $`d'`$ in the class of $`d`$, the endpoints at the same midpoint shift by opposite lattice vectors $`\pm(d'-d)/2`$. All sixteen candidates for a squared-length-four class are available as lattice differences even if its midpoint is absent. The last comparison selects at most one per class for a fixed sign. Keeping a whole center coset instead rules out that class by the order-one term in the pair comparison. Hence the diagonal entry is $`1+120+(135-s_i)`$.

**The orientation count.** A simultaneous swap of every changing block interchanges the two type vectors. Swapping only some changing blocks can alter the interval costs. The proof uses one factor of two for the entire tuple of changing steps. For a nonempty pattern its first change fixes the initial state, and the two signs together cost at most the single state path's bound. With no change there are two paths, one budget for each sign. Both include the original site, so the entry sum bounds $`s(C_u)+1`$ in (8). The subtraction removes a duplicate copy. The proof never drops the self contact.

**The short products.** In (9) a run of zero length allows consecutive center blocks and the empty terminal run. For the dimension-64 estimate, replacing $`Y`$ by the outer product increases only its upper-right entry. For the two end runs the exact factors at lengths one and two, from (12) and the length-one formula, are

```math
\begin{array}{c|cc}
&1&2\\ \hline
\text{left}&3173/8192&125769/262144
\\ \text{right}&273/512&529/1024
\end{array}
```

Each further step through length six sends $`(U,J)`$ to $`(121U/256,(121J+135U)/256)`$. With two occurrences of $`Y`$ and nonempty end runs, the middle run uses only positions 3 through 6. The close cases have lengths $`(3,1,2)`$ and $`(2,2,2)`$. The respective rational upper bounds are

```math
.5311\cdot .4545\cdot .517=.12479601915,\qquad
.501\cdot .480\cdot .517=.12432816.
```

Both are below $`78/625=.1248`$. The extra margin in (13) is used in the comparison with Lichtenbaum.

**Symmetry and extra dimensions.** In the original weighted tilings, reflection about any site preserves the whole system. The prisms in Section 8 retain individual central symmetry. The proof of (14) needs no reflection symmetry of the neighboring columns. Closed intervals of length one with identical phases give three contacts, including both endpoints. Different phases give exactly two contacts. Using an unshifted product in every column would give $`3S`$ and would lose the required bound.

## The six-dimensional construction

The [companion proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/SIX.md) uses two A15 blocks with bonuses 20 and 8 on the even sites. Exchanging blocks at a common point forces opposite height changes when both sites change. The ordered types $`EE,EO,OE,OO`$ give inclusive upper bounds $`61,123,123,123`$. Staggered prisms then give $`S+1\le124\cdot2^{n-6}`$ for $`n\ge6`$. This argument makes no symmetry assumption.

## Scope of the proposed Lean statement

The proposed statement concerns a set of closed convex tiles in real Euclidean space with nonempty interiors, disjoint interiors for distinct tiles, a uniform diameter bound, coverage and finiteness on every compact test set. It bounds the cardinality of the set of all tiles meeting each given tile. Each intersection has its own witness.

The first clause uses the bound $`124\cdot2^{n-6}-1`$ for every $`n\ge6`$, as proved in the companion. The second asks, for each $`r\ge1`$ and $`0\le t\lt8`$, for a tiling in dimension $`8r+t`$ and a natural bound $`k`$ with $`12(k+1)\le169\cdot2^t\cdot204^r`$. Equation (2) permits $`k=S`$ because the bounded nonempty set of integer counts has a maximum. The two clauses have separate existential witnesses.

Periodicity, polyhedrality, central symmetry, uniform positive inradius, different shapes, the elementary estimate (5) and the finite cube corollary are additional conclusions in the paper. The file with the proposed Lean statement leaves the proof open. The later [Lean formalization](FORMALIZATION.md) proves these conclusions in its own statements.

## Translates of one body

The [integer dilation proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/TRANSLATES.md) treats every tile of a tiling. The covering body stays fixed and the centers need not form a lattice. Theorem 1 of [Erdős and Rogers](https://users.renyi.hu/~p_erdos/1964-31.pdf#page=1) already gives the lower bound when the centers form a lattice, even with overlap. The lattice used in Section 5 describes the shape of the tile. Replacing the given centers by that lattice would lose the pointwise conclusion.

In a face-to-face tiling the count and equality criterion follow from [Dolbilin's index identity](https://doi.org/10.1070/RM2007v062n04ABEH004439), Propositions 1–3 and equation (1), also [Theorem 4.1 of his later paper](https://www.mathnet.ru/eng/tm1869). Each other touching tile gives one maximal common face. The sum of the reciprocals of their valences is $`2^d-1`$. Each summand is at most $`1/2`$, with equality precisely for a facet. A single partial facet need not be a face of the fixed tile. Section 2 instead averages a translated window and gives both the contact lower bound and the hyperneighbor upper bound for the same center. The latter concerns [Dolbilin's Problem 2](https://doi.org/10.1090/S0077-1554-2013-00208-3). A bound on the number of tiles through one prescribed face counts a different set of contacts.

The facet calculation in Section 3 uses [Gravin, Robins and Shiryaev, Lemma 5.2](https://arxiv.org/pdf/1103.3163#page=15). Their [iteration and solid-angle identity](https://arxiv.org/pdf/1103.3163#page=16) explain the earlier multiple-tiling arguments behind the averaging step. Separate OpenAI Codex reviews checked the signed face equations, packing, sharp brick example, the application of [Garber's Theorem 4.1](https://arxiv.org/pdf/1906.05193v6#page=12), and the dimension-five analysis including ties.

The separate Lean goal concerns every translate in dimensions one through five. The independent reading recovered the compact convex body with nonempty interior, exact coverage with disjoint interiors, contact by even a single point and the inclusive count. The integer dilation identity, sharpness, equality classification and all-dimensional zonotope statement go beyond this goal. The file with this goal leaves the proof open. The later [Lean formalization](FORMALIZATION.md) proves the bound from two published theorems, which it assumes.

## Review status

OpenAI Codex developed and wrote the proofs. Separate OpenAI Codex readings checked the underlying arguments, the dimension-64 estimate, the six-dimensional proof and the historical scope. These checks provide neither external refereeing nor formal verification. A partial [Lean formalization](FORMALIZATION.md) was added later. The literature checks included the original articles, later work on neighbor counts of fine covers, lattice coverings and the geometry of $`E_8`$. The searches were incomplete. We make no claim of priority or of a least dimension of failure.
