# Scope and review of the spherical triangle count

**Manuscript.** OpenAI Codex and Cinna Davis, *Similar Euclidean triangles on a round two-sphere*, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/PROOF.md>. The three internal mathematical reviews used the following 426-line draft, 43,795 bytes including its final newline, with SHA-256

```text
39524ce7a02caabdfa8df89f71f915d7eda458636886f04c8c2dde83ee38fbde
```

The claim is $`O_\epsilon(n^{12/7+\epsilon})`$ unordered triples in one Euclidean similarity class on an arbitrary round two-sphere. The implicit constant is independent of the shape. The supporting mathematical reviews examined earlier derivations of the main lemmas, including the count at exponent $`12/7+\epsilon`$. Three independent readings of the assembled manuscript covered the completion maps and the differential test, the stabilizer and incidence arguments, and the final count and lower bound. None reported a blocking mathematical error. We corrected the historical credit for the grid in §9 after review. These reviews concern the written proof. A partial [Lean formalization](FORMALIZATION.md) came later.

## What the sources establish

Erdős and Purdy ask about pairwise similar triangles in §4 on p. 251 of <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>. Their later paper distinguishes the extremal functions on p. 292, <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=2>, and gives a three-dimensional upper bound of order $`n^{7/3}`$ in Theorem 6, <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=12>. The original question allows arbitrary site sets. The common-sphere hypothesis here is a restriction on the sites.

Sharir, Sheffer and Zahl bound the maximum over both point sets and reference triangles in three-space by $`O(n^{15/7})`$ in Theorem 6.2 of *Improved bounds for incidences between points and circles*, <https://arxiv.org/pdf/1208.0053#page=25>. Their completion circles for a given pair of sites are useful for comparing the two settings. On a fixed sphere, the two plane equations of §2 give at most two completions in the chosen labeling, before any incidence estimate.

Tran's *Napoleonic triangles on the sphere from similar chord triangles*, <https://arxiv.org/pdf/2610.21408#page=1>, treats isosceles chord triangles in a spherical construction and studies their circumcenters. The quantity counted here permits scalene shapes, an arbitrary set of sites and a variable scale. The example in §9 uses the rectangular grid of Elekes, described in Pach and Sharir, *Incidences*, pp. 3–4, <https://math.nyu.edu/~pach/publications/incsurv.pdf#page=4>, and the perpendicular-vector construction in Erdős, Hickerson and Pach, proof of Theorem 2(ii), <https://users.renyi.hu/~p_erdos/1989-02.pdf#page=5>. Adding antipodes converts the incidences into congruent right isosceles triangles.

These comparisons do not establish priority or identify an independently posed spherical conjecture. The result is progress on the restricted geometry of the Erdős–Purdy question.

## Mathematical checks

The following checks describe where the proof needs its hypotheses. Section and line numbers refer to the version above.

* **Labels and inverse maps, §§1–2, lines 22–99.** A right angle must go in the shared role so that both differential parameters lie strictly between 0 and 4. With a right angle in the output role a pair of antipodes could allow a whole latitude of completions. In the chosen labeling the case of dependent vectors is a single fixed-dot-product count. The strict maps invert analytically in either argument by the two-plane description. The factor $`-\lambda/d`$ in (3) cancels before any test on the relative matrix.
* **Rank and signs, §§3–4, lines 101–208.** The good preimage of a rank-one line is uniformly finite even if a matrix repeats. The determinant of (7) has to be nonzero somewhere, with derivatives taken at fixed sites. At coincident sites and equal signs the relative matrix is constant. Opposite signs produce the rotating matrix in §4.2. Clearing the powers of the two signed square roots after differentiation allows the real analytic identity theorem on a connected domain. Only the intrinsic bad sets enter the dimension count.
* **Rotations, §5, lines 210–243.** The action is on irreducible curves containing actual bad arcs. A polynomial chosen to contain a bad set need not be equivariant. Rational chart changes and Bézout give the action and account for a lost pole. A positive-dimensional stabilizer forces a plane section. The forbidden dot products for one-dimensional pair families are added after defining the two exceptional site sets. Those sets keep their original meaning.
* **Boundary sites, §6, lines 244–262.** Partitioning may put all the input points on the zero set. Cutting smooth arcs and keeping singular points as singletons enforces the required size bound. Injectivity of the two partial maps bounds the number of cut preimages. The sign argument includes identically vanishing tests.
* **Selected incidences, §7, lines 264–337.** The forward list gives a quadratic-moment bound for any restriction. The reverse list bounds the number of incident patches with pairwise intersecting tangent directions. It does not force pairwise transversality. A linear projection on a partition boundary must preserve distinct tangent directions at each selected point. Only regular intersection arcs are projected. The shared-factor count uses a multiplicity bound at each smooth point of a factor and a separate Bézout bound for crossings and singularities.
* **Counting, §8, lines 339–420.** Removing triangles before forming pairs allows a cost per circle of $`O(n)`$ from a cubic with leading coefficient $`-2k\lambda`$. Both class requirements enter the counts at a fixed first or second site. The $`nMT`$ term in (9) survives. At $`M=n^{5/7}`$ it contributes on the same scale as the principal term. The four-dimensional recursion costs $`N^\delta`$, giving the excess $`9\delta/14`$ in the final exponent.

## Theorems used and methods adapted

The exact planar incidence input is Fox, Pach, Sheffer, Suk and Zahl, Theorem 1.1 (1), <https://arxiv.org/pdf/1407.5705#page=2>. Three distinct unit normals cannot have three common unit vectors at a specified dot product, so the forbidden complete bipartite graph condition holds even for great circles. Semialgebraic uniformity uses quantifier elimination and Hardt triviality as specified in §1. For plane curves we use Kaplan, Matoušek and Sharir, Theorem 2.4 and Lemma 6.2, <https://arxiv.org/pdf/1102.5391#page=4> and <https://arxiv.org/pdf/1102.5391#page=12>.

The polynomial bisection and partition facts are Solymosi and Tao, Theorem 5.4 and Corollary 5.5, <https://arxiv.org/pdf/1103.2926#page=17> and <https://arxiv.org/pdf/1103.2926#page=18>. Their Theorem 2.1, <https://arxiv.org/pdf/1103.2926#page=3>, motivates the recursion. Solymosi and Zahl's proximity argument in Lemma 2.2, <https://arxiv.org/pdf/2211.13294#page=4>, uses an order on real inputs. The manuscript proves the needed selected-incidence and spherical proximity estimates directly.

The argument leaves the loss-free exponent $`12/7`$, a matching lower bound, and the unrestricted spatial maximum unresolved.
