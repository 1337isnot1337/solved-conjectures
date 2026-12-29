# Sources and prior-art check

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## Where the questions come from

- D. V. Feldman, *Arranging convex bodies for maximum intersection volume: the sharp efficiency of centroid alignment*, [`arXiv:2608.04516v1`](https://arxiv.org/abs/2608.04516v1) (5 August 2026, the only version).
  - Theorem 1: centroid alignment gives more than $`(\frac2{n+1})^n`$ of the largest volume, and the constant is sharp. Feldman has checked the results of the paper in Lean 4.
  - Theorem 4 and Section 3: the inclusion $`K-c(K)\supseteq\frac1{n+1}(I-I)`$ for $`I\subseteq K`$, which our proofs use as well.
  - [Questions 19–22, p. 10](https://arxiv.org/pdf/2608.04516v1.pdf#page=10).
  - [Remark 17, p. 9](https://arxiv.org/pdf/2608.04516v1.pdf#page=9): "Whether the offcenter core equals the full dilate $`\frac n{n+1}(A-\mathrm{Cen}(A))+\mathrm{Cen}(A)`$ for every $`A`$ we leave open."
- M. de Berg, O. Devillers, M. van Kreveld, O. Schwarzkopf and M. Teillaud, *Computing the maximum overlap of two convex polygons under translations*, [Theory Comput. Syst. 31 (1998), 613–628](https://doi.org/10.1007/pl00005845). They prove the bound $`\frac9{25}`$ for two bodies in the plane and conjecture $`\frac49`$. We quote this from Feldman's paper.

## Facts used in the proofs

- M. Fradelizi, *Sections of convex bodies through their centroid*, [Arch. Math. 69 (1997), 515–522](https://doi.org/10.1007/s000130050154): a $`k`$-dimensional section through the centroid of a convex body in $`\mathbb R^N`$ has at least $`(\frac{k+1}{N+1})^k`$ times the volume of any parallel section. We use it only for the lower bound in Theorem A. The bound $`\frac9{25}`$ is the case $`k=2`$, $`N=4`$. The inequality $`G(b)\ge e^{-d}\sup G`$ for log-concave densities in Lemma 4 is known as well, and we include a proof.
- A. Figalli, F. Maggi and A. Pratelli, *A refined Brunn–Minkowski inequality for convex sets*, [Ann. Inst. H. Poincaré Anal. Non Linéaire 26 (2009), 2511–2519](https://doi.org/10.1016/j.anihpc.2009.07.004). We use it only in part 1 of Theorem C.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, second edition, Cambridge University Press, 2014: regular boundary points, the Steiner point, and equality in the Brunn–Minkowski inequality.
- The theorems of John, Prékopa–Leindler and Ramsey.

The inequality in Lemma 1 is the classical Minkowski–Radon inequality. The exact formula there is a short calculation, and we do not claim that it is new.

## Earlier announcements

**29 December 2026.** Zixuan He’s three papers below match statements in the [27 December draft](https://github.com/1337isnot1337/solved-conjectures/blob/f126e22d0296700c80272d2427def2766f3652b4/research/centroid-alignment-of-convex-bodies/PROOF.md). The dates come from the public DataCite registrations. Zenodo removed the deposits on 18 December. We compared the statements in the full papers on World Research State. We cannot check byte identity with the removed files.

| Draft | Earlier statement | Scope |
| --- | --- | --- |
| Theorem A, Question 19 | [5 December, 09:52 UTC](https://api.datacite.org/dois/10.5281/zenodo.24858623) · [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P003498/v/1/paper.pdf#page=2) · [removed version](https://zenodo.org/records/24858624) | The infimum for $`m`$ bodies in dimension $`n`$ equals $`(2/(n+1))^n`$ exactly when $`m\ge n`$. This includes the negative answer for two bodies in dimension at least three. The paper leaves the exact values for $`2\le m\lt n`$ open. |
| Theorem E, Remark 17 | [5 December, 09:52 UTC](https://api.datacite.org/dois/10.5281/zenodo.24858630) · [Theorems 1 and 2](https://worldresearchstate.com/research/papers/WRS-P003500/v/1/paper.pdf#page=2) · [removed version](https://zenodo.org/records/24858631) | For a body $`A`$ centred at its centroid the core is $`\mathrm{conv}(nA\cup(A-A))/(n+1)`$. This equals $`nA/(n+1)`$ exactly when $`-A\subseteq(n-1)A`$. |
| Theorem D, Question 22 | [10 December, 02:11 UTC](https://api.datacite.org/dois/10.5281/zenodo.25029550) · [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P005084/v/1/paper.pdf#page=2) · [removed version](https://zenodo.org/records/25029551) | The sharp guarantee for the integral of a product of $`m`$ nonnegative log-concave functions on $`\mathbb R^n`$, each with positive finite integral, is $`e^{-n(m-1)}`$. |

The comparison leaves several distinctions.

- Question 19. He’s [page 5](https://worldresearchstate.com/research/papers/WRS-P003498/v/1/paper.pdf#page=5) leaves the infima for $`2\le m\lt n`$ unevaluated. Theorem A of this draft also gives explicit upper and lower bounds.
- Remark 17. He’s [Theorem 2](https://worldresearchstate.com/research/papers/WRS-P003500/v/1/paper.pdf#page=3) gives the equality condition. Theorem E here also addresses sharpness of the volume guarantee in Feldman’s Theorem 15.
- Question 22. He proves that the maximum over translations in the denominator exists. Theorem D here also asserts that the sharp *infimum of the ratio* is never attained for $`m\ge2`$. These are separate extremal statements.
- The three papers do not settle Question 20 on arbitrary selectors or Question 21 on quantitative stability. These comparisons by themselves establish neither priority nor correctness for the additional assertions.

## Earlier search, 27 December 2026

The search log below predates the correction. In particular the DataCite search missed the three records above.

| Place | Search | Outcome |
| --- | --- | --- |
| This repository | issues, pull requests, `main` and `research` by arXiv number and terms | nothing on these questions |
| arXiv | the source, centroid alignment, maximum overlap, Steiner point and intersections, selectors, offcenter, newest first | only the source paper |
| Semantic Scholar | papers citing the source | none |
| Zenodo, DataCite | centroid, convex bodies, translates, alignment | incomplete on 27 December. Some DataCite title searches returned an error. See the 29 December correction above. |
| GitHub issues, code and repositories | `2608.04516`, title and terms | no match |
| Collections of computer-assisted results (Kiwi, Omega and others) | centroid, Steiner point, maximum overlap, common intersection, Minkowski–Radon, Feldman | no match on these questions |
| Web search | statements of the questions and of the answers | only the source paper |
