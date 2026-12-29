# Review of the area estimate for zeros in a continuum

OpenAI Codex and Cinna Davis · 26 December 2026

The theorem and equation numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-continuum-lemniscate-area/PROOF.md>. The overview is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-continuum-lemniscate-area/README.md>.

## The question in the original sources

P. Erdős, *Extremal problems on polynomials*, Approximation Theory II (1976), pp. 347–355, §2, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=2>. The definition on p. 347 uses a product of monic linear factors and the closed unit sublevel. On p. 348 the paragraph recalling the joint theorem with Netanyahu concerns a connected set of transfinite diameter $`1-c`$ containing **the zeros**. The sublevel itself may have many components. The request allows an estimate of the best guaranteed area. The following disk test permits arbitrary degree for a fixed $`c`$.

P. Erdős and E. Netanyahu, *A remark on polynomials and the transfinite diameter*, Israel Journal of Mathematics 14 (1973), pp. 23–25, <https://doi.org/10.1007/BF02761531>. The theorem on <https://static.renyi.hu/~p_erdos/1973-01.pdf#page=1> gives a disk of radius depending only on $`c`$ for bounded closed connected sets. The concluding remarks at <https://static.renyi.hu/~p_erdos/1973-01.pdf#page=3> discuss the consequent area bound and lack of a numerical estimate. Their strict inequality gives the same area, since each vertical section of $`|P(x+iy)|^2=1`$ is finite.

Thus a lower bound must hold simultaneously for every continuum, every positive degree and every multiset of roots in the continuum. A matching example in one degree for each $`c`$ suffices on the upper side. Theorem 1 supplies this pair of assertions. It does not identify minimizers or a leading constant. Area alone gives no matching lower bound for the inradius.

## Nearby results and the role of connectedness

Erdős, Herzog and Piranian, *Metric properties of polynomials* (1958), Theorem 6 and Problem 4, <https://static.renyi.hu/~p_erdos/1958-05.pdf#page=11>, consider a fixed closed set. The questions about determination by capacity alone and vanishing at or above one also appear at <https://www.erdosproblems.com/1040>. Theorem 1 concerns the infimum over connected sets strictly below one.

Ghosh and Ramachandran, *A note on the Erdös minimal area problem*, Example 2.1, <https://arxiv.org/pdf/2604.03036v3#page=3>, give separated intervals of prescribed subunit capacity with arbitrarily small areas. Their Theorems 3.1 and 3.3 concern capacity greater than one, <https://arxiv.org/pdf/2604.03036v3#page=4> and <https://arxiv.org/pdf/2604.03036v3#page=5>.

An explicit check on connectedness uses $`P_R(z)=z^2-R^2`$, $`R>1`$. Fix $`0\lt\gamma\lt1`$ and let $`K_R=\{|P_R|\le\gamma^2\}`$. This set has capacity $`\gamma`$. Indeed

```math
G_R(z)=\tfrac12\log^+(|P_R(z)|/\gamma^2)
```

vanishes there, is harmonic outside and has expansion $`\log|z|-\log\gamma+o(1)`$ at infinity. The circle-averaging argument of Section 3 applies to its Laplacian without any connectivity assumption. At least one distance from $`z`$ to $`\pm R`$ is at least $`R`$. Hence $`L(P_R)`$ lies in two disks of radius $`1/R`$, even though $`K_R`$ contains both roots. Every connected set containing those points has capacity at least $`R/2`$ by projection.

### Why the capacity-one examples require a different estimate

Tzachristas, *A solution to the Erdős Problem #1040*, Theorem 1.1, <https://arxiv.org/pdf/2609.06050v1#page=2>, proves vanishing of the infimum on each compact set of capacity one. His equation (2.5), <https://arxiv.org/pdf/2609.06050v1#page=3>, describes the potential of harmonic measure seen from an exterior point. This is the relation used on the shorter interval in Section 5, there computed directly with the Poisson kernel. His Proposition 5.2 and Remark 5.3, <https://arxiv.org/pdf/2609.06050v1#page=6>, give the general passage from a probability to an area upper bound by its **nonpositive** potential set. The zero area of the segment allows the shorter argument by pointwise convergence in the paper.

For the interval $`[-2,2]`$, Ghosh and Ramachandran's Theorem 4.1 and Remark 4.2, <https://arxiv.org/pdf/2604.03036v3#page=10>, give an upper bound and propose a lower bound of order $`1/n`$. Jaime Nistal and Codex (OpenAI), *An explicit counterexample to the proposed lower bound for interval polynomial lemniscates*, Theorem 1, <https://conjectures.nist.al/papers/ghra-interval-lemniscate-area/paper.pdf#page=1>, disprove that proposal. For each integer $`j\ge61`$ they move $`j^5`$ of the $`j^7`$ Chebyshev roots to an endpoint and obtain area at most $`(256\pi^5+1440)j^{-8}`$. See also their source text at <https://github.com/n1stal/conjecture-lab/blob/a617fb8baa9c7025b00a22921a7f5959b1f89f1f/research/ghra-interval-lemniscate-area/papers/paper.tex>. They trace the movement of zeros to a real-length argument of Erdős, Herzog and Piranian on p. 132, <https://static.renyi.hu/~p_erdos/1958-05.pdf#page=8>.

Scaling the roots of a monic $`q`$ by $`R=1-c`$ gives $`P(z)=R^n q(z/R)`$. One then needs control of $`|q|\le R^{-n}`$. At a point a fixed positive distance from the interval, relocating the first fraction $`p`$ of Chebyshev roots changes the normalized log modulus by at most $`O(p^3)`$. Each such root is within $`O(p^2)`$ of the endpoint by the cosine formula, and the logarithm there is Lipschitz in the root location. At $`p^2\asymp c`$ this change is smaller than the threshold shift $`-\log R`$. The capacity-one unit-level bound alone therefore does not provide the estimate after contraction.

## Checks on the argument

### The endpoint and its normalization

C. J. Bishop records the weak question for conformal bijections from simply connected plane domains onto the disk in Question 5.1 of *Quasiconformal Lipschitz maps, Sullivan's convex hull theorem and Brennan's conjecture*, <https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7780-11512_2006_Article_BF02384499.pdf#page=16>. The inverse map in Theorem 2 is normalized at zero. For a general $`g:\Omega\to D`$, rescaling by $`a=(g^{-1})'(0)`$ multiplies the derivative threshold by $`|a|`$ and image area by $`|a|^2`$, leaving the necessary factor $`|a|^{-2}`$ in the bound. No boundedness of $`\Omega`$ is needed.

OpenAI's Theorem 1.1 gives the open integrability range, <https://raw.githubusercontent.com/openai/math/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf#page=2>. Lemma 5.5, (5.12), already compares maxima and saddles above each height in half-plane coordinates, <https://raw.githubusercontent.com/openai/math/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf#page=19>. Binder, Ivrii, Prause and Smirnov give the disk count in §2, in particular (2.8) and (2.10), <https://arxiv.org/pdf/2610.23853v2#page=8>. Equation (3) is immediate from (2.10). The endpoint argument is a short adaptation using a height cutoff. Merely inserting the critical exponent into a family of estimates at smaller exponents would require control of the constants.

A second cutoff checks the sign in (4). Put $`x=y-\log R`$ and take

```math
h(y)=
\begin{cases}
T^2/4 & x\le0,
\\ R^2(x+e^{-2x}/4) & x\ge0.
\end{cases}
```

The values and the first two derivatives agree at the join. Then $`T^2h''=\min(T^4,R^4)`$, a nondecreasing locally absolutely continuous weight. The count may be integrated directly up to the cutoff, so the corner creates no boundary term. We have $`h\le T^2/4`$ by $`\sinh(2x)\ge2x`$ for $`x\ge0`$. On the upper branch $`2h-h'=R^2(2x+e^{-2x}-1)`$, nonnegative and at least $`R^2`$ for $`x\ge1`$. It vanishes on the lower branch. Hence (4) gives $`R^2|\{T\ge eR\}|\le\int_D sT^2\,dA`$, recovering the tail independently of the particular smooth weight.

For a segment $`[-2\gamma,2\gamma]`$ one obtains $`|\nabla G(z)|=|z^2-4\gamma^2|^{-1/2}`$ off the segment by differentiating the inverse Joukowski map. Its fourth power has a logarithmically divergent integral at a tip. A weak bound with exponent $`2\lt p\lt4`$ would give only $`\int_E X^2\lesssim |E|^{1-2/p}`$ in Section 4, leading to the weaker area exponent $`p/(p-2)>2`$.

### The potential comparison

- **Exterior normalization.** For $`|w|\ge1/2`$ two fixed points of $`K`$ suffice in the proof of (5). One is at distance at least $`\gamma/2`$ from $`\Phi(w)`$. This gives the upper bound on $`|f_a(w)|`$, while Koebe growth gives the lower bound needed to control the area Jacobian of the inversion. Choosing an unrestricted point separately for each $`w`$ would not justify a uniform distribution estimate.
- **Energy sign.** The positive-log convention gives $`U_\omega=-\delta`$ on $`K`$. The difference $`G-V`$ tends to $`\delta`$, and its Laplacian has total mass zero. The two cross terms in the integration by parts are $`\int G\,d\nu=H`$ and $`\int V\,d\omega=H-\delta`$. Their sum explains $`2H-\delta`$ in (6). The individual Dirichlet energies diverge at infinity.
- **Singularities.** At the nearest boundary point $`y`$ the root measure on $`2B`$ is controlled with a factor $`\log(4/3)`$ from the circular means. For the singular integral in (8), reversing the measures puts the circle center at a root, where $`G=0`$. Continuity of $`U_\omega`$ rules out an atom there even for a repeated root of $`P`$.
- **Where the area enters.** Equation (7) is used only when $`\gamma\ge1/2`$ and $`|E|\lt\pi/1024`$. Every circle used for the trace estimate then meets $`K`$. The disjoint disks of radius $`d/5`$ lie inside $`E`$. The larger disks controlling their means may overlap. Only integrals over the smaller disks are summed.

### The segment and the passage to finite degree

The maximum Poisson density in Section 5 is exactly $`1/m`$. Thus $`\omega_0-m\omega_a`$ is nonnegative and the added endpoint mass restores total mass one. The extended segment has midpoint $`2c`$ and length $`4(1-c)`$. The identity

```math
2bm\sinh\lambda=2b(\cosh\lambda-1)=4c
```

checks the radius estimate. The strict inequality $`\beta>0`$ gives a factor $`1/\cosh(\beta/m)\lt1`$, even when $`c`$ is very small. It supplies slack between the limiting area and $`16\pi c^2`$. The approximating polynomials may have sublevel points far outside the small disk. The argument bounds their areas by a limit superior and needs no enclosure of the entire finite sublevel. At $`c=1/4`$ the linear example already gives $`16\pi c^2=\pi`$.

## The two disk assertions

**The variance disk is an earlier result.** Yujian Geng and Dong Qiu, Lemma 3.1, equation (3.2) and its proof at <https://arxiv.org/pdf/2609.06461#page=5>, give the disk about the root mean with squared radius $`1-\sum_j|z_j|^2/n+|\sum_j z_j/n|^2`$. The bound on each modulus immediately gives area at least $`\pi(2c-c^2)`$. The small-inradius hypothesis in their section enters the later radial stability conclusion. Their variance proof applies to the full disk test here.

**The two-parameter order is an application.** Krishnapur, Lundberg and Ramachandran, Theorems 1 and 2, <https://arxiv.org/pdf/2503.18270v1#page=5>, supply the degree lower bound and the order for fixed levels above one. Their proof for higher levels uses growth of harmonic functions, <https://arxiv.org/pdf/2503.18270v1#page=19> and <https://arxiv.org/pdf/2503.18270v1#page=20>. In (9) the level $`R^{-n}`$ can be unbounded, so a bound with constants depending on that level cannot be used uniformly.

The harmonic argument of Nazarov, Polterovich and Sodin, Theorems 2.2 and 2.3, Lemmas 2.6 and 2.13, <https://arxiv.org/pdf/math/0402412#page=7>, <https://arxiv.org/pdf/math/0402412#page=9> and <https://arxiv.org/pdf/math/0402412#page=11>, yields the lower side of (9). Replacing $`w-a_j`$ by $`1-\bar a_j w`$ removes interior zeros from the auxiliary logarithms. On circles of radii between $`1/4`$ and $`1/3`$ the zero count of their real sum is bounded both by $`2n`$ and, unless a fixed disk works, by $`C(1+\log(1/c))`$. The smaller bound is what enters the sign-area estimate.

For the upper side, one can also use the quantitative margins in Pendyala's proof of Proposition 4.1, equations (45)–(52), <https://arxiv.org/pdf/2606.17097v1#page=12> and <https://arxiv.org/pdf/2606.17097v1#page=13>. For all large $`j`$ his monic polynomial $`q_j`$ with unit-circle zeros satisfies

```math
j^{-1}\log|q_j(w)|\ge\exp(-Cj^{1/4})
```

on $`|w|\le2`$ outside an exceptional set of area $`O(1/\log j)`$. Indeed his $`N\le j^{1/4}`$, $`B\le e^{C_2N}`$, $`\alpha=\eta/(jB)`$ give the margin $`3\alpha/4`$ before (51). The exterior margin preceding (52) is at least $`\delta/3-\alpha/4`$ with $`\delta=A/\log j`$.

Write $`Y=\min(n,\log(1/c))`$, $`M=\lfloor Y\rfloor`$ and $`n=qM+l`$ with $`0\le l\lt M`$ for large $`Y`$. The product $`q_M^{q-1}q_{M+l}`$ requires only two exceptional sets, regardless of $`q`$. Its normalized log modulus elsewhere in radius two exceeds $`-\log R\le2e^{-Y}`$. Beyond radius $`1+1/R`$ all distances to roots exceed $`1/R`$. The intervening annulus from radius two has area $`O(c)`$. Rescaling proves the upper order. Section 6 gives a direct construction with the same separator for both degrees. In the reflection step it is the strict alternation on successive arcs that puts every zero on the circle. A polynomial invariant under reflection can otherwise have reciprocal roots off the circle.

## Scope of the review

The numbered questions at <https://www.erdosproblems.com/116> and <https://www.erdosproblems.com/1039> concern the unit disk with degree varying. They address area and inradius respectively. Theorem 1 estimates the unnumbered 1976 area question. We treat Theorem 2 as a consequence of the critical-point method with a cutoff, and the disk statements as applications.

The literature comparison through 26 December 2026 covered the primary papers above, the related problem discussions and searches for earlier resolutions under transfinite diameter, logarithmic capacity below one, minimum lemniscate area, constrained roots, weak-type Brennan, inverse derivatives and Green gradients. The searches included the repository's two branches and issue records, arXiv, citation records in OpenAlex and Semantic Scholar, DataCite, Zenodo, public proof collections and formal libraries. A title or abstract match was a lead for reading the actual statement. The coverage was limited by indexing gaps and rate limits. We found no earlier two-sided estimate of the form (1) in the material checked and make no claim of priority.

Separate OpenAI Codex readings examined the endpoint calculation, the potential comparison, the segment construction, the disk bounds and the source attribution. These checks concern a written argument. They provide no external referee report. A complete [Lean formalization](FORMALIZATION.md) was added later.
