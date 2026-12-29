# Review of the maximum of Erdős’s area integral

OpenAI Codex and Cinna Davis · 26 December 2026

## The question in the scan

P. Erdős, *Extremal problems on polynomials*, in *Approximation Theory II*, Academic Press, 1976, pp. 347–355.

* Section 2, p. 347, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=1>, defines the monic product and the closed set $`E_n(f)=\{z:|f_n(z)|\le1\}`$. The equality bar is visible in the scan. The restriction to a real interval in §1 belongs to another problem.
* Section 5, p. 351, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=5>, discusses a possible root restriction for a distance inequality. Lower on the page Erdős asks about the least unweighted area. The last sentence starts a related question and explicitly requires connectedness again.
* Page 352, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=6>, continues with the area integral of the modulus and asks for both extrema. Erdős writes “The maximum is probably achieved for $`z^n`$” and suggests real roots with intervening modulus one for the minimum.

The degree is fixed. The roots may be arbitrary complex numbers, with multiplicities. Dividing the integral by $`\pi`$ only changes units. Dividing by the area of the sublevel set would change the question. Theorem 1 solves the maximum, including all equality cases. The general connected minimum remains open here. The unweighted minimum on p. 351 is also outside the result.

The level curve has area zero by slicing the nonzero real polynomial $`|P(x+iy)|^2-1`$ at fixed $`x`$. The closed and strict sublevels can nevertheless differ in connectedness. For $`z^n-1`$, $`n\ge2`$, the closed petals meet at zero, while the open disk $`|u-1|<1`$ has $`n`$ disjoint inverse images under the branches of the $`n`$th root. The maximizing shifts have modulus strictly below one, so both conventions admit all maximizers.

## Earlier formulas and their relation to the result

### Unweighted areas

Pólya’s area theorem, recalled on p. 347 of the source, gives $`|\{|P|\le t\}|\le\pi t^{2/n}`$ after scaling. The monomial attains equality at every height. The weighted integral subtracts the integral of these areas over $`0<t<1`$ from the area at height 1. This explains how a polynomial with less area at every height can have a larger weighted integral.

A. Rehouma, *Counting methods of area integrals and Tchebychev polynomials of second kind on the ellipse*, Theorems 6 and 7, (24), (34)–(36), <https://arxiv.org/pdf/2506.00663#page=6>, <https://arxiv.org/pdf/2506.00663#page=8> and <https://arxiv.org/pdf/2506.00663#page=9>, gives Gronwall’s area formula at an exterior radius and the binomial-square series at the petal level. The calculation following (34) and the polar check on <https://arxiv.org/pdf/2506.00663#page=10> use level one. For $`t>a>0`$, take radius $`(t/a)^{1/n}`$ in the map $`w(1+w^{-n})^{1/n}`$ and multiply its image by $`a^{1/n}`$. The modes $`1-nj`$ in (24) then give precisely (3) in the proof. Section 2 derives the series by differentiating a moving disk and uses its signs in the weighted comparison (4).

For fixed degree there is also a short deduction from the quadratic area deficit of Novamatematika and Maxxik, *Sharp near-maximal-area inradius stability for polynomial lemniscates*, first version, §3, p. 2, <https://isitsolved.com/files/9ef1efd33d000d4b36077a28f20d5498fcfaa9d0a64c2a0970fd3c0ba28aa4ad/iis-2612-01181.pdf#page=2>. Zixuan He gives the same quadratic formula in [equation (3) on page 3](https://worldresearchstate.com/research/papers/WRS-P004314/v/1/paper.pdf#page=3) of *Sharp inradius loss for near-maximal distance-product regions*. The [earlier registration](https://api.datacite.org/dois/10.5281/zenodo.24914960) survives [removal of the Zenodo copy](https://zenodo.org/records/24914961). Theorem 1 concerns how the inradius changes when the unweighted area is nearly maximal. The question here maximizes a weighted integral. The proof requires neither manuscript.

Indeed the constant-term perturbation gives, uniformly on $`e^{-2}\le t\le1`$ by scaling,

```math
L_a(t)=\frac{n-1}{n^2}a^2t^{2/n-2}+O_n(a^3).
```

The integral of $`t^{2/n-2}`$ over this interval is at least 2. Since the loss at the omitted heights is nonnegative, subtracting $`L_a(1)`$ leaves a strict gain for sufficiently small $`a>0`$. This deduction uses only the quadratic coefficient. Neither this coefficient nor the unweighted binomial-square series determines which polynomials maximize the weighted integral.

### The quadratic case and disk potentials

Completing the square reduces every monic quadratic, up to translation and rotation, to the scalar integral

```math
J(a)=\frac1{2\pi}\int_{|u|\le1}\frac{|u|}{|u-a|}\,dA(u).
```

The equilibrium equation for this case already occurs in J.-M. Huré and F. Hersant, *A new equation for the mid-plane potential of power law disks* (2007), <https://arxiv.org/pdf/astro-ph/0703603#page=1>, <https://arxiv.org/pdf/astro-ph/0703603#page=2> and <https://arxiv.org/pdf/astro-ph/0703603#page=3>. Set $`s=1`$ and $`\Delta=0`$. Their equations (6)–(7) give $`\chi=1/2`$ and $`\widetilde\psi=2J`$. With $`K`$ the complete elliptic integral of the first kind, (20)–(21) give $`aJ'=2J-2K(a)/\pi`$. The angular integral for $`B(a)`$ equals $`2K(a)/\pi`$ by the power series in (2). Their (31) is therefore the stationarity equation $`2J(a)=B(a)`$. The reduction of arbitrary higher-degree polynomials to shifted powers needs the mixture theorem in this paper.

In a later normalization, $`J`$ is the negative of the normalized potential $`\psi/\psi_{\rm out}`$ of a disk with density proportional to radius. See J.-M. Huré, F. Hersant, C. Carreau and J.-P. Busset, *A new equation for the mid-plane potential of power law discs. II. Exact solutions and approximate formulae*, equations (1)–(5), (12)–(13), (17), (21)–(22), (39) and §8.1, <https://arxiv.org/pdf/0808.1634#page=2>, <https://arxiv.org/pdf/0808.1634#page=3>, <https://arxiv.org/pdf/0808.1634#page=5> and <https://arxiv.org/pdf/0808.1634#page=7>. Take outer radius one, inner radius zero and density exponent $`s=1`$. The logarithmic term in (39) has index $`n_\Delta=1`$ and coefficient $`\gamma_1=1/4`$. It gives

```math
J(a)=\tfrac12+\tfrac14a^2\log(1/a)+O(a^2)
\qquad(a\downarrow0).
```

One check is to integrate over rings $`2a<|u|=r<1`$. The angular mean of $`|1-(a/r)e^{i\theta}|^{-1}`$ is $`1+(a/r)^2/4+O((a/r)^4)`$. Integrating against $`r\,dr`$ produces the logarithm, and the omitted disk costs $`O(a^2)`$ by scaling. This earlier potential formula already implies a counterexample in degree two after identifying the integral.

### Why a set inequality leaves a gap

E. Crane, *The Area of Polynomial Images and Preimages*, Theorem 2, <https://arxiv.org/pdf/math/0302189#page=2>, proves

```math
|P^{-1}(K)|\le\pi(|K|/\pi)^{1/n}
```

for monic $`P`$ and measurable planar $`K`$. The mixture formula implies this bound by integrating the decreasing radial kernel over a centered disk of the same area. Applying the inequality separately to $`t<|u|\le1`$ gives only

```math
I(P)/\pi\le\int_0^1(1-t^2)^{1/n}\,dt .
```

To see the loss, take the abstract density $`U(u)=q(1-|u|^2)^{q-1}`$ inside the unit disk and $`U=\Phi`$ outside, with $`q=1/n`$. The change $`r^2\mapsto1-r^2`$ preserves radial area on the disk, so $`U`$ is equimeasurable with $`\Phi`$ and satisfies the same numerical bound on every measurable set. It attains the bound on every one of those annuli. For $`0<t<1`$ any translate of $`\Phi`$ gives strictly less on the annulus, since a disk centered at its singularity uniquely maximizes the integral at fixed area up to null sets. Integrating in $`t`$ shows that even the best shift in Theorem 1 falls strictly below this bound. The example tests what follows from the set inequalities alone. We make no claim that $`U`$ is the density of a polynomial image of area.

## Mathematical checks

OpenAI Codex developed the argument and carried out separate written reviews of the direct disproof, the representation and the scalar optimization. Two reviews checked the representation, including the extension across critical values and inversion. A further review took the measure properties as hypotheses and checked the scalar argument and equality cases. The reviews concern the underlying arguments before assembly of this text. The original reviews were of written proofs. The [later Lean checks](README.md#lean-verification) cover the monomial formula and specified shifted examples. The maximizing configurations and their uniqueness still rest on the written argument.

### Periods, signs and normalization

The sign in (10) can be checked against C. T. McMullen, *Braid groups and Hodge theory*, Theorem 3.1 and Corollary 3.2, <https://people.math.harvard.edu/~ctm/papers/home/text/papers/bn/bn.pdf#page=16>. For $`d=n`$ and $`k=1`$ the signature is $`(0,n-2)`$. B. Moonen, *Special subvarieties arising from families of cyclic covers of the projective line*, Lemma 2.7, p. 799, <https://pure.uva.nl/ws/files/949135/83991_Moonen_DocMath_2010.pdf#page=8>, gives the differential basis. For $`n`$ simple branch points, covering degree $`n`$ and character $`-1`$, the fractional parts sum to 1, leaving no holomorphic differential of that character. Section 5 supplies the required period count directly.

There are two multiplicities. The $`n`$ sheets above the $`z`$-plane multiply $`I_\delta`$ by $`n`$. The $`n`$ poles contribute $`\pi\sum_j|n/P'(z_j)|^2\varepsilon^{-2}`$. Dividing by the first factor gives exactly the subtraction in (9). The cutoff must use $`|t|=\delta^{1/n}`$. A perturbation to radius $`\varepsilon+b\varepsilon^3`$ for real $`b`$ would change the constant term of the inverse square by $`-2b`$.

An independent check on vanishing is available. If (10) is zero at a regular value then the antiholomorphic representative vanishes. Adding the local primitives back gives a global meromorphic primitive $`f`$ of $`\omega`$ with at most simple poles at $`t=0`$. Replacing it by $`n^{-1}\sum_{j=0}^{n-1}\zeta^j f\circ T^j`$ preserves its derivative and imposes the required character. Thus $`tf`$ descends to a function of $`z`$ with no finite poles and growth at most linear at infinity. Invariance makes the expansion at a branch point a series in $`t^n`$. Write $`tf=Az+B`$. Differentiating gives

```math
A Q-(Az+B)Q'/n=1.
```

The case $`A=0`$ would force a constant derivative. Otherwise expansion about $`-B/A`$ gives $`Q=(z+B/A)^n+1/A`$. This is exactly the exceptional family. Nonnegativity suffices in the proof.

### Critical values and inversion

At a critical value of local degree $`d=n-1`$, the smallest possible positive exponent gap in (11) is $`2/(n(n-1))`$. Integrating the majorant over a disk of radius $`r`$ costs $`O(r^{2/d-2/n})`$. Multiple critical points over one value contribute additively. At $`d=n`$ this estimate fails, and indeed (13) gives concentration at the critical value for a shifted power. In degree two completing the square is essential before (14), since its separated diagonal integral would diverge logarithmically at infinity.

For conventions on fractional Laplacians and Riesz potentials see M. Kwaśnicki, *Ten equivalent definitions of the fractional Laplace operator*, Theorem 1.1 and Definition 2.12, <https://arxiv.org/pdf/1507.07356#page=2> and <https://arxiv.org/pdf/1507.07356#page=11>. The singular integral in §4 has the opposite sign and omits the normalizing factor. Section 7 proves the needed inversion with the same truncation on both sides. This avoids any assumption that the singular density belongs to a particular operator domain. The tail bound preceding (13) controls the part of (14) outside a fixed disk. The bound $`O(|u|^{-2})`$ in (11) alone would allow infinite mass. The disk averages at the end of §7 prove mass one without assuming finiteness first.

### The maximizing circle

For the scalar step (5) proves strict decrease of $`J'/a^\alpha`$ on $`(0,1)`$. The small shift supplies the positive sign somewhere, and the boundary integral supplies the negative sign near 1. Equation (6) gives a second check. Differentiating its right side minus its left side at variable $`a`$ gives $`-a^{-\alpha}(h'(a)+(1-\alpha)h(a)/a)<0`$ by (2). Even for $`n=2`$, $`h'>0`$ supplies strictness. The substitution $`v=a/t`$ is used only for $`a>0`$.

The measure in (7) must give full mass to the maximizing circle to attain equality. Merely excluding individual atoms would leave open, for instance, uniform measure on that circle. The density in §7 excludes this possibility. For the minimum, shifts of modulus above one give disconnected sublevels. Optimizing over all shifts for that problem would lose the constraint.

## Scope of the literature search

The search through 26 December 2026 covered the source title and question, connected polynomial lemniscates, modulus integrals, area moments, extremal preimage areas, polynomial images of planar measure, inverse Jacobians, Riesz potentials, fractional Laplacians, cyclic covers and disk potentials. It included forward citations, scholarly indexes, public problem lists, proof libraries and the repository’s two permanent branches and issue records. Several citation and catalogue queries were rate-limited or timed out.

The material checked contained earlier formulas implying special cases of the disproof. We found no earlier determination of the fixed-degree weighted maximum and all equality cases or the common positive measure in (7). This search cannot rule out work indexed under other terminology or establish priority.

## Appendix review

The maximum expansion in (15) was also obtained by a separate analysis of area and higher moments. The appendix uses only the one-parameter maximum. Its bounds hold uniformly for $`1/2\le n(1-a)\le2`$, and (5) places the maximizer there before any expansion at that point.

There are three contributions to the first loss in $`J(a_n)`$. The opposite ray lengths give $`q\log(2q)`$ in the area, multiplication by $`a_n`$ contributes $`-q`$, and the signed integral contributes $`-2q(1-\log2)`$. Their sum is $`-q(\log n+3(1-\log2))`$. For the radius, the Poisson average is taken at the same point $`a`$ as the shift, so the mean of $`\log|1-ae^{i\theta}|`$ with that weight is $`\log(1-a^2)`$. A uniform angular average instead would give zero and change the correction. The second line of (15) follows by the exact stationary equation, without differentiating any asymptotic remainder.
