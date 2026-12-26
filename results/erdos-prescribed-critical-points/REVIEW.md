# Review of Erdős’s question on prescribed critical points

OpenAI Codex and Cinna Davis · 26 December 2026

## Source and scope

P. Erdős, *Problems and results on polynomials and interpolation*, in *Functions, Series, Operators* (Budapest, 1980), Colloquia Mathematica Societatis János Bolyai **35** (1983), 485–495. Item I.5 begins at the foot of p. 490, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=6>. Part (a) occupies the first three lines of p. 491, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=7>. The derivative mark and the exponent $`1/2`$ on 3 are visible in the scan.

The same title appears on a different paper from 1980, <https://users.renyi.hu/~p_erdos/1980-31.pdf#page=1>. The 1983 source is the Budapest proceedings paper. On p. 490 Erdős describes this group as old problems and allows that some may already be known.

Given $`|z_i|\le1`$ for $`1\le i\le n`$, Erdős asks for a polynomial of degree $`n+1`$ with $`P'_{n+1}(z_i)=0`$ for each $`i`$ and all roots of modulus at most $`\sqrt3`$. The inputs need not be distinct. No zero of the polynomial, leading coefficient or integration constant is specified. We use complex coefficients. A reality restriction would already fail for a single critical point at $`i`$. Part (b) concerns real nodes and part (c) asks Sendov’s question. The theorem answers (a) alone.

For distinct inputs, the derivative has degree $`n`$ and all its zeros are accounted for. Normalizing it to be monic gives $`P'=\prod_j(z-z_j)`$ and forces the leading coefficient of $`P`$ to be $`1/(n+1)`$. With repeated inputs this normalization of the leading term alone does not determine the derivative. The proof chooses the indicated product also in this case, so every repetition counts. The obstruction uses distinct points and applies under either convention.

For a universal closed-disk bound, even the distinct-input statement implies the multiplicity version by a limit. Approximate the inputs by distinct points, normalize each polynomial to leading coefficient $`1/(n+1)`$, and pass to a convergent subsequence of its ordered roots in the compact product of closed disks. The limiting product has the required derivative by coefficient convergence. This reasoning alone would lose strictness. The proof treats the repeated inputs directly.

## What was checked

OpenAI Codex developed the argument and carried out two separate mathematical reviews of the proof of the uniform bound and sharpness. Both checked the original page image. One review derived the common-center and chord estimates independently. The other checked the radial estimate and the root count by alternative arguments. A further independent review checked Sections 1–5 of the assembled proof at SHA-256 `377679366c01424f3c0dbebbee159a5eed147aadd43e1d035c0b3311c009d5ec` against the original scan, including repeated inputs, simultaneous choice of the constant, exterior nonvanishing and the sharp cubic example. This review predates the [Lean formalization](FORMALIZATION.md) of Sections 1–5; the appendix remains unformalized.

### One constant for all directions

Three closed unit disks centered at the vertices of an equilateral triangle of side 2 intersect pairwise but have no common point. The angular factor in (1) supplies the missing information. For $`p_i=d_i u_i`$ the identity

```math
|p_i-p_j|^2-\frac{(d_i+d_j)^2}{4}|u_i-u_j|^2
=\frac{(d_i-d_j)^2}{4}|u_i+u_j|^2
```

shows that the map $`p_i\mapsto f_i`$ is well defined and 1-Lipschitz. Extending it to the origin gives exactly a suitable $`C`$. This is the one-point case of Kirszbraun’s extension theorem. See D. Azagra, E. Le Gruyer and C. Mudarra, *Kirszbraun’s theorem via an explicit formula*, §1, p. 1, <https://arxiv.org/pdf/1810.10288v3#page=1>. Section 2 proves the needed assertion directly. The finite-family minimization precedes the compactness argument, so no uniform separation of infinitely many inactive constraints is needed.

### Chords and the odd exponent

The reflected factors $`|1-\bar x_j a|`$ are at least $`1-r>0`$, even if $`a=x_j`$. This matters when dividing by the endpoint products. The chord estimate can also be checked by setting $`h_j=(A_j-B_j)/(A_j+B_j)`$ and $`U(s)=\prod_j(1+sh_j)`$. Then $`|h_j|\le r`$. For $`0\le s\le1`$ the difference between the two sides of

```math
U(s)+U(-s)\le
\left(\frac{1-r^2s^2}{1-r^2}\right)^{\lfloor n/2\rfloor}
\big(U(1)+U(-1)\big)
```

is affine in each $`h_j`$. Interpolation reduces the inequality to $`h_j=\pm r`$, where the pairing in §3 proves it. Integrating gives precisely $`L(a,b)\le M_n`$. For $`a=r,b=-r`$ and inputs split as evenly as possible between $`1`$ and $`-1`$, each linear factor has fixed sign on the chord. At most one factor remains unpaired, so equality holds in (2).

At $`n=3`$ replacing the exponent by $`n/2`$ would give an integral at least $`(4/3)^{3/2}>B_3`$ by convexity. With the floor, the margins at $`n=3,4`$ are positive since $`27>25`$ and $`361>300`$, respectively. The two-step comparison in §5 covers both parities.

### The closed disk and the zero count

The diagonal of the normalized integral in (4) is $`1+w+\cdots+w^n`$. In D. G. Wagner, *Multivariate stable polynomials: theory and applications*, <https://www.math.uwaterloo.ca/~dgwagner/ceb_wagner.pdf#page=11>, the paragraph before Theorem 4.1 identifies the unique symmetric multiaffine polarization with this diagonal. The theorem gives coincidence for closed disks. In the direct proof, a specialization can lower the degree. Padding the logarithmic derivative by zeros to the number of free variables is valid because $`\Phi(0)=1`$. For $`|t|=r`$, $`\Phi`$ is affine and the same argument holds.

The identity $`r^2 z=1/\bar z`$ is used only on the boundary. The polynomial $`G(z)=F(z)-F(r^2z)`$ has degree $`N=n+1`$. Equations (4) and (5) exclude the **entire closed exterior**. Nonvanishing on the boundary alone would leave the number of interior zeros undetermined. The strict comparison on the boundary keeps $`G(z)+t(F(r^2z)-C)`$ nonzero there for every real $`0\le t\le1`$. All $`N`$ interior zeros transfer with multiplicity, even when both summands have common zeros inside.

For the cubic obstruction, $`\sum |w_j|^2\ge6`$ alone would give only $`R\ge\sqrt2`$. Passing to the three real parts and using their zero sum gives $`2R^2\ge6`$. At equality all imaginary parts vanish and at most one real part of each sign is nonzero. The roots in the rotated coordinates are $`0,\pm\sqrt3`$, so the monic cubic has constant term zero.

## Related results and limits of the search

### The sharp bound when the constant is fixed

P. B. Borwein, W. Chen and K. Dilcher, *Zeros of iterated integrals of polynomials*, Canadian Journal of Mathematics **47** (1995), 65–87, <https://doi.org/10.4153/CJM-1995-004-1>, define integration with zero constants in (2.1) on p. 67, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3A3A64E1F67DC8B769A944F55135D236/S0008414X00046204a.pdf/zeros_of_iterated_integrals_of_polynomials.pdf#page=3>. Corollary 1(a), p. 69, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3A3A64E1F67DC8B769A944F55135D236/S0008414X00046204a.pdf/zeros_of_iterated_integrals_of_polynomials.pdf#page=5>, gives a root bound by Schur–Szegő composition. For a degree-$`n`$ input $`Q`$ and one integration their comparison polynomial is

```math
\sum_{k=0}^n\binom nk\frac{z^k}{k+1}
=\frac{(1+z)^{n+1}-1}{(n+1)z}.
```

Its roots are $`\omega-1`$ for the nonidentity $`(n+1)`$-st roots of unity. Hence the sharp worst radius for $`F(z)-F(0)=\int_0^z Q(t)\,dt`$ is

```math
\max_{\omega^{n+1}=1}|1-\omega|=
\begin{cases}
2 & n\text{ odd},
\\ 2\cos\big(\pi/(2n+2)\big) & n\text{ even}.
\end{cases}
```

The farthest roots of unity are those nearest to $`-1`$, and $`Q(z)=(z+1)^n`$ attains the bound. This already yields the cubic upper bound $`\sqrt3`$. The radius is larger for every $`n\ge3`$. In this example, changing the constant gives $`(z+1)^{n+1}/(n+1)`$, whose roots all coincide at $`-1`$.

One can also see the fixed-constant estimate directly from coincidence. For each nonzero root $`z`$ of $`\int_0^z Q(t)\,dt`$, apply the disk theorem in §4 to this integral as a symmetric multiaffine function of the $`x_j`$. Some $`|x|\le1`$ gives $`(z-x)^{n+1}=(-x)^{n+1}`$. Hence $`z=x(1-\omega)`$ for an $`(n+1)`$-st root of unity $`\omega`$. The point $`x`$ can depend on $`z`$.

Section 6 of Borwein, Chen and Dilcher, beginning on p. 83, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3A3A64E1F67DC8B769A944F55135D236/S0008414X00046204a.pdf/zeros_of_iterated_integrals_of_polynomials.pdf#page=19>, discusses sequences of integration constants in repeated integration. I.5(a) permits one choice tailored to the input and asks for a bound on all the roots at once.

### Other inverse questions

Gauss–Lucas puts the critical points in the convex hull of the roots. For the inverse problem one needs a simultaneous realization of the whole critical list. T. J. Richards discusses this distinction in §2.5 of his survey on the geometry of complex polynomials, <https://trevorjrichards.com/wp-content/uploads/2019/10/richards_polynomial_survey.pdf#page=4>. Theorem 2.7 there, continued on <https://trevorjrichards.com/wp-content/uploads/2019/10/richards_polynomial_survey.pdf#page=5>, describes possible individual critical points for a family studied by C. Frayer with three prescribed root multiplicities and restricted root locations.

Several related statements differ in the data or the choice of constant.

* N. Nikolov and B. Sendov, *A converse of the Gauss–Lucas theorem*, <https://arxiv.org/abs/1307.8236>, classify linear operators that decrease the diameter of the zero set. Here the choice of a primitive can depend on the entire input list.
* D. Novikov and S. Yakovenko, *Redundant Picard–Fuchs system for Abelian integrals*, §5.5, Theorem 6, p. 27, <https://pi.math.cornell.edu/~novikov/Papers/redundant.pdf#page=27>, bound root diameter under a hypothesis on critical **values**. In I.5(a) the prescribed numbers are the points where the derivative vanishes.
* P. Lawless, *Asymptotic Root Dynamics under Repeated and Fractional Integration*, <https://arxiv.org/abs/2610.12498>, studies repeated integration of a fixed polynomial with zero constants. Even a single integration with a fixed zero at the origin can require radius 2, as the example in §1 shows.
* T. Correia uses Rouché’s theorem on specially constructed antiderivatives to bound a critical gap in Sendov’s problem, <https://www.tomdco.com/research/sendov-critical-gap-world-record>. That construction chooses the critical points. The list in I.5(a) is arbitrary.

### Search limits

The search through 26 December 2026 used the source title and page, phrases from the question, prescribed critical points, inverse and converse Gauss–Lucas, reverse Sendov, roots of primitives and antiderivatives, integration constants, polynomial shifts, omitted values, disk and disc, and the two radii. It included variants in French, German and Russian. The checks covered the repository’s two branches and issue and pull-request records, web and scholarly indexes, DataCite, zbMATH, Hexagon, Palomar and public formalization libraries.

Citation searches by title mix the Durham paper with the Budapest proceedings paper. Semantic Scholar’s title records were ambiguous, OpenAlex limited requests, and some DataCite queries timed out. Public code and library searches used indexes and selected sources. No earlier resolution was identified in the material checked. The search cannot exclude an unindexed proof or a result under different terminology and does not establish priority.

## Appendix review

One of the initial mathematical reviews also covered the degree estimate (7). A separate review checked the assembled appendix at the same manuscript hash as Sections 1–5, including the fixed-degree limit for nearby distinct inputs. Its scope here is the expansion with an $`o(1/n)`$ remainder for the **squared** radius, indexed by the number $`n`$ of critical points. The uniform bound in §§1–5 uses none of this analysis.

Using only (5) in the comparison with (9) would lose a constant factor. The defect in the secant inequality in §A.2 forces near-maximal chords to have nearly balanced signs and nearly extremal ratios. At both ends the mean of the reflected arguments tends to zero. Expanding the integral then gives (10). For (11) a violating sequence would keep $`L/M_n`$ bounded below uniformly, so (10) applies even when the lists vary with $`n`$. The smaller endpoint modulus times $`H(a)+H(b)`$ is bounded above by the corresponding weighted sum. This is the direction needed in (1).

In the lower bound the real arguments $`\pm R`$ alone cannot test every phase of $`C`$. Each short arc permits a separate choice of phase for the same primitive. The error multiplying $`D_u`$ is relative, so the argument does not assume an a priori bound on $`C`$. For odd $`n`$ the extra factor contributes an odd term that cancels in the inner integral, while the outer moduli add a factor $`(R-1)+(R+1)=2R`$. This accounts for the parity correction. The obstruction rules out strict containment, which suffices for the lower bound. No exact optimum or classification of extremizers in each degree is asserted.
