# Fourier rank and the full period spectrum

Let $`\mathscr H`$ be the span of the actual weight-three synthesis outputs, with its global Petersson probability norm. Use the bounded-Salem family of growing even degree $`d`$ and growing root discriminant $`r=D^{1/d}`$. For the operator on $`\mathscr H`$ with quadratic form $`\int_{\{U_*\ge\sqrt D\}} |f|^2\,d\mu`$, every fixed $`A>0`$ satisfies
```math
 \lambda_{R+1}\le D^{-A},\qquad
 R\le |\mathrm{Cl}(F)[2]|\,D^{1/2+o(1)}.                              \tag{FR1}
```
Here $`\mathrm{Cl}(F)[2]`$ is the ordinary ideal-class 2-torsion. The whole deep-region Gram is approximated in positive order by an explicit Gram of this rank, including all cusps and finite branches. The error is relative to the global Petersson norm. The $`o(1)`$ may depend on $`A`$ and the Salem ceiling. The same result holds when the cutoff is multiplied by $`e^{O(d)}`$. [Physical cusp height AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md#ideal-classes-widths-and-normalized-height). [All-cusp weights HB3](horizontal-concentration-on-the-critical-height-bands.md#the-upper-band-selects-finitely-many-actual-fourier-rows).

There is a tradeoff for the **full** spherical spectrum of an actual intensity. Fix $`-1/2\le\beta\le1`$. There is a subspace $`\mathscr H_\beta\subseteq\mathscr H`$ of codimension at most $`|\mathrm{Cl}(F)[2]|D^{1+\beta+o(1)}`$ such that every finite nonnegative sum $`e`$ of squared forms from this subspace satisfies
```math
 |Z_e(1/2+it)|\le C_{B,b}^{\,d}e^{-bd|t|}D^{\nu(\beta)/2}\bar e,\qquad
 \|Pe\|_2^2\le C_{B,b}^{\,d}\frac{D^{\nu(\beta)}}{K}\bar e^2,\qquad
 \nu(\beta)=\min(1/2,1-\beta).                                        \tag{FR2}
```
Here $`0<b<\pi/2`$ is fixed, the first inequality holds for almost every $`t`$, and $`K`$ is the all-cusp residue in WM4. At $`\beta=-1/2`$ the power in the global squared bound improves from $`D/K`$ to $`\sqrt D/K`$ on the indicated kernel. At $`\beta>1/2`$ its signed exponent is smaller than $`1/4`$. FR2 gives no lower bound for the dimension of the kernel in an individual synthesis space. It makes no assertion about a period vector in the removed span. [Full global scale GS1–GS2](global-critical-mean-square-of-the-period-energy.md). [Global remainder after radial subtraction FRE1](a-fourth-root-bound-for-the-nonconstant-eisenstein-remainder.md).

## Positive approximation by finitely many coefficient maps

For any normalized cutoff $`u>0`$, let $`G_u`$ be the Gram on $`\mathscr H`$ weighted by the number $`C_u`$ of rational lines of height at least $`u`$. If $`u\ge1`$, this is the ordinary Gram of the region $`U_*\ge u`$ up to a null set. At smaller $`u`$ the counting Gram majorizes that region Gram. Keep the notation $`x_\rho,w_\rho`$ from HB3 for each cusp and signed frequency orbit. For $`e=|f|^2`$, each $`w_\rho`$ is a nonnegative quadratic form in the actual finite-branch coefficients of $`f`$. Write $`G_{u,X}`$ for the sum of $`w_\rho\Pr(P\ge u x_\rho)`$ over $`x_\rho\le X`$. Whenever $`u X\ge1`$,
```math
 0\preceq G_u-G_{u,X}
 \preceq C^d(1+X)\exp[-2\pi d(uX)^{1/d}]\,\mathrm{Id}_{\mathscr H}.     \tag{FR3}
```

In fact AM–GM implies that $`P\ge h`$ forces the sum of the $`d`$ gamma variables to be at least $`d h^{1/d}`$. The exponential moment at $`2\pi`$ of one shape-two, rate-$`4\pi`$ variable is four. Thus $`\Pr(P\ge h)\le4^d\exp[-2\pi d h^{1/d}]`$. Split the omitted rows into $`2^kX<x_\rho\le2^{k+1}X`$ for $`k\ge0`$. Their total unrestricted weight is at most $`C^d(1+2^{k+1}X)\|f\|^2`$ by HB3. Since $`2^{k/d}\ge1+(k/d)\log 2`$ and $`(uX)^{1/d}\ge1`$, the probabilities gain at least $`2^{-2\pi k}`$ beyond the common exponential in FR3. Sum the resulting geometric series. This proves the operator order for all input superpositions.

Let $`\mathfrak n`$ be the finite ideal in WM9 and set $`Q=2^dD N\mathfrak n\le C_B^dD`$. For a chart represented by a column of content $`I_c`$, the integral ideal attached to a frequency is
```math
 \mathfrak m=(\xi)\mathfrak D(2\mathfrak n)\mathfrak a_c
              =(\xi)(2\mathfrak n) I_c^{-2},\qquad N\mathfrak m=Qx_\rho.
                                                                         \tag{FR4}
```
For each $`\mathfrak m`$ the cusp class solves $`[I_c]^2=[\mathfrak n][\mathfrak m]^{-1}`$, so at most $`|\mathrm{Cl}(F)[2]|`$ cusps occur. Each permits at most $`2^d`$ generators modulo unit squares by Dirichlet's unit theorem. Above each cusp the number of finite sheets is at most $`C_B^d`$ by the EC2 level index, also allowing the finite line character and signed real charts. Consequently the number of actual scalar coefficient maps needed for $`G_{u,X}`$ is at most
```math
 C_B^d|\mathrm{Cl}(F)[2]|
                 \#\{\mathfrak m\text{ integral}:N\mathfrak m\le QX\}.    \tag{FR5}
```
Changing generator within its unit-square orbit permutes the branch coefficients up to unit phases. Including all the branches of one representative therefore takes care of the entire orbit. [Cusp classes and maximal widths AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md#ideal-classes-widths-and-normalized-height). [A common translation lattice for the actual branches WM9](weighted-moments-and-the-spherical-energy-projection.md#the-deep-half-of-the-scalar-mean-square). [The actual finite level and its volume EC2](covariance-outside-the-unit-return-sector.md#a-cusp-at-the-adapted-compact-level).

Take $`u=e^{O(d)}D^{-\beta}`$ in the range of FR2, and choose $`X=(a\log r)^d/u`$ with fixed $`a`$ sufficiently large depending on $`A`$. Then $`1+X\le D^{\max(0,\beta)+o(1)}`$ and the exponential in FR3 is $`D^{-2\pi a}`$. The error is at most $`D^{-A}`$ eventually. For $`Y=QX\le D^{1+\beta+o(1)}`$ the ideal count is at most $`Y^{1+\delta}\zeta_F(1+\delta)`$, with $`\delta=1/\sqrt{\log r}`$. Its Euler bound $`\zeta(1+\delta)^d\le(1+1/\delta)^d=D^{o(1)}`$ proves the codimension claimed in FR2 for the common kernel of the maps in FR5. If $`Y<1`$ the count is zero. In the embedded case the rank and the positive approximation in FR3 prove FR1 by the min-max principle. For an arbitrary cutoff, every $`f`$ in the common kernel has
```math
 \int_{\{U_*\ge u\}}|f|^2\,d\mu\le D^{-A}\|f\|^2.                      \tag{FR6}
```
This last conclusion uses only the majorization by $`G_u`$.

## Full spectral estimate on the common kernel

In FR6 take $`u=e^{-a_\theta d}D^{-\beta}`$, where the height displacement constant is from GS8 for a fixed $`b<\theta<\pi/2`$. Use $`A=3`$. For every intensity in FR2, its relative mass $`q`$ on $`U_*\ge u`$ is at most $`D^{-3}`$ by positivity. The same statement holds after finite-fiber averaging on the base.

In the region $`U_*\le D^{-\beta}`$, the Eisenstein kernel is bounded by $`C_B^d(1+|t|)^{2d+1}D^{\nu(\beta)/2}`$. For the nonconstant part use the smaller of the global $`D^{1/4}`$ estimate and $`1+\sqrt{DU_*}`$ from FRE1. The radial terms have modulus at most $`2\sqrt{U_*}`$. For $`-1/2\le\beta\le1/2`$ this is at most $`2D^{1/4}`$, and for $`\beta>1/2`$ it is at most two. Pair with the complex circle mean, whose $`L^1`$ norm is at most $`C_\theta^d\bar e`$.

On the complement the polarization majorant of HMS4 sees only translates with $`U_*\ge u`$. The nonconstant part then costs $`C_{B,\theta}^d(1+|t|)^{2d+1}D^{1/4}q\,\bar e`$. For the radial contribution GS8 allows the $`\sqrt{U_*}`$ weight to move onto those same real translates at cost $`C_\theta^d`$. When $`q>0`$, split the resulting positive mass integral at $`V=D/q`$. The portion below $`V`$ contributes at most $`q\sqrt V\,\bar e`$. Above it, unfolding disjoint cusps and applying $`H_e(y)\le C_B^d D\bar e/K`$ from WM9 contributes at most $`2C_B^d D\bar e/\sqrt V`$. The radial contribution is therefore at most $`C_{B,\theta}^d\sqrt{Dq}\,\bar e`$, with the zero-mass case immediate. These errors are absorbed by the bound in the lower region. Dividing by the circle multiplier gives the first estimate of FR2, using a spare exponential to absorb the spectral polynomial, as in GS8. Squaring and integrating by WM6 gives the second. [Circle multiplier and exact pairing GS7–GS8](global-critical-mean-square-of-the-period-energy.md#pairing-with-the-actual-intensity). [Deep moment and spectral normalization WM6–WM10](weighted-moments-and-the-spherical-energy-projection.md).

For an unrestricted intensity $`e=\sum_i a_i|f_i|^2`$, let $`P_\beta`$ denote the Petersson orthogonal projection onto the span of the Riesz representatives of the removed coefficient maps. Define the fraction $`s_\beta=\sum_i a_i\|P_\beta f_i\|^2/\bar e`$. Then
```math
 \frac{K\|P e\|_2^2}{\bar e^2}
              \le C_{B,b}^d\left(D^{\nu(\beta)}+D s_\beta\right).       \tag{FR7}
```
Indeed apply the triangle inequality on the restricted region to the vector of forms $`(\sqrt{a_i} f_i)_i`$, splitting each entry by $`P_\beta`$. FR6 bounds the kernel portion there, and the full norm bounds the projected portion. This gives $`\sqrt q\le\sqrt{s_\beta}+D^{-3/2}\sqrt{1-s_\beta}`$. In the proof of FR2 the two exceptional contributions are bounded together by $`C_{B,b}^d\sqrt{Dq}`$ times the common decay and mean, since $`q\le1`$. Substitution and squaring prove FR7. For example, if $`K\|Pe\|_2^2/\bar e^2\ge D^{1/2+\delta}`$ for fixed $`\delta>0`$, then eventually $`s_{-1/2}\ge \tfrac12 C_{B,b}^{-d}D^{-1/2+\delta}`$. This identifies actual Petersson mass forced into the stated span by a large measured period projection.

The principal binary input with constant quaternion coefficient gives a nonzero removed component already at $`\beta=-1/2`$. Its unit-frequency coefficient at the adapted cusp is nonzero by EC3, and this row has $`x_\rho=1/D`$, inside the cutoff. More quantitatively, EL1 and EL3 put at least $`c_B^d\kappa'/(LD)`$ of its probability energy at $`U_*\ge D/C_B^d`$, hence in the region of FR6. The preceding bound on $`\sqrt q`$ gives $`s_{-1/2}\ge c_B'{}^d\kappa'/(LD)`$ for these inputs, since $`1/\kappa'\le C_B^d`$ and $`L\le\log B`$. [Principal coefficient EC3](covariance-outside-the-unit-return-sector.md#a-cusp-at-the-adapted-compact-level). [Actual principal mass and its localization EL1–EL4](where-the-adapted-cusp-energy-lives.md#global-moments-forced-by-the-cusp).

There is also a field-specific test for a nonzero remaining kernel. Let $`C_E`$ be the finite binary class group and $`h=|C_E|`$. The synthesis space has dimension at least $`(h+|C_E[2]|)/2`$. Indeed AC2 gives a nonzero unit coefficient for each class character, and AC3 gives orthogonality between their inversion orbits. Multiplication by the common nonzero quaternion genus mean preserves linear independence: on the connected finite-level Hilbert quotient its nonvanishing locus is dense by real analyticity, and a linear combination vanishing there vanishes everywhere. Connectedness here follows from strong approximation for the source $`\mathrm{SL}_2`$ and connectedness at the real places. Consequently any chosen list of $`m`$ scalar coefficient maps leaves a kernel of dimension at least $`(h+|C_E[2]|)/2-m`$. The estimates above do not place that difference above zero uniformly at the cutoffs in FR2. [Binary character synthesis and inversion orbits AC1–AC3](all-binary-genus-covariance.md#2-inversion-multiplicity-controls-the-whole-binary-map).

The dimension threshold here varies with the discriminant and class-group 2-torsion. The physical coefficient directions below that threshold can still carry the full period obstruction. The Mahler gap remains open.
