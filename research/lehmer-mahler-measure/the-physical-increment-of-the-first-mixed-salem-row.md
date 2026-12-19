# The physical increment of the first mixed Salem row

Keep the hypotheses and the row normalizations of (PC1). In particular the trace field is totally real, the Salem ceiling is fixed, the quaternion auxiliary is split at all finite places, the dyadics are absolutely and relatively unramified or split as in (MI3), and five is not a relative norm. Write $`D=|\mathrm{disc}(F)|`$, $`d=[F:\mathbb Q]`$ and $`R=N\mathfrak d_{E/F}`$. For the normalized Petersson Riesz vectors of the unit and index-five measurements with the finite Rallis convolution $`A`$ inserted, the Gram matrix satisfies
```math
  G_{\eta\xi}=\langle A l_\xi,l_\eta\rangle
    =\mathbf1_{\{\eta=\xi\}}+O(C^d R^C D^{-2}).
                                                                    \tag{BR1}
```
Here and below $`C`$ can be enlarged by an absolute constant, independent of the field. One may include the second pure unit row of (WF1) when it is available. In that case choose one index for each distinct squareclass.

Suppose $`D^{1/d}\to\infty`$. Let $`V_{\mathrm{pure}}`$ be the exact variational lower bound from the selected one or two pure tests in units of $`8S/3`$, and $`V_{\mathrm{both}}`$ the corresponding bound after adding index five. The local coefficient computation (MI2) and the physical bound (BR1) give
```math
  V_{\mathrm{both}}-V_{\mathrm{pure}}
          =\Delta_5\bigl(1+O(D^{-1/2+o(1)})\bigr),
   \qquad \Delta_5=D^{-3+o(1)}.                                    \tag{BR2}
```
In particular the signed physical correlation is too small to cancel the mixed amplitude. The error in comparing the pure diagonal with its modeled value can still be of order $`D^{-2+o(1)}`$ under this estimate. [Riesz normalization and the physical Schur complement PC1, PC6](a-signed-petersson-correlation-for-the-unit-and-mixed-salem-rows.md). [Exact mixed coefficient and norm calibration MI1–MI3](a-mixed-squareclass-in-the-physical-inverse-period.md). [The two possible unit rows WF1](the-unit-whittaker-fiber-at-every-odd-ramified-salem-place.md).

## The two Whittaker integrals of the Petersson kernel

Write $`G=\mathrm{SL}_2`$ and $`N`$ for its upper unipotent subgroup. At infinity use the integrable discrete-series matrix coefficient of the weight-three lowest vector, times formal degree, with the conjugate coefficient for any conjugate real type. This is the convolution projection onto that compact type in the designated discrete series. Each holomorphic Fourier coefficient is determined by its value at $`y_\sigma=1`$ divided by the value of the known archimedean Whittaker function there. Thus one may measure the Riesz Gram by inserting this archimedean projection in the automorphic convolution kernel and integrating on $`[N]\times[N]`$ with the two characters. At the finite places take the normalized raw kernel of (PC1), translated on either side by the finite evaluations defining the two tests. The locally constant compact-sheet averages can equivalently be taken after unfolding. Projecting a test to the central character of the seed preserves the measurement and the raw Gram. This construction acts on the same determinant-one quotient as (PC1).

Here are the volume and Bessel factors in that unfolding. At each finite place take additive Haar giving $`\mathfrak D_v^{-1}`$ volume one, where $`\mathfrak D`$ is the different. At infinity start with the usual real Lebesgue measures. The covolume of $`F`$ in the resulting adeles is $`D^{-1/2}`$, the covolume of the lattice $`\mathfrak D^{-1}`$ at infinity. A diagonal rational orbit retains one unipotent stabilizer. Distinct squareclasses cannot give such an orbit, and an identical index gives just the identity after quotient by the rational sign. This term is the local model diagonal used to normalize $`G`$. The open orbit has trivial unipotent stabilizer. Hence relative to the geometric mean of the two local modeled diagonals it carries a factor $`\sqrt D`$. Equivalently, normalizing the unipotent adelic quotient to volume one supplies an additional $`\sqrt D`$ on the open orbit, where there are two independent unfolded integrations instead of one. The rational center changes the counting convention by at most two and introduces no field-degree power.

The open orbits are indexed by nonzero $`c\in F`$ up to the common rational sign, represented by the matrix with rows $`(0,-1/c)`$ and $`(c,0)`$. The modulus of the real local factor **relative to the two identity factors** is
```math
     \frac{2\pi}{|c_\sigma|}
     \left|J_2\left(4\pi\sqrt{\eta_\sigma\xi_\sigma}/|c_\sigma|\right)\right|.
                                                                    \tag{BR3}
```
This is the local discrete-series orbital integral: in the projective-coordinate computation put $`\mu=-1/c_\sigma^2`$. The factors $`(\eta_\sigma\xi_\sigma)^{(k-1)/2}e^{-2\pi(\eta_\sigma+\xi_\sigma)}`$ cancel against the geometric mean of the identity terms. Conjugating the type or multiplying by a central lift changes only its phase. The additional $`\sqrt D`$ above records the change to the different-adjusted finite Haar, not a second archimedean normalization. We use the individual orbital integrals, allowing the actual ramified compact tests and separately prescribed determinant-one squareclasses. [Knightly and Li, *Petersson's trace formula and the Hecke eigenvalues of Hilbert modular forms*, Propositions 5.3 and 5.6](https://charlesli.org/math/papers/pethil.pdf#page=17).

The unfolding can first be performed for compactly supported finite kernels. The sum over rational elements of the absolute archimedean coefficient is integrable uniformly on the two compact unipotent quotients for fixed field and finite support. Indeed the allowable rational matrices at infinity are a finite union of translates of a discrete arithmetic group: cover the compact finite support by cosets of a fixed integral compact. On each such translate compare disjoint small neighborhoods with the integrable majorant $`\prod_\sigma \|g_\sigma\|_{\mathrm{op}}^{-3}`$, stable up to a constant under compactly bounded multiplication. The bounds below dominate the resulting **integrated** open orbits uniformly under finite truncation.

## The raw spherical kernel on an open orbit

Use character-adjusted coordinates. If $`d_v`$ generates $`\mathfrak D_v`$, the integral unipotent parameter is $`u'=d_vu`$ and the lower-left entry is $`C_v=c/d_v`$. The adjusted additive character has conductor $`O_v`$ up to a unit twist. Write $`n=v(C_v)`$, $`\pi`$ for a uniformizer and $`q`$ for the residue size. At a good odd prime away from five the two additive frequencies are units. The normalized spherical kernel of (GW2), in the **raw** direction, is
```math
      \sum_{j\ge0} h^j\mathbf1_{\{\|g\|\le q^j\}},
         \qquad h=\epsilon_v q^{-3},
                                                                    \tag{BR4}
```
where $`\|g\|`$ is the maximum entry norm. In fact the raw coefficient on shell $`j`$ is $`h^j`$ and its extracted Euler scalar is $`(1-h)^{-1}`$. The sum of all balls containing a matrix on that shell is exactly $`h^j/(1-h)`$. This use of the raw operator avoids taking square roots of an oscillatory orbital sum. [Finite spherical multiplier H6.5](quaternion-auxiliary-rallis-interface.md#3-real-gaussian-and-good-finite-factors).

For a ball, put $`m=\pi^j C_v`$. If $`v(m)<0`$ the orbital integral vanishes. Otherwise, in the matrix $`n(x)w_{C_v}n(y)`$, the two diagonal entries impose $`u=mx,v'=my\in O_v`$. The fourth entry imposes $`uv'\equiv\pi^{2j}\bmod m`$. Each pair of residues modulo $`m`$ is a product of two additive cosets of volume one in $`x,y`$. Up to units and choices of signs its orbital integral is therefore
```math
    \sum_{\substack{u,v'\bmod m\\uv'\equiv\pi^{2j}\bmod m}}
             \psi\big((\eta u+\xi v')/m\big).
                                                                    \tag{BR5}
```
For $`v(m)=0`$ this is one. Otherwise the sum over solutions in $`v'`$ vanishes when $`u`$ is a nonunit, because $`\xi`$ is a unit. The resulting sum over invertible $`u`$ has phase $`(\eta u+\xi\pi^{2j}/u)/m`$. For $`j\ge1`$ and $`v(m)\ge2`$, varying the last digit of $`u`$ gives zero: the linear coefficient modulo $`\pi`$ is the unit $`\eta`$. For $`j\ge1`$ and $`v(m)=1`$ one obtains $`-1`$. In particular, if $`n=-s\le0`$ the whole kernel has orbital integral $`h^s(1-h)`$. If $`n>0`$ it has just the ordinary Kloosterman sum of the radius-zero ball.

We only require cancellation when $`n=1`$. For a finite field $`k`$, set $`S(a,b)=\sum_{x\ne0}\psi(ax+b/x)`$. Orthogonality gives $`\sum_{a,b}|S(a,b)|^4\le3q^4`$: the count of four nonzero variables with equal sums and equal sums of inverses is at most $`3q^2`$. Outside the zero-sum pairs, the sum and inverse sum determine the product and at most two ordered pairs; the zero-sum pairs contribute at most $`(q-1)^2`$. For $`ab\ne0`$ the $`q-1`$ frequency pairs $`(at,b/t)`$ give the same value. Hence $`|S(a,b)|\le Cq^{3/4}`$. The bound $`q^n`$ suffices at all $`n\ge2`$. This elementary saving at the first residue layer is enough for an absolutely convergent ideal sum. The standard-library verifier enumerates 240 prime-power ball sums, comparing their exact cyclotomic coefficients, and checks the fourth-moment count at eight prime fields. Run it from the repository root with `python3 research/lehmer-mahler-measure/verify_bruhat_ball_orbits.py`. [Finite orbital verifier](verify_bruhat_ball_orbits.py).

At the primes above $`10`$ and the odd relatively ramified primes, write $`P_{\mathrm{bad}}`$ for this entire finite set. After integrating the normalized PC row tests the absolute value of their local finite kernel is bounded by $`q^{C}q^{-3j}`$ on Cartan shell $`j`$. For clarity, an odd ramified raw kernel is the product of a quaternion coefficient $`q^{-2j}`$ and a binary coefficient $`O(q^Cq^{-j})`$. Compact translates of its normalized binary seed are supported on the polar dual of an integral congruence lattice of bounded depth, have bounded depth of constancy and have supremum norm at most $`q^C`$. To see this take the space of Schwartz functions supported on $`L^\#`$ and invariant under $`L`$, with $`L=\pi O_{E_v}`$ and the integral polar form. This finite space contains the seed, is preserved by upper unipotents, Weyl Fourier transform and unit diagonals, and its basis cells have volume $`q^{-O(1)}`$. Binary dilation then gives the stated coefficient bound in every compact direction. The shifts and compact tests in (WF2), (MI1) have bounded initial radius and total weight $`q^{O(1)}`$. The dyadic kernel is compactly supported after the conjugation in (DI3); the initial dyadic shifts also have bounded radius. Its normalized evaluation waveform and compact scalar cost at most $`q^C`$ by (DI3–DI4). At an ordinary prime over five the raw kernel is still (BR4), and the two identity row normalizations are bounded by the local Green factors (MI2). None of the bounds uses cancellation in a ramified character sum.

Independently of the phases, the number of pairs in (BR5) is bounded by $`(v(m)+1)q^{v(m)}`$: stratify by the truncated valuation of $`u`$ and then count the compatible $`v'`$. Bounding the absolute integral over each ball and summing the geometric majorant gives at every bad place
```math
  q^C(1+n_+)q^{n_+}q^{-3n_-},\qquad
                   n_+=\max(n,0),\quad n_-=\max(-n,0).                \tag{BR6}
```
This argument also applies to signed averages of left and right translates. Their relative bounded Cartan radii only enlarge the pointwise radial majorant by $`q^C`$. The product of the initial losses is at most $`C^dR^C`$.

## Summing reciprocals of denominators in the inverse different

Write $`(c)\mathfrak D^{-1}=\mathfrak a/\mathfrak b`$ in relatively prime integral ideals, and write $`A_1=N\mathfrak a`$, $`B_1=N\mathfrak b`$. For a fixed numerator $`\mathfrak a`$ put $`x=1/c`$. Every contributing rational denominator gives a point of $`\Lambda=(\mathfrak D\mathfrak a)^{-1}`$ and satisfies $`B_1=D A_1 |N x|`$. This ties the archimedean shape to the denominator ideal; allowing an independent choice of denominator at each norm loses a discriminant factor.

Define a multiplicative majorant $`H(\mathfrak a)`$ by its nontrivial local factors. At a good prime set $`H(\mathfrak p)=Cq^{3/4}`$ and $`H(\mathfrak p^n)=q^n`$ for $`n\ge2`$. At a bad prime take $`H(\mathfrak p^n)=(1+n)q^n`$. Equations (BR4–BR6) bound the entire finite orbital product by $`C^d R^C H(\mathfrak a)B_1^{-3}`$, since $`\prod_{v\ \mathrm{good}}(1+q_v^{-3})\le\zeta(3)^d`$. This bound also works for finite ball truncations at the good primes: every partial sum for $`n\le0`$ has modulus at most $`(1+q^{-3})q^{-3n_-}`$, and for $`n>0`$ all terms after the first vanish.

Put $`w_\sigma=\sqrt{\eta_\sigma\xi_\sigma}`$, $`V=\prod w_\sigma`$. For the chosen rows $`1\le V\le 5^d`$, also when a totally positive unit index has very different sizes at different real embeddings. From (BR3) and $`|J_2(t)|\le C\min(t^2,1)`$, the total for one numerator is bounded by
```math
 C^dR^C D^{-5/2}\frac{H(\mathfrak a)}{A_1^3}\,
       V^2\sum_{x\in\Lambda}
           \prod_\sigma \min\{1,|w_\sigma x_\sigma|^{-2}\}.           \tag{BR7}
```
We have added the zero lattice point in an upper bound. The factor $`D^{-5/2}`$ is $`\sqrt D`$ from the extra unipotent integral times $`D^{-3}`$ from $`B_1^{-3}`$. Two of the three inverse powers of $`|N x|`$ remain after multiplying by $`1/|Nc|`$.

The lattice sum in (BR7) is at most $`C^d\sqrt D A_1`$. Indeed, $`\Lambda`$ has covolume $`1/(\sqrt D A_1)`$ and trace dual $`\mathfrak a`$. For every nonzero point of the dual to $`\mathrm{diag}(w_\sigma)\Lambda`$ the product of its coordinate moduli is at least $`A_1/V`$. Majorize $`\min(1,|t|^{-2})`$ by a constant times the sum of two squared sinc functions of spacing $`b`$, one shifted by half a period:
```math
  \left(\frac{\sin(\pi b t)}{\pi b t}\right)^2+
  \left(\frac{\sin(\pi(b t-1/2))}{\pi(b t-1/2)}\right)^2 .
```
Here $`b=\tfrac12\min(1,(A_1/V)^{1/d})`$. The two squared numerators sum to one, the majorant works with an absolute constant for $`b\le1`$, its integral is $`2/b`$ and its Fourier support is $`[-b,b]`$. Its product Fourier transform thus meets the dual only at zero. Poisson summation gives the upper bound $`C^d\sqrt D A_1\,\max(1,V/A_1)/V\le C^d\sqrt D A_1`$. One can justify Poisson directly by periodizing the continuous product majorant; the product decay makes its lattice translates uniformly summable on compact sets (partition into unit cubes), and its compactly supported Fourier transform determines the Fourier series.

Finally,
```math
  \sum_{\mathfrak a}\frac{H(\mathfrak a)}{(N\mathfrak a)^2}
       \le C^d R^C .
                                                                    \tag{BR8}
```
Each good Euler factor is $`1+O(q^{-5/4}+q^{-2})`$ and the product is bounded by a fixed power of $`\zeta_F(5/4)\le\zeta(5/4)^d`$. The finitely many bad factors are bounded by an absolute constant per prime; at bounded Salem ceiling the number of relatively ramified primes is $`O_B(d)`$ (indeed $`o_B(d)`$). Alternatively their product is absorbed in the earlier $`R^C`$. Equations (BR7–BR8) prove the error in (BR1). At any finite stage the global formula uses the actual matrix kernel and the specified finite tests. Finite spherical products and shell truncations converge in operator norm on the weight-three scalar space by (H6.5) and (WF4), including compact projection outside the positive range. The same limit gives the modeled diagonal; the uniform integrated orbital bound passes to the limit. This proves (BR1) on the physical quotient.

Under growing root discriminant the error is $`D^{-2+o(1)}`$. In the Schur complement for adding the fifth index, the vector of cross terms times the inverse pure block and the vector of pure measurements is $`O(D^{-2+o(1)})`$, since the pure block has size at most two and the pure measurements have modulus one. This is smaller than $`\sqrt{\Delta_5}=D^{-3/2+o(1)}`$ by $`D^{-1/2+o(1)}`$. The Schur denominator equals $`1+O(D^{-2+o(1)})`$. These two estimates give (BR2) for the same projected physical test space as (PC6). The exact pure value can itself differ from the model by the larger diagonal error. A lower bound for that diagonal contribution with the required sign, or a larger aligned family of measurements, is still needed for the absolute period comparison. The same mixed increment survives after including every calibrated pure split row below the first mixed norm; their joint fractional-chart estimate also supplies a positive excess over the modeled unit terms. [Complete split window and its mixed increment](a-noncancelling-split-row-on-every-salem-sequence.md#the-mixed-increment-after-the-whole-pure-window).
