# Which power relations can approach the degree ceiling at a slow prime?

Let $`x`$ have order greater than $`\sqrt p`$ in $`\mathbb F_p`$. Set $`N=\lceil\log_2p\rceil`$, let $`E=E_N(x)`$ be the collision entropy of the fair binary sum on the first $`N`$ powers, and suppose $`h=E/N`$ is sufficiently small. At sufficiently large $`p`$ the full plateau gives a monic unit polynomial $`D`$ of degree $`d_D\ll E/\ln(2+1/h)`$ and log Mahler measure $`\ln M(D)\ll h`$. On each mask $`J`$ of the original word it satisfies

```math
 E_J(x)\ge E_J(D)-C\min(d_D,|J|)\epsilon,\qquad
 \epsilon=\exp[-c\exp(c'/h)].
```

Let $`\alpha`$ be a root of any nontorsion irreducible factor of $`D`$. Projection gives $`E_J(D)\ge E_J(\alpha)`$. Put $`d=[\mathbb Q(\alpha):\mathbb Q]`$, $`H_0=\ln M(\alpha)`$, $`u=N/d`$ and $`E^*=E+C d_D\epsilon`$. Thus $`H_0\ll h`$, $`u\gg\ln(2+1/h)/h`$, and $`E^*/E=1+O(\epsilon/\ln(2+1/h))`$. The degree estimates below apply to this factor. [Full plateau and transfer error, (3)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial).

## A dyadic stride retaining the determinant after degree loss

For any nontorsion algebraic unit $`\alpha`$ and dyadic $`r=2^a`$, set $`K_j=\mathbb Q(\alpha^{2^j})`$, $`e_j=[\mathbb Q(\alpha):K_j]=2^{v_j}`$, and let $`P_j`$ be the minimal polynomial of $`\alpha^{2^j}`$. Each transition increases $`v_j`$ by zero or one because it consists of taking a square. The integers $`j-v_j`$ start at zero, increase by at most one, and tend to infinity since $`e_j\le d`$. Take the last $`j`$ with $`j-v_j=a`$. Put $`e=e_j`$, $`\delta=d/e`$, $`k=2^j=re`$, $`\beta=\alpha^k`$ and $`P=P_j`$. Then $`e_{j+1}=e`$. The polynomials $`P`$ and $`P'=P_{j+1}`$ have the same degree $`\delta`$, and their log Mahler measures are $`rH_0`$ and $`2rH_0`$, respectively.

Multiplication by $`\beta`$ and $`\beta^2`$ in $`\mathbb Q(\alpha)`$ has full characteristic polynomials $`Q_j=P^e`$ and $`Q_{j+1}=(P')^e`$. The integral matrix-power congruence gives $`Q_j\equiv Q_{j+1}\pmod{2^{j+1}}`$ even when earlier powers dropped in degree. Each signed coefficient is the trace of the corresponding power of an integral exterior-power matrix. In its $`2^{j+1}`$-st power trace, a rotation orbit of index words of least period $`2^b`$ contributes $`2^b w^{2^{j+1-b}}`$ for an integer primitive weight $`w`$. The longest period contributes zero modulo $`2^{j+1}`$. Smaller periods compare to the preceding power using $`w^{2^m}\equiv w^{2^{m-1}}\pmod{2^m}`$. Injectivity of Frobenius in $`\mathbb F_2[X]`$ gives $`P\equiv P'\pmod2`$. Each sum $`P^{2^i}+(P')^{2^i}`$ has even coefficients and leading coefficient exactly two. The minimum coefficient valuation is additive under products by Gauss's lemma. Factoring the difference of the $`e`$-th powers gives

```math
 P\equiv P'\pmod{2^{j+1-v_j}},\qquad 2^{j+1-v_j}=2r.                 \tag{1}
```

The irreducibles are distinct by their different positive log measures. Let $`\Delta_t(P)`$ be the Gram determinant of its first $`t`$ coefficient shifts. Evaluating (1) at $`\beta`$ and taking norms shows that $`(2r)^\delta`$ divides the resultant of $`P`$ and $`P'`$. The Sylvester determinant bound gives $`\Delta_\delta(P)\Delta_\delta(P')\ge(2r)^{2\delta}`$. Among the first $`4\delta`$ powers of $`\beta`$ the even columns are the first $`2\delta`$ power coordinates of $`\beta^2`$ after an integral basis inclusion of full rank, since $`K_{j+1}=K_j`$. Cauchy–Binet and the complementary-minor Gram identity give $`\Delta_\delta(P')\le\Delta_{3\delta}(P)\le\Delta_\delta(P)^3`$, the last inequality by grouping the shifts into thirds. Consequently

```math
 \ln\Delta_\delta(P)\ge\frac{\delta}{2}\ln(2r).                        \tag{2}
```

Only the final squaring step needed to preserve degree. [Characteristic polynomials and complementary minors, (2)–(4)](how-binary-occupancy-in-one-interval-controls-mahler-measure.md#congruences-between-powers-and-their-binary-zonotopes).

For $`H_0\to0`$ we have $`\delta\to\infty`$ uniformly in the selected strides. Indeed the relative norm $`\eta=N_{\mathbb Q(\alpha)/\mathbb Q(\beta)}(\alpha)`$ is an algebraic integer unit in $`\mathbb Q(\beta)`$. Each of the $`e`$ relative conjugate factors has $`k`$-th power $`\beta`$, so $`\eta^k=\beta^e`$ and $`(\eta^r/\beta)^e=1`$. Thus $`\eta`$ is nontorsion. Its absolute logarithmic Weil height is at most $`e`$ times that of $`\alpha`$, and its degree is at most $`\delta`$. Hence $`\ln M(\eta)\le H_0`$, and bounded-degree Northcott gives the assertion.

## Independent lanes inside the original word

Let $`s_i`$ be the Gram–Schmidt lengths of the successive coefficient shifts of $`P`$. These lengths are decreasing, $`s_i\ge M(P)`$, and their first $`\delta`$ logarithms sum to $`\frac12\ln\Delta_\delta(P)`$. Write $`c_r=4^{-r}\binom{2r}{r}`$, $`b(r)=-\ln c_r`$, $`\tau^2=(r+1/2)/2`$ and $`D_G(t)=\sum_{z\in\mathbb Z}\exp(-z^2/(2t^2))`$. For an integer $`l\ge0`$ the width $`n=re(\delta+l)`$ satisfies

```math
 E_n(\alpha)\ge e\left[(\delta+l)b(r)
                        -\sum_{i=1}^l\ln D_G(\tau/s_i)\right].          \tag{3}
```

Index the original positions by $`mre+ae+b`$ for $`0\le m\lt\delta+l`$, $`0\le a\lt r`$ and $`0\le b\lt e`$. Apply Hölder across the $`r`$ groups indexed by $`a`$. For fixed $`a`$ the $`e`$ lattices $`\alpha^{ae+b}\mathbb Z[\beta]`$ form a direct sum. Divide by $`\alpha^{ae}`$ and use the linear independence of $`1,\ldots,\alpha^{e-1}`$ over $`\mathbb Q(\beta)`$. Restricting Haar characters to this subgroup gives product Haar probability on the $`e`$ character groups. After Hölder, the single $`\beta`$-lane binomial integral of exponent $`r`$ therefore occurs $`e`$ times. Its binomial coefficient at $`t`$ divided by the zero coefficient $`c_r`$ is at most $`\exp(-t^2/(r+1/2))`$ by the exact successive ratios. Summing on the integral cofactor lattice of dimension $`l`$ gives the product of the $`D_G(\tau/s_i)`$ by successive QR and Poisson summation. This proves (3) with the stated multiplicity and physical width. [Binomial and QR bounds](how-prediction-lengths-add-fair-binary-entropy-on-the-original-power-sites.md#original-bits-binomial-ratios-and-prediction-lengths).

In particular the short-window excess previously established for degree-preserving powers holds for every nontorsion unit as $`H_0\to0`$. For dyadic $`r\to\infty`$ with $`rH_0\le1/16`$, take $`l=\lfloor\delta\ln r/(8K)\rfloor`$, where $`K=C\sqrt\delta\ln(2\delta)`$ bounds $`\ln\|P\|_2`$ by the folded discriminant estimate below. By (2) and monotonicity all first $`l`$ log lengths exceed $`(\ln r)/8`$. Otherwise the total over the first $`\delta`$ is at most $`lK+\delta\ln r/8`$, less than $`(\delta/4)\ln(2r)`$. We have $`l\asymp\sqrt\delta\ln r/\ln(2\delta)`$ since $`\delta\to\infty`$, and (2) gives $`l\le\delta`$. Each of these positions contributes $`b(r)-\ln D_G(\tau/s_i)\gg\ln r`$ for large $`r`$.

Starting with $`r`$ fair bits on each of the $`d`$ basis vectors, allocating another $`rel`$ sites as evenly as possible increases the repeated-basis entropy by at most $`rel/(2r+1)\le el/2`$, since $`b(t+1)-b(t)=\ln(1+1/(2t+1))`$. At the same width $`n`$ the original native gain over this balanced entropy is thus at least a constant times $`e\sqrt\delta(\ln r)^2/\ln(2\delta)`$. The balanced benchmark also dominates the earlier reflected bound at all strides. Its full-mask rank at stride parameter $`v`$ is $`\min(d,n/v)`$ even when taking powers drops the degree, and $`nH_0/d\le1/8`$ gives the same scalar comparison. At slow marks one may choose a dyadic $`r\asymp1/h`$ with a sufficiently small absolute constant. The plateau ceiling gives $`n\le2rd\le N`$, and the transfer subtracts at most $`C d_D\epsilon`$ from the native excess. This error can matter for an individual low-degree factor. [Same-width scalar comparison](how-prediction-lengths-add-fair-binary-entropy-on-the-original-power-sites.md#an-excess-above-two-same-width-benchmarks).

## The original budget forces concentration on initial shifts

For any dyadic $`2\le r\le u/2`$ use (1) and put $`L=\ln r`$, $`t_i=\ln s_i`$ for $`1\le i\le\delta`$, $`X=E^*/d`$ and $`G=1+(X-b(r))_+`$. Setting $`l=\delta`$ in (3) uses width $`2rd\le N`$ and yields

```math
 \sum_{i=1}^{\delta}\min(t_i,L/2)\le C\delta G,\qquad
 \sum_{i=1}^{\delta}t_i\ge\frac{\delta}{4}\ln(2r).                    \tag{4}
```

More precisely $`X\ge b(r)+\delta^{-1}\sum_{i=1}^\delta\min(t_i,L/2)-C_0`$. Indeed $`D_G(\tau/s)\le1+\sqrt{2\pi}\tau/s`$ and $`b(r)=\frac12\ln(\pi r)+O(1/r)`$, so $`b(r)-\ln D_G(\tau/s)\ge\min(\ln s,L/2)-C_0`$ for every $`s\ge1`$. The second bound in (4) is (2). Using $`E^*`$ pays for the plateau transfer once. These strides all refer to the same prime and the same original word.

Suppose $`G\le c_0L`$. Put $`A=c_1L^2/G`$ with a sufficiently small absolute $`c_1>0`$, then take $`c_0`$ small enough that $`A\ge L/2`$. For $`t_i\le A`$ we have $`t_i\le(2A/L)\min(t_i,L/2)`$. Thus (4) bounds the sum on those indices by $`\delta L/8`$. The initial $`m`$ indices where $`t_i>A`$ carry at least half the full logarithmic determinant, equivalently half of $`\sum_i t_i`$. Moreover

```math
 \frac{c\delta L}{\ln\|P\|_2}\le m\le\frac{C\delta G}{L},\qquad
 \|P\|_2>\exp(c_1L^2/G).                                              \tag{5}
```

The upper count follows from the first bound in (4), and the lower from the required mass and $`t_i\le\ln\|P\|_2`$. Every nonzero integral multiple $`F`$ of $`P`$ with $`\deg F\lt\delta+m`$ satisfies $`\|F\|_2>e^A`$, and hence $`\|F\|_1>e^A`$. The last nonzero cofactor coordinate is an integer of absolute value at least one. Projection off the preceding shifts costs the corresponding $`s_i>e^A`$. Thus the concentration also restricts integral relations on the powered lane.

Since $`t_i\ge rH_0`$, (4) gives $`rH_0\le CG`$ when $`G\le c_0L`$. At $`\rho=\exp(-1/\delta)`$ the folded discriminant estimate gives

```math
 \ln\|P\|_2\le rH_0+\tfrac12+
   C\sqrt{\delta\ln(2\delta)[\ln(2\delta)+rH_0]} .
```

The damped folded potential is at most $`\sqrt{L_1[\delta L_1+2(\delta-1)rH_0+(\delta-1)/2]}`$ with $`L_1=-\ln(1-\rho)`$. Passing to the circle costs a factor at most $`\rho^{-\delta/2}`$, and undoing the folding multiplies the boundary modulus by $`\exp(rH_0)`$. Combine this with (5), decreasing $`c_0`$ to absorb $`1/2+CG`$ into $`c_1L^2/G`$. This gives

```math
 \delta\ln(2\delta)[\ln(2\delta)+G]\gg L^4/G^2 .                       \tag{6}
```

For bounded $`G`$ this implies $`\delta\gg L^4/\ln^2(2L)`$, with constants depending on its bound. Dobrowolski applied to the relative norm $`\eta`$ above gives $`\ln(2\delta)\gg H_0^{-1/3}`$ as $`H_0\to0`$ since $`\ln M(\eta)\le H_0`$. In the regime below with $`rH_0\le CG`$ and $`G=o(L)`$, this degree growth already dominates (6). The additional restrictions concern the location of the logarithmic determinant and the relation lengths in (5). [Folded discriminant estimate](how-many-channels-carry-the-finite-scattering-determinant.md#a-single-channel-cannot-carry-the-whole-lower-bound).

Take the largest dyadic $`r\le u/2`$, so $`u/4\lt r\le u/2`$. If $`\|P\|_2\le r^B`$ for a fixed $`B>0`$, then $`\min(t_i,L/2)\ge t_i/\max(1,2B)`$. Consequently

```math
 X\ge\left[\tfrac12+\frac1{4\max(1,2B)}\right]\ln u-O(1),\qquad
 d\le\left[\tfrac12+\frac1{4\max(1,2B)}-o(1)\right]^{-1}
       \frac{E}{\ln(1/h)}.                                              \tag{7}
```

Here $`h\to0`$, $`\ln u\ge\ln(1/h)+\ln\ln(1/h)-O(1)`$ and $`E^*/E=1+O(\epsilon/\ln(2+1/h))`$. The balanced-basis estimate alone gives leading coefficient two in this degree bound. The first $`d`$ consecutive sites and their successive length-$`d`$ translations are bases, so Hölder on $`\lfloor N/d\rfloor`$ complete blocks gives $`E^*\ge d\,b(\lfloor N/d\rfloor)`$. Thus (7) adds a fixed fraction to the coefficient in the logarithmic denominator under the specified bound on $`\|P\|_2`$.

Conversely, suppose $`d\sim2E/\ln(1/h)`$ along a sequence of marked factors with $`h\to0`$. Then $`u\sim\ln(1/h)/(2h)`$, $`d_D/d=O(1)`$ and $`X=(1/2+o(1))\ln u`$. For every dyadic $`r`$ in $`[u\exp(-\sqrt{\ln u}),u/2]`$ we have $`G=o(L)`$ uniformly. Equations (4)–(5) force half of the determinant's logarithm onto $`o(\delta)`$ initial shifts, each with $`t_i/\ln r\to\infty`$ uniformly in this window. For each fixed $`B>0`$ the fraction of mass on $`t_i\le B\ln r`$ tends to zero, since their sum is at most $`\max(1,2B)C\delta G`$. Thus the powered polynomial's coefficient norm grows faster than every fixed power of $`r`$ throughout this window. Bounded additive slack $`G`$ is a stronger assumption than this leading saturation. A joint estimate for several powered polynomials now rules out the hypothesized degree asymptotic for every nontorsion irreducible factor. It gives $`d\le(4\ln 2+o(1))E/[\ln(1/h)\ln\ln(1/h)]`$ and leaves the uniform positive collision-entropy rate open. [Merging congruent power relations on one original binary word](merging-congruent-power-relations-on-one-original-binary-word.md).
