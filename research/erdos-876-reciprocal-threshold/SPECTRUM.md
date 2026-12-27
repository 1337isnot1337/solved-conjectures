# From distant intervals to finite patterns

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

We prove the upper bound and computability in [the interval formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md). Fix a finite set $`B`$ of nonnegative integers containing zero, $`S=\max B`$ and an integer $`C\ge2`$. We consider sets $`Y\subset[M,CM)`$ excluding sums of distinct smaller members plus $`b\in B`$. The variable $`M`$ tends to infinity. A pattern is the family of intervals with residues defined in that formula.

There are two types of constraints. To handle a sum of two or more terms we retain the largest Fourier coefficients. To keep track of individual differences we also record the binary sequence seen from a random site. This distinction occurs in [Henriksson’s transfer argument, Sections 6–11](https://zenodo.org/records/24988407/files/Erdos-876value-effective-supremum.pdf#page=5). Related results include [Candela and Sisask on extremal densities](https://arxiv.org/abs/1109.2934) and [Candela, Szegedy and Vena on removal in compact groups](https://arxiv.org/abs/1408.6753). We give the limit and approximation arguments for this weighted problem, with all the prescribed shifts, below.

## 1. Limit data

Put $`D=2C^2+2`$ and $`\mathbb T=\mathbb R/\mathbb Z`$. We use the coordinates of $`X=\mathbb T^{\{0,1,\ldots\}}`$, with $`e_i`$ the coordinate characters taking values in $`\mathbb T`$. The characters $`v`$ we use are finite integer combinations of the $`e_i`$. Write $`E(t)=\exp(2\pi i t)`$.

Take a point $`g\in X`$ and a probability law $`\lambda`$ for $`(z,\omega)\in X\times\{0,1\}^{\mathbb Z}`$. Denote the marginal of $`z`$ by $`\mu`$. Impose the following conditions.

1. For every $`v`$, the coefficient $`\int E(-v(z))\,d\mu(z)`$ belongs to $`\{0,1\}`$. Call $`v`$ trivial if this coefficient is 1. Write $`v\equiv w`$ when $`v-w`$ is trivial. The coordinate $`e_0`$ is uniform under $`\mu`$. Every trivial $`v`$ satisfies $`v(g)=0`$, and $`e_0(g)=0`$.
2. If $`m v\equiv l e_0`$ for integers $`m\ge1`$ and $`l`$, and $`v(g)=0`$, then $`m`$ divides $`l`$ and $`v\equiv(l/m)e_0`$.
3. The law is invariant under $`(z,\omega)\mapsto(z+g,(\omega_{i+1})_i)`$. Almost surely $`\omega_0=1`$ implies $`e_0(z)\in[1/D,C/D]`$ and $`\omega_b=0`$ for every positive $`b\in B`$.
4. Put $`u(v)=\int \omega_0 E(-v(z))\,d\lambda(z,\omega)`$. The characters $`e_j`$ for $`j\ge1`$ are pairwise inequivalent. For every $`r\ge1`$, if $`v`$ is inequivalent to each of $`e_1,\dots,e_r`$, then $`|u(v)|\le 1/\sqrt{r+1}`$. For all $`2\le h\le C`$, $`b\in B`$, $`r\ge1`$ require
```math
 \left|\sum_{j=1}^r u(e_j)\overline{u(e_j)}^{\,h} E\bigl(b e_j(g)\bigr)\right|\le 1/\sqrt{r+1}.
 \tag{1}
```

The law $`\mu`$ is Haar measure on the closed subgroup $`K`$ of $`X`$ cut out by the trivial characters. In fact coefficient 1 forces the character to vanish almost surely. The law is supported on $`K`$ by countability. Translation by any point of $`K`$ preserves every Fourier coefficient of $`\mu`$ and hence the law by uniform density of trigonometric polynomials. In particular it has full support in $`K`$, and $`g\in K`$.

Let $`W`$ be the continuous periodic function equal to $`1/t`$ on $`[1/D,C/D]`$ and linearly interpolated on the complementary arc. Our objective is
```math
 J=\int W(e_0(z))\,\omega_0\,d\lambda.
 \tag{2}
```

## 2. Why these conditions give an upper bound

Take sets along a sequence realizing the limsup of the window maxima. Use the cyclic group of order $`DM`$. Send a site $`n`$ to the point $`z(n)`$ with first coordinate $`n/(DM)`$ and subsequent coordinates $`a_j n/(DM)`$. Order the $`DM`$ frequencies $`a_j`$ by decreasing absolute normalized Fourier coefficient of $`1_Y`$, including the zero frequency in the ordering. Pad unused coordinates by zeros. Set $`g_M=z(1)`$ and take the law of
```math
 \left(z(n), (1_Y(n+i))_{i\in\mathbb Z}\right)
```
at a uniform site. Its objective is $`w(Y)`$ by the normalization $`1/(DM)`$.

Pass to a convergent subsequence of the points and laws by compactness. Every fixed character has marginal coefficient either zero or one before taking limits, so along this subsequence its triviality eventually agrees with the limit. This proves condition 1 and the distinctness assertion in condition 4. The word constraints in condition 3 hold for large $`M`$ since $`B`$ is bounded and the occupied sites avoid the boundary of the cyclic group. Invariance and the support conditions pass to the limit.

For condition 2 write $`v(g_M)=a/(DM)`$ using the least absolute representative. The hypotheses imply $`a=o(M)`$ and $`ma\equiv l\bmod DM`$ eventually. Thus $`ma=l`$ eventually. This gives exactly the second condition, since $`z(n)=ng_M`$.

Parseval bounds the sum of the squared absolute coefficients by one, giving the pointwise bound in condition 4. The full sum in (1), with all $`DM`$ frequencies, counts solutions of
```math
 n_1+\cdots+n_h+b=n_0,\qquad n_0,n_1,\dots,n_h\in Y
```
divided by $`(DM)^h`$, by Fourier inversion. There is no wrap for large $`M`$. Hence every solution repeats an input and their number is $`O_C(M^{h-1})`$. The omitted terms after the first $`r`$ have total absolute value at most $`1/\sqrt{r+1}`$ by Parseval and $`h\ge2`$. This proves (1) in the limit. Thus the limsup is at most the largest possible $`J`$.

## 3. Removing exceptional points

Now take any data satisfying Section 1. The measure obtained by weighting $`\lambda`$ by $`\omega_0`$ and projecting to $`K`$ is $`f\,d\mu`$ for a measurable $`0\le f\le1`$. Its coefficients are $`u(v)`$. The restricted characters, counted once per equivalence class, give an orthonormal basis by uniform density and translation invariance. Those outside the list $`e_j`$, $`j\ge1`$, have zero coefficient by condition 4.

For $`2\le h\le C`$ and $`b\in B`$, (1) therefore gives
```math
 \int_{K^h} f(z_1)\cdots f(z_h)
 f(z_1+\cdots+z_h+b g)\,d\mu^h=0 .
 \tag{3}
```
Indeed the Fourier sum converges absolutely by Parseval, and gives the integral by pairing the $`h`$-fold convolution with a translate of $`f`$. The law of the sum of independent Haar points is Haar, so choices of representatives on null sets do not affect it.

There is a subset of $`\{f>0\}`$ missing only a null set on which **no** tuple $`z_1,\dots,z_h,z_1+\cdots+z_h+bg`$ lies, even with repetitions. To see this put $`A=\{f>0\}`$ and let $`\nu_j`$ be normalized restrictions of Haar measure to neighborhoods shrinking to zero. For each $`1\le i\le C`$, the probability that $`z`$ plus $`i`$ independent $`\nu_j`$-increments is in $`A`$ tends to $`1_A(z)`$ in $`L^1(d\mu)`$ by continuity of translations in $`L^1`$. Pass to a subsequence giving pointwise convergence almost everywhere for all these $`i`$. Retain only convergence points of $`A`$. Given a tuple there, perturb the inputs independently with law $`\nu_j`$ and the output by the sum of those perturbations. With probability tending to one the entire tuple stays in $`A`$. The perturbed inputs have a joint density with respect to $`\mu^h`$, contradicting (3).

For any $`\epsilon>0`$ take a compact subset $`A_0`$ of the retained set with $`e_0`$ strictly between $`1/D`$ and $`C/D`$ and
```math
 \int_{A_0} W(e_0(z)) f(z)\,d\mu(z)> J-\epsilon.
```
This is possible by regularity and the uniform marginal for $`e_0`$. We may assume $`J>0`$.

## 4. A finite projection and the step of size one

We give details of two features of the projection. It must retain all the exclusions with at least two inputs, and its finite component in the directions transverse to time must be traversed by the unit step.

Some projection onto the first $`d+1`$ coordinates preserves the exclusions on $`A_0`$ for all $`h,b`$ in (3). Otherwise, for one fixed $`h,b`$ there are tuples in $`A_0^{h+1}`$ satisfying the relation on arbitrarily many initial coordinates. A convergent subsequence gives an excluded tuple. Write $`K'`$ for the projected subgroup, $`g'`$ for the projected step and $`\pi:K'\to\mathbb T`$ for coordinate zero. Choose an open set $`U`$ around the projected compact set with closure in $`1/D\lt\pi\lt C/D`$ such that
```math
 z_1,\dots,z_h\in\overline U\ \Longrightarrow\
 z_1+\cdots+z_h+b g'\notin\overline U
 \quad(2\le h\le C,\ b\in B).
 \tag{4}
```
This follows from compactness. Equation (4) still holds with any step in $`\ker\pi`$ sufficiently close to $`g'`$. Choose $`U`$ as a finite union of coordinate boxes intersected with $`K'`$, with boundary of Haar measure zero. For this choose faces at values of measure zero under the corresponding marginals.

Put $`G=\ker\pi`$. As a closed subgroup of a finite-dimensional torus it is a torus times a finite abelian group. We recall the elementary description. Such a subgroup is the common kernel of the integer characters vanishing on it, by Fourier uniqueness applied to translates of its Haar measure. A basis change using the Smith normal form of the integer relations then gives a product of circles and finite cyclic groups, and every character on this product extends to an integer character of the ambient torus. Also $`\pi`$ is onto by the uniform time coordinate. Applying the same description to $`K'`$ gives a continuous homomorphism $`\sigma:\mathbb R\to K'`$ with $`\pi\sigma(t)=t\bmod1`$, by taking a real line in the torus part on which $`\pi`$ has nonzero slope and scaling that line.

The image of $`g'`$ generates the finite component group of $`G`$. Otherwise there is a nontrivial finite-order character of $`G`$ vanishing on $`g'`$. Extend it to an integer character $`v`$ on the finite-dimensional torus. Some $`m v`$ vanishes on $`G`$, hence on $`K'`$ it factors through $`\pi`$ as $`l\pi`$ for an integer $`l`$. Condition 2 of Section 1 implies that $`v`$ itself factors through $`\pi`$ on $`K'`$, a contradiction.

Thus identify $`G`$ with $`\mathbb Z/q\mathbb Z\times\mathbb T^a`$ so that $`g'=(1,\theta)`$. Choose a prime $`L>S`$ coprime to $`q`$. There are steps $`v\in G`$ tending to $`g'`$ with finite periods $`p`$ coprime to $`L`$ such that the uniform measures on their orbits tend to Haar measure on $`G`$. For $`a=0`$ take $`v=g'`$. Otherwise take $`v=(1,u/Q)`$ for primes $`Q\to\infty`$ coprime to $`Lq`$, with $`u/Q\to\theta`$. We can ensure $`m\cdot u\not\equiv0\bmod Q`$ eventually for each nonzero $`m\in\mathbb Z^a`$. For any fixed finite list of such $`m`$, the forbidden hyperplanes each have $`Q^{a-1}`$ points for large $`Q`$, while every fixed neighborhood of $`\theta`$ has order $`Q^a`$ grid points. Use successively larger finite lists and smaller neighborhoods. By coprimality the average of every nontrivial character on the orbit is eventually zero. This proves the convergence.

## 5. Selecting the residues

For a step $`v`$ as above and $`y\in K'`$ let $`I_v(y)`$ be a largest subset of
```math
 \{0\le j\lt L-S:y+jv\in U\}
```
having no positive difference in $`B`$. Break ties by a fixed ordering of subsets. For $`v=g'`$, project $`(z,\omega)`$ to $`(y,\omega)`$ using the projection of Section 4. By condition 3 the indices $`0\le j\lt L-S`$ with $`\omega_j=1`$ and $`y+jg'\in U`$ are an allowed choice almost surely. Indeed shift invariance gives all the required pair constraints at once. As $`W(\pi(y))`$ is unchanged by $`g'`$, this shows
```math
 \int_{K'}W(\pi(y))\,|I_{g'}(y)|\,dy
 \ge (L-S)(J-\epsilon),
 \tag{5}
```
where $`dy`$ is probability Haar measure. Each position contributes the same expectation, at least the integral on $`A_0`$.

Choose a sufficiently close step $`v`$ of period $`p`$ for which (4) holds. We will make a pattern of modulus $`pL`$. For a residue $`r`$ modulo $`pL`$ let $`j`$ be its representative modulo $`L`$ between 0 and $`L-1`$. At real time $`1\lt x\lt C`$ use residue $`r`$ if
```math
 j\in I_v\bigl(\sigma(x/D)+(r-j)v\bigr).
 \tag{6}
```
Every selected point corresponds to $`\sigma(x/D)+rv\in U`$. Hence no relation with two or more summands is possible by (4), since $`\sigma`$ is additive. If $`b\in B`$ is positive and both $`r,r+b`$ were used at the same time, then $`j\lt L-S`$ gives $`j+b\lt L`$. Both membership tests would use the same argument in (6), contrary to the difference restriction.

For each residue this selection consists of finitely many intervals with possibly some individual endpoints. Indeed the coordinates of $`\sigma`$ in the ambient torus are linear modulo one, and only finitely many box tests on a bounded interval are made. Constant coordinates give constant tests. Discard individual endpoints and shrink to open intervals with rational endpoints, losing arbitrarily little in the integral.

To compute the mean weight before shrinking, note that a uniform residue $`r`$ gives independent uniform residues modulo $`p`$ and $`L`$. Thus the weight is
```math
 \frac1L\int_1^C\frac1p\sum_{i=0}^{p-1}
 \left|I_v\big(\sigma(x/D)+iv\big)\right|\,\frac{dx}{x}.
 \tag{7}
```
For each fixed $`j`$ the residue $`r-j`$ is uniform modulo $`p`$, which justifies summing the membership indicators in (6). With $`L`$ fixed let $`v\to g'`$ along the choices of Section 4. A uniform point of $`K'`$ can be written as $`\sigma(t)+u`$ with $`t`$ uniform on $`[0,1)`$ and $`u`$ independently Haar on $`G`$. This follows by translation invariance. The orbit averages with $`iv`$ in place of $`u`$ converge weakly to this law, also jointly with the deterministic step $`v\to g'`$. The finitely many membership tests are continuous off translates of the null boundary of $`U`$ in the limiting law. On the time support of the tests the weight is $`W(t)=1/t`$, with $`t=x/D`$. Thus (7) tends to the left side of (5) divided by $`L`$. Taking $`L`$ arbitrarily large and $`\epsilon`$ arbitrarily small gives patterns of value arbitrarily close to $`J`$ from below or better.

Combining this with Section 2 and the lower bound by integer sampling in [the interval formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md), we have proved that the limsup and liminf agree, the largest possible $`J`$ is attained and equals their common value, and the rational patterns have this value as their supremum. Attainment here refers to a probability law, not to the original problem on integers.

## 6. Certified approximation

The interval patterns give increasing lower bounds by enumeration. We finish by explaining why the limit data also give a terminating search for upper bounds. We include the details because a compact representation alone would not suffice for effective approximation.

The ambient space of points $`g`$ and probability laws $`\lambda`$ is compact for the product and weak topologies. The requirements of Section 1 are countably many closed conditions. For uniformity use the vanishing of the nonzero integer Fourier coefficients of $`e_0`$. For invariance test against every product of a trigonometric character with a finite binary cylinder indicator. These tests determine the law by uniform density. For the time support use a zero integral of $`\omega_0`$ times the distance to the closed arc. For each forbidden difference use $`\int\omega_0\omega_b=0`$.

Triviality and nontriviality are separate closed alternatives, since the marginal coefficient must be 1 or 0. Whenever an implication uses one of these alternatives, include that two-value condition for every coefficient involved. Condition 2 is closed as well. When $`mv\equiv le_0`$, the value $`v(g)`$ is killed by $`m`$. Thus the exception $`v(g)\ne0`$ may be written as distance to zero at least $`1/m`$. This uses condition 1, and the resulting closed formulation is equivalent in the full list. For pairwise inequivalence simply require coefficient zero for the difference.

To certify that a rational $`a`$ is strictly above the maximum, append $`J\ge a`$ and search for an infeasible finite sublist. All tests in a finite list involve finitely many coordinates of $`g,z,\omega`$ and finitely many integrals of explicit continuous functions of these coordinates. Each condition is a finite union or intersection of equalities and weak inequalities. There is a nonnegative continuous violation function for the list. Use absolute differences for equalities, positive parts for inequalities, minima for alternatives and maxima for simultaneous requirements. Complex quantities can be treated by real and imaginary parts. Its zeros are precisely the feasible points.

For clarity, the following is one finite search at each precision.

* Keep the required binary coordinates exactly. Round all circle coordinates to a mesh of spacing $`1/n`$, identifying the ends. This includes rounding the points supporting the probability law, by sending each point to its cell representative.
* If the grid for the law has $`T`$ points, enumerate probability vectors on it with masses in multiples of $`1/(nT)`$. Rounding down and distributing the missing units approximates any probability vector with total absolute error at most $`2/n`$.
* Bound the change in each integral by a Lipschitz constant times $`1/n`$ in the maximum metric on the circle coordinates plus $`2/n`$ times a supremum bound. Computable bounds follow directly from the integer frequencies, the slopes of $`W`$, the distance function and the finite cylinder tests. Carry these errors through the finite expression by addition, multiplication on bounded intervals, maxima and minima. Absolute value and positive part are 1-Lipschitz. Evaluate the grid values to absolute error at most $`1/n`$, for example by the power series for sine and cosine with remainder bounds.

If the smallest computed violation exceeds the combined error, the list is infeasible. Every point on the finite grid extends to an ambient point and law by filling unused coordinates arbitrarily. Thus for an infeasible list the minimum violation is strictly positive by compactness, and the test eventually succeeds. If $`J\ge a`$ is impossible, some finite sublist already suffices by compactness. Dovetail over lists, precisions and rational $`a`$. This semidecides every strict upper bound and cannot certify a false one. Together with the rational lower approximations to the logarithmic integrals of the interval patterns it yields any required accuracy. The search may be very large.
