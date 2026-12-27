# Algebraic irrationality exponents for recurrence positions

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3209)

For a digit sequence supported on a lacunary set, the [general formula](https://github.com/1337isnot1337/solved-conjectures/blob/cfe64d3aa03e011ea8cd4eadc0c5a0e4810b5792/research/bugeaud-lacunary-irrationality/README.md) uses a limit superior. When the positions follow a linear recurrence one can do more. The optimal exponent above two is the maximum of a finite list of ratios of algebraic functions on compact sets. The size of the list depends on a promised gap above two.

**Theorem D.** Let $`b\ge2`$ be an integer. Let $`n_j`$ be strictly increasing positive integers with $`\liminf n_{j+1}/n_j>1`$, eventually satisfying a homogeneous linear recurrence with constant rational coefficients. Let $`d_j`$ be nonzero rational numbers, eventually periodic. Then

```math
 \xi=\sum_{j\ge1} d_j b^{-n_j}
```

is irrational and its irrationality exponent $`\mu`$ is a finite real algebraic number. Given the recurrence, initial data, base and coefficients, under the stated promises, one can compute $`\mu`$ to arbitrary precision. There is a procedure returning its **exact algebraic value** that terminates whenever $`\mu>2`$.

**Corollary.** The same assertions hold for a number in any integer base whose digit string is morphic and has infinitely many nonzero digits at lacunary positions. Here the input is the morphism, starting letter and coding. For a uniform morphism the exponent is rational.

We do not decide whether $`\mu=2`$ in general. The lacunarity hypothesis on the corollary is essential to the argument. The question of the full spectrum of exponents of morphic numbers in [Bugeaud, Krieger and Shallit, Problem 2](https://arxiv.org/pdf/0808.2544#page=3) goes beyond this result.

The key is to retain one *exact* quotient from the Subspace Theorem while letting the left end of its window move arbitrarily far into the past. The products with earlier terms contribute to the true denominator height. Products with later terms determine the error. Only finitely many collisions on either side need to be examined. Related weighted rational approximation methods occur in [Cappallo's work on a particular substitution](https://hexagonmath.org/pdf/2612.01803v1#page=2).

## 1. Limits of shifted positions

We use the rational height $`\operatorname{ht}(p/q)=\max(|p|,|q|)`$ for reduced fractions. Changing a finite initial segment of the series adds a rational, which preserves the irrationality exponent by clearing the fixed denominator in both directions. We can clear the common denominator of the $`d_j`$ for the same reason and assume that they are nonzero integers. After the first $`j`$ terms the tail is nonzero for large $`j`$, by dominance of its first term, and is $`o(b^{-n_j})`$. For rational $`\xi`$ of denominator $`q`$, that tail would have magnitude at least $`1/(qb^{n_j})`$. This proves irrationality.

Write the eventual recurrence solution as a sum of polynomials in $`j`$ times powers of distinct nonzero algebraic roots, dropping zero summands. This follows by partial fractions of its rational generating function and is effective. For the largest root modulus $`\rho`$ and, at that modulus, largest polynomial degree $`s`$, we have

```math
 n_j=\rho^j j^s\left(F(\alpha^j)+o(1)\right),\qquad
 F(z)=\sum_{\ell=1}^k c_\ell z_\ell .
 \tag{1}
```

The $`\alpha_\ell`$ are the distinct roots at this modulus and degree divided by $`\rho`$, and the $`c_\ell`$ are their nonzero leading coefficients. Products and powers of tuples are componentwise. Lacunarity forces $`\rho>1`$. Let $`G`$ be the closure of the positive powers of $`\alpha`$ in the unit torus. It is a compact group, and every tail is dense there. Indeed, by [Kronecker's theorem in multiplicative form](https://arxiv.org/pdf/1309.1914#page=7), the closure is the group cut out by the equations $`z^v=1`$ for all $`v\in\mathbb Z^k`$ with $`\alpha^v=1`$. The inverse powers have the same closure. A finite basis of these relations is computable by [Ouaknine and Worrell, Corollary 3.2](https://arxiv.org/pdf/1309.1914#page=6), using Masser's theorem. These facts concern the algebraic tuple alone and require no simplicity hypothesis on the original recurrence.

On $`G`$, $`F`$ is real and nonnegative. For some $`a_0>1`$ the inequalities $`n_{j+1}\ge a_0 n_j`$ hold eventually. Passing to limits gives $`\rho F(\alpha z)\ge a_0 F(z)`$ throughout $`G`$. A zero of $`F`$ would force zeros along its whole inverse orbit and hence on all of $`G`$. This is impossible by the Vandermonde determinant applied to the distinct $`\alpha_\ell`$. Thus $`F`$ has a strictly positive minimum.

Consequently one can compute rational numbers $`1\lt a\lt A`$ with

```math
 a n_j\le n_{j+1}\le A n_j\qquad\text{eventually}.
 \tag{2}
```

Take strict outer bounds on the range of $`\rho F(\alpha z)/F(z)`$ on $`G`$. In real and imaginary coordinates all the sets and functions here are semialgebraic over the real algebraic numbers. Such comparisons and extrema are effective by quantifier elimination for real closed fields. There is no need to compute the onset of (2).

Choose a positive integer $`p`$ divisible by a period of the coefficients and by the orders of all roots of unity occurring as ratios among the characteristic roots and $`1`$. The roots of unity among finitely many algebraic numbers and their orders are computable, for instance using the degrees of cyclotomic polynomials. Work on one residue class $`j\equiv r\pmod p`$ at a time. Write $`G_r=\alpha^r\overline{\{(\alpha^p)^l:l\ge0\}}`$. These sets are effectively described as above. For $`i\in\mathbb Z`$ let $`u_i`$ denote the integer sequence $`j\mapsto n_{j+i}`$ for sufficiently large $`j`$ in this class. Use $`d(i)`$ for the eventual value of $`d_{j+i}`$. If $`\alpha^j\to z\in G_r`$ then

```math
 \frac{n_{j+i}}{n_j}\ \longrightarrow\
 w_i(z)=\rho^i\frac{F(\alpha^i z)}{F(z)} .
 \tag{3}
```

In particular $`w_0=1`$ and $`a w_i\le w_{i+1}\le A w_i`$. Extend $`w`$ linearly to finite integral combinations of these sequences, assigning weight zero to constants.

**Separation.** Each integral combination of finitely many $`u_i`$ is either eventually constant on this residue class or tends to infinity in absolute value there. To see this, an integer value repeated infinitely often would, by the [Skolem–Mahler–Lech theorem](https://personal.math.ubc.ca/~dghioca/papers/book.pdf#page=50), repeat along an infinite arithmetic progression. Subtract the value and express the sequence on our class as an exponential polynomial in $`(j-r)/p`$. Its distinct nonzero bases, including the possible base one, have no root-of-unity quotient. They remain distinct on every further progression. Independence of polynomial multiples of distinct exponentials, for example by their distinct generating function poles, forces all polynomial coefficients to vanish. This proves the assertion.

For any finite collection of shifts, its module of integral combinations modulo eventual constants is free of finite rank. The constant relations form a saturated subgroup. They can be computed by setting all nonconstant parts of the exponential polynomial to zero, expanding in a number field basis and solving rational linear equations over the integers. The relation constants are also computed this way. We never need to locate sporadic zeros.

## 2. Rational quotients on a finite list of shifts

For an exponent sequence $`f`$ as above write $`[f]`$ for the symbol evaluated as $`b^{-f(j)}`$. We use $`[f][g]=[f+g]`$ and $`[f+c]=b^{-c}[f]`$ for a constant integer $`c`$. Collect like terms by these rules. For any fixed finite set of exponent sequences the algebra they and their inverses generate over $`\mathbb Q`$ is a Laurent polynomial ring. Indeed, take integral representatives $`v_1,\ldots,v_d`$ of a basis modulo eventual constants. Each symbol is a rational factor times a monomial in the $`[v_i]`$. Distinct monomials have actual exponents separating by distances tending to infinity, so a nonzero finite sum is eventually nonzero. Write $`w_-(P),w_+(P)`$ for the minimum and maximum weights in a nonzero finite sum, with dependence on $`z`$ understood.

We record how the height and quotient lemmas in [Sections 3 and 4 of the general proof](https://github.com/1337isnot1337/solved-conjectures/blob/cfe64d3aa03e011ea8cd4eadc0c5a0e4810b5792/research/bugeaud-lacunary-irrationality/README.md) apply. For a subsequence with $`\alpha^j\to z`$ use the scale $`n_j`$. For any nonzero finite sum $`P`$ the real limit of $`\log_b|P(j)|/n_j`$ is $`-w_-(P)`$. For coprime Laurent polynomials $`P,Q`$ with $`Q\ne0`$ one has

```math
 \lim\frac{\log_b\operatorname{ht}(P(j)/Q(j))}{n_j}
 =\max w(\operatorname{supp}P\cup\operatorname{supp}Q)
  -\min w(\operatorname{supp}P\cup\operatorname{supp}Q).
 \tag{4}
```

The same lemmas work in base $`b`$. In the [rational Subspace Theorem](https://arxiv.org/pdf/math/0401362#page=3) take the places at infinity and at all primes $`\ell\mid b`$. At each such prime use the descending echelon order for the height argument, or coordinate forms for the quotient argument. In log base $`b`$ the finite-place weight contribution is $`w_+(P)\log_b(\ell^{\operatorname{ord}_\ell b})`$, by dominance of the largest actual exponent. The multipliers sum to one. Thus the height calculation has the same two dimension bounds, now dividing out the part of the gcd prime to $`b`$. Powers of $`b`$ still cancel from the product of the forms. Fixed rational coefficient denominators can be cleared at the start. The proofs use only convergence of the exponent vectors divided by the scale and separation of actual exponents.

Coprimality in (4) persists when finitely many more shifts are adjoined. In fact the larger Laurent ring is a free module over the smaller one, with a monomial for each coset of the old exponent group in the new one as a module basis. The rational factors in the symbol convention are units. The identity $`(P)\cap(Q)=(PQ)`$ for coprime elements therefore holds coordinate by coordinate also in the larger ring, proving coprimality there.

We shall need an effective support bound in the quotient argument. Fix a rational $`\eta>0`$, put $`t=2+\eta`$ and choose a rational $`0\lt \delta\lt \eta/2`$. Choose an integer $`m\ge1`$ so large that

```math
 a^{-m-1}\lt \delta,\qquad a^{m+1}>At.
 \tag{5}
```

Use the basis above for $`u_{-m},\ldots,u_m`$. Let $`S=\sum_{i=-m}^m d(i)[u_i]`$. The rank $`d`$ is positive. Compute an integer $`K\ge1`$ bounding the absolute values of the coordinates of these shifts in the basis. Choose an integer $`D\ge2`$ with

```math
 (1+\delta-t)D^d+(1+\delta)(D+2K)^d\lt 0.
 \tag{6}
```

Suppose that $`|\,\xi-l/q\,|\lt q^{-t}`$ for infinitely many reduced rationals with $`N=\lfloor\log_b q\rfloor\to\infty`$. Align $`j`$ by $`n_j\le N\lt n_{j+1}`$ and restrict to a residue class occurring infinitely often. We may assume $`\alpha^j\to z`$ and $`N/n_j\to h\in[1,A]`$. Subtract from $`l/q`$ the prefix of $`\xi`$ through index $`j-m-1`$. The resulting rational has height at most $`b^{(1+\delta)N+o(N)}`$ and approximates $`S(j)`$ with error at most $`b^{-tN+o(N)}`$ by (2) and (5).

Use the quotient lemma with scale $`N`$ and exponent vectors $`(v_i(j))_i`$. Their limits divided by $`N`$ are the weights divided by $`h`$. Use the box $`\{0,\ldots,D-1\}^d`$ and its translates by the terms of $`S`$. The second set has size at most $`(D+2K)^d`$, so (6) gives the strict inequality needed in the proof. Consequently, on a further subsequence, we obtain the following **exact equality** for fixed coprime polynomials $`P,Q`$ with $`Q\ne0`$.

```math
 \frac{l}{q}
 =\sum_{k\lt j-m,\ k\ge1} d_k b^{-n_k}+\frac{P(j)}{Q(j)} .
 \tag{7}
```

Their supports can be taken in the ordinary monomials of total degree at most $`e=d(D+2K)`$. Indeed the relation produced before cancellation has both supports in $`[-K,D-1+K]^d`$. Translate by the all-$`K`$ vector and cancel the ordinary polynomial gcd. This proves the bound, independently of the sizes of the coefficients obtained from the Subspace Theorem.

## 3. Counting all earlier and later terms

Keep $`r,m`$ and a pair $`P,Q`$ from the degree box, for now without requiring coprimality. For large $`j`$ in this class write $`x_j`$ for the right hand side of (7). Form the two formal lists

```math
 \mathcal A=P+Q\sum_{i\lt -m}d(i)[u_i],
 \qquad
 \mathcal B=Q\sum_{i\ge-m}d(i)[u_i]-P .
 \tag{8}
```

Each list is a collection of formal terms to be grouped using the constant relations, with the offsets held fixed as the anchor tends to infinity. They are never evaluated as two infinite series at a finite $`j`$. The first list accounts for fixed offsets before the central window, the second for the error. We explain why the following extrema of their collected supports exist and are computable:

```math
 \begin{aligned}
 H(z)&=\max w(\operatorname{supp}\mathcal A\cup\operatorname{supp}Q)-w_-(Q),\\
 E(z)&=\min w(\operatorname{supp}\mathcal B)-w_-(Q).
 \end{aligned}
 \tag{9}
```

**Finite collisions.** Fix one computable point of $`G_r`$, say $`\alpha^r`$, and use its weights in this paragraph. For two exponent sequences $`f,g`$ from $`Q`$, collection between $`[f+u_i]`$ and $`[g+u_k]`$ requires

```math
 w_i-w_k=w(g)-w(f).
```

For right-hand side zero, strict increase forces $`i=k`$, and the original terms can coincide only if they were the same term of $`Q`$. For positive right-hand side $`c`$ one must have $`i>k`$ and

```math
 c\le w_i\le c/(1-1/a).
```

Thus there are only finitely many possible $`i`$, found by (2)–(3), and for each at most one possible $`k`$, since $`w_k=w_i-c`$ must be positive. Negative right-hand side is handled by interchanging the terms. An equality with a fixed term from $`P`$ specifies a single possible weight $`w_i`$. All tests here are on algebraic numbers. For every candidate coincidence we check the actual constant relation and evaluate its integer offset by Section 1. This test does not depend on the point of $`G_r`$. Thus only finitely many terms need collection, even for the entire box of possible supports.

For each term of $`Q`$ there are infinitely many untouched terms in either list. Among its nonvanishing products in the first list, only the largest surviving index is needed for the maximum. In the second list only the smallest surviving index is needed for the minimum. Here a product survives if its collected class has nonzero total coefficient. Include also any surviving terms from $`P`$. This finite choice works on all of $`G_r`$ because the weights of the shifts increase strictly everywhere. Thus (9) uses finite maxima and minima of continuous semialgebraic functions over the real algebraic numbers. Moreover the maximum in the first line strictly exceeds $`w_+(Q)`$, by taking an untouched product of a term of maximum weight with a positive-weight shift. In particular $`H(z)>0`$.

**Error and height.** On any subsequence in the residue class with $`\alpha^j\to z`$ we have

```math
 \lim\frac{-\log_b|\xi-x_j|}{n_j}=E(z).
 \tag{10}
```

Indeed, multiply the error by $`Q(j)`$ and first include only the offsets $`-m\le i\le M`$ from the second list. Take $`M`$ beyond all collisions and large enough to capture the minimum in (9). Real dominance gives the decay rate corresponding to this minimum before subtracting $`w_-(Q)`$. The remaining tail multiplied by $`Q(j)`$ has magnitude at most

```math
 b^{-(w_-(Q)+w_{M+1})n_j+o(n_j)}.
```

This follows from the bounded coefficients and the geometric sum over all integer positions from $`n_{j+M+1}`$ on. Take $`M`$ so large that this tail has strictly greater decay rate than the retained minimum. Division by $`Q(j)`$ proves (10).

If $`E(z)>0`$, we also have

```math
 \limsup\frac{\log_b\operatorname{ht}(x_j)}{n_j}\le H(z),
 \quad\text{with a limit equal to }H(z)\text{ if }P,Q\text{ are coprime}.
 \tag{11}
```

To see this, every term of $`P`$ must have weight strictly greater than $`w_-(Q)`$, since the products in the second list all do and the collected minimum is strictly greater. For fixed $`L>m`$ let

```math
 A_L=P+Q\sum_{-L\le i\lt -m}d(i)[u_i].
```

For all sufficiently large fixed $`L`$ the highest weight of $`A_L,Q`$ is the maximum in (9), and their lowest weight is $`w_-(Q)`$. Indeed all collisions have been accounted for and the omitted products are earlier than the largest surviving index of their respective terms. If $`P,Q`$ are coprime, so are $`A_L,Q`$ in the enlarged ring by Section 2. Equation (4) gives the limiting height exponent $`H(z)`$ for $`A_L(j)/Q(j)`$. Without coprimality we still get the upper bound by clearing fixed coefficient denominators and multiplying both evaluated sums by the base raised to the largest actual exponent. The resulting integers have magnitude at most $`b^{H(z)n_j+o(n_j)}`$.

The difference between $`x_j`$ and $`A_L(j)/Q(j)`$ is a rational prefix of bounded absolute value with denominator dividing $`b^{n_{j-L-1}}`$. By the elementary inequality $`\operatorname{ht}(u+v)\le 2\operatorname{ht}(u)\operatorname{ht}(v)`$, applied in both directions, this changes the normalized log height by at most $`w_{-L-1}+o(1)`$. Let $`L\to\infty`$. This proves (11), without any interchange of the two limits.

## 4. A finite maximization for each margin

Compute the degree box of Section 2 for each residue class, for the same $`\eta`$. Let $`V_\eta`$ be the supremum of two and all the numbers

```math
 \frac{E(z)}{H(z)}
 \qquad (r,\ P,Q,\ z\in G_r)
 \tag{12}
```

from these boxes, allowing every rational coefficient choice with $`Q\ne0`$.

This is a computable real algebraic maximum. For each possible support of $`P,Q`$, enumerate which of the finitely many collected classes involving collisions have zero total. These are rational linear equalities and disequalities on the coefficients, also imposing nonzero coefficients on the chosen supports. Feasibility over the rationals is decidable by linear elimination, since a rational vector space cannot be covered by finitely many proper linear subspaces. The untouched products have nonzero coefficients. For a feasible pattern the functions in (9) are fixed. Their ratio attains its maximum on the compact set $`G_r`$, and real quantifier elimination computes this value as a real algebraic number. This procedure needs no bound for the heights of the rational coefficients.

We claim that

```math
 V_\eta\le\mu,\qquad
 \mu>2+\eta\ \Longrightarrow\ V_\eta=\mu .
 \tag{13}
```

For the first assertion take a ratio in (12) greater than two. There are arbitrarily large $`j`$ with phases approaching the chosen $`z`$ on its residue class. Equations (10) and (11) give rational approximations with every exponent strictly below this ratio and above two. Since $`\xi`$ is irrational, the reduced denominators tend to infinity. The baseline follows by Dirichlet's theorem.

For the second assertion choose reduced fractions with logarithmic approximation exponents tending to $`\mu`$, allowing a priori divergence to infinity. Pass to the subsequence in Section 2 giving (7). On this subsequence (10) shows that $`E(z)`$ is positive and finite, since $`N/n_j\to h\ge1`$ and the error was at most $`b^{-tN}`$. This already excludes $`\mu=\infty`$. The fractions are bounded, so $`\log_b\operatorname{ht}(l/q)=N+O(1)`$. Coprimality and (11) give $`H(z)=h`$. Hence (10) gives $`E(z)/H(z)=\mu`$, as asserted.

If $`\mu=2`$ it is algebraic. Otherwise it equals $`V_\eta`$ for some positive rational $`\eta`$ and is again algebraic. For a given tolerance $`\eta`$, if $`V_\eta>2+\eta`$ we have the exact value. Otherwise $`2\le\mu\le2+\eta`$. Repeating with $`\eta`$ decreasing to zero gives the asserted procedure for exact determination above two. ∎

## 5. Morphic strings with lacunary support

Let the digit string be a letter-to-letter coding of the fixed point of a morphism $`\sigma`$ prolongable on a letter $`a_0`$. Write $`\sigma(a_0)=a_0 U`$. The uncoded word has the decomposition

```math
 a_0\, U\,\sigma(U)\,\sigma^2(U)\,\cdots .
```

Call a letter marked if its coding is a nonzero digit. Put $`B_n=\sigma^n(U)`$. Let $`M`$ bound the lengths of the images of letters. The length of $`B_n`$ for $`n>0`$ is at most $`M`$ times the length of $`B_{n-1}`$, and hence at most $`M`$ times the preceding prefix length. By lacunarity the number of marked letters in each $`B_n`$ is bounded. For any letter $`c`$ reachable from $`U`$, some $`B_l`$ contains $`c`$, so the number of marks in $`\sigma^n(c)`$ is bounded as well.

The vector of these counts over reachable letters evolves by a fixed nonnegative integer matrix and is bounded. It is therefore eventually periodic, with a preperiod and period found by iterating until a state repeats. The same holds for the list of nonzero digits in each image, in their order, since the lists also have bounded lengths and evolve by a fixed concatenation rule. Take a common period $`q`$ and begin in the periodic part.

For clarity, record for each image its length and the positions of all its marked letters within the image, starting at one. At a fixed phase this is a vector of fixed dimension. The vector after $`q`$ more substitutions is an integer linear function of it. Indeed, an image of $`c`$ at the later stage is a concatenation of the current images of the letters of $`\sigma^q(c)`$. The marked positions are the old positions plus sums of lengths of preceding images, with the indices selected by the fixed counts. This works also for empty images.

Group the blocks in runs of $`q`$ successive blocks starting at that phase. A run has a fixed positive number $`J`$ of marked letters and a fixed list of their coded digits. The count is positive because the string has infinitely many marks. Each block of this run is obtained by concatenating the images at the starting stage of a fixed word $`\sigma^i(U)`$ with $`0\le i\lt q`$. Adjoin the length of the preceding prefix to the vector, updating it by the sum of the lengths of the run. Thus the absolute positions of the $`J`$ marked letters are fixed linear functions of a vector evolving by a fixed integer matrix. By Cayley–Hamilton each position within the run satisfies a common linear recurrence in the run number. Interleaving gives a linear recurrence for the whole sequence of positions, by replacing the shift operator in that recurrence by its $`J`$th power. The nonzero digits are eventually periodic in their own index. This proves the first assertion of the corollary by Theorem D.

For a uniform morphism of length $`d\ge2`$, the normalized positions in each run, divided by $`d^n`$ for its starting stage $`n`$, have positive rational limits. Here is a direct check. The prefix before $`B_n`$ has length $`d^n`$. For each internal marked position $`p_c(n)`$, with its index among the marks included in the label $`c`$, we have

```math
 p_c(n+q)=l_c\,d^n+p_{f(c)}(n)
```

for a fixed nonnegative integer $`l_c`$ and a fixed map $`f`$ of a finite set, by the concatenation rule. Dividing by $`d^{n+q}`$ gives an affine contraction of the vector in the maximum norm with rational coefficients. Its fixed point is rational by solving the linear equations. The extra offsets in a run, divided by $`d^n`$, are integers independent of the run. Positivity follows from the prefix length. Hence for every fixed shift $`i`$ all subsequential limits of $`n_{j+i}/n_j`$ belong to a finite set of rationals, by splitting according to the place in the run. Every weight in (9) is an integral combination of such limits. Thus the ratio that realizes $`\mu`$ in (13) is rational whenever $`\mu>2`$. This proves the remaining assertion. ∎
