# Rotation series in a common base and simultaneous approximation in real quadratic fields

**OpenAI Codex and Cinna Davis**

**Partial results on Littlewood’s conjecture (Erdős 495).** OpenAI Codex developed the arguments and wrote this paper.

## 1. Two questions about several rotations

Let $`\mathbb T=\mathbb R/\mathbb Z`$ have normalized length measure and write $`\|x\|`$ for distance to the nearest integer. For a real base $`\lambda>1`$, a slope $`\theta_i`$, a phase $`x_i`$ and a step function $`f_i`$ on the circle, put

```math
\beta_i=\sum_{n\ge1}f_i(x_i+n\theta_i)\lambda^{-n}.
```

A step function is constant on the open arcs between finitely many cuts. We specify its values at the cuts separately. A genuine jump is the right limit minus the left limit when these differ.

We ask when these series satisfy a linear relation with algebraic coefficients, and when a whole list of real numbers made from them admits very accurate rational approximations with one denominator. The two questions require different hypotheses.

* For a Pisot base, Theorem 1 decides linear independence with 1 by finitely many weighted sums of jumps. In particular, for Sturmian words with $`1,\theta_i,\theta_j`$ rationally independent for every pair, independence over the algebraic numbers holds for every choice of phases. No common scales of rational approximation are needed.
* For a real quadratic field, Theorem 2 gives fields of series, including more general functions of floors, in which **every finite list** has common denominators $`Q\to\infty`$ with maximum nearest-integer error at most $`Q^{-1+o(1)}`$. The slopes have accurate rational approximations at common scales. The periods at each scale can all be different.
* For a three-interval partition, Theorems 3 and 4 quantify the distinction between completing the rotations separately and finding repeats in a single expansion. Theorem 5 gives two different almost-sure thresholds for long patterns in the greedy expansions of integer multiples. Their exponents are $`r`$ for runs and palindrome radii, and $`r-1`$ for returns after deducting half the shift.

Littlewood’s question [E] asks whether, for **every** pair of real numbers $`x,y`$,

```math
\liminf_{q\to\infty} q\|qx\|\|qy\|=0,\qquad q\in\mathbb N.
```

Theorem 2 gives a bound $`Q^{-1+o(1)}`$ for this product along one sequence for all pairs in the given list. Theorem 4 gives a power saving even for certain badly approximable **slopes**. The universal question and the pair $`(\sqrt2,\sqrt3)`$ singled out by Erdős remain open here. The uniform problem with an external factor $`Q`$ and a minimum over $`1\le q\le Q`$ has different quantifiers [U].

### 1.1. Common slopes, distinct slopes and endpoints

Kebis, Luca, Ouaknine, Scoones and Worrell, **ICALP 2024, Theorem 8(1)** [K], already state linear independence with 1 **over the algebraic numbers** for Sturmian words of one slope, in an algebraic base of modulus greater than one, under a nonsuffix hypothesis. Both [K, Theorem 4] and Luca, Ouaknine and Worrell [L, Theorem 6] use the precise intercept condition

```math
x_i-x_j\notin\mathbb Z+\theta\mathbb Z\qquad(i\ne j).
```

For a single fixed lower mechanical convention, a shift by $`k`$ adds $`k\theta`$ to the phase. Different phases have different words because a nontrivial translate of the marked proper arc disagrees on an open interval and the orbit is dense. Thus the intercept condition is equivalent to no word being a suffix of another in that convention. The codings by $`[0,\theta)`$ and $`[1-\theta,1)`$ differ by translation of the phase.

The discussion preceding [K, Theorem 4] allows up to two letter changes to achieve a fixed coding. With both endpoint conventions allowed, use the intercept condition or require that no two tails agree after possibly different shifts. For example, index from zero and take $`0\lt\theta\lt1`$ irrational. The words

```math
u_n=\lfloor(n+1)\theta\rfloor-\lfloor n\theta\rfloor,\qquad
v_n=\lceil(n+1)\theta\rceil-\lceil n\theta\rceil
```

differ only at zero. Neither is a suffix of the other, since equality after a positive shift would make the common tail periodic despite its irrational frequency of ones. Their series with weights $`\lambda^{-n}`$ differ by 1. Finitely many letter changes add algebraic constants and preserve independence with 1, but they can change the literal suffix condition. We use the proceedings and the authors’ first version for [K]. The replacement preprint has different scope.

For a single rotation, [R, Theorem 1(i)] treats interval codings under its cut and weight hypotheses. In [H, Definition 5 and Theorem 6] a sparse recurrence uses a finite set of multiples of a common shift for one sequence. We use separate shifts for different rotations and retain their subset sums. The shifted-series and Subspace Theorem methods in [L, R, H] precede this work. Even for different slopes, Masser [M] gives **algebraic independence** for the ordinary floor series of real quadratic irrational slopes at a common nonzero algebraic point of modulus below one when the slopes are distinct up to sign modulo integers. This includes zero-phase lower Sturmian values because, for $`z=\lambda^{-1}`$ and $`0\lt\theta\lt1`$,

```math
\sum_{n\ge1}(\lfloor(n+1)\theta\rfloor-\lfloor n\theta\rfloor)z^n
=(z^{-1}-1)\sum_{n\ge1}\lfloor n\theta\rfloor z^n.
```

The scope here is **linear** independence for several arbitrary irrational slopes, real phases and finite partitions in a common Pisot base. The separate return shifts in Section 2 give descent of relations even for a general real algebraic base. The Pisot hypothesis enters the decision by jumps.

### 1.2. Simultaneous approximation and previous constructions

Fields defined by very good approximations have a substantial history. Senthil Kumar, Thangadurai and Waldschmidt [F] treat Liouville sets, and Senthil Kumar [V] treats approximation in a fixed number field. For each fixed list outside the ground field, the estimates below permit thinning to distinct approximants of fixed individual degrees and superpolynomial accuracy in a common height scale. Thus field closure and the exclusion of further algebraic elements overlap that theory. In integer bases [B, Corollary 2.5] characterizes the Liouville property of Sturmian numbers by unbounded slope quotients. For an irrational real slope, any real intercept and an algebraic base of modulus greater than one, [H, Theorem 1] treats transcendence of the series with coefficients $`f(\lfloor n\theta+\alpha\rfloor)`$ for a nonconstant polynomial $`f\in\mathbb Z[X]`$. We claim neither individual-value conclusion.

Adamczewski and Bugeaud [A, Theorems 1 and 3] construct uncountably many badly approximable partners even for a prescribed badly approximable coordinate. Their bound with $`\varphi(q)=1/\log(eq)`$ and the individual lower bounds $`\gg1/q`$ give simultaneous errors $`\ll\log(eq)/q`$ for each pair. Their countable-family statement assumes a common bound on the partial quotients of the family and permits the sequence to depend on the pair. Our construction gives one sequence for a finite list of rational expressions in separately completed series with arbitrary intercepts. It does not prescribe an arbitrary badly approximable coordinate. Section 3.4 shows how to include specially constructed badly approximable numbers in the same field.

## 2. A finite criterion for independence

**Theorem 1.** Let $`\lambda`$ be a real Pisot number, that is, an algebraic integer greater than 1 whose other conjugates have modulus less than 1. Put $`K=\mathbb Q(\lambda)`$. Let the slopes be irrational, with $`1,\theta_i,\theta_j`$ linearly independent over $`\mathbb Q`$ for every $`i\ne j`$. Let each $`f_i`$ take values in $`K`$, including at the cuts. For each label group the genuine jumps into classes modulo $`\mathbb Z+\theta_i\mathbb Z`$. In one class write their locations as $`c+h\theta_i`$ on the circle, with signed jumps $`J_h`$ and distinct integers $`h`$. Define

```math
S_i(c)=\sum_h J_h\lambda^{-h}.
```

Changing the representative multiplies the sum by a nonzero power of $`\lambda`$. The following are equivalent.

1. $`1,\beta_1,\ldots,\beta_r`$ are linearly independent over $`\overline{\mathbb Q}`$.
2. Every $`\beta_i`$ lies outside $`K`$.
3. For every $`i`$ at least one class has $`S_i(c)\ne0`$.

These conditions are independent of the phases. More precisely, a sum $`\sum_i A_i\beta_i`$ with $`A_i\in K`$ lies in $`K`$ exactly when every component with $`A_i\ne0`$ has all its class sums zero. Section 2.3 gives the corresponding test for related slopes.

### 2.1. Descent of linear relations

**Lemma 1.** Let $`\lambda>1`$ be real algebraic and $`K`$ any real number field containing it and the step values. Independence of $`1,\beta_1,\ldots,\beta_r`$ over $`K`$ implies independence over $`\overline{\mathbb Q}`$. No independence of slopes is required.

**Proof.** A rational slope would give a periodic digit sequence and hence a series value in $`K`$, so all slopes are irrational under the premise. Suppose a nonzero relation with coefficients $`c_0,\ldots,c_r`$ in the real algebraic numbers exists, taking a real or imaginary part if necessary. Write $`a_{i,n}=f_i(x_i+n\theta_i)`$. For large $`N`$ choose separately for each $`i`$ a minimizer $`1\le q_i\le M=\lfloor\eta N\rfloor`$ of $`\|q\theta_i\|`$, where $`\eta>0`$ is fixed and small. Each minimum $`\delta_i`$ is $`O(1/M)`$ by pigeonhole, and $`q_i\to\infty`$ by irrationality.

In each block of $`M`$ consecutive samples the points are separated by at least $`\delta_i`$. If $`a_{i,n+q_i}\ne a_{i,n}`$, the earlier point lies within $`\delta_i`$ of a cut, including equality. Each such closed arc contains at most three samples per block. Thus up to $`N`$ the number of discrepancies is bounded in terms of $`\eta`$ and the partition, even if the minimum is exceptionally small.

Set

```math
P=\sum_i q_i,\qquad D_N=B_0=\prod_i(\lambda^{q_i}-1),\qquad
B_i=\prod_{l\ne i}(\lambda^{q_l}-1)\sum_{n=1}^{q_i}a_{i,n}\lambda^{q_i-n}.
```

The identity

```math
(\lambda^{q_i}-1)\beta_i=
\sum_{n=1}^{q_i}a_{i,n}\lambda^{q_i-n}
+\sum_{n\ge1}(a_{i,n+q_i}-a_{i,n})\lambda^{-n}
```

gives $`B_i/D_N\to\beta_i`$ and $`D_N\asymp\lambda^P`$. Multiply the relation by $`D_N`$, truncate the difference series at $`N`$ and expand the other factors. We obtain

```math
\sum_{i=0}^r c_i B_i+\sum_{j=1}^k b_j\lambda^{e_j}
=O(\lambda^{P-N}),\qquad -N\le e_j\le P-\min_i q_i-1. \tag{1}
```

Indeed a correction exponent has the form $`\sum_{l\in I}q_l-n`$ with $`i\notin I`$. The number of corrections is bounded and the coefficients come from a finite set. On an infinite subsequence fix their count and coefficients in order of increasing exponent. Pass again so each adjacent gap is constant or tends to infinity. Combine each consecutive cluster of constant gaps using its largest exponent, and remove zero coefficients. Equation (1) persists with fixed coefficients and surviving gaps tending to infinity. Each retained power divided by $`D_N`$ tends to zero.

We use Schlickewei’s number-field Subspace Theorem in the form [S, Theorem 2.5]. For a finite set $`S`$ of places of $`K`$ containing the infinite places, take a basis of linear forms with algebraic coefficients at each place. The $`S`$-integral vectors $`X`$ for which the product of the normalized absolute values of all the forms is at most $`H(X)^{-\epsilon}`$, with $`\epsilon>0`$, lie in finitely many proper $`K`$-linear subspaces. Here $`H(X)=\prod_v\max_j|X_j|_v`$ and the normalizations satisfy the product formula.

Include in $`S`$ the finite denominator places of the labels and all places where $`\lambda`$ is not a unit. Use the vector

```math
X=(B_0,\ldots,B_r,\lambda^{e_1},\ldots,\lambda^{e_k}).
```

Use coordinate forms except at the distinguished real place, where a **prefix** coordinate $`B_i`$ with $`c_i\ne0`$ is replaced by the left side of (1) as a linear form. These forms are independent. Each correction column contributes exactly 1 to the product since its coordinate form is untouched and its entry is an $`S`$-unit. For each $`v\in S`$, every prefix is bounded by $`C_v(N+1)^{O_v(1)}\max(1,|\lambda|_v)^P`$ from the displayed polynomials. Write $`d_K=[K:\mathbb Q]`$ and $`h(\lambda)=\sum_v\log^+|\lambda|_v`$. At the real place the absolute value is ordinary modulus to power $`1/d_K`$. The product is bounded by

```math
\exp\left(-N\frac{\log\lambda}{d_K}
+(r+1)P h(\lambda)+O(\log(N+1))\right).
```

The coefficient of $`P`$ is independent of the number of corrections. Choose $`\eta`$ with $`r(r+1)\eta h(\lambda)\lt\log(\lambda)/(2d_K)`$, since $`P\le r\eta N`$. Outside $`S`$ all coordinates are integral, and the displayed bounds and $`|e_j|\le N+P`$ give $`H(X)\le\exp(O(N))`$. Thus the theorem applies for some fixed positive $`\epsilon`$. This upper estimate requires no division by a potentially zero prefix.

One proper subspace contains the vectors for infinitely many indices. A nonzero $`K`$-linear form vanishing on it cannot involve only the correction columns. Division by the largest active power would contradict the diverging gaps. Dividing the resulting relation by $`D_N`$ and taking limits gives a nonzero $`K`$-relation on $`1,\beta_1,\ldots,\beta_r`$. This contradiction proves the lemma, also when no correction survives.

### 2.2. The Pisot argument

**Proof of Theorem 1.** Define $`F_i(t)=\sum_{n\ge1}\lambda^{-n} f_i(t+n\theta_i)`$. The sums converge uniformly and in bounded variation. Their possible discontinuities form countable sets. The distributional derivative is the sum of the translated atomic jump measures with the same weights, by absolute convergence of the total variations. In particular there is no continuous part. Values prescribed only at single points do not affect this derivative.

The jump of $`F_i`$ at $`c-k\theta_i`$ equals

```math
\lambda^{-k}\sum_{h:\ k+h\ge1} J_h\lambda^{-h}. \tag{2}
```

Separate classes have disjoint orbits. If every class sum is zero, only finitely many jumps remain, by (2) for large positive and negative $`k`$. The right-limit version of $`F_i`$ is therefore a finite step function. Indeed on every complementary interval it has derivative zero in distributions and is constant almost everywhere, hence constant by right continuity. Its jumps belong to $`K`$. The identity

```math
(\lambda-1)F_i(t+)=f_i((t+\theta_i)+)+F_i((t+\theta_i)+)-F_i(t+)
```

puts each right limit in $`K`$, since the last difference is a finite sum of jumps. An irrational orbit visits each cut at most once. Correcting for the actual point values thus preserves membership in $`K`$ at every phase.

Conversely suppose $`\sum_i A_i\beta_i\in K`$, with $`A_i\in K`$. Multiply the equation by one integer so the initial sum and every possible $`A_i f_i`$ are algebraic integers. The states

```math
R_m=\sum_i A_iF_i(x_i+m\theta_i),\qquad
R_{m+1}=\lambda R_m-\sum_i A_i a_{i,m+1}
```

are integral. They are bounded in the given embedding by the tails, and in each other embedding by contraction. They lie in a finite set $`E`$ by discreteness of the lattice of algebraic integers under all embeddings. This uses $`K=\mathbb Q(\lambda)`$.

The forward phase orbit has closure a translate of a compact subgroup of $`\mathbb T^r`$. Positive multiples of the rotation vector approach zero by simultaneous pigeonhole, so negative multiples belong to the closure too. Projection onto each pair is surjective by Kronecker’s theorem. Each individual projection is open, since after translation it is the quotient by its kernel followed by a continuous bijection from a compact group to a circle.

Fix a jump location $`t`$ of $`F_i`$. On the fiber with coordinate $`i`$ equal to $`t`$, Haar probability on the translated kernel has uniform marginal on each other circle by pairwise surjectivity. Hence some point of this fiber avoids all other discontinuities. For one component there is nothing to avoid. Openness and density give sequences of orbit points tending to this point from both sides in coordinate $`i`$. Subtracting the two limits puts $`A_i`$ times the jump in $`E-E`$. If $`S_i(c)\ne0`$, (2) gives infinitely many nonzero jumps tending to zero. Finiteness forces $`A_i=0`$. This proves the precise assertion on sums, and Lemma 1 proves the equivalence.

For integer labels of diameter $`W\lt\lambda-1`$ that are nonconstant modulo null sets, the first jump in any nonempty class dominates the others after rescaling, since its magnitude is at least 1 and the rest total at most $`W/(\lambda-1)`$. For the Sturmian interval the two opposite unit jumps one rotation step apart give a nonzero multiple of $`1-\lambda^{-1}`$ even for smaller bases. General field-valued labels can telescope. Taking $`f(t)=\lambda g(t)-g(t+\theta)`$ gives the value $`g(x+\theta)`$.

### 2.3. Related slopes

Remove rational components as field values. Partition the remaining slopes by rational affine equivalence, writing $`\theta_i=a_i\theta_*+b_i`$ within each class with $`a_i,b_i\in\mathbb Q`$, $`a_i\ne0`$. Choose one positive integer $`h`$ clearing all these denominators. For proposed coefficients $`A_i\in K`$ group positions $`h(m-1)+l`$, $`1\le l\le h`$. The contribution from that class is a single series with phase zero, slope $`\theta_*`$, base $`\lambda^h`$ and label

```math
g(t)=\sum_{i\ \mathrm{in\ class}}\sum_{l=1}^h
 A_i\lambda^{h-l}f_i(x_i+(l-h)\theta_i+h a_i t).
```

Indeed substitution of $`t=m\theta_*`$ produces the desired arguments modulo one. Take the jumps of the composed functions, including the orientation reversal when $`a_i\lt0`$. The power is Pisot and generates $`K`$ because no other embedding can preserve its absolute value. Different representatives satisfy the pair condition. Theorem 1 shows that the sum belongs to $`K`$ exactly when all grouped sums vanish. Use the union of possible cuts and assign zero jump at cancellations. This is a finite linear system over $`K`$. A nonzero solution supplies a dependence with 1, and Lemma 1 makes existence of such a dependence equivalent over the two coefficient fields. Exact congruences between real cuts are needed, so numerical cut approximations need not decide the test.

Distinct slopes alone do not suffice. At phase zero the lower mechanical differences for $`\theta`$ and $`1-\theta`$ sum to 1 for $`n\ge1`$, since $`\lfloor n(1-\theta)\rfloor=n-1-\lfloor n\theta\rfloor`$. Their two values sum to $`1/(\lambda-1)`$.


## 3. Separate periodic completions and a common denominator

Let $`K=\mathbb Q(\sqrt D)`$ with squarefree integer $`D>1`$. Let $`\Theta\subset(0,1)`$ consist of irrational slopes. Assume that for each finite selection $`\theta_1,\ldots,\theta_r`$ from $`\Theta`$ and each $`\delta>0`$, arbitrarily large integers $`N`$ admit reduced fractions with

```math
N\le d_i\le 2N,\qquad
|\theta_i-p_i/d_i|\lt\delta/N^2\qquad(1\le i\le r). \tag{3}
```

For each generator take one slope $`\theta\in\Theta`$, any finite list of real intercepts $`x_l`$ and $`h_l(n)=\lfloor n\theta+x_l\rfloor`$. Consider

```math
\sum_{n\ge1} P(n,h_1(n),\ldots,h_b(n))\,a^n
   \prod_{l=1}^b c_l^{h_l(n)},\qquad
\rho=|a|\prod_l |c_l|^\theta\lt1, \tag{4}
```

with $`P\in K[X_0,\ldots,X_b]`$, $`a,c_l\in K^\times`$. These series converge absolutely.

**Theorem 2.** Let $`F`$ be the field generated over $`K`$ by all (4). For every finite list $`z_1,\ldots,z_k\in F`$ there are positive integers $`Q\to\infty`$ with

```math
\max_j\|Qz_j\|\le Q^{-1+o(1)}. \tag{5}
```

The list can be chosen after the slopes, and the sequence may depend on the list. The exponent is optimal if the list includes a quadratic irrational. The only algebraic elements of $`F`$ are in $`K`$. The field has Hausdorff dimension zero and, if $`\Theta\ne\varnothing`$, cardinality continuum. For each fixed finite dimension, almost every tuple of slopes satisfies (3). There is also a compact set $`\Theta`$ of Hausdorff dimension one satisfying (3) at common scales for the entire set.

For $`\lambda>1`$ in $`K`$ this includes all Section 1 step values with these slopes and labels in $`K`$. Indeed $`\mathbf1_{[t,1)}(\{u\})=\lfloor u+1-t\rfloor-\lfloor u\rfloor`$ for $`0\lt t\lt1`$, and isolated changes add only finitely many terms. Finite geometric sums with upper limit a floor give further examples whenever the terms obtained separately satisfy (4).

One single-slope subclass already occurs in the work of Bugeaud and Laurent [BL]. Put $`h(n)=\lfloor n\theta+\rho\rfloor`$. Then $`(h(n)-h(n-1))b^n a^{h(n)}`$ has the form in (4) with intercepts $`\rho,\rho-\theta`$ whenever the bases satisfy our hypotheses. Their Theorem 1.1 gives transcendence for irrational $`0\lt\theta\lt1`$, $`0\le\rho\lt1`$ and nonzero algebraic $`a,b`$ with $`|b|\,|a|^\theta\lt1`$ and $`b\ne1`$. Their Section 5 uses long approximations at unbounded partial quotients. Our conclusion concerns common denominators for finite lists in a field. Some generators in (4) can themselves belong to $`K`$.

### 3.1. Slopes

For a fixed interval $`I\subset(0,1)`$ the number of reduced fractions in $`I`$ of denominator in $`[N,2N)`$ is

```math
(9/\pi^2)|I|N^2+O(N\log N).
```

Möbius inversion for each $`d`$ gives $`|I|\varphi(d)+O(\sum_{a\mid d}1)`$. Summing $`\varphi(d)=d\sum_{a\mid d}\mu(a)/a`$ and using $`\sum_{a\ge1}\mu(a)/a^2=6/\pi^2`$ gives the formula. Distinct centers have separation at least $`1/(4N^2)`$. For fixed $`0\lt\delta\lt1/100`$ place intervals of radius $`\delta/(2N^2)`$ about the centers in the middle half of $`I`$. For large $`N`$ they cover at least $`c\delta|I|`$ in $`I`$, with absolute $`c>0`$. In every fixed box the product event therefore occupies proportion at least $`(c\delta)^r`$ for all sufficiently large scales. This persists through unions over tails and their decreasing limit. Lebesgue density gives full measure, and countable intersection as $`\delta\downarrow0`$ proves (3) almost everywhere.

For the compact example start with a closed interval inside $`(0,1)`$. At stage $`j`$ choose $`\delta_j\downarrow0`$ below $`1/100`$ and one large $`N_j`$ for all parents. Retain the closed intervals just described of length $`\ell_j=\delta_j/N_j^2`$, strictly decreasing to zero. Every parent of length $`\ell_{j-1}`$ has at least $`c_0\ell_{j-1}N_j^2`$ children. Divide mass equally between them. Increase $`N_j`$ so each parent has at least two children and each child has mass at most $`\ell_j^{1-1/(j+1)}`$. This is possible because its mass is $`O_j(N_j^{-2})`$ with previous stages fixed.

For each $`0\lt s\lt1`$ the limit measure gives every generation interval mass $`O_s(\ell_j^s)`$. An interval of length $`\ell_j\le t\lt\ell_{j-1}`$ meets at most two parents. For $`t\lt N_j^{-2}`$ only a bounded number of children meet it. Otherwise at most $`O(tN_j^2)`$ children per parent meet it by separation, giving mass $`O_s(t\ell_{j-1}^{s-1})`$. Either bound is $`O_s(t^s)`$. Summing over any cover gives dimension at least $`s`$. Each point obeys (3) at the chosen stages and is irrational by the lower bound $`1/(bd)`$ between distinct reduced fractions of denominators $`b,d`$. This proves the compact assertion.

### 3.2. A long interval with exact increments

Fix descriptions of the finite list by finitely many generators, and let $`J`$ count their floor functions with multiplicities. For an integer $`R\ge2`$ use $`J+1`$ consecutive disjoint windows $`(m,m+L]`$ starting at $`m=0`$, each with $`L=R(m+N)`$. The next left endpoint is $`m+L`$. All indices are at most $`C_R N`$ where $`C_R=(1+R)^{J+1}`$. Choose (3) with $`\delta\lt1/(20(C_R+3))`$.

For one floor with slope $`\theta=p/d+\epsilon`$, the displacement $`n\epsilon`$ has magnitude less than $`1/(20N)`$ for $`n\le(C_R+2)N`$. At most one residue of $`n`$ modulo $`d`$ can have $`np/d+x_l`$ within that distance of an integer, since the spacing is $`1/d\ge1/(2N)`$. The correction to the rational floor is zero elsewhere. On that residue the displacement is monotone and traverses length less than one, so the correction changes at most once. Thus

```math
h_l(n+d)=h_l(n)+p
```

fails at most once for $`1\le n\le C_R N`$. One window avoids every failure. Keep the prefix through $`m`$, retain the next $`d`$ entries of each floor of this generator and continue by the displayed increments forever. The continuation agrees through $`m+L`$ since $`L\ge d`$. Do this with each generator’s own $`p,d`$. Write $`U=m+N`$ so that $`L=RU`$.

### 3.3. Height and conversion to rational approximations

At $`n=m+u+vd`$, $`1\le u\le d`$, $`v\ge0`$, a continued term is a polynomial in $`v`$ of bounded degree times an initial exponential factor and $`B^v`$, where $`B=a^d\prod_l c_l^p`$. We have $`d^{-1}\log|B|\to\log\rho\lt0`$. Each continued floor differs from $`n\theta+x_l`$ by at most $`1+n|\epsilon|`$. Consequently both true and continued terms are $`O((1+n)^{p_0} e^{-c n})`$ for a fixed polynomial exponent $`p_0`$ and $`c>0`$ independent of $`R`$ and the chosen window for large $`N`$. The error after summation is $`O(e^{-c_1(m+L)})`$.

The continued sum belongs to $`K`$. Applying $`B\,d/dB`$ repeatedly to $`1/(1-B)`$ gives each moment $`\sum_{v\ge0}v^h B^v`$ with denominator $`(1-B)^{h+1}`$. We spell out the height cost because multiplying the separate periods would lose the estimate. Clear the fixed constants in (4), the inverses of its bases and its coefficients into $`\mathbb Z[\sqrt D]`$ by one integer $`b_0`$. Initial exponential factors, prefix terms, $`B`$ and polynomial coefficients in $`v`$ use $`O(U)`$ powers of fixed constants and polynomially bounded integer factors. One power $`b_0^{O(U)}`$ clears all of them and both embeddings of their numerators have size $`e^{O(U)}`$. There are $`O(U)`$ terms. For each generator use a **single** bounded power of $`1-B`$ common to all residues, then rationalize by the conjugate after clearing denominators. Its nonzero integer norm and both cleared numerators are still bounded by $`e^{O(U)}`$ in magnitude.

Fixed rational expressions preserve this estimate by the quadratic norm formula for inversion. Their real denominators stay away from zero near the specified inputs, so local Lipschitz bounds preserve the error. Taking a common positive denominator for the fixed list gives integers with

```math
z_j^*=(u_j+v_j\sqrt D)/s,\qquad
|z_j-z_j^*|\le C e^{-c R U},\qquad
1\le s\le e^{CU},\quad |u_j|+|v_j|\le e^{CU}. \tag{6}
```

Here and below constants in (6) are independent of $`R`$. Choose a Pell unit $`\xi>1`$ of norm one in $`\mathbb Z[\sqrt D]`$. For $`k=\lfloor\sqrt R\,U\rfloor`$ write $`\xi^k=A_k+B_k\sqrt D`$. Then $`B_k\asymp\xi^k`$ and $`|B_k\sqrt D-A_k|=\xi^{-k}`$. With $`Q=sB_k`$,

```math
\|Qz_j\|\le |v_j|\xi^{-k}+CQe^{-cRU},\qquad
\log Q=k\log\xi+O(U).
```

Letting $`R`$ and the selected $`N`$ tend to infinity proves (5). For any fixed $`\eta>0`$ a single sufficiently large $`R`$ already gives $`Q^{-1+\eta}`$ for large $`N`$. Any quadratic irrational $`\alpha`$ has $`\|Q\alpha\|\gg_\alpha Q^{-1}`$ by taking the quadratic norm of $`Q\alpha`$ minus its nearest integer after clearing a fixed denominator.

If $`z\in F`$ were algebraic outside $`K`$, a fixed integral multiple of $`sz-u-v\sqrt D`$ would be a nonzero algebraic integer in $`K(z)`$. All other conjugates are $`e^{O_z(U)}`$ in size, while the chosen one has size at most $`e^{O(U)-cRU}`$, contradicting the integer norm. For any $`M>0`$ every element of $`F`$ belongs infinitely often to the covers by intervals of radius $`e^{-Ml}`$ about the $`O(e^{3l})`$ triples in (6) of sizes at most $`e^l`$, taking $`l=\lceil CU\rceil`$ for that element. The sum of the $`t`$-powers of diameters converges when $`Mt>3`$. Arbitrariness of $`M`$ gives dimension zero. Finally, for one allowed slope take the indicator of a half-circle in base 3 and vary its phase. Density separates the words, and a first digit difference exceeds the sum of all later possible differences. This gives continuum many distinct values and finishes Theorem 2.

### 3.4. Badly approximable numbers in the same field

Suppose there are common scales $`N_j`$ with accuracies $`\delta_j\to0`$ for all of $`\Theta`$, as for the compact example or a finite tuple. Pass to a subsequence with $`N_{j+1}>(j+2)^2N_j`$. Adjoin all numbers in $`(0,1)`$ with bounded continued-fraction digits for which, for some finite word $`W`$ of positive integers with $`[0;\overline W]\in K`$, the positions $`N_j+1,\ldots,(j+1)N_j`$ agree with the first $`jN_j`$ digits of the periodic word for every sufficiently large $`j`$. Each number can have its own word and bound.

Replacing the entire tail after $`N_j`$ by that periodic word gives an element of $`K`$ by the integral fractional linear transformation for the prefix. Its matrix has entries $`e^{O(N_j)}`$ by bounded digits. Agreement through $`(j+1)N_j`$ gives error $`O(2^{-(j+1)N_j})`$ by the cylinder length bound $`1/q_n^2`$ and $`q_{n+2}\ge2q_n`$ for convergent denominators. For each fixed list and $`R`$ choose $`j`$ sufficiently large for Section 3.2 and $`j\ge R(1+R)^J`$. Then $`U\le(1+R)^J N_j`$, so (6) holds for the added inputs as well. All conclusions about the field follow as before.

For $`K=\mathbb Q(\sqrt5)`$ take constant words 1 and 4, whose periodic values are $`(\sqrt5-1)/2`$ and $`\sqrt5-2`$. Use digits from $`\{1,2\}`$ and $`\{4,5\}`$, respectively, freely outside the prescribed runs. The gaps leave infinitely many free digits. Each family has cardinality continuum and every member is badly approximable by the bounded partial quotient criterion. Choose a transcendental member of the first and then a member of the second outside the countable algebraic closure of the field generated over the rationals by the first. This gives an algebraically independent badly approximable pair compatible with (5) for all finite lists in the enlarged field. We have made no bounded-quotient assertion about the rotation values themselves.


## 4. Quantitative bounds in a quadratic base

For the rest of the paper take $`r\ge2`$, $`B=3^r-1`$ and a norm-one Pell unit $`\lambda\in\mathbb Z[\sqrt D]`$ with $`\lambda>4B+1`$. Write a prime for quadratic conjugation, so $`\lambda'=\lambda^{-1}`$, and let $`T=\lambda+\lambda^{-1}\in\mathbb Z`$. Define the right-continuous label

```math
f(t)=
\begin{cases}
0&0\le t\lt1/2,
\\ 1&1/2\le t\lt5/6,
\\ 2&5/6\le t\lt1.
\end{cases}
\qquad
b_n=\sum_{i=1}^r 3^{i-1}f(x_i+n\theta_i),\qquad
\beta=\sum_{n\ge1}b_n\lambda^{-n}.
```

Thus $`0\le b_n\le B`$, and $`\beta=\sum_i3^{i-1}\beta_i`$ with these labels. For the irrational slopes in Theorem 1, their distinct rational cuts lie in distinct orbit classes. We use natural logarithms unless a base is shown. All almost-everywhere statements on slopes refer to Lebesgue measure on the corresponding unit cube.

For any positive integer $`s`$ and fixed bound $`M`$ consider **any** representation

```math
s\beta=a_0+\sum_{n\ge1}a_n\lambda^{-n},\qquad
a_0,a_n\in\mathbb Z,\quad |a_n|\le M\ (n\ge1).
```

For $`\sigma\in\{1,-1\}`$, $`c\in\mathbb Z`$, define a forward match or a reflection of length (respectively radius) $`L`$ by

```math
\begin{aligned}
a_{m+d+j}&=\sigma a_{m+j}+c &&(1\le j\le L,\ m\ge0,\ d\ge1),
\\ a_{n+j}&=\sigma a_{n+e-j}+c &&(1\le j\le L,\ e=0,1).
\end{aligned} \tag{7}
```

All indices compared must be positive. The reflection has a central digit at $`n`$ for $`e=0`$ and a center between $`n`$ and $`n+1`$ for $`e=1`$.

**Theorem 3.** Suppose for all positive integers $`q`$

```math
\|q\theta_i\|\gg q^{-1-a},\qquad
\max(\|q\theta_i\|,\|q\theta_j\|)\gg q^{-\nu}\ (i\ne j),\qquad
a\ge0,\quad 1/2\lt\nu\lt 1/(1+a). \tag{8}
```

Alternatively take all slopes of bounded type (bounded continued-fraction digits), with $`1,\theta_i,\theta_j`$ rationally independent for each pair. In this alternative set $`a=0`$ and drop the pairwise exponent hypothesis. Put $`F(h)=h^{1+a}`$ for $`h>0`$.

**(1)** For the linear form only, allow arbitrary fixed integer step labels $`f_i`$ of diameter at most 8, including their cut values, each nonconstant modulo null sets. Let $`A_i\in\mathcal O_K`$ be not all zero and $`H=\max(2,\max_i|A_i|,\max_i|A_i'|)`$. For all integers $`t`$,

```math
\max(1,|t|)\left\|\sum_i A_i\beta_i-t\lambda\right\|
\ge c_1\exp(-C F(\log H)). \tag{9}
```

**(2)** For the three-interval label, reflections of either sign and negative-sign forward matches satisfy $`L\ll_M F(\log(2s))`$. For positive-sign forward matches, if $`\max_i\|d\theta_i\|\gg d^{-\tau}`$ for all $`d`$, then

```math
L\ll_M F(d^\tau)+F(\log(2s)). \tag{10}
```

**(3)** For almost every slope tuple, for every $`u>1`$ use $`F(h)=h(\log(2+h))^u`$ instead in (9) and the reflection and negative-sign bounds. The positive-sign bound becomes

```math
L\ll_{M,u} F\big((d(\log(2d))^u)^{1/r}\big)+F(\log(2s)). \tag{11}
```

All constants may depend on the fixed base, slopes, parameters and labels. They are independent of phases, coefficients apart from the displayed height, positions, and the chosen bounded expansion. The coefficients in (9) are quadratic integers. Theorem 1 gives no comparable height claim for arbitrary algebraic coefficients.

### 4.1. A circle estimate

Write $`\Delta_v g(t)=g(t+v)-g(t)`$. Suppose an integer step function $`g`$ has at most $`J`$ cuts, $`J\ge1`$, and $`\|\Delta_v g\|_1\le\delta`$. If

```math
b=\min_{1\le k\le J}\|kv\|>2J\delta,
```

then $`g`$ agrees with one integer outside a set of measure at most $`J\delta`$. Indeed delete the points where the first $`J+1`$ successive values at step $`v`$ are not all equal, together with all corresponding translated cuts. By integrality the deleted measure is at most $`J\delta`$. The remaining points can be joined by steps shorter than $`b`$. To see this, choose a fine equally spaced mesh and a remaining point within clockwise distance $`J\delta+\epsilon`$ of each node, possible by the measure bound. For sufficiently small mesh and $`\epsilon`$ the chosen points and any two prescribed remaining points form such a chain. Different values across a step would force a cut in each of the $`J+1`$ disjoint translates of its short arc, impossible. For bounded magnitude the distance in $`L^1`$ to a constant is therefore $`O(\delta)`$. If $`g`$ has integral zero its norm is at most twice this distance.

### 4.2. A recurrence on a finite interval

We give the local estimate used both here and for the sharp metric laws. Suppose $`g_i`$ are integer step functions of uniformly bounded magnitude and cut count and diameter at most 8. They may depend on the sample. Retain the coefficient and height assumptions $`A_j\in\mathcal O_K`$ and $`H\ge\max(2,\max_j|A_j|,\max_j|A'_j|)`$ of Theorem 3. For $`0\le n\le N`$ let $`R_n\in\mathcal O_K`$ satisfy

```math
|R_n|+|R_n'|\le C_0 H,\qquad
R_n=\lambda R_{n-1}-\sum_j A_jg_j(y_j+n\theta_j)\quad(n\ge1). \tag{12}
```

Fix $`i`$ with $`A_i\ne0`$. Any one of the following suffices for Lemma 2. Assume (8), the bounded-type alternative of Theorem 3 with its pairwise rational independence hypothesis, or the metric bounds

```math
\|q\theta_i\|\gg 1/(q(\log(2q))^u),\qquad
\max(\|q\theta_i\|,\|q\theta_j\|)\gg q^{-3/4}\quad(i\ne j). \tag{13}
```

**Lemma 2.** There are constants $`c_2>0,C_2>0`$ such that, if $`Q_i`$ is the last convergent denominator of $`\theta_i`$ at most $`\lfloor c_2 N\rfloor`$, then for large $`N`$

```math
N\ge C_2\log H,\qquad Q_i>C_2\log H
\quad\Longrightarrow\quad
\min_{k\in\mathbb Z}\|g_i-k\|_1\ll 1/Q_i. \tag{14}
```

In particular $`N>C_3 F(\log H)`$ suffices with $`F`$ from the relevant part of Theorem 3. The large-denominator test in (14) is required only for the chosen coordinate.

**Proof.** For each $`j\ne i`$ choose a closest return $`q_j`$ up to $`M_0=\lfloor N/(4r)\rfloor`$ as in Lemma 1. The number of nonzero differences of label $`j`$ at this shift in the first $`N`$ samples is bounded. With $`S`$ the forward shift apply $`P=\prod_{j\ne i}(S^{q_j}-1)`$ to (12) for $`1\le n\le N-\sum_{j\ne i} q_j`$. The other shift factors produce only a bounded number of translates of each exceptional list. Since $`\sum q_j\le N/4`$, on an interval of length at least $`c_0N`$ we have

```math
w_n=\lambda w_{n-1}-A_iG(y_i+n\theta_i),\qquad
w=PR,\qquad G=\prod_{j\ne i}\Delta_{q_j\theta_i}g_i. \tag{15}
```

The state bounds remain $`O(H)`$ in both embeddings, including the preceding state. The cut count is bounded and the diameter is at most $`W=8\cdot2^{r-1}\lt\lambda-1`$.

Fix $`J`$ bounding all intermediate cut counts. Under (8) we have, for $`1\le k\le J`$,

```math
\|kq_j\theta_i\|\gg N^{-\nu},
```

by the pair bound at $`kq_j`$ and $`\|kq_j\theta_j\|\ll1/N`$. Under (13) use $`\nu=3/4`$. For bounded type we instead choose either of the two successive denominators $`q,\tilde q`$ of $`\theta_j`$ ending at the last one up to $`M_0`$. Both are comparable to $`N`$, have errors $`O(1/N)`$, and give bounded exceptional counts because sample separation is $`\gg1/N`$. For any fixed $`T_0`$ and large $`N`$ one choice has $`\min_{1\le k\le J}\|kq_j\theta_i\|>T_0/N`$. Otherwise along a subsequence multiply by $`l=\mathop{\mathrm{lcm}}(1,\ldots,J)`$ to obtain integers $`v,\tilde v`$ approximating $`lq\theta_i,l\tilde q\theta_i`$ within $`O_{T_0,J}(1/N)`$. With convergent numerators $`p,\tilde p`$, unimodularity gives integers $`a_0,b_0`$ with

```math
v=a_0q+b_0p,\qquad \tilde v=a_0\tilde q+b_0\tilde p.
```

Then $`|b_0|=|q\tilde v-\tilde qv|=O_{T_0,J}(1)`$ and $`a_0`$ is bounded too. Freeze both along a subsequence and divide by $`q`$ to contradict the independence of $`1,\theta_i,\theta_j`$. This choice is made separately for each suppressed coordinate.

Let $`h=\lceil C\log H\rceil`$. There are $`O(h)`$ words of length $`h`$ for $`G`$, since the translated cuts partition the circle into that many open arcs and singleton endpoints. Equal words in (15) force equal preceding states. The difference has real size $`O(H\lambda^{-h})`$ from the recurrence and conjugate size $`O(H)`$, so its integer norm vanishes for large $`C`$. Conversely, suppose two states are equal and at least $`v\ge h`$ more inputs are available after each. Expanding the next $`v`$ inputs and dividing by $`A_i`$ shows that a discrepancy of the first digits would require

```math
1\le W/(\lambda-1)+O(H^2\lambda^{1-v}),
```

since $`|A_i|\ge1/H`$ by its norm. This is impossible for sufficiently large $`C`$. The next states therefore agree too. Pigeonholing among the first $`O(h)`$ starts and iterating gives a period $`p=O(h)`$ for the sampled $`G`$ on at least half the interval once $`N/h`$ is large enough. For any prescribed finite bound on $`m`$, equality at shifts $`mp`$ then holds on a common subinterval of length at least $`c_2 N`$, say $`c_2=c_0/8`$, by increasing the required ratio $`N/h`$.

We use the elementary continued-fraction facts that a convergent with denominator $`Q`$ and successor $`Q^+`$ has error in nearest-integer distance between $`1/(Q+Q^+)`$ and $`1/Q^+`$, and that all smaller positive denominators than $`Q^+`$ have error at least this convergent error. Thus under (8), bounded type and (13), respectively,

```math
Q_i\gg N^{1/(1+a)},\qquad Q_i\gg N,\qquad
Q_i\gg N/(\log(2N))^u. \tag{16}
```

Any $`Q_i`$ consecutive points form a net with gaps at most $`3/Q_i`$ by comparison with the rational grid. On it $`\Delta_{mp\theta_i}G`$ vanishes. Each open arc of constant nonzero value has length at most the mesh. There are boundedly many arcs, and singleton exceptions have measure zero. Hence $`\|\Delta_{mp\theta_i}G\|_1\le C_4/Q_i`$ with $`C_4`$ independent of $`m`$.

Ensure $`Jp\lt Q_i`$ in (14). Best approximation at the preceding convergent gives $`\|kp\theta_i\|>1/(2Q_i)`$ for $`1\le k\le J`$. Fix $`T_1>2JC_4`$. If all these distances exceed $`T_1/Q_i`$, take $`m=1`$. Otherwise for an offending $`k_0`$ put $`m=b k_0`$ with fixed integer $`b>2T_1`$. For large $`N`$,

```math
T_1/Q_i\lt kb\|k_0p\theta_i\|\le JbT_1/Q_i\lt1/2
\quad(1\le k\le J),
```

so the middle expression is $`\|kmp\theta_i\|`$. Section 4.1 gives closeness of $`G`$ to a constant. Remove its differences successively. Each intermediate difference has zero mean, so it has small norm, and the shifts being removed have the separation needed in Section 4.1. In (8) and (13) this follows from (16) and the strict exponent gap. In bounded type choose $`T_0`$ sufficiently large. The constants are selected in order, first the interval fraction and mesh bound uniform over either convergent choice, then the finite multiple bound and separation factors, finally $`C_2`$ and the large-$`N`$ threshold. This proves (14). Formula (16) gives the last assertion by inversion, using $`\log(2+F(h))\asymp\log(2+h)`$ in the metric case.


### 4.3. From states to linear forms and matches

**Proof of Theorem 3.** Choose $`w`$ nearest to $`\sum_i A_i\beta_i-t\lambda`$ and put $`e_0=\sum_i A_i\beta_i-t\lambda-w`$. Start the recurrence at $`w+t\lambda`$ with labels $`f_i`$. After $`m=\lceil\log_\lambda\max(1,|t|)\rceil`$ steps the conjugate is $`O(H)`$ and stays so, by contraction from $`O(H+|t|)`$. The real state at time $`j`$ is the weighted tail rescaled to start at $`\lambda^{-1}`$, minus $`\lambda^j e_0`$. If $`\lambda^{m+N}|e_0|\le1`$, the next $`N+1`$ states starting at $`m`$ satisfy (12). For $`N`$ just above a sufficiently large multiple of $`F(\log H)`$, Lemma 2 contradicts the positive distance of any active label from constants. We may enlarge the multiple for small heights. Since $`\lambda^m\le\lambda\max(1,|t|)`$, this proves (9).

For the digit tests it suffices to find a bounded stream $`u_j`$ which through $`N`$ is a sum of step labels with weights $`3^{i-1}`$, and $`z\in K`$ satisfying

```math
\left|s\sum_{j\ge1}u_j\lambda^{-j}-z\right|\ll_M s\lambda^{-N},
\qquad |z|+|z'|\ll_M s,\qquad D_0z\in\mathcal O_K \tag{17}
```

for a fixed positive integer $`D_0`$. Indeed start at $`D_0z`$ with $`A_i=D_0s3^{i-1}`$. The real tail and error bound give (12) and conjugate contraction controls the other embedding. Here $`H\asymp_M 2s`$.

For a forward match let $`U_k,V_k`$ denote the tails of the $`b`$ and $`a`$ streams after index $`k`$, rescaled to begin at $`\lambda^{-1}`$. Then $`C_k=V_k-sU_k`$ starts at $`-a_0`$ and

```math
C_{k+1}=\lambda C_k-a_{k+1}+s b_{k+1}.
```

Thus $`C_k\in\mathcal O_K`$ and both embeddings are $`O_M(s)`$, by the tails and contraction since $`|a_0|\le s|\beta|+M/(\lambda-1)`$. Take

```math
u_j=b_{m+d+j}-\sigma b_{m+j},\quad
z=c/(\lambda-1)-C_{m+d}+\sigma C_m,\quad N=L.
```

The match gives (17) by summing, with $`|c|\le2M`$. The component labels are $`g_i(t)=f(t+d\theta_i)-\sigma f(t)`$. Whenever (14) applies they are constant off sets of measure $`O(1/Q_i)`$ by integrality. For large $`N`$ the map $`v\mapsto\sigma v+k_i`$ must therefore send each of the three labels to a label, since each has measure at least $`1/6`$. It permutes them by injectivity. Corresponding masses differ by at most the exceptional measure. The distinct masses differ by at least $`1/6`$, forcing the identity. Thus $`\sigma=1`$ and the symmetric difference of the half-circle with its translate gives

```math
2\|d\theta_i\|\ll 1/Q_i. \tag{18}
```

For a reflection take $`\gamma=1`$ for positive sign and $`\gamma=\sqrt D`$ for negative sign, so $`\gamma'=\sigma\gamma`$. For a bounded integer stream $`c_j`$, zero at nonpositive indices, write $`X=\sum_{j\ge1}c_j\lambda^{-j}`$. Reducing each earlier digit by the integer trace of $`\gamma\lambda^{n-j}`$ gives

```math
\mathop{\mathrm{Tr}}(\gamma\lambda^n)X\equiv
\gamma c_n+\gamma\sum_{j\ge1}(c_{n+j}-\sigma c_{n-j})\lambda^{-j}
+\gamma'\lambda^{-n}X\pmod1.
```

For $`e=1`$ add the equation at $`n+1`$. Write $`E_j(c_\bullet)=c_{n+j}-\sigma c_{n+e-j}`$. The combined stream is $`E_j+e E_{j+1}`$ with central terms $`c_n+e c_{n+1}`$ outside the stream. For the $`a`$ digits this stream equals $`(1+e)c`$ through $`N=L-e`$. Subtract $`s`$ times the identity for $`b`$ from that for $`a`$. The left sides agree modulo 1 by integrality of $`a_0`$. Since $`n\ge L`$, the last terms are $`O_M(s\lambda^{-N})`$. This proves (17) with

```math
u_j=E_j(b)+e E_{j+1}(b),\qquad
z=k/\gamma+a_n+e a_{n+1}-s(b_n+e b_{n+1})+(1+e)c/(\lambda-1)
```

for an integer $`k=O_M(s)`$ by the bounds on the reduced expressions. Both denominators clear uniformly, and the formula bounds the conjugate. The case $`L\le1`$ is immediate.

Set $`v_i=2x_i+(2n+e)\theta_i`$ and $`G_i(t)=f(t)-\sigma f(v_i-t)`$. Through $`N`$ the label is $`G_i(t)+eG_i(t+\theta_i)`$ at $`t=x_i+(n+j)\theta_i`$, with diameter at most 8. When $`e=1`$, the difference of this label at shift $`\theta_i`$ is $`\Delta_{2\theta_i}G_i`$. If (14) holds, Section 4.1 applied with this fixed irrational shift makes $`G_i`$ close to a constant too. For $`e=0`$ this follows directly. The same mass argument forces $`\sigma=1`$ and almost complete agreement under reflection. Yet a reflection preserving the three distinct arcs up to null sets would fix their three different midpoints, while a circle reflection has just two fixed points. The disagreement measure is continuous in $`v_i`$ by translation continuity of interval indicators. Its compact minimum is strictly positive. This contradicts (14) for large $`N`$. The reflection conclusion depends on the chosen partition. A single marked interval does have a reflection symmetry.

These contradictions bound reflection radii and negative-sign lengths by the height term. For a longer positive-sign match use (18) for all coordinates and (16) at $`N=L`$. The joint lower bound gives (10). Almost everywhere (13) and

```math
\max_i\|q\theta_i\|\gg(q(\log(2q))^u)^{-1/r}
```

hold by the first Borel–Cantelli lemma. For denominator $`q`$ the three bad volumes are bounded respectively by constants times $`1/(q(\log(2q))^u)`$, $`q^{-3/2}`$ and $`1/(q(\log(2q))^u)`$. Intersect over a sequence $`u\downarrow1`$. Inverting the bound on $`L/(\log(2L))^u`$ from (18) gives (11).

### 4.4. Very good approximations without long repeats at a fixed multiplier

Intersect the full-measure sets in Theorems 2 and 3. For each tuple in the intersection and every phase choice, $`\sqrt D,\beta_1,\ldots,\beta_r,\beta`$ satisfy (5) together. The digits $`b_n`$ are themselves greedy, since every rescaled tail is at most $`B/(\lambda-1)\lt1`$. At each fixed positive integer multiplier $`s`$, (11) bounds all forward lengths by $`O_{s,u}(d^{1/r}(\log(2d))^{u(1+1/r)}+1)`$ in the greedy expansion, and the reflection radii are bounded. Thus the surplus $`L-d/2`$ is bounded at every fixed $`s`$ despite the simultaneous approximations. The dependence on $`s`$ will matter in Section 6.

## 5. An intersection with bounded type

**Theorem 4.** Fix $`0\lt\eta\lt1/2`$, $`1/r\lt\tau\lt1`$ and $`\epsilon>0`$. There is a family of slope tuples of Hausdorff dimension at least $`r-\epsilon`$, each coordinate badly approximable, such that for **every** phase choice the following hold.

* The values $`1,\beta_1,\ldots,\beta_r`$ are linearly independent over the algebraic numbers. In particular $`\beta`$ is transcendental. It has finite irrationality exponent.
* For $`v=(1,\beta_1,\ldots,\beta_r)`$ the coordinates of $`(v,\sqrt D\,v,\beta)`$ simultaneously satisfy $`\|Qz\|\le Q^{-1+\eta}`$ for infinitely many integers $`Q`$. In particular the Littlewood product for $`\sqrt D,\beta`$ is at most $`Q^{-1+2\eta}`$ there.
* Theorem 3 gives a polynomial lower bound in $`H`$ in (9), the forward length bound $`O_M(d^\tau+\log(2s))`$ and reflection radius bound $`O_M(\log(2s))`$. In particular at every fixed multiplier the forward lengths grow sublinearly in the shift and reflection radii are bounded.

**Proof.** For the prescribed three-interval partition, (6) at one fixed $`R`$ holds with constants independent of slopes and phases whenever (3) holds at the required accuracy. Use the two floor differences for the two thresholds, with the same increments canceling within each. The continued digits remain in $`[0,2]`$ per component, and the error is $`O(\lambda^{-(m+L)})`$. The height estimate uses just the prefix and one period and one geometric denominator per component. Form the entire list $`(v,\sqrt D\,v,\beta)`$ in the quadratic field approximations (6) before converting to rational approximations. Its fixed linear combinations preserve both bounds, and the approximation to $`\beta`$ is the merged continued word. Choose $`R`$ sufficiently large for $`Q^{-1+\eta}`$ in Section 3.3 and $`cR>3C+4`$ in (6), and then an integer $`A>20(C_R+3)`$.

Start with the empty continued-fraction prefix and $`N_0=1`$. At stage $`j`$ the denominator is in $`[N_j,2N_j)`$. Append $`A`$, then choose freely the canonical finite word for a reduced fraction in $`(0,1)`$ of denominator in $`[M,2M)`$ with last digit at least two. Here $`M`$ is a large fixed integer independent of the digit bound in Theorem 3. There are $`b\gg M^2`$ such choices by Section 3.1. They are prefix-free because a proper extension ending with a digit at least two at least doubles the denominator. Appending a word of denominator $`q`$ multiplies the current denominator by at most $`2q`$ by the continued-fraction matrix product. The resulting denominator is at most

```math
N_{j+1}=8(A+1)MN_j.
```

Append ones until first reaching this threshold. A step by one increases the denominator by a factor less than two here. All digits are bounded by $`2M+A`$. Each marked prefix with denominator $`d`$ has next digit $`A`$, so its convergent error is less than $`1/(A d^2)`$. This supplies (3) at the **fixed** accuracy needed at $`R`$, infinitely often. Arbitrary accuracy in (3) is impossible for a bounded-type slope.

The stage $`j`$ cylinders have disjoint interiors and lengths between $`1/(8N_j^2)`$ and $`1/N_j^2`$ by the formula $`1/(d(d+d_{\mathrm{prev}}))`$. Give every child equal mass. For $`N_{j+1}^{-2}\lt t\le N_j^{-2}`$ an interval of length $`t`$ meets boundedly many stage $`j`$ cylinders of mass $`b^{-j}`$ each. This gives a bound $`O_{A,M}(t^\sigma)`$ with $`\sigma=\log b/(2\log(8(A+1)M))`$. The product measure gives dimension at least $`r\sigma`$. Take $`M`$ large enough that this exceeds $`r-\epsilon`$, $`r-1`$ and $`(r+1)/(1+\tau)`$. Remove rational dependence with 1, a countable union of hyperplanes, and tuples with $`\max_i\|d\theta_i\|\le d^{-\tau}`$ infinitely often. The latter limsup has dimension at most $`(r+1)/(1+\tau)`$ by summing powers of the diameters of $`O(d^r)`$ boxes of side $`2d^{-1-\tau}`$ at each $`d`$. These removals preserve the dimension bound. Theorems 1 and 3 and the fixed-accuracy conversion now give all assertions except finite irrationality exponent.

Write $`\beta_j^*`$ for the continued approximation at $`N_j`$. It has an eventually periodic integer word $`b_i^*`$ in $`[0,B]`$. This uses existence of a common multiple of the periods only to infer periodicity. It does not enter the height estimate. For large $`j`$ the value is positive by convergence to $`\beta>0`$ and less than 1 by the digit bound. Extend the periodic part after $`m`$ to a two-sided periodic stream $`e_i`$. Conjugating the geometric series of the pure periodic word gives

```math
(\beta_j^*)'=\sum_{i=1}^{m}(b_i^*-e_i)\lambda^i-\sum_{i\le0}e_i\lambda^i.
```

Indeed for period $`p`$ the conjugated sum of the positive indices is $`\sum_{i=1}^p e_i\lambda^i/(1-\lambda^p)`$, the negative of the sum over nonpositive indices. With no positive-index discrepancy the conjugate is nonpositive. At a last discrepancy $`i`$ its magnitude is at least $`\lambda^i(1-B/(\lambda-1))>1`$. Thus $`\beta_j^*`$ is irrational.

For $`p/q\in[-1,2]`$ use (6) and the nonzero integer norm of $`q(u+v\sqrt D)-sp`$. The conjugate has size $`O(qe^{CU_j})`$ where $`U_j=m_j+N_j`$, and the real value is $`qs(\beta_j^*-p/q)`$. Hence

```math
|\beta_j^*-p/q|\gg q^{-2}e^{-2CU_j}.
```

Choose the first $`j`$ with $`N_j\ge\log q`$. For large $`q`$ we have $`\log q\le U_j\le (1+R)^J8(A+1)M\log q`$. The approximation error in (6) is less than half this separation by the choice of $`R`$. Thus $`|\beta-p/q|\gg q^{-C'}`$ for a finite constant, proving the claim. The dimension assertion concerns the slopes. No conclusion about bounded partial quotients of $`\beta`$ follows.


## 6. Two metric laws for integer multiples

For real $`y`$ start at $`y_0=\{y\}`$ and take greedy digits $`a_j=\lfloor\lambda y_{j-1}\rfloor`$, $`y_j=\lambda y_{j-1}-a_j`$. The digits lie in $`[0,T-1]`$. In this expansion define the following suprema, including zero and allowing infinity.

* $`Z(y)`$ is the longest run of zeros or of the digit $`T-2`$.
* $`P(y)`$ is the largest ordinary palindrome radius in (7), allowing either parity.
* $`R(y)`$ is the supremum of $`L-d/2`$ over all forward matches in (7), with both signs and all integer translations. Write $`R_0(y)`$ for the restriction to $`\sigma=1,c=0`$.

**Theorem 5.** For each prescribed nondecreasing sequence $`w_n\ge1`$ indexed by positive integers, put $`n(s)=\lfloor\log_2\log_\lambda s\rfloor`$ for large positive integers $`s`$. For almost every tuple of slopes, simultaneously for every phase choice,

```math
\limsup_{s\to\infty}
\frac{Y(s\beta)}{(\log_\lambda s)w_{n(s)}}=
\begin{cases}
0&\displaystyle\sum_{n\ge1}w_n^{-k}\lt\infty,
\\ +\infty&\displaystyle\sum_{n\ge1}w_n^{-k}=\infty,
\end{cases}
\qquad
k=
\begin{cases}
r & Y=Z,\ P,
\\ r-1 & Y=R_0,\ R .
\end{cases} \tag{19}
```

The null set can depend on the prescribed sequence. Upper bounds are uniform in the phases. Each divergent conclusion admits a common subsequence of multipliers for all phases, although positions can vary. The upper bounds for the match tests hold for every fixed digit bound and all such representations. The divergence claims concern greedy expansions.

For example $`w_n=n^{1/(r-1)}`$ gives zero for the normalized runs and infinite limsup for the normalized ordinary return surplus. Along an unbounded sequence of the same multipliers these two statistics therefore separate. A long ordinary return need not come from a long constant block.

### 6.1. Runs and quadratic approximations

The quadratic greedy run test was previously described in the [public discussion of Erdős 495](https://github.com/1337isnot1337/solved-conjectures/issues/392#issuecomment-8080675213). We include the proof to fix the normalization used below.

Write $`H_t=\max(1,|t|)`$, $`\rho_0=1-1/\lambda`$ and $`D_\lambda(y)=\inf_{t\in\mathbb Z}H_t\|y-t\lambda\|`$. Then

```math
D_\lambda(y)\asymp_\lambda\lambda^{-Z(y)}, \qquad \lambda^{-\infty}=0. \tag{20}
```

To see one direction, after $`m`$ digits extend a run of length $`L`$ forever. The value so obtained for the fractional part belongs to $`\mathbb Z[\lambda]`$ because $`\lambda^{-1}=T-\lambda`$ and $`(T-2)/(\lambda-1)=\rho_0`$. Its conjugate is $`O(\lambda^m)`$, so its coefficient of $`\lambda`$ is $`O(\lambda^m)`$ by subtraction of embeddings. Its error is $`O(\lambda^{-m-L})`$, proving the upper bound on $`D_\lambda`$.

Conversely write $`\{y\}=w+t\lambda+e`$ for integers $`w,t`$ with $`|e|=\|y-t\lambda\|`$. The states $`z_j=y_j-\lambda^j e`$ belong to $`\mathbb Z[\lambda]`$ by the digit recurrence. On the consecutive interval where $`\lambda^j\ge C H_t`$ and $`\lambda^j|e|\le\epsilon_0`$, for fixed sufficiently small $`\epsilon_0>0`$ and large $`C`$,

```math
-\epsilon_0\le z_j\le1+\epsilon_0,\qquad
-U_0-\epsilon_0\le z_j'\le\epsilon_0,\qquad
U_0=(T-1)/(1-1/\lambda).
```

Indeed the initial conjugate is $`O(H_t)`$ and the conjugated digit prefix lies in $`[0,U_0]`$. Since $`1+U_0\lt2(\lambda-1/\lambda)`$ at these bases, $`(z_j-z_j')/(\lambda-1/\lambda)`$ is 0 or 1. Taking $`\epsilon_0\lt1/(2\lambda)`$ leaves only $`0,1,\rho_0`$ in the real interval. In the recurrence $`z_{j+1}=\lambda z_j-a_{j+1}`$ within this list, zero stays zero, 1 goes to $`\rho_0`$ and $`\rho_0`$ stays there. The digits are respectively $`0,T-1,T-2`$. The interval thus gives

```math
Z(y)\ge-\log_\lambda(H_t|e|)-O_\lambda(1)
```

with the infinite case understood by taking every finite length. If the interval is empty the right side is bounded above by a constant before the additive loss. This proves (20).

In particular a uniform positive lower bound for $`sD_\lambda(s\beta)`$ would require $`Z(s\beta)\le\log_\lambda s+O(1)`$. A polynomial lower bound with unknown exponent in (9) gives only $`Z(s\beta)\le C\log_\lambda s+O(1)`$. The difference persists in Theorem 4. For any prescribed $`A>0`$ one may choose its family so that $`Z(s\beta)>A\log_\lambda s`$ infinitely often. Indeed write $`\lambda=a+b\sqrt D`$ with $`b>0`$ and (6) for $`\beta`$ with denominator $`l`$ and numerator $`u+v\sqrt D`$. For $`s=bl`$ the number $`s\beta`$ differs from $`bu-av+v\lambda`$ by $`O(s e^{-cRU})`$, so

```math
D_\lambda(s\beta)\ll e^{(2C-cR)U},\qquad \log s\le CU+O(1).
```

Take $`R`$ sufficiently large **before** constructing the bounded-type family. Formula (9) on the coefficient vector $`s3^{i-1}`$ forces $`s\to\infty`$ since each fixed multiplier has positive infimum. Equation (20) gives the assertion. For one fixed bounded-type tuple the ratio remains bounded.

### 6.2. Convergence in Theorem 5

Work on the full-measure set (13) with a fixed $`u>1`$. For positive integers $`C_1,C_2`$ call coordinate $`i`$ good at scale $`n`$ if

```math
\|q\theta_i\|>C_2/(2^n w_n)\qquad(1\le q\le C_1 2^n). \tag{21}
```

The complementary event has measure at most $`2C_1 C_2/w_n`$ by the union bound. Product measure across coordinates gives failure probabilities $`O(w_n^{-r})`$ for having no good coordinate and $`O(w_n^{-(r-1)})`$ for having fewer than two. In each corresponding convergent case Borel–Cantelli gives the required number at every sufficiently large $`n`$. Intersect over all $`C_1,C_2`$.

Fix rational $`\delta>0`$, take $`2^n\le\log_\lambda s\lt2^{n+1}`$ and let $`N=\lceil\delta 2^n w_n\rceil`$. Convergence forces $`w_n\to\infty`$, so $`N/\log s\to\infty`$. For (12) with $`H\asymp_M 2s`$, take $`C_1`$ large enough that $`C_1 2^n`$ exceeds the threshold $`C_2^{\mathrm{loc}}\log H`$ of Lemma 2, where $`C_2^{\mathrm{loc}}`$ denotes that lemma’s constant. For (21) choose $`C_2>2/(c_2\delta)`$. The last denominator $`Q_i`$ up to $`\lfloor c_2N\rfloor`$ has error below $`2/(c_2N)`$. Hence a good coordinate has $`Q_i>C_1 2^n`$. This conclusion persists at every larger sample size by monotonicity. All choices of constants are covered by the countable intersection.

With one good coordinate, the argument for (9) at this $`N`$ gives $`D_\lambda(s\beta)\gg\lambda^{-N}`$, since all coefficients $`s3^{i-1}`$ are active. Thus $`Z(s\beta)\le N+O(1)`$ by (20). For reflections with $`L-e\ge N`$ or negative-sign matches with $`L\ge N`$, apply (17) at length $`N`$. That coordinate alone contradicts Section 4.3. This also bounds ordinary palindromes. A run in any bounded representation itself contains a palindrome of radius at least half the run length rounded down.

With two good coordinates suppose $`L-d/2>N`$. Use the **full length** $`L`$ in Section 4.3. Both coordinates pass (14), and (18) gives $`\|d\theta_i\|\ll(\log(2L))^u/L`$ for both. This contradicts the pair bound in (13) since $`d\lt2L`$. Taking just $`N`$ samples would not control a large $`d`$. Let $`\delta`$ decrease to zero through rationals to get the convergent halves of (19). Countable intersection handles every integer digit bound.

### 6.3. Simultaneous events at varying scales

For positive integers $`N`$ and real $`v\ge1`$ let $`E(N,v)`$ consist of the intervals of radius $`c_*/(N^2 v)`$, $`c_*=1/100`$, about reduced fractions of denominators $`N\le q\lt2N`$ inside $`(0,1)`$. They are disjoint. For every fixed positive-length interval $`I`$ in $`(0,1)`$ and all large $`N`$, Section 3.1 and separation give

```math
|E(N,v)\cap I|\asymp |I|/v.
```

The constants are absolute once $`N`$ is sufficiently large for $`I`$. For $`M\ge2N`$, $`w\ge v`$ a later interval centered at $`b/d`$ meeting the earlier one about $`p/q`$ must have

```math
1\le |pd-bq|\le 8 c_*M/(Nv).
```

The determinant cannot vanish because the reduced denominator ranges are disjoint. For each signed determinant, $`d`$ is restricted to one residue class modulo $`q`$, giving $`O(M/N)`$ choices and fixing $`b`$. Thus each earlier interval meets $`O(M^2/(N^2 v))`$ later intervals, valid also when the determinant bound is below 1. Only $`O(|I|N^2)`$ earlier intervals meet $`I`$. Multiplying by the later lengths yields

```math
|I\cap E(N,v)\cap E(M,w)|\ll |I|/(vw). \tag{22}
```

Use one event in each coordinate, allowing different scales with at least doubling in each coordinate and nondecreasing weights there. If $`p_n`$ is the product of the reciprocals of the weights at stage $`n`$ and $`\sum_n p_n=\infty`$, the product events occur infinitely often almost everywhere. Indeed inside any fixed box $`B_0`$ their measures are comparable to $`|B_0|p_n`$ and off-diagonal intersections at most $`C|B_0|p_np_m`$. For the sum of indicators in a finite tail, the second moment is at most $`C'|B_0|(\sum p_n+(\sum p_n)^2)`$. Cauchy–Schwarz gives a fixed positive fraction of the box in every sufficiently extended tail union. Pass to the decreasing limit and use Lebesgue density. No independence between scales is assumed.

### 6.4. Divergence for runs and palindromes

Let $`c_r=\lceil\log_2(2r)\rceil`$ and set $`N=2^n`$, $`v_n=A w_{n+c_r}`$ for a sufficiently large positive integer $`A`$. If $`\sum w_n^{-r}`$ diverges, Section 6.3 gives infinitely many simultaneous occurrences of $`E(N,v_n)`$ in all coordinates. Choose the corresponding reduced fractions of denominators $`q_i`$ independently of phases.

Up to $`Nv_n+2N`$ the displacement of the $`i`$th rotation from its rational model is at most $`3c_*/N`$. For each cut only one residue modulo $`q_i`$ can reach it by this displacement. On that residue the movement is monotone and, since the endpoints are consistently half-open, there is at most one failed comparison at shift $`q_i`$ per cut. One of $`3r+1`$ consecutive disjoint windows of length

```math
L=\lfloor Nv_n/(3r+1)\rfloor
```

avoids every failure. Write it as $`(m,m+L]`$. Choose $`A`$ so the periods fit. Complete each label periodically after $`m`$ with its own period $`q_i`$, giving $`\beta^*`$ with $`|\beta-\beta^*|\ll\lambda^{-m-L}`$. The continued tail of component $`i`$ is

```math
\lambda^{-m}
\frac{\sum_{j=1}^{q_i} f(x_i+(m+j)\theta_i)\lambda^{q_i-j}}
{\lambda^{q_i}-1}.
```

Its conjugate is $`O(\lambda^m)`$ since the conjugate numerator inside the fraction is bounded and the conjugate denominator stays away from zero. The same estimate holds for the prefix.

Use the positive integer

```math
s=\left|\mathop{\mathrm{N}}_{K/\mathbb Q}\prod_i(\lambda^{q_i}-1)\right|
=\prod_i\lambda^{q_i}(1-\lambda^{-q_i})^2.
```

As $`\lambda`$ is a unit in $`\mathbb Z[\lambda]`$, we have $`s\beta^*\in\mathbb Z[\lambda]`$ regardless of $`m`$. Its coefficient of $`\lambda`$ has size $`O(s\lambda^m)`$ by subtraction of embeddings. Hence

```math
D_\lambda(s\beta)\ll s^2\lambda^{-L},\qquad
Z(s\beta)\ge L-2\log_\lambda s-O(1). \tag{23}
```

Here the cost of a late prefix cancels from the product. This cancellation does not replace the growing windows in the rational approximation proof in Section 3.

We have $`\log_\lambda s\asymp_r N`$ and $`\log_\lambda s\le2rN`$, whence $`n(s)\le n+c_r`$. Dividing (23) by the denominator in (19) gives a lower bound $`c'_r A-2-o(1)`$ with positive $`c'_r`$ independent of $`A`$. A run gives palindrome radius at least $`(Z-1)/2`$. Intersect the full-measure sets for arbitrarily large integers $`A`$ and select increasing multipliers. The shift in $`w`$ covers abrupt jumps, and the large factor covers bounded sequences. These multipliers are independent of the phases.

The divergence proof for runs also works with a single component at the same base. In particular taking $`w_n=\max(1,(n\log(2n))^{1/r})`$ gives infinite limsup for runs divided by

```math
(\log_\lambda s)\big(\log\log s\,\log\log\log s\big)^{1/r}.
```

For the one-component application use $`w_n=\max(1,n\log(2n))`$ and replace $`r`$ by 1 only in the run construction, keeping the same large base. This makes no assertion about a one-component return law. The resulting run bound and (20) rule out replacing $`F(h)`$ by $`h\log(2+h)`$ in (9) almost everywhere for arbitrary coefficient vectors, by activating just that coordinate at integer coefficient $`s`$. This argument gives no such obstruction for the vector with all coefficients $`s3^{i-1}`$.


### 6.5. Passing an uncleared period through greedy digits

We need one more elementary estimate. Suppose $`|\lfloor x\rfloor|\ll s`$ and there is a real $`x^*`$ with

```math
(\lambda^d-1)x^*\in\mathbb Z[\lambda],\qquad
|((\lambda^d-1)x^*)'|\ll s\lambda^m,\qquad
|x-x^*|\ll s\lambda^{-m-L}. \tag{24}
```

Here $`m\ge0`$, $`d\ge1`$ are integers. For large $`L`$, if $`d\le L/100`$ and $`L\ge100(\log_\lambda s+C_0)`$ with sufficiently large fixed $`C_0`$ depending on the base and the implicit constants, then $`R_0(x)\ge L/50`$.

**Proof.** Let $`y_j`$ be the greedy remainders of $`\{x\}`$ with digits $`a_j`$. Set

```math
e_j=(\lambda^d-1)\lambda^j(x-x^*),\qquad
u_j=y_{j+d}-y_j-e_j.
```

The prefix formula for $`y_j`$ gives $`u_j\in\mathbb Z[\lambda]`$ by (24), and

```math
u_{j+1}=\lambda u_j-(a_{j+d+1}-a_{j+1}).
```

Take integer $`C_0`$ large and put $`a=\lceil\log_\lambda s\rceil+C_0`$. On the state interval $`I=[m+a,m+L-d-a]`$ the errors satisfy $`|e_j|\le\epsilon_0`$ for a sufficiently small fixed $`\epsilon_0`$. In the conjugate expression the contribution from (24) is $`O(s\lambda^{m-j})`$ and that from the integer part is $`O(s\lambda^{-j})`$. Each conjugated prefix lies in $`[0,U_0]`$, so their **difference** has magnitude at most $`U_0`$. Therefore $`|u_j|\le1+\epsilon_0`$ and $`|u'_j|\le U_0+\epsilon_0`$. The strict inequality of Section 6.1 forces the coefficient of $`\lambda`$ to be $`0,\pm1`$. The real bound then leaves

```math
0,\quad \pm1,\quad \pm\rho_0,\quad\pm1/\lambda .
```

If $`u_j=\pm1`$ occurs in the first half of $`I`$, one of the two remainders is at most $`|e_j|`$. It gives zero digits through the end of the interval because $`\lambda^{k-j}|e_j|=|e_k|\le\epsilon_0\lt1`$ there. This supplies a long ordinary match at distance one.

Otherwise, within the first half reduce $`\lambda u_j`$ modulo one in the remaining list. Zero stays zero, $`\pm1/\lambda`$ goes to zero, and $`\pm\rho_0`$ stays there or goes to $`\mp1/\lambda`$. Thus at most two transitions intervene between at most two constant stretches. Since $`|I|\ge0.9L`$ for large $`L`$, one stretch has at least $`L/5`$ internal transitions. At zero this is an ordinary match at shift $`d`$. At $`\pm\rho_0`$ the digit differences are $`\pm(T-2)`$ because $`(\lambda-1)\rho_0=T-2`$. The larger digits form a block in $`\{T-2,T-1\}`$. Immediately after $`T-1`$ the greedy remainder is less than $`\rho_0`$. Since $`\lambda\rho_0=T-2+\rho_0`$, subsequent digits constrained to be at least $`T-2`$ must then equal $`T-2`$ and keep the remainder below $`\rho_0`$. There is at most one $`T-1`$ in the block. A constant run of at least half its length minus one gives a match at distance one. After the losses of one digit for a run and $`d/2`$ or $`1/2`$ for the shift, all cases give $`R_0(x)\ge L/50`$.

### 6.6. Divergence for returns

Suppose $`\sum_n w_n^{-(r-1)}=\infty`$. Take $`K_0>1000(3r+1)`$ integral and keep $`N=2^n`$, $`v_n=A w_{n+c_r}`$. In the first $`r-1`$ coordinates impose $`E(N,v_n)`$. In the last impose

```math
E(M_n,K_0),\qquad M_n=\lfloor Nv_n/K_0\rfloor.
```

For all large $`n`$ these last scales at least double. By (22) and the product argument with $`p_n=v_n^{-(r-1)}/K_0`$ the simultaneous event occurs infinitely often almost everywhere. Denote its last denominator by $`d\in[M_n,2M_n)`$. Up to $`Nv_n+2M_n`$ the last displacement is at most $`3c_*/M_n`$ for large $`n`$, since $`Nv_n\lt K_0(M_n+1)`$. Each cut therefore again costs at most one failed comparison.

The same window construction gives $`L=\lfloor Nv_n/(3r+1)\rfloor`$, with $`d\le L/100`$, and the same real error and conjugate bound for the periodic completion $`\beta^*`$. Choose $`A`$ so large that all periods fit. Use only the first $`r-1`$ factors in

```math
s=\left|\mathop{\mathrm{N}}_{K/\mathbb Q}\prod_{i\lt r}(\lambda^{q_i}-1)\right|.
```

Then $`\log_\lambda s\asymp_r N`$, $`n(s)\le n+c_r`$, and $`L\ge100(\log_\lambda s+C_0)`$ for sufficiently large $`A,n`$. Multiplying $`s\beta^*`$ by $`\lambda^d-1`$ clears the remaining denominator and the additional conjugate factor has absolute value below 1. Thus (24) holds for $`x=s\beta`$ and $`x^*=s\beta^*`$ with constants independent of $`A,n`$ and the phases. We obtain $`R(s\beta)\ge R_0(s\beta)\ge L/50`$. After normalization the lower bound grows at least proportionally to $`A`$. Countable intersection over large integers $`A`$ gives divergence uniformly over the phases and finishes Theorem 5.

## 7. Scope

The common scale in Theorem 2 pays for separate geometric denominators. The estimate in Lemma 2 recovers one rotation from a short word in a bounded recurrence. Theorem 5 uses these facts in opposite directions. One well-distributed coordinate excludes a long constant run. Two exclude a long return at a shift smaller than twice its length. In the lower construction for returns the multiplier clears all but one geometric denominator.

The positive Littlewood conclusions in this paper come directly from simultaneous rational approximations. No converse for arbitrary pairs is used. In $`K=\mathbb Q(\sqrt2)`$ the field of Theorem 2 excludes $`\sqrt3`$, and in Theorem 4 the second coordinate is transcendental. Controlling repeats separately for each fixed multiplier cannot supply a uniform bound with the exact coefficient of $`\log_\lambda s`$ in Section 6.1. None of these arguments settles the case of two arbitrary badly approximable numbers.

## References

**[E]** P. Erdős, *Some unsolved problems* (1961), I.34, equation (I.34.1), printed p. 238. <https://old.renyi.hu/~p_erdos/1961-22.pdf#page=18> · Problem index <https://www.erdosproblems.com/495>

**[U]** J. Schleischitz, *Disproof of the uniform Littlewood conjecture*, equations (1)–(2) and Theorem 1.1. <https://arxiv.org/pdf/2603.12611#page=1> · <https://arxiv.org/pdf/2603.12611#page=2>

**[K]** P. Kebis, F. Luca, J. Ouaknine, A. Scoones and J. Worrell, *On Transcendence of Numbers Related to Sturmian and Arnoux-Rauzy Words*, ICALP 2024, article 144, Theorems 4 and 8(1). <https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.144/LIPIcs.ICALP.2024.144.pdf#page=6> · <https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.144/LIPIcs.ICALP.2024.144.pdf#page=13> · First version with explicit coefficient field <https://arxiv.org/html/2405.05279v1#Thmtheorem8>

**[L]** F. Luca, J. Ouaknine and J. Worrell, *Transcendence of Sturmian Numbers over an Algebraic Base*, Theorem 6. <https://arxiv.org/pdf/2308.13657#page=6>

**[R]** F. Luca, J. Ouaknine and J. Worrell, *On the transcendence of a series related to Sturmian words*, equations (1)–(4) and Theorem 1(i). <https://arxiv.org/pdf/2204.08268v2#page=3> · <https://arxiv.org/pdf/2204.08268v2#page=4>

**[H]** F. Luca, J. Ouaknine and J. Worrell, *Transcendence of Hecke–Mahler series*, Bulletin of the London Mathematical Society (2025), Theorem 1, Definition 5 and Theorem 6. <https://doi.org/10.1112/blms.70033>

**[M]** D. W. Masser, *Algebraic independence properties of the Hecke–Mahler series*, Quarterly Journal of Mathematics 50 (1999), 207–230. <https://doi.org/10.1093/qjmath/50.198.207> The common-point statement used for comparison is given by B. Adamczewski and C. Faverjon, *Mahler’s method in several variables II*, Theorem 7.3. <https://arxiv.org/pdf/1809.04826#page=35>

**[S]** H. P. Schlickewei, *The p-adic Thue–Siegel–Roth–Schmidt theorem*, Archiv der Mathematik 29 (1977), 267–270. For the precise number-field version and height normalization used here see Y. Bilu, *The many faces of the Subspace Theorem*, Theorem 2.5 and reference 54. <https://arxiv.org/pdf/0907.2098#page=5> · <https://arxiv.org/pdf/0907.2098#page=6> · <https://arxiv.org/pdf/0907.2098#page=32>

**[F]** K. Senthil Kumar, R. Thangadurai and M. Waldschmidt, *Liouville numbers, Liouville sets and Liouville fields*, Theorem 1. <https://arxiv.org/pdf/1312.7151#page=2>

**[V]** K. Senthil Kumar, *Liouville Fields, Mahler Fields and Schanuel’s Conjecture*, thesis, Definitions 3.3.1–2 and 3.4.1–2, Theorem 3.5.1. <https://www.hri.res.in/~libweb/theses/softcopy/senthil-kumar-math.pdf#page=74> · <https://www.hri.res.in/~libweb/theses/softcopy/senthil-kumar-math.pdf#page=75> · <https://www.hri.res.in/~libweb/theses/softcopy/senthil-kumar-math.pdf#page=76> · Related article <https://doi.org/10.1016/j.jnt.2015.02.017>

**[B]** Y. Bugeaud and M. Laurent, *Combinatorial structure of Sturmian words and continued fraction expansions of Sturmian numbers*, Corollary 2.5. <https://arxiv.org/pdf/2104.09239v1#page=7>

**[BL]** Y. Bugeaud and M. Laurent, *Transcendence and continued fraction expansion of values of Hecke–Mahler series*, Theorem 1.1 and Section 5. <https://arxiv.org/pdf/2203.12901#page=2> · <https://arxiv.org/pdf/2203.12901#page=3> · <https://arxiv.org/pdf/2203.12901#page=23>

**[A]** B. Adamczewski and Y. Bugeaud, *On the Littlewood conjecture in simultaneous Diophantine approximation*, Theorems 1 and 3. <https://arxiv.org/pdf/math/0511678v1#page=3> · <https://arxiv.org/pdf/math/0511678v1#page=4>
