# Finite fields, intersections and carries

We use the notation of [the construction](setup.md).

## 1. Parabola families

In $`K=\mathbb F_{p^e}`$, write $`q=|K|`$ and let $`\chi`$ be its quadratic character, extended by zero. For $`s=s_p`$ choose $`\tau\in K`$ so that the $`s`$ quantities $`u=\tau+i`$ are nonzero, no two sum to zero, and the following holds for every $`\lambda\ne0`$. Put

```math
 D_\lambda=\{(x,\lambda x^2/u):x\in K\setminus\{0\},\ u=\tau+i,\ 1\le i\le s\}.
```

Every nonzero vector has $`s^2+O(s^{3/2})`$ representations in $`D_\lambda+D_\lambda`$. Zero has none.

Here is the calculation adapted from [Cilleruelo, Ruzsa and Vinuesa, Section 3](https://arxiv.org/pdf/0909.5024#page=6). Scale the vertical coordinate to take $`\lambda=1`$. Temporarily allow a labelled zero on each curve. Completing the square for labels $`u=\tau+i,v=\tau+j`$ gives

```math
 1+\chi(uv)\chi((u+v)b-a^2)
```

representations of $`(a,b)`$. The sum of the error terms is bounded in absolute value by

```math
 \sum_r\left|\sum_{i+j=r}\chi((\tau+i)(\tau+j))\right|.
```

Over all $`\tau`$ its mean square is $`O(s^3+s^4/\sqrt q)`$. Indeed apply Cauchy–Schwarz over at most $`2s`$ values of $`r`$ and expand. Write the two pairs as $`(i,j)`$ and $`(k,l)`$. Bound a term trivially by one if they agree up to order, or if either pair is diagonal. This accounts for $`O(s^2)`$ terms in all. For instance, if $`i=j`$, then choosing $`i,k`$ fixes $`l=2i-k`$. In the remaining $`O(s^3)`$ terms the four shifts are distinct, since the two pairs have equal sums and any common entry would force agreement up to order. The quadratic-character Weil bound gives $`O(1/\sqrt q)`$ for each average. Deleting the $`O(s)`$ forbidden translates still permits the required choice. Removing labelled zeros costs at most $`2s`$ at a nonzero target. For zero, nonopposite denominators force both horizontal coordinates to vanish.

For the auxiliary set modulo $`\sigma^2`$, the same construction with $`e=1`$ and a sufficiently large **fixed** $`s`$ covers the plane after adding the origin, with bounded counts. Encode $`(a,b)`$ by $`[a]_\sigma+\sigma[b]_\sigma`$. Take both the image and its translate by $`-\sigma`$. The carry from the first digit is either zero or one, so the resulting set covers the cyclic group by sums. Guessing the two translates and the carry bounds the counts by eight times the plane bound. This is the finite carry correction used in [Astronage, Section 5](https://hexagonmath.org/pdf/2612.00888v1#page=6).

## 2. A simultaneous choice of scalar coefficients

Consider any two stages at comparable indices sharing the same prime $`p`$. Use the smaller common length $`2a`$ of the two digit strings. Prescribe a sum of the common digits over $`\mathbb F_p`$, the labels, and the extra horizontal digits of the longer string. This problem includes any fixed choices of row translations and ordinary digit carries. The number of solutions can be made at most $`2^a`$, simultaneously for the whole lifetime of $`p`$.

To see this, eliminate the second common horizontal vector by the prescribed sum. The common vertical equations are $`a`$ polynomials of degree at most two in the first horizontal vector. Their leading forms are the smaller map $`F`$ plus the projection of the larger map evaluated on the common variables with the remaining inputs zero. The linear terms, prescribed constants and extra horizontal values do not affect the leading forms. We ensure these forms have no common nonzero zero even over an algebraic closure.

Each time a new group is created, choose a fresh scalar $`\lambda_b`$, retaining the scalar on a group that persists. Identical surviving groups use exactly the same basis and family. In the test of the leading forms for one pair, specialize scalars of the longer side's groups that are not shared with the shorter side to zero. Set the other scalars to one. What remains is a direct product of nonzero multiples of squaring, since shared groups have no opposite denominators. After extending scalars to the algebraic closure each field algebra splits into copies of that closure. Thus after invertible changes of inputs and outputs the specialized forms are coordinate squares.

For clarity, multiply the forms by all monomials of degree $`a-1`$. At the specialization they span the homogeneous polynomials of degree $`a+1`$, since every monomial of that degree has a squared variable. Some full minor is therefore a nonzero polynomial in the scalar coordinates, of degree at most $`\binom{2a}{a+1}`$. Its nonvanishing ensures there is no nonzero common zero. There are at most $`j^{O(1)}D`$ tests for this prime, from pairs of stages and labels. The elementary polynomial zero bound over $`\mathbb F_p`$, also excluding zero scalars, gives one simultaneous choice, as $`p=2^{\Theta(z)}`$. The bound on the number of affine solutions now follows from Bézout's theorem. Indeed the homogenized intersection avoids the hyperplane at infinity and hence is zero dimensional. Once the horizontal variables are known, all vertical digits are fixed.

When a group of degree $`be`$ is split into $`b`$ groups of degree $`e`$, use a basis over $`\mathbb F_{p^e}`$ together with the child bases. The same leading-form assertion gives the bound $`2^b`$ for this part of the system, with fixed labels and identical linear terms. In fact over the algebraic closure the parent algebra is a product of $`e`$ conjugate algebras of dimension $`b`$ after splitting the common subfield. A nonzero common zero for one such system would give one for the full system by putting zero in the other factors. We can alternatively include the degree-$`b`$ minor tests above for each such split and merge. The bound applies in either direction.

## 3. Adjacent changes

Suppose all groups on the common coordinates are the same, apart from one split or merge of bounded arity, or a change in one matrix entry with both its coordinates exposed as singleton groups. During a split or merge the two matrices on the common coordinates are the same. During an addition or removal of one digit pair, the matrix on the extra pair and its couplings to the others are zero and the remaining data agree.

For a fixed vector sum subtract the common linear term using the known total horizontal vector. The untouched groups now solve independent plane problems. For a single changed entry the one or two singleton groups involved are isolated together. The number of solutions there is at most four per label pair by the preceding argument. The corresponding bound for a split of arity $`b`$ is $`2^b`$. These constants are absolute, even when the maximum arity is large.

Consequently, per label pair the count on the common coordinates is at most $`C2^{\max(r_1,r_2)}`$. After summing over labels it is at most $`C S_1 S_2`$ on the common coordinates, with the factor of an extra group omitted if applicable. To obtain this last estimate, each unchanged group costs at most $`s_p^2(1+O(s_p^{-1/2}))`$, and there are $`O(\log d)`$ groups. For identical masks it is at least $`(1-o(1))S^2`$ provided every transformed group target is nonzero. All these statements concern vector addition before checking the actual carries.

## 4. Rotation vectors

The vectors $`v_p`$ can be fixed with the following property. Use any pair of stages in the same or adjacent parts of the schedule, fix a value of $`i+i'`$ for the two rows, and restrict $`i`$ to an interval and a class modulo the least common multiple of the relevant $`J_p`$. In the common digit coordinates the points $`i v_p`$ together, reduced to $`[0,1)`$ by dividing representatives by $`p`$, have the expected counts in all axis-parallel boxes with absolute error at most

```math
 R_{\min}\exp(-d^2).
```

The bound also holds for arbitrary translates on the torus. Here the interval is within the legal row range, of length at most $`2R_{\min}`$ for the adjacent stages being considered.

Here is a version of the estimate that also allows faster growth of $`d`$. Write $`T=\exp(d^2)`$ for now. We use only $`T=j^{o(1)}`$, $`\log T\gg d\log d`$ with ratio tending to infinity, and $`\log\log T=O(\log d)`$. In the estimates for an epoch use the largest value of $`T`$ there and in its two neighbors.

Take independent uniform entries of $`v_p`$. Use the Erdős–Turán–Koksma inequality in dimension $`m=O(d)`$ with cutoff $`F=\lceil T^4\rceil`$. For a contiguous portion $`I`$ of one progression and $`u_i`$ its points, the unnormalized error on a box is at most

```math
 C^m\left(
 \frac{|I|}{F}+\sum_{0\lt\|\nu\|_\infty\le F}
 \frac{\left|\sum_{i\in I}\exp(2\pi\mathrm i\,\nu\cdot u_i)\right|}
 {\prod_{a=1}^m\max(1,|\nu_a|)}\right).
```

For each such frequency the mean squared modulus of the character sum equals $`|I|`$. For distinct indices the mixed term has mean zero by averaging one nonzero frequency over its prime. Both $`F`$ and the row ranges are smaller than that prime. By Cauchy–Schwarz and the sum of the weights, the expected value of the second term including its dimensional factor is at most

```math
 \sqrt{|I|}\,(C'\log(2F))^m=\sqrt{|I|}\exp(O(d\log d)).
```

We bound the **sum** before applying Markov's inequality. For each progression starting in the legal row range, test prefixes from its first term on a grid of step $`\max(1,\lfloor R_{\min}/T^3\rfloor)`$ in the progression index. Here one progression is a whole residue class in the row range. There are $`j^{o(1)}`$ tests per epoch. Indeed there are boundedly many choices of primes and row powers in adjacent epochs, polynomially many exponents and phase classes in $`d`$, and $`O(T^3)`$ grid points per class. The matrix values, partitions, target sums, boxes and translates require no additional tests. With failure probability at most $`j^{-1/2+o(1)}`$ the second term is at most $`R_{\min}/T^2`$ on the grid. The first term is smaller. Extending to all prefixes costs $`O(R_{\min}/T^3)`$ in absolute counting error. Take differences for subintervals and split translated boxes at the edges of the torus at cost at most $`2^m`$. This proves the displayed claim since $`2^m=o(T)`$.

These failure bounds are summable over the epochs, whose left endpoints grow geometrically. We can discard finitely many initial stages.

## 5. From vectors to raw residues

Fix an integer target and a legal row sum $`w_0=i+i'`$. There are at most three choices of $`w_0`$ when row moduli agree or one doubles. At each shared prime guess the carry bits on the common digits, **including** the last outgoing carry. The incoming carry at the units digit is zero. Subtract the incoming bits from the target digits and subtract the sum of the two translations in Section 1 of [the construction](setup.md). This fixes all the common vector sums once the row classes are fixed.

For target digit $`a`$ with incoming bit $`b`$, the actual digit $`x`$ of the first summand must satisfy $`x\le a-b`$ for outgoing bit zero and $`x>a-b`$ for bit one. These are boxes in the first summand's physical digits. Their normalized volumes $`\beta_\delta`$, one for each carry list $`\delta`$, sum to one, since the two choices at each step have complementary lengths. For any given vector solution and row classes the first translated-back point is fixed. The physical point is its translate by the rotation and the fixed phase shift. Part 4 counts the legal rows for this solution with proportion $`\beta_\delta`$, up to the stated additive error.

The errors remain negligible after summing over $`2^{O(d)}`$ carries, polynomially many classes and at most $`D`$ solutions per carry and class. By Part 3 the number of pairs of compatible raw residues on the common coordinates is $`O(R S_1 S_2)`$, omitting the label factor of any extra group. The number is over all legal row pairs with sum prescribed modulo the smaller row modulus. For identical stages it is $`\gg R S^2`$ for every target.

For the lower bound, at a given carry list and integer row sum the horizontal coordinate of a group can vanish in the target only for at most two residue classes of $`i\bmod J_p`$. In fact this requires a specified value of $`2^{[i]_{J_p}}+2^{[w_0-i]_{J_p}}`$ in $`\mathbb F_p`$. These sums are smaller than $`p`$ and determine the unordered exponents. Discarding such classes over all groups costs $`o(R)`$ rows per carry list. In the main term this loss is weighted by $`\beta_\delta`$, independently of the class. Finally there are exactly $`R`$ possible ordered row pairs modulo $`R`$ in the identical-stage case. This proves the stated lower bound.
