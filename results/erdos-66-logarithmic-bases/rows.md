# Row averages and the cyclic masks

We count pairs before the Bernoulli choices in [the construction](setup.md). Fix two stages $`k\le j`$ with $`j-k\le T`$, and a target $`n`$. At a common prime keep just the digits present on **both** sides. If a digit pair has been inserted or deleted, its matrix row and column are zero on the longer side. The test on the common part therefore does not use that pair. Refer to sides one and two in a fixed order.

## 1. The common raw count

Write $`R_*=\min(R_1,R_2)`$. For each row pair $`i,i'`$ with $`i+i'\equiv n\bmod R_*`$ count the ordinary digit strings satisfying the common tests and the specified sum in all common prime powers. There are $`R^*=\max(R_1,R_2)`$ such row pairs because either the moduli agree or one doubles. **The total count is**

```math
 (1+o(1))R^*,
```

uniformly in $`n,k`$. This includes the case of two copies of a single stage.

Fix the ordinary integer row sum $`w_0=i+i'`$, with at most three possibilities. The legal $`i`$ form an interval. At each shared prime guess all the ordinary carries, including the outgoing carry at the last common digit. The incoming carry to the units digit is zero. Subtract the incoming bits from the physical target digits and subtract $`w_0v_p`$ in the vector space. This fixes a common horizontal sum $`a`$ and a vertical sum $`b`$ for the translated-back coordinates, independently of the individual rows.

First ignore the requirement that the carry guesses be correct. When the common matrices agree, subtract their common linear term $`B_p a`$ from $`b`$. The remaining equations are independent plane equations

```math
 x+x'=a_0,\qquad x^2/u+(x')^2/v=b_0
```

in each position. Here $`u=\tau+1+[i]_s`$ and $`v=\tau+1+[w_0-i]_s`$ for its private period $`s`$. The number of solutions is

```math
 1+\chi(uv)\chi((u+v)b_0-a_0^2)
```

by completing the square, with $`\chi(0)=0`$. On a full period, $`u+v`$ takes at most two values. For either, the sum of $`\chi(uv)`$ is bounded by $`2s^{3/4}`$ by the [sign choice](schedule.md). Thus the average count is $`1+O(s^{-1/4})`$ for **all** targets, even zero. By the Chinese remainder theorem the averages multiply over positions. There are $`O(d)`$ factors, so the product is $`1+o(1)`$ by the period sizes.

In the only matrix change possible here, one off-diagonal entry changes. Subtract the common matrix term using one side's matrix. The affected equation has just an additional linear term in the other position indicated by the column. Solve all other equations first. For every such solution the affected equation again has a fixed right side independent of its own private period class. Average over that class last in the count of extensions, before averaging the remaining equations. This proves the same estimate. In all cases the number for fixed rows and guessed carries is at most $`2^r`$, where $`r=O(d)`$ counts the common pairs of positions.

## 2. Making the ordinary carries correct

Here is an elementary implementation of the [row rotation method](https://github.com/1337isnot1337/solved-conjectures/blob/0771d38163ffd870df62b3629d2ea43fb4f0b1dc/research/erdos-66-logarithmic-bases/rotation.md). Choose all entries of the rotations independently and uniformly over their fields. Write $`m=O(d)`$ for the total number of common physical digits. In a legal interval of first rows restricted to one class modulo the product of the relevant periods, we require the vectors $`(i v_p)_p`$ to hit each product of cyclic digit intervals with absolute count error

```math
 O\big(R_*^{5/6}+m R_*/G\big),\qquad
 G=\lfloor R_*^{1/(100(m+1))}\rfloor ,
```

relative to the number of rows times the fraction of the whole digit space in the box. This includes all translates. With no digits the assertion is automatic.

For the proof temporarily add an independent uniform vector to the rotation sequence, the **same** offset for all rows of the sequence. The resulting vectors at two different indices are independent uniform vectors. Indeed the map from slope and intercept to the two values is invertible at each digit prime, since the indices differ by less than the prime. Thus the variance of the count for any fixed box on any prefix is at most the prefix length.

Divide each digit cycle into $`G`$ consecutive intervals of nearly equal sizes. Test cyclic intervals with endpoints on this grid, including empty and full intervals. This gives at most $`(G+2)^{2m}\le R_*^{1/50+o(1)}`$ boxes. In each period class in the full row range test prefixes on a grid of mesh $`\lfloor R_*^{5/6}\rfloor`$ in the progression index. Apart from the boxes, there are $`R_*^{1/6+o(1)}`$ tests per epoch. Indeed there are boundedly many possible row powers and prime lists, polynomially many exponents in $`d`$ and only $`(\log j)^{O(1)}`$ classes. Neither the matrices nor the target sums enter.

Chebyshev's inequality with count threshold $`R_*^{5/6}`$ gives failure probability $`O(R_*^{-2/3})`$ per test. The sum over the tests and then over geometric epochs is finite. Extending to all prefixes and taking differences costs $`O(R_*^{5/6})`$ in error. Sandwich an arbitrary product of cyclic intervals between grid boxes, changing its fraction of the space by $`O(m/G)`$. This proves the required bound on a tail. Since it holds for all translates, subtracting the temporary uniform offset preserves the property. In particular it holds almost surely for the slopes alone.

For a target digit $`a_0`$ with incoming bit $`b_0`$, the first summand's physical digit must be at most $`a_0-b_0`$ for outgoing bit zero and larger for bit one. This exactly tests the outgoing carry once the vector sum holds. Write $`\beta_\delta`$ for the product of the fractions of allowed digits for a carry list $`\delta`$. The fractions are lengths of half-open intervals after division by the prime. We have $`\sum_\delta\beta_\delta=1`$, since the two outgoing choices at each step have complementary lengths.

Fix $`w_0`$, a carry list, a class of $`i`$ modulo the period product, and one vector solution. All translated-back digits are constant as $`i`$ moves along the progression. Thus the actual carry test keeps a fraction $`\beta_\delta`$ of the rows up to the stated absolute error. Replacing the lengths of the progressions in the interval by the interval length divided by the period product costs at most one per class. Summing all errors costs at most $`(R_*^{5/6}+m R_*/G+1)(\log j)^{O(1)}2^{O(d)}=o(R_*)`$. Indeed $`\log G\gg (\log j)/(d+1)`$ dominates $`d+\log\log j`$. Use Part 1 and sum the main terms first over carry lists and then over legal row sums. This proves the common raw count.

## 3. Exceptional row pairs

Apart from the row and column positions of a changed entry, every position has one fixed equation of Part 1 for each carry list and row sum. Call a row pair exceptional if **for any of these carry lists** in one of the other positions the two distinct roots have the same color of $`x/u`$ on side one. If there is no entry change use every position. The fraction of exceptional pairs is at most

```math
 2^{O(d)}\left(\max_b s_b^{-1/4}
         +\frac{\max_b s_b}{R_*}\right).
```

For each position and each of at most two denominator sums, [the coloring lemma](colors.md) excludes all but fewer than $`\lceil s_b^{3/4}\rceil`$ classes as possible sources of a collision. Count the rows in each class directly and take a union bound over positions, row sums and carries. The estimate follows. Its product with any factor $`2^{O(d)}`$ is at most $`\exp(-2^{C d})`$ eventually for **each fixed** $`C`$. Indeed $`\log s_b`$ dominates $`2^{C'd}`$ for every fixed $`C'`$ and the periods are bounded by a fixed power of $`\log j`$.

In a nonexceptional row pair, prescribed keys leave at most four common raw solutions. The two bins at each digit determine the outgoing carry from the incoming one. The sum of the diameters of two digit bins is smaller than the prime, so the residue of the sum determines its value. Induct on the digits. The color on side one separates the roots outside the possible two affected positions. Those two have at most four solutions together by the triangular order of Part 1.

## 4. Auxiliary cyclic sets

We recall the [earlier cyclic construction](https://github.com/1337isnot1337/solved-conjectures/blob/0771d38163ffd870df62b3629d2ea43fb4f0b1dc/research/erdos-66-logarithmic-bases/cyclic.md). Write $`k=k_\sigma`$ and $`m=m_\sigma`$. Take the union $`E`$ of the curves $`(x,x^2/u)`$, $`x\ne0`$, over $`\mathbb F_\sigma`$ for $`k`$ consecutive nonzero denominators with no opposite pair. We use [Cilleruelo, Ruzsa and Vinuesa's reciprocal parabola calculation, Section 3](https://arxiv.org/pdf/0909.5024#page=6), with the following choice of signs.

Choose the signs of the $`k`$ quadratic characters so that the sum over all anti-diagonals of the absolute values of the signed sums in [Part 1 of the schedule](schedule.md) is $`O(k^{3/2})`$. Such signs exist since, with independent fair signs, each of the $`O(k)`$ sums has second moment at most $`2k+1`$ by pairing the reversed terms. Realize the signs by the same prime and shift selection as in that schedule. By Part 1 above, summing the plane counts including the labeled origins gives $`k^2+O(k^{3/2})`$ at every target. Off zero, removing the origins costs at most $`2k`$ since each nonzero point occurs on at most one curve. At zero there are no pairs left, as the denominators have no opposite pair.

Use $`x+\sigma a+\sigma m^2 y`$, where $`0\le a\lt m^2`$, $`0\le x,y\lt\sigma`$ and $`(x,y-\lfloor a/m\rfloor^2)\in E`$. This gives $`k(\sigma-1)m^2`$ elements modulo $`\sigma^2 m^2`$. For a prescribed middle sum digit $`b`$ set $`a'_0=[b-a]_{m^2}`$. The actual second middle digit is $`[a'_0-\delta]_{m^2}`$ where $`\delta`$ is the units carry. Unless $`m\mid a'_0`$, neither the second square shift nor the outgoing middle carry depends on $`\delta`$. For such $`a`$ every plane solution determines its own correct carry and therefore gives exactly one cyclic pair. Each of the $`m`$ boundary choices costs $`O(k^2)`$ by guessing the carry.

For each residue $`a\bmod m`$ and each possible outgoing middle carry, the two quotients upon division of $`a,a'_0`$ by $`m`$ have fixed sum. A zero plane target requires their squares to have a specified sum modulo $`\sigma`$. This gives at most two choices of the first quotient because $`m\lt\sigma`$ and the leading coefficient is two. Thus at most $`4m`$ additional choices need be discarded. The cyclic counts are uniformly $`k^2m^2(1+O(k^{-1/2}+m^{-1}))`$.

## 5. The extra residue at an insertion

When the modulus grows from $`L`$ to $`PL`$ or shrinks back, with $`P>2`$, the set of possible extra residues $`z'`$ on the larger side is either a frozen auxiliary set or a single physical plane

```math
 z'=x+p[(x-a)^2/u+b]_p,\qquad 0\le x\lt p,\qquad P=p^2,
```

with known shifts. This uses the zero row and column at insertion and removal. For every unit $`D`$ modulo $`P`$, the points $`[D z']_P/P`$ have interval discrepancy $`o(1)`$ uniformly in these data.

For the cyclic set this follows since the square of each nonconstant Fourier coefficient of the uniform probability measure is a coefficient of its sum distribution, which is within $`o(1)`$ in total variation of uniform. For the plane, fix a nonzero integer frequency $`a_1`$. The exponential sum over $`x`$ has a nondegenerate quadratic phase modulo $`p`$ times $`\exp(2\pi\mathrm i\,a_1 D x/p^2)`$. Expanding the latter factor on the $`p`$ residues costs $`O(\log p)`$ in the sum of absolute values of normalized Fourier coefficients, by the geometric sum bound summed in order of distance from $`a_1 D/p`$ modulo $`p`$. Each completed quadratic sum has modulus $`\sqrt p`$ since $`p\nmid a_1 D`$ eventually. Division by $`p`$ gives $`o(1)`$. These bounds for each fixed nonzero frequency imply the uniform interval estimate. Indeed, on any fixed grid they give convergence for every interval with grid endpoints by the Weyl criterion (or by continuous upper and lower approximations and trigonometric polynomials). Sandwich arbitrary intervals between those grid intervals and then refine the grid.
