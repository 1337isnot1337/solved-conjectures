# Common complements for cyclic spectra above density one twelfth

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

**Priority correction, 27 December 2026.** [Ali Uyar, condition (5), Lemmas 2–6 and Proposition 7](https://zenodo.org/records/25109611/files/fuglede-cyclic-groups-pnm-lean4.pdf) already gives the odd-prime reduction under exactly $`h\lt ps`$, including the matching of the two lists and the transfer of a common complement. The present historical argument predates our identification of this overlap. The [consolidated proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fuglede-line/complement.md) uses the prior proposition directly. See also the [issue correction](https://github.com/1337isnot1337/solved-conjectures/issues/3037#issuecomment-8112196562).

Let $`A,B\subseteq\mathbb Z_N`$ be nonempty sets of the same size $`m`$. They form a **spectral pair** if their character matrix $`M=(\exp(2\pi ixy/N))_{x\in A,y\in B}`$ satisfies $`MM^*=m I`$. A **common complement** for $`B`$ is a set $`D\subseteq\mathbb Z_N`$ such that every element of $`\mathbb Z_N`$ has exactly one representation as $`x+d`$ with $`x\in A`$ and $`d\in D`$, for every spectral partner $`A`$ of $`B`$.

**Theorem.** Write $`R=N/m`$. We have the following two conclusions for arbitrary cyclic groups.

1. If $`R\lt 12`$, there is a common complement for $`B`$.
2. If $`R\lt 360/13`$, then $`m\mid N`$.

Jiahui Liang proves a common complement when $`R\lt 6`$ in <https://doi.org/10.5281/zenodo.24092725>. The approach below uses a different criterion. At a prime where the density already forces enough first differences, two inequalities at every cut of the digit trees determine exactly where they occur. One inequality comes from the divisibility of a rectangle size and the other from an operator norm. This fixes the positions needed for a reduction that preserves the common-complement question. We do not know how to handle all the residual densities by this method.

## 1. Locations of first differences

Write $`N=p^n h`$, where $`p`$ is prime, $`n\ge 1`$ and $`p\nmid h`$. Use the product coordinates $`\mathbb Z_{p^n}\times H`$ with $`H=\mathbb Z_h`$, absorbing units in the frequency coordinates so that the character pairing is the product pairing. Write $`m=p^v s`$ with $`p\nmid s`$. Throughout sections 1 to 4 suppose

```math
0\le v\le n,\qquad s>h/p .
\tag{1}
```

The second inequality is equivalent to $`R\lt p^{n-v+1}`$. Write $`\zeta_d=\exp(2\pi i/d)`$ and $`\chi_z(t)=\zeta_h^{zt}`$.

Number row positions from $`1`$ to $`n`$ in increasing significance. Number column positions in the opposite order, so row position $`i`$ is paired with column position $`i`$, the $`(n+1-i)`$-th digit from the bottom. A prefix on either side always starts at the least significant digit. Let $`I_A`$ be the set of positions of first differences of rows **over the same element of $`H`$**, and define $`I_B`$ for columns using the reflected numbering.

Every $`i\in I_A`$ forces the column counting polynomial in the first coordinate to be divisible by $`\Phi_{p^{n+1-i}}`$. Indeed the character sum at a root of that order vanishes by row orthogonality. Equivalently, the column counts split evenly among the $`p`$ children at every prefix of length $`n-i`$. This follows by collecting coefficients modulo $`X^{p^{n+1-i}}-1`$ and using

```math
\Phi_{p^j}(X)=\sum_{a=0}^{p-1}X^{a p^{j-1}} .
```

Likewise $`i\in I_B`$ forces $`\Phi_{p^i}`$ on the row side. Distinct factors on each side divide the counting polynomial jointly. Evaluating at one gives $`|I_A|,|I_B|\le v`$.

Call the digits at the listed positions a record. Over each fixed element of $`H`$ the row record determines a row, since otherwise the first difference would occur at a position outside the list. The same holds for columns. Consequently

```math
m\le h p^{|I_A|},\qquad m\le h p^{|I_B|}.
```

By (1) both lists have size $`v`$ and $`s\le h`$.

## 2. Two bounds at a cut

Fix $`0\le r\le n`$. Restrict to any occupied row prefix of length $`r`$ and any occupied column prefix of length $`n-r`$. Let their sizes be $`a,b`$. The corresponding unnormalized matrix has all its nonzero singular squares equal to $`m`$, with rank $`ab/m`$.

To verify this, two rows from different row classes have a first-coordinate difference of order $`p^k`$ with $`k>n-r`$. Orthogonality gives a polynomial vanishing at a primitive root of that order, with coefficients in $`\mathbb Z[\zeta_h]`$ from the other coordinates. The cyclotomic degree over $`\mathbb Q(\zeta_h)`$ is still $`\varphi(p^k)`$ by coprimality. The same coefficient comparison as above gives zero inner product separately on every column prefix of length $`k-1`$, hence on each prefix of length $`n-r`$. Thus the row selector commutes with the column selector transported by $`M/\sqrt m`$. The product is an orthogonal projection, with trace $`ab/m`$ by flatness. This proves the assertion. In particular $`m\mid ab`$.

Put $`i_A=|I_A\cap[1,r]|`$, $`i_B=|I_B\cap[1,r]|`$. The minimum of $`v_p(a)`$ over occupied row prefixes of length $`r`$ is $`v-i_B`$. Indeed this minimum starts at $`v`$, never increases under refinement, and drops by one at each of the $`v`$ uniform splits forced by $`I_B`$. There is no room for any other drop. On the column side the minimum of $`v_p(b)`$ is $`i_A`$, since the column prefix has passed the positions of $`I_A`$ above $`r`$. Choosing the two minima independently in $`m\mid ab`$ gives $`i_A\ge i_B`$.

For the other direction, the $`p`$-part of the phase factors into a row and a column phase in this rectangle. We have a Fourier matrix on $`H`$ with rows and columns restricted and repeated. Each row label occurs at most $`p^{v-i_A}`$ times, and each column label at most $`p^{i_B}`$ times, by the remaining records. An operator that repeats any coordinate at most $`k`$ times has squared norm at most $`k`$. The Fourier matrix on $`H`$ has squared norm $`h`$. Therefore

```math
m\le h p^{v-i_A+i_B}.
```

Since $`m>h p^{v-1}`$, we have $`i_A\le i_B`$. Equality at every cut gives

```math
I_A=I_B=:I.
\tag{2}
```

In particular the list for every partner of a fixed $`B`$ is determined by $`B`$. Each record occurs exactly $`s`$ times on either side. At a prescribed digit retain $`1/p`$ of the mass in every surviving node by uniform splitting, and at the other digits retain the entire mass.

## 3. Odd primes give a smaller spectral pair

Assume $`p`$ is odd. We use the local decomposition and ordered product of Zichen Huang, <https://github.com/Moonlight-1210/fuglede-cyclic-blocks/blob/99515a92b399f7df2a6a86755b27a0926d0ee200/Manuscripts/Blocks.md> and <https://github.com/Moonlight-1210/fuglede-cyclic-blocks/blob/99515a92b399f7df2a6a86755b27a0926d0ee200/Manuscripts/Digits.md>. Section 1 of the dyadic projection proof accompanying this note gives the details used here. Recall these facts in our numbering.

* At position $`r`$, take a parent with row and column prefix lengths $`r-1,n-r`$. On its supported spaces the normalized matrix splits into intersections of the two next-digit partitions and copies of the normalized Fourier matrix of order $`p`$. Call these the passive and active parts. Row and column changes of basis preserve the respective children.
* The paired phase on digits $`i,j`$ is $`\zeta_p^{ij}`$. Suppressing it on this parent gives singular square $`pm`$ in the unnormalized matrix if any active copy occurs. Indeed on this copy the normalized Fourier matrix becomes the all-ones matrix divided by $`\sqrt p`$. Passive intersections only change by scalar phases.
* At all positions simultaneously one can replace the paired phases by unit phases whose matrix, divided by $`\sqrt p`$, is unitary on active copies. On a purely passive parent there is no restriction besides unit modulus. At a fixed position this follows from the decomposition. Multiplying the layers with the higher row positions on the left implements all entrywise ratios at once. Each column selector from a higher layer commutes with the row selectors from all lower layers by the complementary prefix calculation. This permits collecting the row selectors on the left and the column selectors on the right. Local phases depending on a parent and just one of its two next digits are allowed as well.

Take $`r\notin I`$. Up to row and column phases, the matrix on each parent, after suppressing $`\zeta_p^{ij}`$, is a Fourier matrix on $`H`$ with repetitions. The two multiplicity bounds from section 2 still apply, since neither list contains the omitted position. Its squared norm is at most $`hp^v\lt pm`$. Thus every such parent is purely passive.

Pack the $`v`$ retained positions in their original order into $`\mathbb Z_{p^v}`$ on each side. On the row side one may first add to each retained digit any digit-valued function of the original less significant row digits, reducing modulo $`p`$. The matrix for these new coordinates and the original $`H`$ coordinates is again a character matrix of a spectral pair of size $`m`$. Here are the details of the replacement. In the original product pairing, the factor for a row digit $`i`$ at position $`r`$ and a column first coordinate $`y=w+p^{n-r}j\bmod p^{n+1-r}`$, $`0\le w\lt p^{n-r}`$, is

```math
\zeta_{p^{n+1-r}}^{iw}\zeta_p^{ij}.
```

At an omitted position delete this factor. At a retained position substitute the shorter factor from the packed coordinates. Its shorter column prefix depends only on $`w`$. The shifted digit for $`i`$ is a permutation at the given row prefix. Thus the replacement is an allowed local Fourier matrix up to row phases and a permutation. This proves the assertion, including injectivity on both sides since the new matrix cannot have repeated rows or columns.

The smaller order $`p^v h`$ has reciprocal density $`h/s\lt p`$. In this situation fixing the lowest row digit and the highest column digit independently gives a spectral pair in order $`p^{v-1}h`$ of size $`m/p`$ whenever $`v\ge1`$. Indeed each such submatrix, up to phases, is a restriction of the shorter Fourier matrix. Its squared norm is at most $`p^{v-1}h\lt m`$. Therefore no passive intersection is possible in any first-layer parent. If $`P_i`$ selects the row digit and $`Q_{wj}`$ the transported column selector at prefix $`w`$ with final digit $`j`$, the active formula is

```math
P_i Q_{wj}P_i=P_i Q_w/p.
```

Summing over $`w`$ and using the analogous formula on the column side gives both Grams equal to $`m/p`$ times their identity. Flatness gives the claimed sizes. Now repeat, since the reciprocal density is unchanged.

Thus fixing any shifted retained row record and any unshifted retained column record independently gives two sets of size $`s`$ projecting injectively to spectral partners in $`H`$. For $`v=0`$ this follows directly from the packed matrix.

Fix one record of $`B`$ and let $`B'`$ be its projection to $`H`$. If $`D'`$ is a common complement for $`B'`$, put

```math
L=\{z\in\mathbb Z_{p^n}:\text{the digits of }z\text{ at }I\text{ are zero}\}.
```

Then $`L\times D'`$ is a common complement for $`B`$. Indeed for any target first coordinate $`g`$, the condition $`g-x\in L`$ requires a single shifted record of the first coordinate $`x`$ of a row. At each retained position the digit of $`x`$ plus the borrow from lower digits must equal the target digit modulo $`p`$. This borrow depends only on the lower row digits and the fixed target. The corresponding slice therefore projects injectively to a partner of $`B'`$. The complement $`D'`$ supplies exactly one row for the desired second coordinate, and the remaining summand is uniquely determined.

## 4. Filling the other coordinate above one half

This section also works for $`p=2`$. Suppose $`s>h/2`$. We prove $`s=h`$ and construct a common complement using just sections 1 and 2.

Enumerate $`I`$ in increasing row order as $`i_1,\ldots,i_v`$. The corresponding column positions counted from the bottom are $`j_k=n+1-i_k`$, in decreasing order. For $`\beta\in H`$ form the polynomial

```math
P_\beta(X)=\sum_{(y,t)\in B} X^y\chi_\beta(t),\qquad 0\le y\lt p^n .
```

We prove by induction on $`k`$ that over **each fixed $`t`$** the column counts split evenly at every occupied node just before digit $`j_k`$. Thus the factors $`\Phi_{p^{j_l}}`$ for $`l\lt k`$ already divide each fixed-$`t`$ polynomial and hence every $`P_\beta`$.

Choose two row records differing only at $`i_k`$. Each projects to $`s>h/2`$ distinct elements of $`H`$, so for every $`\beta`$ we can choose rows of these records with difference $`\beta`$ in $`H`$. Their first-coordinate difference first occurs at a position $`r\le i_k`$. If $`r\lt i_k`$, then $`r\notin I`$ since the earlier prescribed digits agree. Orthogonality supplies a further factor $`\Phi_{p^{n+1-r}}`$ of $`P_\beta`$, distinct from the preceding factors. The factorization holds over $`\mathbb Z[\zeta_h]`$ by coprimality and monic division.

There are now $`k`$ distinct factors, each reducing to $`p`$ modulo $`X^{p^{j_k-1}}-1`$. Thus the sum of $`\chi_\beta(t)`$ on each column prefix of length $`j_k-1`$ belongs to $`p^k\mathbb Z[\zeta_h]`$ for every $`\beta`$. Fourier inversion shows that $`h`$ times each fixed-$`t`$ count at that prefix lies in this same ideal. Since $`\mathbb Z[\zeta_h]\cap\mathbb Q=\mathbb Z`$ and $`p\nmid h`$, the count is divisible by $`p^k`$ in the integers. Only $`k`$ record digits remain, so the count is at most $`p^k`$. A nonempty node therefore uses all remaining records. This gives the required split and completes the induction.

It follows that $`B`$ has $`p^v`$ elements over every point of its projection $`C`$ to $`H`$, so $`|C|=s`$. For $`\beta\ne0`$ choose two rows with difference $`\beta`$ in $`H`$ now in the **same** record. If their first coordinates agree then $`P_\beta(1)=0`$. Otherwise the first difference lies outside $`I`$, giving one more factor distinct from the $`v`$ just proved. In either case

```math
\sum_{t\in C}\chi_\beta(t)=P_\beta(1)/p^v\in p\mathbb Z[\zeta_h].
```

By inversion, $`h 1_C(t)\equiv s\bmod p`$ at every $`t`$. Since $`p\nmid s`$, no point is missing. Hence $`C=H`$ and $`s=h`$. This includes $`v=0`$.

Every fiber of $`A`$ over $`H`$ also has size $`p^v`$, by the record bound and equality of the total sizes. A first difference inside that fiber must be in $`I`$, whereas the first difference of two elements of $`L`$ must be outside $`I`$. Consequently $`L\times\{0\}`$ gives direct sums with every such $`A`$. The sizes give a tiling.

## 5. Arithmetic of the reduced fractions

Write $`R=a/b`$ in lowest terms. For every prime $`p\mid a`$ let $`\delta=v_p(a)=v_p(N)-v_p(m)>0`$. If $`p^{\delta+1}>R`$, condition (1) holds. For $`p=2`$ section 4 gives $`R=2^\delta`$ and the common complement. For odd $`p`$ section 3 gives a new fixed spectrum in order $`h`$ with reciprocal density $`R/p^\delta`$. A common complement there lifts to the original group. The numerator strictly decreases and the reduced denominator stays unchanged.

Continue until we have the binary conclusion, $`R=1`$, or a reduced fraction with $`a>1`$ and

```math
p^{v_p(a)+1}\le a/b \quad\text{for every prime }p\mid a.
\tag{3}
```

At $`R=1`$ the singleton zero is a common complement. We check the two thresholds in reverse order.

**Divisibility.** Suppose $`b>1`$ and $`a/b\lt360/13`$. Condition (3) implies $`a\mid 2^3 3^2 5=360`$. A single prime is impossible. For exactly two primes we have three cases.

* For $`2,3`$ we have $`b\ge5`$. If $`9\mid a`$ then $`a/b\le72/5\lt27`$. Otherwise $`a/b\le24/5\lt9`$.
* For $`2,5`$ we have $`b\ge3`$ and $`a/b\le40/3\lt25`$.
* For $`3,5`$ we have $`b\ge2`$ and $`a/b\le45/2\lt25`$.

Each contradicts (3). With all three primes, $`b\ge7`$. If $`9\nmid a`$ then $`a/b\le120/7\lt25`$. If $`9\mid a`$ then $`a>180`$ since $`180/7\lt27`$. Thus $`a=360`$, which requires $`b>13`$ and gives $`a/b\le360/14\lt27`$. This also contradicts (3).

**Common complements.** For $`R\lt12`$ divisibility already gives $`b=1`$. If $`1\lt a\lt12`$ satisfies (3), its only possible prime factors are $`2,3`$ and both must occur. Also $`9\nmid a`$ by (3). This leaves $`a=6`$, which violates (3) at $`3`$. The reduction must therefore reach a common complement. Lifting proves the theorem.

Both $`12`$ and $`360/13`$ satisfy the residual inequalities (3). The latter is only an arithmetic possibility here. Neither endpoint has been shown to be sharp for spectral pairs. The theorem leaves the unrestricted real-line problem open.
