# Rank distance and concentration of two binary cubes

Let $`B`$ be any nonsingular integral $`d\times d`$ matrix and $`k=\min_S\mathop{\mathrm{rank}}_{\mathbb Q}(B-S)`$, over signed permutation matrices. Let $`Z=X+BY`$ for independent uniform $`X,Y\in\{0,1\}^d`$, and let $`Z'`$ be an independent copy. Then

```math
 \max_z\Pr(Z=z)\le 2^{-d-k/49},\qquad
 \Pr(Z=Z')\le (3/8)^d e^{-k/8000}.                                  \tag{1}
```

Signed permutations attain both reference values at $`k=0`$. For multiplication by $`\alpha^d`$ in the power basis of a nonzero nontorsion algebraic integer of degree $`d`$, the commutator estimate gives $`k>d/8`$. The collision estimate therefore gains an exponential factor in the degree. The binary sums of the first $`2d`$ powers have at least $`(8/3)^d e^{d/64000}`$ values by Cauchy–Schwarz. [Rank distance for consecutive power bases](a-strict-collision-bound-for-two-consecutive-power-bases.md#rank-distance-of-a-multiplication-matrix)

The proof works modulo three. It uses that the two units in this field have unique lifts to signs and that the three possible binary differences all have distinct residues. For related inverse results on images of the cube under real matrices see [Aaronson and Nguyen, *Near invariance of the hypercube*](https://arxiv.org/abs/1409.7447).

## Two disjoint sets of pivot columns

Write $`L=B\bmod3`$, let $`b=d-\mathop{\mathrm{rank}}(L)`$, and let $`r`$ be the largest number of rows for which two disjoint sets of $`r`$ columns each give a nonsingular minor on those same rows. There is a signed permutation $`S`$ with

```math
                   u=\mathop{\mathrm{rank}}_{\mathbb F_3}(L-\bar S)\le 6r+b.       \tag{2}
```

Choose maximizing rows $`R`$ and disjoint column sets $`C_1,C_2`$. For any further row, separately subtract combinations of the rows $`R`$ to make it zero on $`C_1`$ or on $`C_2`$. Consider the supports of these two residual rows outside $`C_1\cup C_2`$. Two distinct positions, the first from one support and the second from the other, would enlarge both minors with the same new row, contrary to maximality. One of the supports therefore has size at most one. Keep that residual outside the two column sets and put zero everywhere else. For rows of $`R`$ keep zero. The resulting matrix $`E`$ has at most one nonzero entry per row. The difference $`L-E`$ is a sum of a matrix in the row span of $`R`$ and a matrix supported on the $`2r`$ selected columns. Thus $`\mathop{\mathrm{rank}}(L-E)\le3r`$.

The rank of $`E`$ equals the number of its occupied columns, because their supports are disjoint. Keep one row for each occupied column and use the remaining rows to complete a signed permutation. At most $`d-\mathop{\mathrm{rank}}(E)\le b+3r`$ rows change, proving (2). This proof also covers $`r=0`$ using the empty minor.

## The gain from two bases

Use the coordinate law $`\nu`$ on $`\{-1,0,1\}`$ with masses $`1/6,2/3,1/6`$, respectively. For a uniform binary digit and for a digit with law $`\nu`$, each nontrivial Fourier coefficient modulo three has absolute value $`1/2`$. Use either input law independently in every coordinate. The law $`P`$ of the $`r`$ selected output coordinates of $`L`$ has

```math
                          \sum_v P(v)^2\le(3/8)^r.                    \tag{3}
```

Indeed the product Fourier transform separates the two column bases, and the remaining factors have absolute value at most one. In the normalized Parseval sum use Cauchy–Schwarz on the two basis factors. In each fourth-moment sum the invertible basis map reindexes all characters, giving $`[(1+2(1/2)^4)/3]^r=(3/8)^r`$.

For $`q_z=\Pr(z-BY\in\{0,1\}^d)`$, the atom at $`z`$ is $`2^{-d}q_z`$. The selected outputs have at most $`2^r`$ admissible values, so $`q_z\le(3/4)^{r/2}`$ by (3). We also have $`q_z\le2^{-b}`$. Indeed the binary output belongs modulo three to a coset of the image of $`L`$, in which projection onto $`d-b`$ information coordinates is injective. Distinct binary points have distinct residues modulo three, and each output has at most one input over the integers.

For the collision probability define the affinity of two probability masses by $`\mathcal A(\mu,\eta)=\sum_v\sqrt{\mu(v)\eta(v)}`$. Its value can only increase under a common projection, by Cauchy–Schwarz in each fiber. If $`\mu`$ is the law of a difference of independent uniform binary vectors, its pointwise square is $`(3/8)^d\nu^{\otimes d}`$. Independence, symmetry and injectivity of $`B`$ give the exact identity

```math
 A:=\Pr(Z=Z')/(3/8)^d
 =\mathcal A(\nu^{\otimes d},B_*\nu^{\otimes d}).
```

Projecting modulo three and onto the selected rows, (3) and Hölder with exponents $`4,4/3`$ give

```math
 A\le \left(\sum_v P(v)^2\right)^{1/4}
          \left(\sum_v(\nu^{\otimes r}(v))^{2/3}\right)^{3/4}
   \le \tau^r,\qquad \tau^4=\frac{(4^{2/3}+2)^3}{96}<1.             \tag{4}
```

Projection modulo three alone also gives $`A\le(2/3)^{b/2}`$. A product vector with law $`\nu`$ lies in the image of $`L`$ with probability at most $`(2/3)^b`$, by fixing the free coordinates of the subspace and imposing its $`b`$ pivot values. Use Cauchy–Schwarz on that image.

## Lifting the discrepancies

Fix the signed permutation $`S`$ from (2). There are at most $`3^u`$ values of $`e=(L-\bar S)y`$. For a fixed value and a successful binary input, the coordinate $`(By)_i`$ belongs to $`\{z_i-1,z_i\}`$, and it is congruent to $`(Sy)_i+e_i`$. If both values of the paired input bit occur, the two corresponding outputs differ by the indicated sign, since modulo three the differences $`+1,-1`$ are distinct. If only one input bit occurs, the same affine formula with that slope fits its unique output. Thus $`(B-S)y`$ is a fixed integer vector throughout the successful slice. Any rational affine system of rank at least $`k`$ contains at most $`2^{d-k}`$ binary points by projection onto free coordinates. We obtain $`q_z\le3^u2^{-k}`$.

For ternary inputs use the same partition in the sum for $`A`$. Denote by $`w`$ the number of nonzero coordinates of $`e`$. The contribution of this slice is at most $`(5/6)^w`$. Indeed, with $`y`$ and $`By`$ both in the ternary cube, the residue $`\bar Sy+e`$ specifies the integer output uniquely. Dropping the input constraints from the affinity sum gives the full product affinity between a ternary residue vector and its signed permutation followed by translation by $`e`$. On a shifted coordinate this factor is $`1/6+2\sqrt{(2/3)(1/6)}=5/6`$.

On all coordinates outside the support of $`e`$, the integer outputs satisfy $`(By)_i=(Sy)_i`$, again by uniqueness of the three digit lifts. These equations have rational rank at least $`k-w`$. Their probability under $`\nu^{\otimes d}`$ is at most $`(2/3)^{k-w}`$ when $`w\le k`$. Cauchy–Schwarz bounds the affinity contribution by the square root of this probability, since the sum of output masses on the slice is at most one by injectivity. Use the first estimate for $`w\ge k/2`$ and the second for $`w\le k/2`$. Thus

```math
        A\le 3^u e^{-\lambda k},\qquad
        \lambda=\min\{\tfrac12\log(6/5),\,\tfrac14\log(3/2)\}.        \tag{5}
```

For $`q_z>0`$ let $`v=-\log_2 q_z`$. The binary estimates yield $`b\le v`$, $`r\le 2v/\log_2(4/3)`$ and $`k\le v+u\log_2 3`$. Inserting (2) gives $`k\le49v`$. Similarly, for $`v'=-\log A`$, we have $`b\le2v'/\log(3/2)`$, $`r\le v'/(-\log\tau)`$ and $`\lambda k\le v'+u\log 3`$. Combining them gives

```math
 k\le\frac{1+\log 3\,\big(6/(-\log\tau)+2/\log(3/2)\big)}{\lambda}\,v'
 \le 8000v',
```

which proves (1).

## Pairwise separation over many steps

For $`d=2l`$, let $`U`$ have identity diagonal blocks, upper-right block $`2I_l`$ and lower-left block zero. For distinct $`h,j`$ the upper-right block of $`U^{h-j}-S`$ is $`2(h-j)I_l-S_{12}`$. The submatrix $`S_{12}`$ has Euclidean operator norm at most one, so this block is invertible. Taking $`S=I`$ gives rank distance exactly $`l`$ for every pair of powers. At one step $`B=U`$, each two-dimensional shear retains two of its four binary inputs in a suitable translated square, and no translate retains more because its first row has four distinct values. Thus $`q_z`$ can be as large as $`2^{-k}`$ in arbitrarily high dimension.

In the sum of the $`m`$ cubes with bases $`I,U,\ldots,U^{m-1}`$, each lower coordinate ranges from zero to $`m`$ and each upper coordinate from zero to $`m+2\sum_{h=0}^{m-1}h=m^2`$. Thus the entire support has size at most $`[(m^2+1)(m+1)]^l`$. Pairwise separation proportional to the dimension permits polynomial growth in the number of steps at fixed dimension. This example concerns unipotent integer matrices.

## Keeping the entire first cube

Suppose $`B`$ is nonsingular modulo five. This includes every unimodular $`B`$. For a set $`J`$ of retained output coordinates, let $`B_J`$ denote its rows, write $`h=d-|J|`$, and put

```math
 k_J=\min_S\mathop{\mathrm{rank}}_{\mathbb Q}(B_J-S_J)\ge k-h .
```

For independent uniform binary vectors $`Y,Y'`$ and $`E=\{-1,0,1\}`$, for every $`z\in\mathbb Z^J`$ we have

```math
            \Pr\big(B_J(Y-Y')\in z+E^{J}\big)\le e^{-k_J/500}.          \tag{6}
```

In particular there is a set of at least $`e^{k/500}`$ second-cube words such that the translates of the **entire** first cube by their images under $`B`$ are mutually disjoint. For a unit power basis this gives at least $`e^{d/4000}`$ choices in the second block while keeping all $`2^d`$ choices in the first. For a nonzero nonunit algebraic integer all binary words are distinct already: a nonzero signed return, after removing initial powers, has leading and constant coefficients equal to signs.

To prove (6), work now over $`\mathbb F_5`$. Take $`r`$ maximal as above for the retained rows. The two-minor elimination still gives a row-singleton matrix $`E_0`$ whose difference from $`\bar B_J`$ has rank at most $`3r`$. Full row rank of $`\bar B_J`$ implies that at most $`3r`$ of the $`|J|`$ rows of $`E_0`$ need changing to obtain a partial monomial matrix, with distinct columns and arbitrary nonzero field entries. Complete it to a square monomial matrix $`M`$. Then $`u=\mathop{\mathrm{rank}}_{\mathbb F_5}(\bar B_J-M_J)\le6r`$.

The input $`V=Y-Y'`$ has independent digits with masses $`1/4,1/2,1/4`$. In the proof of (3), the one-coordinate fourth Fourier moment is now $`70/256`$. It counts a zero sum of four independent differences of fair bits, giving $`4^{-4}\binom84`$. The integer sum lies in $`[-4,4]`$, so zero modulo five is exactly zero. Cauchy–Schwarz on the $`3^r`$ allowable output patterns gives

```math
 p_J:=\Pr(B_J V\in z+E^{J})\le (210/256)^{r/2}.                       \tag{7}
```

Slice again by $`e=(\bar B_J-M_J)V-\bar z`$, with at most $`5^u`$ values. A scalar affine map $`y\mapsto ay+e_i`$, $`a\ne0`$, takes all three residues in $`E`$ into $`E`$ exactly for $`a=\pm1`$ and $`e_i=0`$. Indeed the sum of the three output residues gives $`3e_i=0`$, after which the two nonzero points determine $`a`$. If $`w`$ rows fail this condition, each rules out at least one input digit. Their paired coordinates are distinct, so each slice has probability at most $`(3/4)^w`$.

On every other row a successful integer output must equal the signed paired input digit plus the fixed translation on that row. Extend the good signs and the permutation pattern to an integer signed permutation $`S`$. The retained good rows of $`B-S`$ have rational rank at least $`k_J-w`$. Since every input atom has mass at most $`1/2`$, their joint equations have probability at most $`2^{-(k_J-w)}`$ when $`w\le k_J`$. With $`\lambda_5=\log(4/3)\log2/(\log(4/3)+\log2)`$, the better of the two bounds gives at most $`e^{-\lambda_5 k_J}`$ in every slice. Thus $`p_J\le 5^{6r} e^{-\lambda_5 k_J}`$. Eliminating $`r`$ with (7) yields

```math
 k_J\le
 \frac{1+12\log5/\log(256/210)}{\lambda_5}\,(-\log p_J)
 \le500(-\log p_J).
```

For the packing assertion take $`z=0`$. Two second words have intersecting first-cube translates on $`J`$ exactly when their image difference lies in $`E^J`$. Join distinct conflicting words by an edge. Its average degree plus one is $`2^d p_J`$, including the diagonal in the probability. Ordering vertices randomly and keeping those earlier than every neighbor gives an independent set of size at least $`1/p_J`$ by Jensen's inequality.

One can also keep a single family for every erasure of at most $`h`$ rows, of size at least $`e^{(k-h)/500}/\binom dh`$, by applying the same argument to the union of the conflict graphs. It suffices to consider exactly $`h`$ deletions. For $`k>d/8`$ and $`h=\lfloor d/100000\rfloor`$ this gives at least $`e^{d/8500}`$ choices: $`\log\binom dh\le (1+\log 100000)d/100000`$. Their projected translates remain disjoint on every retained set. Within each translate projection keeps the full cube on the surviving coordinates.

## A bound allowing row failures

Let $`W`$ count the rows $`i\in J`$ with $`(B_J V)_i\notin z_i+E`$, in the setting of (6). Then

```math
                         \mathbb E\,2^{-W}\le e^{-k_J/2250}.           \tag{8}
```

Among the $`r`$ selected rows, every sublist of $`j`$ rows still has two disjoint sets of $`j`$ pivot columns, by taking suitable subcolumns in each original basis. Therefore (7) bounds the probability of no failed tests on that sublist by $`a^j`$, where $`a=\sqrt{210/256}`$. Keeping each of these rows with probability $`1/2`$ independently gives $`\mathbb E2^{-W}\le[(1+a)/2]^r`$.

On a fixed residue slice let $`m`$ be the number of bad affine maps. On each of their distinct input sites, the residue test fails with probability at least $`1/4`$ under the unrestricted input law. Dropping the slice constraint and retaining just these independent necessary tests bounds its contribution to $`\mathbb E2^{-W}`$ by $`(7/8)^m`$. Among the good rows take $`l\ge k_J-m`$ independent rational equations. On the slice, on each selected row success is precisely that affine equation. Drop the slice constraint after bounding the weight by the product of the $`l`$ factors $`(1+\mathbf 1_{\mathrm{equation}})/2`$. Any subset of $`j`$ of those equations holds with probability at most $`2^{-j}`$ by independence of their rows and the pivot bound. Expanding the product therefore bounds the slice contribution by $`(3/4)^l`$.

Set $`\lambda'=\log(8/7)\log(4/3)/(\log(8/7)+\log(4/3))`$. The two slice bounds give $`\mathbb E2^{-W}\le 5^{6r} e^{-\lambda'k_J}`$. Combining with the selected-row estimate proves (8), since $`[1+6\log 5/(-\log((1+a)/2))]/\lambda'\le2250`$.
