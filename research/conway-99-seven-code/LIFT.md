# Completing signed words modulo 49

[Code over seven elements](README.md) · [Signed kernel words](SIGNED.md) · [Sources](SOURCES.md) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352)

**Research theorem, 12 December 2026.** A strongly regular graph with parameters $`(99,14,1,2)`$ exists if and only if there are **89** words of length 99 satisfying the following conditions.

* Each word has one zero and 98 signs $`\pm1`$. The zero positions are distinct.
* The ordinary dot product of any two different words is divisible by 49.

No symmetry or sums are prescribed. Any such family can be completed to the rows of $`S=I+2A-J`$ of a Conway graph after permuting labels and changing signs of whole rows and columns. Here $A$ is the adjacency matrix. This does not determine whether the 89 words exist.

The [exact decoder](complete.py) reads a JSON matrix with 89 rows on standard input. Run `python3 complete.py < words.json` to normalize, complete and check all 99 rows. Its output order starts with the given row indices and may permute the last ten positions. The proof below does not depend on the decoder. Run `python3 complete.py --control` for a test on two other graphs, including a fractional completion that requires switching.

## The lift in a full graph

Necessity follows from $`S^2=49(I+J)`$. In fact the span of the rows modulo 49 is self-dual. To see this, put $`w_i=Se_i/7`$ and let $L$ be generated over the integers by these vectors and $`7\mathbb Z^{99}`$. Its integrality is immediate. The Gram matrix of the $`w_i`$ is $`I+J`$, of determinant 100. They span a copy of the root lattice $`A_{99}`$ by identifying them with $`e_i-e_{100}`$ in the coordinate-sum-zero hyperplane in 100 dimensions.

The image of $`7e_j`$ there has first 99 coordinates $`S_{ij}+7/10`$ and last coordinate $`7/10`$, as seen by taking dot products with the roots and using the column sums. Modulo the root lattice all these images have the same class of order ten. Thus $L$ is the index-ten unimodular extension $`A_{99}^+`$. Equivalently, if $`D`$ is the row code modulo 49, then $`L=\{x/7:x\in\mathbb Z^{99},\ x\bmod49\in D\}`$. The dual lattice has the same description with $`D^\perp`$, proving the assertion. Reduction modulo seven gives the Seidel code.

## Normalizing 89 rows

Two rows have 97 common sign positions. Hence their product is odd, so it is 49 or $`-49`$. A triple cannot have a negative product of its three pairings. Otherwise, by changing row signs, all three pairings could be made $`-49`$, making the sum of the three rows have square zero. This is impossible on any coordinate outside the three zero positions. We can therefore make all off-diagonal pairings 49 by orienting each row against the first.

Index each row by its zero. In the resulting matrix $X$ normalize column signs to have sums $`-w_j\le0`$, and put $`T=\sum_j w_j`$. Then $`XX^\mathsf T=49(I+J)`$ and

```math
T^2\le99\sum_j w_j^2=99\cdot49\cdot89\cdot90,\qquad T\le6233 .
```

The projection onto the row space has diagonal entries at most one. Since $`(I+J)^{-1}=I-J/90`$ in this dimension, column $j$ satisfies

```math
\|X_{\cdot j}\|^2-w_j^2/90\le49.
```

Thus $`w_j\ge60`$ on the 89 indexed columns and $`w_j\ge61`$ on the other ten, using the parity of the sums. Write $`D_i`$ for the positive positions in row $i$. Taking its product with the sum of all rows gives

```math
w_i+2\sum_{j\in D_i} w_j=T-49\cdot90\le1823.
```

So $`|D_i|\le14`$ for all $i$. If all sizes were 14, $T$ would be 6230, so the only possible exception is a single row of size 13. For two rows the number of disagreements among the 97 common sign positions is 24. Thus

```math
|D_i|+|D_j|-[j\in D_i]-[i\in D_j]-2|D_i\cap D_j|=24.
```

An exceptional row would have precisely one incidence with each of the other 88 rows, impossible since it has only 13 positives and its column at most 14. All row sums are therefore $`-70`$. The same identity gives reciprocity on the indexed positions and 1 or 2 common positives according to adjacency.

## A real symmetric completion

We now have an $`m\times99`$ partial adjacency matrix $`[H\ B]`$, with $`m=99-t`$, $`t=10`$, $H$ symmetric with zero diagonal, row sums 14 and

```math
H^2+H+BB^\mathsf T=12I+2J.
```

We will reduce the number $t$ of missing rows. The next argument works whenever the same conditions hold at smaller $t$.

First form the corresponding signed rows $X$ again. Append a zero column, add $`7/10`$ to every entry and include one extra row constant $`7/10`$. These rows are mutually orthogonal of square 49. Put the extra position with the known indices. The resulting matrix has the form $`[P\ W]`$ with $P$ symmetric and $`P^2+WW^\mathsf T=49I`$.

It admits a symmetric rational completion with square $`49I`$. For the missing block $R$, prescribe

```math
R W^\mathsf T=-W^\mathsf T P .
```

This is well-defined and symmetric on $`\mathop{\mathrm{im}} W^\mathsf T`$ since $P$ commutes with $`WW^\mathsf T`$. Squaring gives $`R^2=49I-W^\mathsf T W`$ there. On $`\ker W`$ take $`R=7I`$. Both spaces and the projections onto them are rational. A sign change to $`-7`$ on a rational line of the kernel is also allowed.

Subtract the constant $`7/10`$ from every entry and drop the extra row and column. By the equations at that constant row the resulting symmetric matrix $S$ has row sums $`-70`$ and square $`49(I+J)`$. Therefore

```math
F=(S-I+J)/2=\begin{pmatrix}H&B\\B^\mathsf T&C\end{pmatrix},
\qquad F\mathbf1=14\mathbf1,\qquad F^2+F=12I+2J .
```

The unknown block $C$ is rational. For $`Bz=0`$ and $`\sum_j z_j=0`$ we have $`Wz=0`$, hence $`Cz=3z`$ with the indicated default choice. We can switch this eigenvalue to $`-4`$ on the line of any such nonzero rational $z$.

## Finding integral rows

Write $`b=B\mathbf1`$ and $`y=C\mathbf1=14\mathbf1-B^\mathsf T\mathbf1`$. Put $`D=C+I/2`$. We have

```math
BC=2J-(H+I)B,\qquad
D^2=\frac{49}{4}I+2J-B^\mathsf T B,\qquad
\|D_{\cdot j}\|^2=y_j+1/4.
```

In particular $y$ has nonnegative integral entries. Also

```math
C_{jj}^2+\sum_{k\ne j} C_{jk}(C_{jk}-1)=0 .
```

An integral row of $C$ therefore has diagonal zero and every other entry binary. Such a row can be added to the known rows and the argument applied again, since all the required products hold in $F$.

Suppose there is no integral row. Write $`g_j=C_{j\cdot}\bmod\mathbb Z^t`$ for the nonzero fractional rows. The first displayed identity gives zero sum of $`g_j`$ on every row support of $B$. Thus no $`b_i`$ is one. Summing the entries of $`D^2`$ and using $`\sum b_i=14t-\sum y_j`$ gives

```math
\sum_i b_i(b_i-2)+\sum_j y_j(y_j-1)=2t(t-8).                         \tag{1}
```

Every summand is nonnegative. This handles $`1\le t\le7`$.

Form the graph on the missing positions whose edges are the supports of size-two rows of $B$. On an edge the two fractional rows are opposite. For $t=8$, (1) makes $`y_j\le1`$ and $`b_i\le2`$. Distinct columns of $B$ have product at least $`2-5/4>0`$ by the displayed identity for $`D^2`$ and Cauchy–Schwarz. The graph is complete. All fractional rows are equal of order two, and symmetry forces every entry of $C$ to be a half-integer with nonzero fractional part. Then $`\|D_{\cdot j}\|^2\ge7/4>5/4`$, impossible.

## Connectivity for nine or ten missing positions

For a subset of $u$ missing positions with indicator $x$, put $`h=Bx`$. The number of rows meeting this subset once is at least

```math
\sum_i h_i(2-h_i)=16u-2u^2-2y^\mathsf T x+x^\mathsf T Cx+\|Cx\|^2.
```

Completing the square, this equals

```math
\frac{67u}{4}-2u^2-t+\|Cx-\mathbf1+x/2\|^2.
```

If the subset is a union of components, all these rows have $`b_i\ge3`$. There are at most 6 such rows for $t=9$ and at most 13 for $t=10$, by (1). The bound exceeds 13 when $`2\le u\le5`$ and $`t\le10`$. Hence the graph is connected except possibly for one isolated position.

At $t=9$, (1) gives $`y_j\le4`$, so each position occurs in at least ten row supports, ruling out isolation. At $t=10$, an isolated position $j$ consumes at least

```math
3(14-y_j)+y_j(y_j-1)=38+(y_j-2)^2
```

of the budget 40. There is at least one such occurrence, and every one is in a row of size three, since size four would add five more. On the connected nine positions all fractional rows equal one vector up to sign. A triple through the isolated position forces its fractional row to be twice that vector up to sign.

In the connected case write $`g_j=z_j g`$ with all $`z_j=\pm1`$. In the isolated case one coefficient has magnitude two instead. Symmetry, using a position of coefficient 1 after a possible sign change, gives

```math
C=M+\alpha zz^\mathsf T,\qquad
M\text{ symmetric integral},\qquad \alpha=a/q
```

with $`q>1`$ and the fraction reduced. The integrality of $`C\mathbf1`$ and $`C^2+C`$ gives $`q\mid\sum z_j`$ and $`q\mid z^\mathsf T z`$. For the latter, multiply the matrix equation by $q$ and inspect a diagonal entry with $`z_j=1`$. In the isolated case $q$ divides 13 but the sum is odd and has magnitude at most eleven. Thus the graph is connected.

At $t=9$ we now have $`q\mid9`$, so $`|\sum z_j|\ge3`$. Only rows of size at least three can contribute to the sum of $Bz$. By (1) their total size is at most 18. Also $`\sum y_j\le18`$ by (1) and Cauchy–Schwarz. But

```math
42\le14\left|\sum z_j\right|\le\left|\sum_i (Bz)_i\right|+\sum_j y_j\le36 .
```

It remains to treat $t=10$ and $`q=2,5,10`$.

## The three denominators

**Denominator two.** All $`b_i`$ are even. The diagonal entries of $D$ are integral, its off-diagonal entries odd halves. Thus $`y_j\ge2`$. An off-diagonal entry of magnitude at least $`3/2`$ would raise both corresponding $`y_j`$ to at least four. This exhausts (1), since $`2\cdot12+8\cdot2=40`$. All diagonal entries of $D$ would have to vanish. But $`\mathop{\mathrm{tr}} C=\mathop{\mathrm{tr}} F`$ is divisible by seven, from the principal eigenvalue 14 and 98 remaining eigenvalues in $`\{3,-4\}`$. A zero diagonal of $D$ would give trace $`-5`$ for $C$.

All off-diagonal entries of $D$ therefore have magnitude $`1/2`$ and $`y_j=2+D_{jj}^2`$. Equation (1) excludes $`|D_{jj}|\ge2`$. The number of threes among the $`y_j`$ is even, since $`\sum b_i`$ is even. Thus $`\sum y_j(y_j-1)\equiv4\pmod8`$, whereas all $`b_i(b_i-2)`$ are multiples of eight. This contradicts (1).

**Denominators five and ten.** Since $`q\mid\sum z_j`$, the signs are balanced or all the same. In the latter case $`Bz\equiv0\pmod q`$ forbids size-two rows, contrary to connectivity. Thus five signs occur each way. Put $`u=Cz`$, integral because $`q\mid10`$. Expanding $`C^2+C`$ gives

```math
2z_j u_j\equiv10\alpha-1\pmod q
```

on the diagonal. If $`Bz=0`$ then $`u=3z`$ for our default completion, so $`10\alpha\equiv7\pmod q`$. Switching the eigenvalue on this line replaces $`\alpha`$ by $`\alpha-7/10`$. For $q=10$ this is integral and finishes the construction. For $q=5$ it has denominator two, just ruled out.

If $`Bz\ne0`$, we must have $q=5$. Each nonzero entry is $`\pm5`$ and requires all five positions of one sign and no others. There is at most one row of each kind since two known rows have at most two common positive positions. From the equation for $F$ we have

```math
120=\|Bz\|^2+\|u\|^2+z^\mathsf T u.
```

The last two terms sum to an even number, so both kinds occur. Write $`Bz=5(e_i-e_j)`$ and $`d=1-H_{ij}`$. The equation $`Bu=-(H+I)Bz`$ at these two positions gives $`z^\mathsf T u=-10d`$, hence $`\|u\|^2=70+10d`$. The diagonal congruence gives $`u\equiv k z\pmod5`$ for some integer $k$. Therefore

```math
0\equiv\|u-kz\|^2=70+10d+20kd+10k^2\pmod{25}.
```

It would follow that $`(k+d)^2\equiv3\pmod5`$ since $`d^2=d`$. This is impossible.

The induction gives a binary symmetric matrix with zero diagonal and the required degree and product equations. The open step is to construct or exclude the starting family of 89 signed words.
