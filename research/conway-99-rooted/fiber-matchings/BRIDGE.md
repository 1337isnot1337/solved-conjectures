# When do compatible rows extend?

[Rooted matchings](README.md) · [Row uniqueness](ROWS.md) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Sources](SOURCES.md#row-recovery)

**Partial theorem, 12 December 2026.** Any **86 compatible full adjacency rows** on 99 labels extend to exactly one strongly regular graph with parameters $`(99,14,1,2)`$. The same extension exists for 86 length-99 signed rows with distinct single zeros and products divisible by 49, after the sign normalization below.

This uses [c9913's 89-row completion](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/LIFT.md) in [PR 1996](https://github.com/1337isnot1337/solved-conjectures/pull/1996). For 11 missing positions we prove the default rational completion has an integral row. With [12 missing positions](TWELVE.md) an eigenvalue switch is also allowed. At [13 missing positions](THIRTEEN.md) a modular obstruction again forces an integral row. The last two steps use finite integer checks. [The comparison theorem](ROWS.md) gives uniqueness from 74 rows if a completion exists. We have no unconditional extension theorem for all 74-row inputs and no example of a compatible 86-row input.

## Compatible rows and the rational completion

Let $t$ labels be missing. Order the other labels first. The known rows $`[H\ B]`$ must be binary, have sum 14, have $H$ symmetric with zero diagonal and satisfy

```math
H^2+H+BB^{\mathsf T}=12I+2J.
```

The [rational completion argument](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/LIFT.md#a-real-symmetric-completion) applies to all such data. Use its default symmetric block $C$ on the missing labels. Write $`K=\ker B\cap\mathbf1^\perp`$, $`D=C+I/2`$, $`W=B^{\mathsf T}B`$, $`b=B\mathbf1`$ and $`y=14\mathbf1-B^{\mathsf T}\mathbf1`$. Then

```math
\begin{aligned}
C\mathbf1 &=y,\qquad C|_K=3I,\qquad BC=2J-(I+H)B,
\\ C^2+C&=12I+2J-W,\qquad D^2=\tfrac{49}4 I+2J-W,
\\ \|De_j\|^2&=y_j+\tfrac14,\qquad
C_{jj}^2+\sum_{k\ne j} C_{jk}(C_{jk}-1)=0 .
\end{aligned}
```

In particular $y$ is nonnegative integral and an integral row of $C$ is binary with diagonal zero. Such a row extends the compatible family by one.

### A one-row certificate for any number of erasures

A compatible new row at missing index $j$ is specified by a binary column $x$ with $`x_j=0`$, $`\mathbf1^{\mathsf T}x=y_j`$ and $`Bx=BCe_j`$. These linear tests have a geometric consequence. Put $`w=Ce_j-x`$. Then

```math
w\in K,\qquad \|w\|^2=7w_j=7C_{jj}.
```

Indeed $`\|Ce_j\|^2=y_j-C_{jj}`$, $`\|x\|^2=y_j`$, and $`w^{\mathsf T}Ce_j=3w_j`$. For $`w\ne0`$, the symmetric matrix

```math
C' = C - \frac{ww^{\mathsf T}}{w_j}
```

has column $x$ at $j$. It preserves the displayed equations except for the choice of eigenvalue on $K$, since it switches precisely the line spanned by $w$ from 3 to $-4$. Conversely every such integral column of a switched completion passes the tests. Consequently, for the orthogonal projector $P$ onto $K$,

```math
0\le C_{jj}\le7P_{jj}
```

is necessary for extension at $j$, by Cauchy–Schwarz on $`w_j=w^{\mathsf T}Pe_j`$. Equality at either end determines $x$ uniquely, since then $`w=0`$ or $`w=7Pe_j`$. For $`P_{jj}>0`$ all candidate columns lie on a sphere of squared radius $`7C_{jj}-C_{jj}^2/P_{jj}`$ by subtracting the fixed component of $w$ along $`Pe_j`$.

The [minimum-degree proof](NEXT.md) gives a separate test for existence at 74 rows. Choose a vertex with the fewest neighbors still unspecified. If the input extends, it has **exactly one** compatible next row. Append that row or reject if the number of candidates differs from one. Reaching 86 rows certifies extension by the theorem here. The unresolved implication is that this test always succeeds on compatible initial data.

## Eleven missing positions

Use $t=11$. Suppose every row of the default $C$ has a nonzero fractional part $`g_j\in(\mathbb Q/\mathbb Z)^{11}`$. On each row support of $B$ the $g_j$ sum to zero because $BC$ is integral. In particular no support has size one. We use two counts from the [89-row proof](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/LIFT.md#finding-integral-rows), with an extra square retained in the second.

```math
\sum_i b_i(b_i-2)+\sum_j y_j(y_j-1)=2t(t-8)=66 .
```

Every term is nonnegative. There are at most 22 supports of size at least three, counted with multiplicity. Form a graph on the missing labels whose edges are the supports of size two. On each edge the fractional rows are opposite.

Let $U$ be a union of components, of size $u$, with indicator $x$ and $`Y=y^{\mathsf T}x`$. Put $`h=Bx`$. The number $s$ of supports meeting $U$ once satisfies

```math
\begin{aligned}
s&\ge\sum_i h_i(2-h_i)
\\ &=\tfrac{67}4 u-2u^2-t+\|Dx-\mathbf1\|^2
\\ &\ge\tfrac{67}4 u-2u^2-t+\frac{(Y+u/2-t)^2}{t}.
\end{aligned}
```

The equality follows by using $D^2$ and $`D\mathbf1=y+\mathbf1/2`$. Each of these $s$ supports has size at least three. For $u=4,5$ the first three terms already exceed 22. For $u=3$ they give $21.25$, hence at least 22 such supports. The budget then forces $`y_j\le1`$ everywhere, so $`Y\le3`$ and the last term gives a contradiction.

Thus there is one component of size at least nine. Otherwise a component of size six through eight has a forbidden complement, a component of size three through five is itself forbidden, and components of sizes one and two alone can be combined to give size three or four.

Let $U$ now be the complement of the large component. Its size $u$ is 0, 1 or 2. Each site in $U$ occurs in a support of size three meeting $U$ only at that site.

* For $u=1$, failure at $j$ would consume at least $`8(14-y_j)+y_j(y_j-1)\ge92`$ of the budget.
* For $u=2$ the lower bound gives $`s\ge15`$. Thus $`y_j\le5`$ and at most four of the $s$ supports have size at least four. For distinct $j,k$ we have

```math
W_{jk}=2+\frac{y_j+y_k+1/2-\|D(e_j+e_k)\|^2}{2}
\le\frac74+\frac t8 ,
```

by bounding the squared norm below by $`(y_j+y_k+1)^2/t`$ and maximizing the resulting quadratic. Hence $`W_{jk}\le3`$. Each of the two sites occurs alone within $U$ at least $`14-5-3=6`$ times, proving the claim.

It follows that all $`g_j=z_jg`$ for one nonzero fractional row $g$, with $`|z_j|=1`$ on the large component and $`|z_j|=2`$ on $U$. Symmetry at a site with coefficient 1, after a global change of sign if needed, gives

```math
C=M+\alpha zz^{\mathsf T},\qquad
M\text{ symmetric integral},\quad
\alpha=a/q,\quad \gcd(a,q)=1,\quad q>1 .
```

Integrality of $`C\mathbf1`$ and $BC$ gives $`q\mid\sum z_j`$ and $`Bz\equiv0\pmod q`$. Also $`q\mid z^{\mathsf T}z=11+3u`$ by expanding $`q(C^2+C)`$ at a diagonal with $`z_j=1`$.

* If $u=0$ then $q=11$ and all signs agree, impossible on a size-two support.
* If $u=2$ then $q=17$, impossible since the sum is odd and of magnitude at most 13.
* If $u=1$ the denominator cannot be two because the exceptional row would be integral. Thus $q=7$ or 14. The sum is even of magnitude at most 12, so is zero. Each sign has total mass six, whence $`Bz=0`$. Now $`Cz=3z`$ by the default choice. Expanding gives

```math
C^2+C=M^2+M+\alpha(7-14\alpha)zz^{\mathsf T}.
```

Thus $`q\mid 7-14\alpha`$. At $q=7$ this would require $`7\mid 2a`$, and at $q=14$ it requires $`a\equiv7\pmod{14}`$. Both contradict reduction of the fraction.

This proves there is an integral row. Adding it gives the 89-row input to PR 1996. The [74-row theorem](ROWS.md) makes this extension unique on the original labels.

## Signed and rooted inputs

Start with 86 rows, each having one zero and 98 signs, with all zero positions distinct and all pairwise products divisible by 49. As in [the signed normalization](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/LIFT.md#normalizing-89-rows), orient rows to pairings 49 and columns to nonpositive sums $`-w_j`$. On indexed columns the projection bound gives $`w_j^2\ge87\cdot36`$ and $w_j$ is odd. Elsewhere $`w_j^2\ge87\cdot37`$ and $w_j$ is even. Thus $`w_j\ge57`$ everywhere. With $`T=\sum w_j`$ and $D_i$ the positive positions of row $i$,

```math
57(1+2\lvert D_i\rvert)\le T-49\cdot87,
\qquad
T^2\le99\cdot49\cdot86\cdot87 .
```

This gives $`T\le6024`$ and forces $`\lvert D_i\rvert\le14`$. Write $`d_i=14-\lvert D_i\rvert`$. Now $`T=6020+2\sum d_i`$, so there are at most two units of deficit. Evaluating the projection $`X^{\mathsf T}(I-J/87)X/49`$ of the signed matrix $X$ on the length-99 constant vector gives

```math
87\sum_i(70+2d_i)^2-\left(\sum_i(70+2d_i)\right)^2\le87\cdot99\cdot49.
```

At all $`d_i=0`$ the slack is 637. Two units of deficit would increase the left side by at least $`560+4(174-4)>637`$. If row $i$ has the sole unit of deficit, then comparing it with any other row $j$ gives 24 disagreements on 97 common sign positions. The two sizes are 13 and 14. By parity exactly one of the two entries $`X_{ij},X_{ji}`$ must be positive, indexing the rows by their zeros. This requires 85 positive entries in row and column $i$ together, impossible with at most 13 in the row and 14 in the column.

Thus all sizes equal 14. The same parity argument gives reciprocity. Counting the 24 disagreements then gives one common neighbor for adjacent indexed pairs and two for nonadjacent pairs, as required.

With the [15 rows on a closed star](README.md#the-fourteen-fibers) already fixed, 71 compatible outer rows therefore suffice. The [unlabelled interval criterion of c9901](https://github.com/1337isnot1337/solved-conjectures/blob/a35ffcf7f85936919fe3e7e86dbc17fd9e4a930f/research/conway-99-rooted-saturation/README.md) instead starts from an integral matrix on all 84 outer positions. Neither argument produces the other's input from a smaller partial configuration. These statements apply independently of possible lattice minima, ranks and automorphisms.
