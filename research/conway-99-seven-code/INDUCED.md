# Completion with seven or eight vertices deleted

[The code](README.md) · [Real marks](MARKS.md) · [Decoder](induced.py) · [Comparison](SOURCES.md) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352)

**Theorem, 12 December 2026.** Let $A$ be the adjacency matrix of a simple graph on $n$ vertices, $`91\le n\le99`$. Test whether

```math
G=3I-A+J/9,\qquad H=4I+A-2J/11
```

are both positive semidefinite with ranks at most 44 and 54, respectively. If $n=91$ and no vertex has degree 13, add one more test,

```math
\mathop{\mathrm{rank}}\nolimits_{\mathbb F_2}\Delta\le6,
\qquad\Delta=12I+2J-A^2-A .
```

Then the graph extends as an **induced subgraph** of an $`\mathrm{srg}(99,14,1,2)`$ if and only if it passes the tests. An extension is unique up to relabeling the deleted vertices, with no nonidentity automorphism fixing the given vertices pointwise.

The input has just the edges among the $n$ given vertices. No incidences to the deleted vertices, common-neighbor bounds, or other labels need to be supplied. For comparison, [98 real marks](MARKS.md) need only the first of the two real Gram tests. These are equivalences. We do not know a matrix passing the tests. Neither a lattice minimum nor an automorphism is assumed.

## Real completion

For the full graph, $G,H$ are seven times the orthogonal projectors for the eigenvalues $-4,3$. Their restrictions give the two real tests. Conversely let $d=99-n$. In the Euclidean hyperplane perpendicular to the all-ones vector of length 99, the $n$ vectors $`e_i-\mathbf1/99`$ have Gram matrix $`I-J/99=(G+H)/7`$. We may therefore identify this hyperplane isometrically with $`\mathbb R^{44}\oplus\mathbb R^{54}`$ so that these vectors have projected Grams $`G/7,H/7`$. Indeed concatenate two Gram realizations, identify the spans, and extend the isometry on the orthogonal complements. Use the operator acting by $-4,3$ on these two summands and by 14 on constants. Its matrix in the original site coordinates has upper block $`(-4G+3H)/7+14J/99=A`$. Denote the whole real symmetric matrix by

```math
F=\begin{pmatrix} A&B\\ B^\mathsf T&C\end{pmatrix}.
```

It has trace zero and satisfies $`F^2+F=12I+2J`$ and $`F\mathbf1=14\mathbf1`$. This already proves the result at $d=0$. For $d>0$ put $`z=\mathbf1_d`$, write $x_i$ for the rows of $B$ as column vectors and put

```math
b_i=14-\deg_A(i),\qquad y=Cz,\qquad s=z^\mathsf T y .
```

We have

```math
BB^\mathsf T=\Delta,\quad x_i^2=x_i\cdot z=b_i,\quad
C x_i=2z-x_i-\sum_{j\sim i} x_j,\quad
B^\mathsf T B=12I+2zz^\mathsf T-C-C^2 .
```

In particular the $x_i$ pair integrally with one another. Taking the trace of the last equation and evaluating it on $z$, with $`\sum b_i=14d-s`$ and $`\mathop{\mathrm{tr}}C=0`$, gives

```math
\mathop{\mathrm{tr}} C^2=s,\qquad
\sum_i b_i(b_i-2)+\|y\|^2-s=2d(d-8).                       \tag{1}
```

## One missing neighbor

If $b_i=1$, rotate the last $d$ coordinates fixing $z$ so that $x_i=e_1$. This is possible since both have norm one and pairing one with $z$. The first column of $B$ is now the integral column $`\Delta_{\cdot i}`$. For any entry $a$ of this column, $`\sum_k (x_j)_k((x_j)_k-1)=0`$ in its row gives

```math
a(a-1)\le(d-1)/4.
```

Thus for $d\le8$ the column is binary. Also $`C_{11}=1-\sum_{j\sim i}\Delta_{ji}`$ is even, since $`\sum_{j\sim i}\Delta_{ji}=\deg_A(i)-2e(N_A(i))`$, with $e$ counting induced edges. The diagonal equation for $F$ minus the row sum gives

```math
C_{11}^2+\sum_{k\ne1} C_{1k}(C_{1k}-1)=0.
```

This forces $`C_{11}=0`$. Adjoin this visible column and row with zero diagonal. The larger induced submatrix passes the real tests since the full real completion still witnesses them. In any graph extension the added vertex is the unique missing neighbor of $i$ and must have precisely this visible column.

If no such $i$ exists then $b_i(b_i-2)\ge0$ for every $i$. Also $`\|y\|^2-s\ge-d/4`$. By (1) this is impossible for $1\le d\le7$. This proves the theorem down through $n=92$, and for $n=91$ with a degree-13 vertex.

## The remaining eight-dimensional case

Suppose $d=8$ and every $b_i\ne1$. Equation (1) gives $`\sum b_i(b_i-2)\le2`$, so each $b_i$ is 0 or 2. Now $`\|y\|^2=s`$, $0\le s\le8$, and $s$ is even. Write $m=56-s/2$ for the number of nonzero rows.

In fact $s=0$ or $8$. All entries of $By$ are even since $`BC=2J-(I+A)B`$ and $`Bz=b`$. Their sum is $`(14z-y)\cdot y=13s`$. So

```math
26s\le \|By\|^2
=12s+2s^2-y^\mathsf T(C+C^2)y
\le (49/4)s+2s^2 .
```

This uses $`C+C^2\succeq-I/4`$. Thus $y=\epsilon z$ with $`\epsilon=s/8\in\{0,1\}`$. The matrix $`B^\mathsf T B`$ is positive definite because $`\mathop{\mathrm{tr}}C^2\le8`$ implies $`\lambda_{\max}(C+C^2)\le8+\sqrt8<12`$.

If an actual graph extension exists, every row of $B$ then has even weight. In the binary field these rows lie in the even-sum hyperplane of dimension seven, whose restricted dot product has rank six. This proves necessity of the last test.

### Many roots

Assume the binary test passes. Let $`u=z/2`$, of squared norm two. Define the lattices

```math
L=\langle z,x_1,\ldots,x_n\rangle_{\mathbb Z},
\qquad M=L+\mathbb Z u .
```

They are even integral of rank eight. The nonzero $x_i$ are roots (squared norm two) satisfying $`x_i\cdot u=1`$. Project these roots off $u$ to $`h_i=x_i-u/2`$. Their squared norms are $3/2$. Distinct lines have absolute mutual product $1/2$ by integrality. If one line has multiplicity $l$ among the $m$ projections, take a representative $h_i$ and use the bound on $`B^\mathsf T B`$ on $`z^\perp`$:

```math
m/4+2l=\sum_{j:b_j=2}(h_i\cdot h_j)^2
\le(49/4)(3/2).
```

Thus $l\le2$ and there are at least 26 lines. Each line gives two different roots $`x_i,u-x_i`$ of $M$ pairing to one with $u$.

We recall the small root calculation to make the identification of $M$ explicit. Its norm-two vectors generate it and form a single component since all generators $`u,x_i`$ with $b_i=2$ meet $u$. Order the roots by a generic linear functional. Each positive root is a sum of positive roots indecomposable as sums of two positive roots, by induction in this ordering. Distinct indecomposables have pairings zero or minus one, since a pairing one makes their difference a root. They are independent, since equating two nonempty disjoint positive linear combinations gives a common squared norm at most zero, contradicting positivity under the functional. These eight simple roots therefore give an integral basis. Their graph of pairings minus one is connected, since norm-two vectors cannot split across orthogonal even summands.

The Gram matrix $2I$ minus the diagram adjacency is positive definite. A cycle, a four-leaf star, or two branch vertices joined by a path with two extra leaves at each end violate this. Use coefficients one on a cycle, or two on the center or the path and one on the leaves. So the diagram is a path or has three arms with lengths $a,b,c$ summing to seven. Eliminating the paths requires $`1/(a+1)+1/(b+1)+1/(c+1)>1`$. The options are the path, $`(1,1,5)`$ and $`(1,2,4)`$.

The path gives the sum-zero lattice on nine coordinates, using successive coordinate differences. The second gives $`D_8=\{v\in\mathbb Z^8:\sum v_i\text{ even}\}`$ using consecutive differences and the sum of the last two coordinate vectors. At a root $u$ these give only 14 and 24 roots respectively pairing to one, by listing differences or signed two-site vectors. This is too few. The last gives

```math
M\simeq E_8=D_8+\mathbb Z(\mathbf1/2).
```

Indeed use $`e_1+e_2`$, $`e_{i+1}-e_i`$ for $1\le i\le6$, and $`(1,-1,-1,-1,-1,-1,-1,1)/2`$. Their Gram determinant is one by the same path elimination.

### Which sublattice?

If $u\in L$ then $L=M$. As $z=2u$, the $x_i$ would span the reduction of $M$ modulo two. Unimodularity would give $`\mathop{\mathrm{rank}}_2\Delta=8`$, contrary to the test. Hence $L$ has index two in $M$. By unimodularity it is given by the even pairings with some $`c\in M`$ nonzero modulo $2M$, with $`c\cdot u`$ odd.

Every such class has a representative of squared norm two or four. Indeed the 240 roots give 120 distinct classes, since two distinct nonopposite roots have difference of squared norm below eight. The 2,160 vectors of squared norm four have types $`(\pm2,0^7),(\pm1^4,0^4),(\pm3/2,\pm1/2^7)`$ up to permutations and the lattice parity condition. Two nonopposite such vectors in the same class are orthogonal since both their sum and difference have squared norm at least eight. Thus they give at least $2160/16=135$ further classes, disjoint from the root classes by the norm modulo four. Together these exhaust the 255 nonzero classes.

If $c$ is a root then $`c\cdot u=\pm1`$. Every $`c\cdot x_i`$ is even, so nonzero only at $`x_i=\pm c`$, with at most two occurrences by the line bound. But

```math
8\ge\|Bc\|^2\ge24+8-2(8+\sqrt8)>8 .
```

Thus we may take $`c^2=4`$. By an isometry of $E_8$ take $`c=2e_1`$. To see transitivity, a half-integral vector of norm four differs from a signed doubled unit at its largest coordinate by a root, whose reflection interchanges the vectors. For four unit entries use a half-integral root with signs agreeing at three of them and disagreeing at one, with the other signs chosen for parity. Reflection gives a half-integral vector of norm four. Coordinate permutations and even sign changes suffice for the doubled units.

Now $L=D_8$. The root $u$ outside $D_8$ is half-integral, and even sign changes make $`z=2u=\mathbf1`$. Every nonzero $x_i$ is a positive pair of coordinate vectors since it has squared norm two and sum two.

### The missing block

We have $`C L\subseteq L`$ from the displayed equations for $`C x_i`$ and $`Cz=14z-\sum x_i`$. Each column of $C$ is therefore half-integral, and any two differ by an integral column, since $2e_i$ and $e_i-e_j$ lie in $D_8$. By symmetry the fractional part is the same in all positions. The case of nonintegral halves would give $`\mathop{\mathrm{tr}} C^2\ge16`$, impossible. Thus $F$ is integral. The row sum subtracted from the diagonal equation gives

```math
F_{ii}^2+\sum_{j\ne i}F_{ij}(F_{ij}-1)=0 ,
```

forcing a simple graph.

For uniqueness, every possible binary realization of $B$ now gives the same $D_8$ with $z$ fixed. Indeed its rows and $z$ generate a sublattice of $D_8$ of the same determinant. Any two realizations are related by an isometry since all their mutual products agree. The dual of $D_8$ consists of the integral and the all-half-integral vectors, whose only norm-one vectors are the signed coordinate units. Hence the isometry fixing $z$ is a permutation. Full column rank of $B$ determines $C$ from $BC$. This also proves the pointwise assertion.

## Decoding and checks

Use `python3 -B induced.py < input.json` here for a square JSON adjacency matrix. The exact tests use symmetric elimination over the integers and bit elimination at two. In the exceptional eight-site case, $C$ is either empty or a perfect matching since its row sums are $`\epsilon`$. Consequently $`B^\mathsf T B`$ shows that every unordered pair of coordinates occurs at least once. Distinct pairs sharing a coordinate have product one, so the decoder recovers the eight stars of seven distinct pairs. Any pairwise intersecting family of at least four distinct pairs shares a coordinate. The product-two repetitions are then restored. All 99 rows and all pair products are checked before output.

`python3 -B induced.py --control` checks the recovered pair incidences on two synthetic eight-coordinate blocks, distinguishes an integral $E_8$ obstruction to the binary test, and reconstructs deleted vertices on two graphs with other parameters. The synthetic rows test only the factorization and rank steps. They are not asserted to come from an order-91 graph. This proof has author checks only, with no independent review or Lean verification.
