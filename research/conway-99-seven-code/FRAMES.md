# Short integral lifts and changes of the seven-frame

[Code and notation](README.md) · [Integer checks](check_lifts.py) · [Sources](SOURCES.md) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352)

**Research note, 12 December 2026.** Suppose a Conway graph exists. Let $`S=I+2A-J`$, $`C=\mathop{\mathrm{im}} S`$ modulo seven and $`r=\dim C`$. Consider its integral lattice

```math
L=\{x/\sqrt7:x\in\mathbb Z^{99},\ x\bmod7\in C\}.
```

We use squared norms. The integral numerators of norm-seven vectors and the shortest characteristic vectors are determined by the same two sets of 99-coordinate labels. **Every orthogonal frame of 99 norm-seven vectors of this lattice yields a Conway graph** after orienting the vectors. Its Seidel rank modulo seven is at most $r$. We give the exact drop below.

These results do not force the existence of any frame producing a smaller rank. They apply without selecting one of the two possible minima of the full translated negative eigenlattice.

## The two sets

Use $`\mathbf1`$ for the all-ones column. Take the following two sets of integral columns.

```math
\mathcal P=\{p:Ap=-4p-2\mathbf1,\ p^2=23,\ p\bmod7\in3\mathbf1+C\},
```
```math
\mathcal Q=\{q:Aq=3q+2\mathbf1,\ q^2=30,\ q\bmod7\in4\mathbf1+C\}.
```

Here and below the square of a column means its dot product with itself. Their sums are respectively $`-11`$ and 18. The standard examples are the columns of $`3I-A`$ and $`4I+A`$ respectively, by direct substitution. Centering gives orthogonal restricted eigenspaces, hence $`p^\mathsf T q=-2`$ for every pair.

* Up to overall sign the norm-seven vectors of $L$ have exactly the numerators $`p+q`$ with $`p\in\mathcal P`$ and $`q\in\mathcal Q`$. Each pair gives a different numerator with sum seven.
* A vector $v$ of $L$ is characteristic if $`v^\mathsf T w\equiv w^2\pmod2`$ for every $`w\in L`$. The characteristic minimum is 21. Up to overall sign its vectors have exactly the numerators $`\mathbf1+2p`$ and $`\mathbf1-2q`$. The two sums are 77 and 63 respectively. Vectors of different types in those orientations have inner product seven.
* Consequently if $`P=|\mathcal P|`$ and $`Q=|\mathcal Q|`$, the respective counts, including negatives, are $`2PQ`$ and $`2(P+Q)`$. In particular they are at least 19,602 and 396. These are counts in $L$, which differs from the [unimodular lattice from modulus 49](LIFT.md#the-lift-in-a-full-graph).

## Arithmetic of a lift

If $`x/\sqrt7\in L`$, write $`n=x^2`$ and $`\sum_i x_i=7m`$, negating if necessary so that $`m\ge0`$. The first is a multiple of seven by self-orthogonality. Set

```math
y=(A-3I)x/7,\qquad z=(A+4I)x/7=x+y.
```

These are integral since $`C\subseteq\ker(A+4I)`$ modulo seven. In fact both residues are in $`C+\langle\mathbf1\rangle`$. Write $`x=Sf+7g`$ and use $`(A-3I)S=7(3I-A-J)`$, together with $`2(A-3I)\equiv S+J`$. Thus the squares of $y,z$ reduce to the squares of their sums. The graph equation gives

```math
Ay=-4y+2m\mathbf1,\qquad Az=3z+2m\mathbf1,\qquad
\sum_i y_i=11m,\qquad \sum_i z_i=18m ,
```
```math
y^\mathsf T z=2m^2,\qquad y^2+z^2=n+4m^2,\qquad
y^2\equiv z^2\equiv 2m^2\pmod7.
```

Use $`49m^2\le99n`$. For any integral entry $t$ we have $`t^2\ge\max(t,3t-2)`$ and $`t^2\equiv t\pmod2`$. The [short enumeration](check_lifts.py) applying these inequalities to $y,z$ gives all numerical possibilities through $n=49$.

| $n$ | $m$ | Pairs $`(y^2,z^2)`$ |
| --- | --- | --- |
| 14, 28 or 42 | 0 | Any two nonnegative multiples of 14 with sum $n$ |
| 42 | 2 | $`(22,36)`$ |
| 49 | 1 | $`(23,30)`$ |
| 49 | 5 | $`(57,92)`$ |

The table excludes positive $n=7,21,35$. The row at $n=42,m=2$ requires binary $y,z$, since each square equals its sum. Their supports are a Hoffman coclique of size 22 and a size-36 set satisfying $`Az=3z+4\mathbf1`$. They intersect in eight sites.

There is no integral column $b$ with $`Ab=3b+\mathbf1`$ and square eleven. Its sum would be nine, so it has just one exceptional coordinate equal to $`-1`$ or 2 and all others binary. A negative site would need neighbor sum $`-2`$. A doubled site would require all seven singles as neighbors, whereas each single needs sum four and can see only the center and at most one mate.

For $n=49,m=5$, take $`b=\mathbf1-z`$ to get this impossibility. For $n=49,m=1$, put $`p=-y`$, $`q=z`$. These give the required pair and are uniquely determined by $x$. Conversely $`p+q`$ has residue in $C$ and square $`23+30-4=49`$.

## Characteristic minimum

Testing against $`\sqrt7 e_i`$ shows that a characteristic vector has all numerator entries odd. This condition suffices by reducing the integral pairings modulo two. Since the numerator square is divisible by seven and is at least 99 and congruent to 99 modulo eight, it is at least 147.

At equality $y$ is odd and $z$ even. Use $`t^2\ge\max(1,4t-3)`$ on odd entries and $`t^2\ge\max(2t,6t-8)`$ on even entries. In addition $`y^2\equiv99\pmod8`$. The same [check](check_lifts.py) leaves

```math
(m,y^2,z^2)=(1,107,44),\ (9,99,372),\ (11,235,396).
```

The first would give the excluded $`b=z/2`$ of square eleven. For $m=9$, equality in $`y^2\ge99`$ and the sum force $`y=\mathbf1`$, giving $`q=\mathbf1-z/2\in\mathcal Q`$ and $`x=\mathbf1-2q`$. For $m=11$, $`z=2\mathbf1`$, giving $`p=(\mathbf1-y)/2\in\mathcal P`$ and $`x=\mathbf1+2p`$. The converses and the cross product now follow by substitution. Standard columns give equality.

## A frame always gives a graph

Let the frame numerators be the columns of $X$. Each column has sum seven after orientation. Hence $`R=X/7`$ is rational orthogonal with $`R\mathbf1=\mathbf1`$. Put $`N=\mathbb Z^{99}`$, $`T=S/7`$ and

```math
M=L/\sqrt7=N+TN .
```

The last equality is the definition of the residue code. We have $`M^*\subseteq N`$, $`7M\subseteq M^*`$ by integrality of $L$, and $`TM\subseteq M`$ since $`T^2=I+J`$. Also $`RN\subseteq M`$. Thus $`S'=R^\mathsf T S R`$ is integral by the pairings of $M$ with $`7TM`$. As the denominators of $R$ are odd and it fixes the constants, $`S'\equiv I+J\pmod2`$. It follows that

```math
A'=(S'-I+J)/2=R^\mathsf T A R
```

is integral. Its row sums are 14 and $`(A')^2+A'=12I+2J`$. Subtracting the row sum from the corresponding diagonal equation gives

```math
(A'_{ii})^2+\sum_{j\ne i} A'_{ij}(A'_{ij}-1)=0 .
```

Hence $A'$ is binary, symmetric and loopless.

## Exact change of rank

Let $`r'`$ be the Seidel rank of $A'$ modulo seven. The quotient $`V=M/M^*`$ has dimension $`2r`$ over $`\mathbb F_7`$, since $`[M:N]=7^r`$ and $N$ is unimodular. It has a nonsingular symmetric form induced by seven times the ordinary dot product. In $V$, $T$ is a self-adjoint involution since $`JM\subseteq\mathbb Z\mathbf1\subseteq M^*`$. The subspaces $`N/M^*`$ and its image under $T$ span $V$ and both have dimension $r$. They are exchanged by $T$, so each eigenspace $`V_\pm`$ of $T$ has dimension $r$.

The unimodular lattice $`RN`$ lies between $`M^*`$ and $M$. Thus $`W=RN/M^*`$ is its own orthogonal complement. Projecting $W$ to $`V_+`$, the orthogonal complement of the image in $`V_+`$ is $`W\cap V_+`$. The kernel is $`W\cap V_-`$. Dimension counting gives

```math
d=\dim(W\cap V_+)=\dim(W\cap V_-).
```

On the other hand $`7^{r'}=[RN+TRN:RN]`$ by conjugating the defining index by $R$. Since $`W\cap TW`$ is the direct sum of these two intersections,

```math
r'=r-2d .
```

One can test the drop on either set of labels. Let $`B_-`$ and $`B_+`$ have columns $p$ and $q$ from the frame pairs. Then

```math
\mathop{\mathrm{rank}}_7(2B_-+J)
=\mathop{\mathrm{rank}}_7(2B_+-J)
=r-d .
```

Indeed the map $`V\to C`$ sending the class of $v$ to $`7v\bmod7`$ has kernel $`N/M^*`$ and is injective on each eigenspace. Apply it to $`(I-T)W`$ and $`(I+T)W`$, using $`T x=2q-x-\mathbf1`$ for each numerator $`x=p+q`$.

In particular if there is any graph, take one of least Seidel rank. For that graph every such frame has both indicated matrices spanning the entire original code. The standard frame always does so. No argument here forces another frame that violates this condition.
