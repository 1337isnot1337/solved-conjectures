# Comparing complementary splits in three coordinates

This lemma is part of the [linear error argument for Erdős 616](LINEAR-ERRORS.md).
It uses the same setting as the [earlier geometric lemma](FINITE-ROWS.md).
Here the split size is fixed. We compare the two choices of part in each split.
They give a symmetry between three functions of two sets, with a short
obstruction from four half-size exchanges.

## Statement

All measures are cardinalities divided by a positive integer $`t`$. A unit
has measure one, and a plus sign between sets denotes disjoint union.
Let $`X,Y,Z`$ be disjoint units. A family of sets called rows contains
$`X+Y,X+Z,Y+Z`$. All rows have measure two and pairwise intersections of
measure at least $`1-\eta`$, with $`\eta\ge 0`$.

Take $`0\lt a\le 1/3`$ with $`at`$ an even integer. For all $`a`$-sets
$`I\subseteq X`$ and $`J\subseteq Y`$ suppose we have a unit $`L_Z(I,J)`$
outside $`X+Y`$ giving the two rows

```math
 (X\setminus I)+J+L_Z(I,J),\qquad
 I+(Y\setminus J)+L_Z(I,J).
```

Use the same hypothesis with the three units permuted. If $`a\gt170\eta`$,
then every such completion satisfies

```math
 |L_Z(I,J)\setminus Z|\le 6\eta.
```

We may fix one choice for each split, prescribing any one completion
whose bound is sought.

## Symmetry

Put $`D_Z(I,J)=Z\setminus L_Z(I,J)`$ and $`E_Z(I,J)=L_Z(I,J)\setminus Z`$.
Write $`d_Z`$ for their common measure. Define $`D_Y(I,N)`$ and $`D_X(J,N)`$
and their counterparts in the same way for $`a`$-sets $`N\subseteq Z`$.
Comparison of the first displayed row with $`Y+Z`$ gives $`d_Z\le a+\eta`$.

For fixed $`I,J,N`$ abbreviate $`j=|J\cap D_Y|`$, $`n=|N\cap D_Z|`$ and
$`e=|E_Y\cap E_Z|`$. Compare the first row for $`L_Z`$ with the second
row for $`L_Y`$, then the second for $`L_Z`$ with the first for $`L_Y`$.
For example the first comparison counts $`a-j`$ in $`Y`$, $`1-a-d_Z+n`$
in $`Z`$ and $`e`$ outside the three units. Thus

```math
 j-n+d_Z-e\le\eta,\qquad n-j+d_Y-e\le\eta.
```

In particular $`|j-n|\le\eta`$ and $`|d_Z-d_Y|\le 2\eta`$. The argument is
symmetric under relabeling the units, since both rows of each split are
available. We will use that the three numbers

```math
 |D_Z(I,J)\cap N|,\qquad |D_Y(I,N)\cap J|,\qquad |D_X(J,N)\cap I|
 \tag{1}
```

differ pairwise by at most $`\eta`$. Also, any two missing-set sizes
differ by at most $`6\eta`$. Indeed two entries sharing one argument
in different functions are compared directly. Even to change both
arguments of the same function we use only three comparisons, as in
$`D_Z(I,J),D_X(J,N),D_Y(I',N),D_Z(I',J')`$.

## Small or almost full

Let $`d`$ be the largest missing-set size. For disjoint $`I,I'`$ the identity
up to error in (1) implies, for every $`N`$,

```math
 |D_Z(I,J)\cap N|+|D_Z(I',J)\cap N|
 \le |D_X(J,N)|+2\eta\le d+2\eta.                  \tag{2}
```

Take a maximizing $`D_Z(I,J)`$, relabeling if necessary. The other set
$`D_Z(I',J)`$ has measure at least $`d-4\eta`$ by comparing both with
$`D_X(J,N)`$. Maximizing the left side of (2) over $`N`$ gives at least
$`\min(a,2d-4\eta)`$, by taking as much of the union as possible. Thus
either $`d\le6\eta`$ or $`d\ge a-2\eta`$.

Suppose we are in the latter case. All missing sets have size at least
$`a-8\eta`$. The two on the left of (2) have union of measure at least
$`a`$. Otherwise a set $`N`$ containing the union would give
$`2a-16\eta\le a+3\eta`$. Taking $`N`$ in the union and including as much
of the intersection as possible now shows that the intersection has
measure at most $`3\eta`$. This applies to any one of the three functions
with one fixed argument and two disjoint choices of its other argument.

## Two simultaneous exchanges

Fix disjoint $`I_1,I_2`$ in $`X`$ of measure $`a`$ and an $`a`$-set $`N`$ in $`Z`$.
The two sets $`A_i=D_Y(I_i,N)`$ overlap in at most $`3\eta`$. Take disjoint
$`a`$-sets $`J,K`$ in $`Y`$ with

```math
 |J\setminus A_1|,\ |K\setminus A_2|\le11\eta,\qquad
 |A_1\setminus J|,\ |A_2\setminus K|\le12\eta.
```

Indeed use as much as possible of the exclusive portions and fill the
two sets disjointly. Split $`J=J_1+J_2`$ and $`K=K_1+K_2`$ into equal
halves and put

```math
 U_{ij}=D_Z(I_1,J_i+K_j),\qquad
 V_{ij}=D_Z(I_2,J_i+K_j).
```

By (1) each of these eight sets meets $`N`$ in measure at least
$`a/2-12\eta`$.

For fixed $`i`$ we claim that

```math
 |N\cap(U_{i1}\setminus U_{i2})|\le18\eta.            \tag{3}
```

Take an $`a/2`$-set $`B`$ in $`Y`$ disjoint from $`J+K`$, and put
$`W=D_Z(I_1,B+K_1)`$. We have $`|N\cap W|\le13\eta`$ by (1) and the bound
on $`A_1\setminus J`$. For any $`a`$-set $`M`$ in $`Z`$, (1) gives

```math
\begin{aligned}
 |M\cap U_{i1}|-|M\cap U_{i2}|
 &\le |K_1\cap D_Y(I_1,M)|-|K_2\cap D_Y(I_1,M)|+2\eta
 \\ &\le |M\cap W|+3\eta .
\end{aligned}
```

Start $`M`$ with $`N\cap(U_{i1}\setminus U_{i2})`$. Fill to size $`a`$
avoiding $`U_{i2}\cup W`$ as far as possible. This union has measure
at most $`2a+2\eta`$, so at most $`2\eta`$ of the added part need meet it.
Since $`M`$ can be filled avoiding $`U_{i2}`$ entirely
($`1-a-\eta\ge a`$), we may assign this possible extra $`2\eta`$ to $`W`$.
This proves (3).

By the same argument
$`|N\cap(V_{12}\setminus V_{22})|\le18\eta`$. Inside $`N`$ consider
$`U_{11},V_{11},V_{12}`$. The first two overlap by at most $`3\eta`$.
The first and third overlap by at most $`21\eta`$ by replacing $`U_{11}`$
with $`U_{12}`$. The last two overlap by at most $`21\eta`$ by replacing
$`V_{12}`$ with $`V_{22}`$, since $`J_1+K_1`$ and $`J_2+K_2`$ are disjoint.
Taking the union in $`N`$ gives

```math
 a\ge 3(a/2-12\eta)-45\eta .
```

This forces $`a\le162\eta`$, contradicting the hypothesis. The
only remaining possibility is $`d\le6\eta`$, as claimed.
