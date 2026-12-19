# How many arbitrary adjacency rows determine a Conway graph?

**Partial theorem, 12 December 2026.** If a strongly regular graph with parameters $`(99,14,1,2)`$ exists, **any 74 full rows** of its adjacency matrix determine it on the given labels. Any 73 determine its isomorphism class. More precisely, distinct labeled solutions differ on at least 26 rows, with equality exactly for transposing two labels. The 74-row threshold for labeled recovery is sharp conditional on existence.

No choice of neighborhood, symmetry, rank over a finite field or lattice minimum is assumed. In the [rooted coordinates](README.md#the-fourteen-fibers), fixing the 15 rows on the closed neighborhood and any 58 more already determines the labeling. Indeed no transposition can fix the 15 rows. A moved point among the 15 would change its row, and distinct outer points have different labels there.

This addresses uniqueness when comparing two completions. A [stronger single-row result](NEXT.md) gives another proof of uniqueness at 74. An [exact decoder](#recovering-the-missing-block) tests existence for a specified input of full rows. Neither argument supplies any feasible input on 99 points. See [sources and overlap](SOURCES.md#row-recovery) for the related rank and contact arguments of Yongxian Zhang.

## A single row change

Let $A,A'$ be distinct solutions on the same vertices. Write $`\Delta=A-A'`$, let $S$ consist of the $n$ nonzero rows of $`\Delta`$, and let $k_i$ count deleted edges incident with $i$. The number added is also $k_i$. By symmetry all changed entries lie in the square block on $S$. Subtraction gives

```math
A\Delta+\Delta A'=-\Delta .
```

For each $`y\in S`$, write $k=k_y$ and let $a,b$ indicate the disjoint sets of its lost and gained neighbors. Thus $`\Delta e_y=a-b`$. Both $a-b$ and $`A(a-b)`$ vanish off $S$.

For $k=1$ write $`a-b=e_i-e_j`$. The set $S$ contains $i,j$ and all other sites adjacent in $A$ to just one of them. This gives exactly 26 required sites. There are 24 distinguishing sites besides the endpoints both when they are adjacent and when they are not.

**For $`2\le k\le4`$ one has $`n\ge27`$.** For a site $`v\ne y`$ abbreviate $`a_v,b_v`$ by $u,w$ and put $`r=(Aa)_v,\ q=(Ab)_v`$. We have $`0\le r\le2`$ and $`r\le1`$ when $u=1$, by counting common neighbors with $y$. Pointwise,

```math
\begin{aligned}
2\mathbf1_S(v)
&\ge u+w+r+2q+(u q-w r)
\\ &\quad -(q(q-1)+w q)-3(qr+u q).
\end{aligned}
```

Indeed outside $S$ we have $`u=w=0`$ and $r=q$, giving a nonpositive right side. Inside, if $u=1$ the right side is $`1+r+q-q^2-3rq\le2`$. If $w=1$ it is $`1+2q-q^2-3rq\le2`$. Otherwise it is $`r+3q-q^2-3rq`$, at most two by separating $r=0$ from $`r\ge1`$.

Sum over $`v\ne y`$. The sums of $r,q$ are $13k,14k$ and the mixed difference sums to zero by symmetry. From $`A^2+A=12I+2J`$ on $b,b$ and on $a,b$, the last two parenthesized terms sum to $`2k(k-1)`$ and $`2k^2`$ respectively before applying their coefficients. Here $`(Ab)_y=0`$. Hence

```math
2(n-1)\ge45k-8k^2,
```

as needed.

## When each changed row loses at least five edges

Assume now $`k_i\ge5`$ on $S$. Write $`E=A[S],\ F=A'[S]`$, let $d_i$ be their common degrees, and put $`m=\sum_i d_i,\ D=\sum_i d_i^2`$. Each $d_i$ is at least five. Let $C$ be the common incidence matrix from the outside into $S$, and $W=C^{\mathsf T} C$. Then

```math
C(E-F)=0,\qquad W=12I+2J-E-E^2=12I+2J-F-F^2.
```

First $`n\ge22`$. No two rows of $E-F$ agree, since they would give at least five common neighbors in $A$. No exterior site has just one neighbor in $S$. A site with two such neighbors requires two opposite rows of $E-F$. The possible pairs are disjoint, each with at most two common neighbors, so there are at most $n$ such exterior sites. If their exterior counts are $c_v$ over all sites outside $S$, we obtain

```math
2n(n-1)-D=\sum_{v\notin S}c_v(c_v-1)
\ge 2\sum_{v\notin S} c_v-2n=26n-2m .
```

The equality follows by summing the off-diagonal entries of $W$. Thus $`16n\le D-2m+n\le n(2n-27)`$.

The image $V$ of $`\Delta`$ is centered, supported in $S$, and invariant under $A,A'$ by the subtracted equation. Their actions agree on its orthogonal complement. On $V$ both have only eigenvalues $3,-4$, with matching multiplicities by equality of trace. Each multiplicity is at most half the dimension since any intersection of the two corresponding eigenspaces lies in $`V\cap\ker\Delta=0`$. Thus the dimension is even, with equal multiplicities. The difference has operator norm at most seven, by bounding each quadratic form between $-4$ and $3$ on unit vectors in $V$. Consequently

```math
49\dim V\ge\mathop{\mathrm{tr}}(\Delta^2)
=2\sum_{i\in S} k_i\ge10n.
```

Since $`n\ge22`$, at least three copies each of $3,-4$ occur in $E$. Also $E,F$ are cospectral, using the split on $S$ into the restriction of $V$ and its orthogonal complement.

### The fourth moment

Let $o$ count ordered off-diagonal entries of $W$ equal to one. Off the diagonal $`E^2+E=2J-W`$ has entries zero, one and two, of sum $D$. Squaring its entries and including the diagonal gives

```math
\mathop{\mathrm{tr}}(E^4)+2\mathop{\mathrm{tr}}(E^3)+m=3D-o .
```

A directed edge lost from $E$ either has its unique common neighbor in $S$, or contributes to $o$. There are at most $`\mathop{\mathrm{tr}}(E^3)`$ directed edges of the first type. The analogous directed edges lost from $F$ are disjoint from those lost from $E$. Thus $`o\ge 10n-2\mathop{\mathrm{tr}}(E^3)`$ and

```math
\mathop{\mathrm{tr}}(E^4)\le 3D-m-10n.
```

Let $`\rho\ge m/n\ge5`$ be the largest eigenvalue of $E$. All eigenvalues are at least $-4$ by restriction. Evaluating the positive semidefinite matrix $`(\rho I-E)(E+4I)`$ on the constant vector gives

```math
D\le (\rho-4)m+4\rho n.
```

The six eigenvalues above contribute 75 and 1011 to the second and fourth moments. Separate also $`\rho`$ and apply Cauchy–Schwarz to the remaining squares. The resulting bounds are

```math
1011+\rho^4+\frac{(m-75-\rho^2)^2}{n-7}
\le \mathop{\mathrm{tr}}(E^4)
\le (3\rho-13)m+n(12\rho-10).
```

Maximize the right side minus the left over real $m$ by completing the square. This requires

```math
0\le (3\rho-13)(75+\rho^2)+\frac{n-7}{4}(3\rho-13)^2
+n(12\rho-10)-1011-\rho^4.
```

The expression increases with $n$. At $n=26$, four times it, in $`x=\rho-6\ge-1`$, is

```math
-4x^4-84x^3-529x^2-66x-85
\le -445x^2-66x-85 \lt 0 .
```

This proves $`n\ge27`$ in the large-change case.

## Equality and sharpness

We have excluded $`n\le25`$. If $n=26$, some row changes just one neighbor. With $i,j$ as in that case, all sites outside $S$ have equal adjacency to $i,j$ in both graphs. Transposing $i,j$ in $A'$ therefore preserves every row outside $S$ and restores row $y$. The resulting matrix differs from $A$ on at most 25 rows, hence equals it. Conversely transposing any two labels in a solution changes precisely the two endpoint rows and the 24 distinguishing rows. This proves the assertion.

At 26 missing rows the ambiguity can also be read directly from the given data. Conditional on a solution, there are two completions if a pair of missing columns agree on the known rows and one otherwise. Indeed any such pair can be transposed. At most one pair can agree. If three columns agree, each missing site outside the three must distinguish all three pairs, impossible with binary entries. With disjoint pairs each of the other 22 missing sites must be adjacent to exactly one from each pair. But the four possible choices have at most two common neighbors each.

## Recovering the missing block

Here $S$ denotes any specified set of $n$ missing rows. Write the known blocks as

```math
A=\begin{pmatrix}H&C\\C^{\mathsf T}&E\end{pmatrix}.
```

The equations fix $`C E=2J-(I+H)C`$ and the column sums of $E$. If there is a completion, its common space of homogeneous column changes has dimension

```math
p=\dim(\ker C\cap\mathbf1^\perp)\le\frac{n(n-1)}{81}.
```

Indeed the matrix $`2 W-27I-J`$, with $`W=C^{\mathsf T}C`$, acts as $-27$ there. Its diagonal is $`-2d_i`$ and off the diagonal its entries have squares at most $`1+4W_{ij}`$ since $`W_{ij}\in\{0,1,2\}`$. Therefore

```math
729p\le\lVert 2W-27I-J\rVert_F^2
\le4D+n(n-1)+4(2n(n-1)-D)=9n(n-1).
```

For $n=25$ this gives $`p\le7`$ and at most 128 binary trials per column before testing mutual compatibility. For $n=26$ it gives $`p\le8`$. Select the same $p$ free coordinates for all columns by row reduction. Symmetry means that the entire matrix is fixed by its entries on pairs of distinct free coordinates. The number of joint binary assignments before pruning is at most $`2^{\binom p2}`$.

[The exact decoder](rows.py) reads a JSON array of 99 binary strings of length 99, with `null` for each omitted row. Give it at least 73 full rows. It prints each completion as one JSON array and prints nothing if there is none. At 73 rows it uses the rational elimination above. From 74 onward it applies [the forced minimum-degree rule](NEXT.md), trying at most 42,504 five-subsets in a step and proceeding to all 99 rows. Both methods enforce symmetry and the common-neighbor counts and check the full matrix before output. Invalid input format is an error. Run `python3 rows.py < input.json` from this directory. The separate [test](test_rows.py) uses graphs with the same local counts at smaller or larger valencies where indicated. Tests on those graphs are controls and make no existence claim at valency 14.
