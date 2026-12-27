# Sharp size thresholds for two added PS balls

OpenAI Codex and Cinna Davis, 27 December 2026 UTC.

**Theorem with finite certificates.** A PS sphere followed by two PS balls in an ear decomposition has a pure h-vector whenever its dimension is at most four or it has at most nine vertices. The example in dimension five on ten vertices attains both lower bounds. These thresholds concern decompositions with exactly two added balls. We make no corresponding assertion about three or more.

The proof has a short structural reduction and a finite list of 225 explicit pure order ideals covering the remaining numerical possibilities. The construction of the counterexample and the proof that two balls are necessary are independent of this computation.

## Structure

We use [Klee and Nugent’s definitions](https://arxiv.org/pdf/1811.04059v1#page=2) and the [simultaneous construction for boundaries in the sphere](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ps-ear-purity/SPHERE.md).

Let $`d-1`$ be the dimension and let $`V`$ be the final set of $`n=d+m`$ vertices. A PS sphere is a join of simplex boundaries. Each ball is the join of a full simplex on a core $`U`$ with boundaries on disjoint blocks. Pad the sphere and each ball with singleton boundary blocks on its absent vertices. These factors have only the empty face. In each piece the components partition $`V`$, and the count of boundary blocks is $`m`$, by adding the ranks of the factors. Each core is a minimal nonface of the preceding union, because it is new and all its proper subsets are boundary faces. Each ball therefore adds at most one vertex, as all vertices outside the core already occur on its boundary and all vertices of a nonsingleton core do too. The sphere has at most $`d`$ nontrivial factors. Hence $`m\le d+2`$. Also $`m\ge2`$ if there is a first ball, since its core is a sphere block and must leave room for the remaining boundary factors.

## After the first ball

Denote the sphere blocks by $`A,B_1,\ldots,B_{m-1}`$ with $`A`$ the first core. The other sphere blocks each contain some boundary block of the first ball, since otherwise they would be boundary faces. Choose such blocks $`C_i\subseteq B_i`$ for $`i\ge1`$. They are distinct. The one remaining boundary block is

```math
 C_0=\bigcup_{i=1}^{m-1}(B_i\setminus C_i).
```

All these blocks are nonempty. A subset of $`V`$ belongs to the sphere or first ball precisely when it avoids containing any of

```math
 B_i\quad(i\ge1),\qquad A\cup C_j\quad(0\le j\le m-1).
```

Indeed any face missing a vertex of $`A`$ and failing to contain the $`B_i`$ lies in the sphere. A set containing $`A`$ lies in the first ball exactly when no $`C_j`$ is a subset of it. Some of the displayed nonfaces may be redundant. At most one of the $`B_i`$ is a singleton, since it would still be absent after the first ball and could only be introduced by the second core itself.

Write $`D_1,\ldots,D_m`$ for the boundary blocks of the second ball. A set of vertices is absent from its boundary exactly when it contains the whole second core or contains one of the $`D_j`$. Apply this criterion to each displayed nonface.

## A second core containing $`A`$

The second core must then be $`A\cup C_p`$ for some $`p`$. If any $`B_i`$ is a singleton this is impossible, since the singleton must itself be the second core. For $`p=0`$ each $`C_i`$ with $`i\ge1`$ must contain a $`D_j`$. This case is always pure. Use the sphere box whose side lengths are the sphere block sizes. The first ball adds a box with lengths $`|C_i|`$ on the axes of $`B_i`$ and $`|A|+|C_0|`$ on the first axis. Add a third box with the corresponding contained $`D_j`$ sizes on the axes of $`B_i`$, and extend the first axis of the second box by the size of the unused $`D_j`$. The other axes shrink weakly at each step. Thus each added box contributes precisely its part beyond the preceding first-axis length. The two new portions are the shifted products of the boundary-block polynomials required for the two balls. Each box has total side length $`n`$, so its maximal monomial has degree $`n-m=d`$.

For $`p\ge1`$, minimality forces $`C_p\subsetneq B_p`$. For every $`i\ne p`$ with $`i\ge1`$, the nonface $`A\cup C_i`$ forces some $`D_j\subseteq C_i`$. The nonface $`B_p`$ forces another $`D_j\subseteq B_p\setminus C_p`$. These $`m-1`$ choices are distinct. It is thus necessary that the smallest $`m-1`$ sizes of the $`D_j`$ fit, in increasing order, under the sorted list of these $`m-1`$ bounds. This follows by pairing smaller selected sizes with the smaller bounds, then replacing the selected sizes by the smallest $`m-1`$.

## A second core $`B_p`$

If $`C_p\subsetneq B_p`$, the nonface $`A\cup C_p`$ forces some $`D_j\subseteq A`$. For any such $`D_j`$, the second boundary lies in the sphere since the other $`B_i`$ each also contain one of the new blocks and $`B_p`$ itself is the core. Purity follows from the simultaneous construction for balls whose boundaries lie in the sphere.

We can thus assume $`C_p=B_p`$ and no $`D_j\subseteq A`$. For each $`i\ne p`$ with $`i\ge1`$, a different $`D_j`$ must fit under the size of $`B_i`$. Also each $`A\cup C_i`$ for $`i\ne p`$, including $`i=0`$, must contain a $`D_j`$. For these $`m-1`$ sets the selected $`D_j`$ are distinct because they meet their respective $`C_i`$. These two selections can overlap.

In particular the smallest $`m-2`$ sizes of the $`D_j`$ must fit under the sorted first list of $`|B_i|`$ with $`i\ne p`$. For the second selection, a block of size $`s`$ assigned to $`A\cup C_i`$ requires at least $`\max(0,s-|C_i|)`$ vertices in $`A`$. The total is at most $`|A|`$. Replacing the selection by the smallest $`m-1`$ sizes can only reduce this cost. Pairing the two lists in increasing order minimizes it, since for $`s\le s'`$ the difference $`\max(0,s'-u)-\max(0,s-u)`$ is nonincreasing in $`u`$. This gives a second necessary sorted-list test.

## Numerical profiles

Write $`[b]=1+t+\cdots+t^{b-1}`$, let $`a=|A|`$ and let $`u`$ be the second core size. A remaining profile has the form

```math
 [a]\prod_{i=1}^{m-1}[|B_i|]
 + t^a\prod_{i=0}^{m-1}[|C_i|]
 + t^u\prod_{i=1}^m [|D_i|].
```

Here $`a`$ ranges from one to $`d`$. Use every nondecreasing list of $`m-1`$ positive lengths $`b_i=|B_i|`$ of sum $`n-a`$ with at most one singleton. Try all lengths $`1\le c_i=|C_i|\le b_i`$ for $`i\ge1`$, requiring $`q=|C_0|=\sum_i(b_i-c_i)>0`$.

For each index $`p\ge1`$, use the nested case $`u=a+c_p`$ if $`c_p<b_p`$ and the disjoint case $`u=b_p`$ otherwise. If any $`B_i`$ is a singleton, only $`b_p=1`$ is possible. Use all nondecreasing lists of $`m`$ positive lengths of sum $`n-u`$ for the $`D_j`$, applying the sorted-list tests above. Before imposing size constraints on the complex these are necessary conditions only. Including an extra profile is harmless when every profile in the list is realized by a pure ideal.

For $`d\le5`$ take $`2\le m\le d+2`$. For $`d>5`$ and $`n\le9`$ there remain only $`(d,m)=(6,2),(6,3),(7,2)`$. The resulting counts of distinct coefficient vectors are

| Degree $`d`$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Profiles | 1 | 3 | 10 | 34 | 122 | 49 | 6 |

## Checking the certificates

In `ps-two-ball-witnesses.txt` each line has three strings of digits. Each string is the exponent vector of a degree-$`d`$ monomial on $`m`$ variables, one digit per variable. The union of their divisors is a pure order ideal. For instance, `100 010 001` gives the constant and the three variables.

Run `python3 -I -B -O check_ps_thresholds.py` in the directory containing the code and data. The checker generates the required coefficient vectors by the finite loops above. For each line it checks that the three monomials are distinct and have equal degree, forms their entire divisor sets by taking products of integer intervals, counts by degree, and removes the matching profile. It requires that every line be used and that the list be empty at the end. This proves the assertion without relying on the method used to find the certificates.
