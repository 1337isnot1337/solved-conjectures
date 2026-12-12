# Complementary determinants and zero runs

We strengthen the [gap bound](walks.md#the-bound-on-the-number-of-gaps)
for generalized doubly nonnegative matrices. Here diagonalizability
is assumed. Write $`p=\mathrm{rank}\,A`$, the number of positive
eigenvalues counted with multiplicity. For a nonempty vertex set $`S`$
and its complement $`B`$ put
```math
P(x)=\det(I-xA),\qquad Q_B(x)=\det(I-xA[B]),\qquad
R_S(x)=Q_B(x)/P(x).
```
Here $`A[B]`$ means the principal submatrix. Let $`c(S)`$ be the
sum of the lengths of the zero runs of the coefficients of $`R_S`$,
each rounded up to an even integer, in increasing order of degree.
The earlier gap bound makes this sum finite. The support is the
additive monoid of lengths of closed walks meeting $`S`$.

**Variation theorem.** If $`V`$ counts sign changes of the nonzero
coefficients in increasing order, then
```math
c(S)\le V(Q_B)\le\deg Q_B\le\min(p,|B|).
```
In particular when $`c(S)=|B|`$, the coefficient of $`x^k`$
in $`Q_B`$ has strict sign $`(-1)^k`$ at every degree
$`0\le k\le |B|`$. This forces $`\det A[B]>0`$ without any
assumption about the spectrum of $`A[B]`$.

## Proof

The last bound follows from the rank bound on principal minors.
The degree of $`P`$ is $`p`$. Consequently the coefficients of
$`R_S`$ agree from index one onwards with samples of a real
exponential polynomial of dimension at most $`p`$, by partial
fractions as in the [gap proof](walks.md#the-bound-on-the-number-of-gaps).
It is nonzero since a closed walk through $`S`$ gives arbitrarily
large positive samples. The zero count from index one is at most
$`p-1`$, charging the leading run at its actual length. Restoring the
constant term adds at most one. Thus $`c=c(S)\le p`$.

Select $`c+1`$ increasing indices of the coefficient sequence
beginning with zero. Use all the zero entries and also the next
positive entry after each odd run. In this selection the entry at
position $`j`$, numbered from zero, has weak sign $`(-1)^j`$,
meaning its product with that sign is nonnegative. The initial
positive entry has strict sign.

Suppose $`b_i`$ is any such sequence with selected indices
$`0=i_0<i_1<\cdots<i_c`$. Multiplying its series by $`1-\lambda x`$
with $`\lambda>0`$ gives $`a_0=b_0`$ and $`a_i=b_i-\lambda b_{i-1}`$
for $`i>0`$. For each $`1\le j\le c`$,
```math
\sum_{k=i_{j-1}+1}^{i_j}\lambda^{-k}a_k
 =\lambda^{-i_j}b_{i_j}-\lambda^{-i_{j-1}}b_{i_{j-1}}.
```
The right side has weak sign $`(-1)^j`$, strict if either endpoint
has strict sign. Choose one term of that sign in each disjoint
interval, strict whenever the sum is strict. Keep index zero.
The length of the initial strictly alternating part increases by
at least one until it includes every selected position.

Apply this operation for the $`p`$ linear factors of $`P`$, with
multiplicity. Since $`p\ge c`$, the resulting coefficients of
$`Q_B`$ have a strictly alternating subsequence of length $`c+1`$.
This proves the theorem.

## Exclusions valid after deleting arcs

Fix a directed graph $`G`$ on the vertex set of $`A`$. Suppose it
contains every positive arc of $`A`$. A missing detour in $`G`$
stays missing when arcs are removed. The charge of the missing
indices cannot decrease. Joining two runs of lengths $`a,b`$ by
one new zero replaces their separate charges by
$`2\lceil(a+b+1)/2\rceil`$, at least their sum. The same holds at
an endpoint. Charges computed through any finite cutoff therefore
give rigorous lower bounds on $`c(S)`$.

For example, let $`M`$ be a nontrivial monoid of allowed detour
lengths truncated at $`N`$. Let $`S`$ consist of the vertices
whose returns through length $`N`$ in $`G`$ all belong to $`M`$.
When this set is nonempty, every closed walk meeting $`S`$ can be
rotated to a return there, so the actual monoid through $`N`$ is
contained in $`M`$. A charge greater than $`|B|`$ is impossible.
A charge equal to $`|B|`$ forces a positive determinant on $`B`$.

One can combine these forced signs. For $`i\in B`$, expand the
permutations of $`B`$ according to the cycle through $`i`$.
Writing $`w(C)`$ for the product of weights on the cycle gives
```math
\det A[B]=
\sum_{\substack{C\ \text{simple cycle in } B\\ i\in C}}
(-1)^{|C|-1}w(C)\det A[B\setminus C].
```
The empty determinant equals one. A positive determinant needs at
least one positive term at **each** choice of $`i`$. The analogous
condition holds for negative determinants. This test never requires
that an arc present in $`G`$ be present in the matrix.

## A cycle forced at several vertices

The same method can reach the coefficients just below the leading
one. Let $`U`$ be a nonempty set of vertices such that every simple
cycle of $`G`$ meeting $`U`$ has the **same vertex set** $`C`$.
Suppose such a cycle exists. Put $`g=|C|`$ and $`F=V(G)\setminus C`$.
Strong connectivity of the matrix support ensures that at least one
of these cycles has positive weight and $`U\subseteq C`$.
Expanding by disjoint cycles gives
```math
P(x)=Q_{V(G)\setminus U}(x)-\gamma x^g Q_F(x),
\qquad \gamma>0,
```
where $`\gamma`$ is the sum of their weights. No two of them can
occur together in a permutation.

If a lower bound $`c(C)\ge q`$ satisfies $`q+g>n-|U|`$, the
variation theorem gives $`\deg Q_F\ge q`$. The highest term of the
second summand cannot cancel, so $`p\ge q+g`$. Let
$`e_j(F)`$ denote the sum of order-$`j`$ principal minors in $`F`$,
with $`e_0(F)=1`$. Comparing coefficients with the positive
eigenvalues of $`A`$ yields
```math
(-1)^{g-1}e_{k-g}(F)>0
\qquad (n-|U|\lt k\le q+g).
```
For these signs one can expand, for any $`i\in F`$ and $`j>0`$,
```math
e_j(F)=e_j(F\setminus\{i\})
+\sum_{\substack{D\ \text{simple cycle in }F\\ i\in D,\ |D|\le j}}
(-1)^{|D|-1}w(D)e_{j-|D|}(F\setminus D).
```
Indeed the first term collects all principal minors avoiding $`i`$.
In the remaining minors use the cycle expansion above.

When $`p\ge2`$, every $`F`$ containing all possible loop vertices
has $`e_2(F)>0`$. Every omitted order-two principal minor has
a zero diagonal entry and hence nonpositive determinant. Thus
$`e_2(F)\ge e_2(V(G))>0`$.
