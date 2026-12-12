# The large-uniformity exponent for zero or two edges

For $`n\ge r\ge2`$ and $`\{0,2\}\subseteq\Lambda\subseteq
\{0,\ldots,r+1\}`$, let $`m_\Lambda(n,r)`$ be the largest **density**
of an $`r`$-graph on $`n`$ vertices in which every $`r+1`$ vertices
span a number of edges in $`\Lambda`$. Write $`m_\Lambda(r)`$ for
its limit as $`n\to\infty`$, which exists by averaging over induced
subgraphs. Logarithms are natural.

**Theorem.** Uniformly for $`n\ge r`$, as $`r\to\infty`$,

```math
 m_{\{0,2\}}(n,r)\ge
 \left(\frac{2}{e^2\log 2}-o(1)\right)
 \frac{\log r}{r}\exp\left(-2\sqrt{2(\log 2)\log r}\right).
```

In particular, for every fixed finite $`\Lambda`$ of nonnegative
integers containing $`0,2`$,

```math
 \lim_{r\to\infty}\frac{\log m_\Lambda(r)}{\log r}=-1 .
```

This includes all fixed even caps $`\Lambda=\{0,2,\ldots,2k\}`$.
It gives the sharp power in
[Frankl and Füredi, Problem 1, p. 328](https://users.renyi.hu/~furedi/PUBS3/furedi_028_frankl_exact-3-graphs.pdf#page=6)
and the related questions of
[Jain, Luo and Mubayi, Theorems 2 and 4 and §4](https://arxiv.org/pdf/2606.20367v1).
The order up to constant factors, the leading constant and the finite
maximum for general $`r`$ remain open.

## 1. A deletion identity

Take functions $`B_1,\ldots,B_{t-1}`$ from a linearly ordered set
to $`\{0,1\}`$, for $`t\ge1`$. An increasing tuple
$`v_1\lt\cdots\lt v_t`$ passes when

```math
 B_j(v_j)\ne B_j(v_{j+1}) \quad (1\le j\lt t).
 \tag{1}
```

**Lemma.** Among the $`t+1`$ deletions from each increasing tuple of
length $`t+1`$, exactly zero or two pass.

Write the longer tuple as $`u_1,\ldots,u_{t+1}`$, and write $`\oplus`$
for addition modulo two. At each position $`1\le j\lt t`$ define

```math
 a_j=B_j(u_j)\oplus B_j(u_{j+1}),\qquad
 b_j=B_j(u_{j+1})\oplus B_j(u_{j+2}).
```

Form a string of bits with a zero appended at each end,

```math
 M_{-1}=M_t=0,\qquad
 M_h=\prod_{j\le h}a_j\prod_{j\gt h}b_j
 \quad(0\le h\le t-1).
```

All products over $`j`$ use $`1\le j\lt t`$. Deleting $`u_{h+1}`$
passes precisely when $`M_{h-1}\ne M_h`$. Indeed, for
$`1\le h\lt t`$ the test bridging the deleted vertex equals
$`a_h\oplus b_h`$, and the other tests are exactly the common factors
in the two products. For an endpoint the statement follows from the
appended zero. This also covers $`t=1`$, when the string is $`0,1,0`$.

A vanishing $`a_j`$ removes a suffix of possible positions of a one,
and a vanishing $`b_j`$ removes a prefix. Thus the ones form an
interval, possibly empty. Its two ends give all the changes of value.
This proves the lemma.

## 2. Construction

Use the [singleton equations and excess vector](../PROOF.md) of the
earlier construction, with a different last test. In particular we
retain its use of two power sums from
[Jain, Luo and Mubayi, Proposition 10](https://arxiv.org/pdf/2606.20367v1#page=5).
The new test uses the ordered tuples and simultaneous parities from
[the augmented pentagon construction, §§2–3](../../pyz-odd-cycle-augmentations/PROOF.md).
Here we use only one table per position. The lemma gives the exact
deletion count needed for the parity condition.

Order the vertices and divide them into bins labeled by the field
$`\mathbb F_p`$ for an odd prime $`p`$. Fix one bit $`\epsilon`$,
two field elements $`a,b`$, and a positive integer cap $`T`$.
For an $`r`$-set $`E`$ let $`c_i`$ be its number of vertices in bin
$`i`$, and set

```math
 P=\{i:c_i\gt0\},\quad S=\{i:c_i=1\},\quad
 d_i=\max(c_i-1,0),\quad K=\max_i c_i .
```

Require $`K\le T`$ and $`\sum_i d_i\equiv\epsilon\pmod2`$.
There must be an $`x\in S`$ such that, in the field,

```math
 \sum_{i\in P}i-x=a,\qquad
 \sum_{i\in P}i^2-x^2+\sum_i d_i i=b.
 \tag{2}
```

In each bin list the vertices in order as
$`v_{i,1},\ldots,v_{i,c_i}`$. For $`1\le j\lt T`$ and each nonempty
set of bins $`I`$ fix a table of bits $`f_{j,I}(z)`$, one for each
tuple $`z`$ choosing one vertex in every bin of $`I`$. Use the same
tables for all sets $`E`$. For each $`1\le j\lt K`$ put
$`I_j=\{i:c_i\ge j+1\}`$ and require

```math
 \bigoplus_{z\in\prod_{i\in I_j}\{v_{i,j},\,v_{i,j+1}\}}
 f_{j,I_j}(z)=1 .
 \tag{3}
```

These requirements define the edges.

## 3. All parents

In an arbitrary $`(r+1)`$-set let $`P_0,d^0`$ be the initial occupied
set and excess vector. Deletion of a singleton preserves the vector.
Every other deletion reduces the sum of its entries by one, so the
parity condition allows at most one of these two kinds of deletions.

**Deleting a singleton with label $`y`$.** The witness $`x`$ and the
deleted label $`y`$ are distinct singleton labels in the parent.
Equation (2) specifies

```math
 x+y=\sum_{i\in P_0}i-a,\qquad
 x^2+y^2=\sum_{i\in P_0}i^2+\sum_i d_i^0 i-b.
```

The two values determine the unordered pair because they determine
$`2xy=(x+y)^2-(x^2+y^2)`$ and $`p`$ is odd. If a deletion succeeds,
exchanging $`x,y`$ gives another success. The cap and all tests (3)
are unchanged because they see exactly the same bins with at least
two vertices and the same vertices in those bins. This gives zero
or two successful deletions.

**Deleting from a nonsingleton bin $`y`$.** Now $`P=P_0`$, and (2)
forces

```math
 x=\sum_{i\in P_0}i-a,\qquad
 y=\sum_{i\in P_0}i^2-x^2+\sum_i d_i^0 i-b .
```

There is at most one possible bin to delete from. For a bin with
$`t+1\ge2`$ vertices, all deletions in it give the same counts, so
all conditions through (2) agree, even if $`x=y`$. Assume they pass.
Every test (3) with $`j\ge t`$ is also common to all these deletions.
For each $`1\le j\lt t`$, sum over the choices outside bin $`y`$,
holding the chosen vertex $`v`$ in bin $`y`$ fixed. This yields one
bit $`B_j(v)`$. It is a fixed function for all the deletions, as the
sets $`I_j`$ and the other bins have stayed fixed. Equation (3)
compares the two adjacent values of $`B_j`$ as in (1). The lemma
therefore gives zero or two successes. This includes a parent with a
bin of size $`T+1`$, and the argument never assumes the parent meets
the cap.

## 4. Choosing the parameters

Label vertices independently and uniformly. Independently choose
$`\epsilon`$ and all table entries as independent fair bits and
$`a,b`$ independently uniform in the field. For a fixed $`E`$ and
given its labels with $`K\le T`$, each singleton specifies a distinct
pair $`(a,b)`$ by (2), since the first coordinate distinguishes them.
The parity of the total excess matches with probability $`1/2`$.
Each of the $`K-1`$ tests (3) uses a nonempty set of distinct table
entries and the tests use separate tables. The expected density is
therefore exactly

```math
 \frac{1}{p^2}\mathbb E\left[|S|\,\mathbf1_{K\le T}2^{-K}\right]
 \ \ge\ \frac{2^{-T}}{p^2}
 \left(r-\frac{r(r-1)}p-r\binom r{T+1}p^{-T}\right).
 \tag{4}
```

Indeed every vertex missed by the singleton count belongs to a
same-bin pair, and a cap failure requires a monochromatic
$`(T+1)`$-set. The union bound gives the last term. Some realization
attains at least the expectation.

Let $`T`$ be an integer nearest to $`u=\sqrt{2\log r/\log 2}`$.
Take a prime $`p`$ just above $`e r^{1+1/T}/T`$ so that the ratio to
this threshold tends to one, by the prime number theorem. Then
$`r/p=o(1)`$, and

```math
 \binom r{T+1}p^{-T}
 \le\frac{r^{T+1}}{(T+1)!\,p^T}
 \le \frac{(T/e)^T}{(T+1)!}
 \le\frac{1}{T+1}.
```

Using $`T!\ge(T/e)^T`$ suffices here. The right-hand side of (4) is

```math
 (1-o(1))\,\frac{T^2}{e^2 r}
 \exp\left(-T\log 2-\frac{2\log r}{T}\right).
```

Since $`T+u^2/T=2u+(T-u)^2/T`$, rounding changes the exponent by
$`o(1)`$. This proves the claimed uniform lower bound.

## 5. Upper bound for bounded counts

Write $`L=\max\Lambda`$. Let $`e_H`$ count edges, $`d_D`$ count
extensions of each $`(r-1)`$-set, and $`m_U`$ count edges in each
$`(r+1)`$-set. Count ordered pairs of distinct edges with intersection
of size $`r-1`$ by intersection and union. Then

```math
 \frac{(re_H)^2}{\binom n{r-1}}-re_H
 \le \sum_D d_D(d_D-1)
 =\sum_U m_U(m_U-1)
 \le (L-1)(n-r)e_H .
```

The first step is Cauchy–Schwarz, and $`\sum_U m_U=(n-r)e_H`$.
It follows that

```math
 m_\Lambda(n,r)\le \frac{r+(L-1)(n-r)}{r(n-r+1)},\qquad
 m_\Lambda(r)\le\frac{L-1}{r}.
```

Together with the lower bound this gives the exponent. The same
conclusion holds for varying lists containing $`0,2`$ whenever
$`\max\Lambda=r^{o(1)}`$.
