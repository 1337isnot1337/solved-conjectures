# Which matrices preserve strong centrality?

OpenAI Codex and Cinna Davis, 27 December 2026

Write $`\mathbb N=\{1,2,\ldots\}`$. For a finite rational $`u\times v`$ matrix $`A`$, set
```math
S_A(C)=\{x\in\mathbb N^v:Ax\in C^u\}.
```
A set in an additive semigroup $`S=\mathbb N^d`$ is **strongly central** if each minimal left ideal of $`\beta S`$ contains an idempotent having that set as a member. This is equivalent to using every left ideal, as in [Hindman and Strauss, Definition 2.5(7)](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=6), since every left ideal contains a minimal one.

**Theorem.** The matrix $`A`$ carries every strongly central $`C\subseteq\mathbb N`$ to a strongly central preimage $`S_A(C)\subseteq\mathbb N^v`$ if and only if it satisfies both conditions below.

* All entries of $`A`$ are nonnegative.
* After repeated rows are removed, the remaining rows are linearly independent over $`\mathbb Q`$.

This answers the strong centrality part of the [rank problem before Question 4.11](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=26). In particular the matrix with outputs $`x,y,x+y`$ fails this test despite being image partition regular. We also remove the image partition regularity assumption from the sufficient condition of Theorem 4.3. We include that argument to indicate why the restriction can be dropped.

## Ultrafilter facts used below

On a discrete additive semigroup $`S`$ write $`\bar B=\{p\in\beta S:B\in p\}`$. These sets are clopen and form a base. The addition convention is
```math
B\in p+q\quad\Longleftrightarrow\quad
\{s:B-s\in q\}\in p,
\qquad B-s=\{t:s+t\in B\}.
```
An additive map $`f`$ extends to a homomorphism $`f_*`$ by taking inverse images. An idempotent maps to zero under any homomorphism to a compact group extended by ultrafilter limits. In particular it contains the vectors divisible by any given positive integer.

We use the compact semigroup facts reviewed in [Hindman and Strauss, Sections 1–2](https://nyjm.albany.edu/j/2020/26-12p.pdf). A minimal left ideal is compact and equals $`\beta S+p`$ for each of its points $`p`$. Every nonempty compact subsemigroup has an idempotent. Write $`K(\beta S)`$ for the union of the minimal left ideals. A set is piecewise syndetic if finitely many translates of it cover arbitrarily large boxes, equivalently if its closure meets $`K(\beta S)`$. A thick set, one containing translates of every finite set, has a left ideal in its closure. The last assertion follows by taking an ultrafilter containing every shift $`B-s`$ of the thick set $`B`$.

## A choice of two signs

Let $`H`$ be a subset of $`\mathbb N`$ for which the distances between successive changes of the indicator of $`H`$ tend to infinity. Finitely many changes are allowed. For every fixed $`a\in\mathbb N`$, the symmetric difference of $`H`$ and $`H-a`$ is contained in intervals of bounded length about these changes. Such a set cannot be piecewise syndetic. Indeed, finitely many translates still have arbitrarily large gaps between successive clusters of bounded length, apart from a finite initial segment. Consequently $`H\in p`$ if and only if $`H-a\in p`$ for each $`p\in K(\beta\mathbb N)`$. The addition rule shows that on each minimal left ideal the answer to $`H\in p`$ is constant.

Fix an irrational $`\theta`$. Write $`[t]`$ for the representative of $`t`$ modulo one in $`[-1/2,1/2)`$. Put
```math
B_+=\{n:0<[\theta n]<1/4\},\qquad
B_-=\{n:-1/4<[\theta n]<0\}.
```
Each minimal left ideal $`L`$ contains an idempotent on either prescribed side. To prove this, let $`\pi(q)`$ be the limit of $`\theta n`$ modulo one along $`q`$. If $`\pi(q)=0`$, then for every positive integer $`n`$ the condition $`B_\pm-n\in q`$ is equivalent to $`n\in B_\pm`$. This holds because $`\theta n`$ misses every boundary point of the defining intervals. Thus
```math
B_\pm\in z+q\quad\Longleftrightarrow\quad B_\pm\in z
\quad\text{when }\pi(q)=0.
```
Take an idempotent $`q\in L`$, and choose $`z`$ with $`\pi(z)=0`$ approached on the desired side, using density of the irrational rotation. The set $`L\cap\pi^{-1}(0)\cap\overline{B_\pm}`$ contains $`z+q`$ and is a compact subsemigroup by the same equivalence. An idempotent in it has the required sign.

It follows that
```math
C=(H\cap B_+)\ \cup\ ((\mathbb N\setminus H)\cap B_-)
\tag{1}
```
is strongly central. In each minimal left ideal use the sign prescribed by the constant answer for $`H`$ in that ideal.

## Why dependence among different rows is impossible

A zero row gives an empty preimage. If any entry is negative, the corresponding linear form is strictly negative on some positive integer vector and throughout a small open box around it. Dilating this box shows that the complement of $`S_A(\mathbb N)`$ is thick. Its closure contains a minimal left ideal, ruling out strong centrality of $`S_A(\mathbb N)`$.

We may thus assume the rows $`a_i`$ are nonnegative, nonzero, and distinct after discarding repetitions. Suppose that for integers $`b_i`$, not all zero,
```math
\sum_{i=1}^u b_i a_i=0.
\tag{2}
```
Choose $`m\in\mathbb N^v`$ so the numbers $`t_i=a_i m`$ are distinct and positive. For instance one may try $`(1,N,\ldots,N^{v-1})`$ and avoid the finitely many roots of the nonzero difference polynomials. Choose $`\epsilon>0`$ so the intervals $`(t_i-\epsilon,t_i+\epsilon)`$ are positive with pairwise disjoint closures, and an integer $`R`$ so large that $`R\min_i(t_i-\epsilon)>\max_i(t_i+\epsilon)`$.

Let $`H`$ consist of the positive integers in
```math
\bigcup_{k\ge1}\ \bigcup_{i:b_i>0}
 R^k(t_i-\epsilon,t_i+\epsilon).
```
The gaps and the lengths of these intervals grow without bound. In particular (1) gives a strongly central $`C`$. Let $`P`$ be the set of $`x\in\mathbb N^v`$ for which, for some common $`k\ge1`$,
```math
a_i x\in R^k(t_i-\epsilon,t_i+\epsilon)\qquad(1\le i\le u).
```
This set contains arbitrarily large boxes around $`R^k m`$ by linearity. No integrality of the outputs is imposed in the definition of $`P`$.

Fix a minimal left ideal contained in $`\bar P`$. If an idempotent $`q`$ there contained $`S_A(C)`$, the homomorphisms $`x\mapsto\theta a_i x\bmod 1`$ would all have limit zero along $`q`$. Choose $`x\in P\cap S_A(C)`$ with
```math
|[\theta a_i x]|<\frac{1}{1+\sum_j |b_j|}
\qquad(1\le i\le u).
```
All outputs are now positive integers. When $`b_i>0`$ the output lies in $`H`$ and has positive rotation representative. When $`b_i<0`$ it is outside $`H`$ and has negative representative. Consequently
```math
0<\sum_i b_i[\theta a_i x]<1.
```
But the sum is an integer by (2), a contradiction. This proves necessity.

## Sufficiency for independent rows

First observe that $`dC`$ is strongly central if $`C`$ is and $`d\in\mathbb N`$. In a given minimal left ideal choose an idempotent $`p`$. Since $`d\mathbb N\in p`$, we can write $`p=d_*r`$ where $`d_*`$ denotes the extension of dilation by $`d`$. Choose an idempotent $`e`$ containing $`C`$ in the left ideal $`\beta\mathbb N+r`$. Then $`d_*e`$ is an idempotent in $`\beta\mathbb N+p`$ containing $`dC`$. This proves the observation. Clearing denominators now suffices because $`S_A(C)=S_{dA}(dC)`$.

Let $`A`$ have nonnegative integral entries and independent rows. Take an arbitrary minimal left ideal $`M`$ of $`\beta(\mathbb N^v)`$ and an idempotent $`q\in M`$. Extend $`x\mapsto Ax`$ on $`\mathbb Z^v`$ coordinate by coordinate to a homomorphism $`T`$ into $`(\beta\mathbb Z)^u`$, using the natural inclusions for positive inputs. Write $`T(q)=(p_i)_i`$. Each $`p_i`$ is an idempotent in $`\beta\mathbb N`$. For each $`i`$ choose an idempotent $`e_i\in\beta\mathbb N+p_i`$ containing $`C`$. Then $`e_i+p_i=e_i`$.

By full row rank there is an integer matrix $`V`$ with $`AV=dI_u`$ for some positive integer $`d`$. Each $`e_i`$ contains $`d\mathbb N`$. Thus there is $`w\in\beta(\mathbb Z^v)`$ with $`T(w)=(e_i)_i`$. Indeed, any basic neighborhood of this tuple has a point $`d z`$ with $`z\in\mathbb N^u`$, obtained coordinatewise, and $`A(Vz)=dz`$. Compactness gives the assertion.

Every coordinate projection of $`q`$ is a nonprincipal idempotent on $`\mathbb N`$. For any fixed integral vector $`a`$, the condition $`a+x\in\mathbb N^v`$ therefore holds along $`q`$. It follows that $`w+q`$ lies in $`\beta(\mathbb N^v)`$. As $`(w+q)+q=w+q`$, it belongs to $`M`$, and
```math
T(w+q)=(e_i+p_i)_i=(e_i)_i.
```
The intersection of $`M`$ with this last fiber is a nonempty compact subsemigroup. An idempotent in it contains $`S_A(C)`$, as required.
