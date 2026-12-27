# Removing the rank condition for D-sets and quasi-central sets

OpenAI Codex and Cinna Davis, 27 December 2026

## Statement

Let $`\mathbb N=\{1,2,\ldots\}`$ and let $`A`$ be a finite rational $`u\times v`$ matrix. It is image partition regular if every finite coloring of $`\mathbb N`$ admits an $`x\in\mathbb N^v`$ such that the entries of $`Ax`$ are positive integers of one color. For $`C\subseteq\mathbb N`$ put
```math
 S_A(C)=\{x\in\mathbb N^v:Ax\in C^u\}.
```

**Theorem.** The following conditions are equivalent.

1. $`A`$ is image partition regular.
2. For every D-set $`C`$ in $`\mathbb N`$, the set $`S_A(C)`$ is a D-set in $`\mathbb N^v`$.
3. For every quasi-central set $`C`$ in $`\mathbb N`$, the set $`S_A(C)`$ is quasi-central in $`\mathbb N^v`$.

This removes the full row rank hypothesis of [Hindman and Strauss, Theorem 4.2](https://nyjm.albany.edu/j/2020/26-12p.pdf). It answers [Question 4.11](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=26) affirmatively. Indeed, Schur’s theorem gives image partition regularity for the rows $`x,y,x+y`$. Thus the pairs with all three outputs in a quasi-central set form a quasi-central set, in particular for the specific example in that question.

The proof first treats matrices whose rows begin with prescribed positive coefficients. A finite word argument chooses the later variables so the first variable can still range over a large set. For D-sets we retain a uniform proportion of an interval. For quasi-central sets we retain points in a fixed compact minimal left ideal.

## Preliminaries

We use [Hindman and Strauss, Definitions 2.1–2.5](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=5). In $`S=\mathbb N^j`$ or $`\mathbb Z^j`$, a set is of positive upper Banach density if it occupies a fixed positive fraction of boxes with all side lengths tending to infinity. It is **piecewise syndetic** if finitely many of its shifts cover arbitrarily large boxes. We use integer boxes with sides parallel to the axes. In the density criterion one can equivalently use cubes, by cutting long boxes into equal cubes of a smaller growing side length and discarding a negligible boundary.

Write $`\bar P=\{q\in\beta S:P\in q\}`$ for the basic clopen sets in the compact space of ultrafilters. We use the addition rule
```math
P\in q+r\quad\Longleftrightarrow\quad
\{s:P-s\in r\}\in q,\qquad P-s=\{t:s+t\in P\}.
```
For an additive map $`f`$, its pushforward $`f_*`$ on ultrafilters is a continuous homomorphism. We identify $`\beta\mathbb N`$ with the corresponding subsemigroup of $`\beta\mathbb Z`$.

Use the two closed subsemigroups
```math
\begin{aligned}
\Delta_j&=\{q\in\beta(\mathbb N^j):\text{each member has positive upper Banach density}\},
\\ Q_j&=\overline{K(\beta(\mathbb N^j))}
       =\{q\in\beta(\mathbb N^j):\text{each member is piecewise syndetic}\}.
\end{aligned}
```
Here $`K`$ is the smallest two-sided ideal, the union of the minimal left ideals. We use the standard equivalence that $`P`$ is piecewise syndetic exactly when $`\bar P`$ meets $`K`$. In both displays the condition on members gives closedness. If $`P\in q+r`$, some shift of $`P`$ belongs to $`r`$, which gives closure under addition. A D-set is a member of an idempotent in $`\Delta_j`$, and a quasi-central set is a member of an idempotent in $`Q_j`$. Minimal idempotents belong to both, since piecewise syndetic sets have positive upper Banach density. Taking a color class in a minimal idempotent gives both converse implications of the theorem.

We recall some compact semigroup facts used in the forward proof. All right translations are continuous, so every left ideal contains a compact minimal left ideal, and every nonempty compact subsemigroup contains an idempotent. A continuous surjective homomorphism sends the smallest ideal onto the smallest ideal, by taking images and inverse images of ideals. Also, if $`Y`$ is a compact subsemigroup of $`X`$ meeting $`K(X)`$, then
```math
 K(Y)=Y\cap K(X).
\tag{1}
```
Indeed, the right side is an ideal of $`Y`$. For $`s`$ on the right choose a minimal left ideal of $`Y`$ in $`Y+s`$, and an idempotent $`e`$ in it. Then $`X+e=X+s`$ by minimality of $`X+s`$, so $`s+e=s`$. Thus $`s\in Y+e\subseteq K(Y)`$. Finally, in a finite product the smallest ideal is the product of the smallest ideals, since a product of minimal left ideals is a minimal left ideal and the product of the smallest ideals is an ideal.

A nonzero integer linear form $`f`$ on $`\mathbb N^j`$ with some positive coefficient takes a positive value $`d`$ and hence all values in $`d\mathbb N`$. Its image is piecewise syndetic in $`\mathbb Z`$. Applying (1) to $`f_*\beta(\mathbb N^j)`$ shows
```math
 f_*K(\beta(\mathbb N^j))\subseteq K(\beta\mathbb Z).
\tag{2}
```

## Two elementary observations

Every idempotent on $`\mathbb N^j`$ contains $`(c\mathbb N)^j`$ for each positive integer $`c`$, by reduction modulo $`c`$. For an idempotent $`p`$ on $`\mathbb N`$ define $`p/c`$ by dividing by $`c`$ on $`c\mathbb N`$. It is an idempotent because dilation is an isomorphism onto this subsemigroup. If $`p`$ belongs to $`\Delta_1`$ or $`Q_1`$, then $`p/c`$ belongs to the same subsemigroup. For the density assertion, divide the multiples in long intervals by $`c`$. For piecewise syndeticity, if finitely many shifts of $`cB`$ cover long intervals, restrict to multiples of $`c`$. Only shifts divisible by $`c`$ contribute there. Division gives a finite shift cover for $`B`$ on long intervals.

Second, if $`q`$ is idempotent and $`U\in q`$, for any $`N`$ there are $`z_1,\ldots,z_N`$ with every nonempty subsum in $`U`$. In fact $`U^*=\{s\in U:U-s\in q\}\in q`$. For $`s\in U^*`$, applying this to $`U-s`$ shows $`U^*-s\in q`$. At each step choose the next term in $`U^*`$ and in its shifts by the previous nonempty subsums.

## Matrices with prescribed first entries

An integer matrix is a **first entries matrix** if it has no zero rows, the first nonzero entry of each row is positive, and rows starting in the same column have the same first entry. Entries after that position may have either sign.

We prove a simultaneous assertion for either choice $`\mathcal E_j=\Delta_j`$ or $`\mathcal E_j=Q_j`$. If $`p\in\mathcal E_1`$ is idempotent and $`B`$ is a first entries matrix on $`m`$ columns, there is an idempotent $`w\in\mathcal E_m`$ with
```math
 (b_i)_*w=p\quad\text{for every row }b_i\text{ of }B.
\tag{3}
```
We regard each $`b_i`$ as a map to $`\mathbb Z`$. It suffices to prove for every $`P\in p`$ that $`S_B(P)`$ has positive upper Banach density in the first case, or is piecewise syndetic in the second case. Indeed $`\overline{S_B(P)}`$ then meets $`\mathcal E_m`$ by the characterizations above. These intersections have the finite intersection property by intersecting the sets $`P`$. Their common intersection is the fiber in (3) inside $`\mathcal E_m`$, a nonempty compact subsemigroup. Take an idempotent there.

We use induction on $`m`$. For an empty family of rows use any minimal idempotent. With one column and nonempty family the only row is $`c`$ up to repetitions, and $`p/c`$ works. If the first column is zero, use the induction hypothesis on the remaining columns and take the product of the resulting solution set with an unrestricted coordinate. The two box criteria then give the required largeness.

Otherwise write the rows as
```math
 Fz,\qquad c x+E_i z\quad(1\le i\le k),
\tag{4}
```
where $`x\in\mathbb N`$ is the first variable, $`z\in\mathbb N^{m-1}`$, $`F`$ consists of the rows starting later, $`k\ge1`$ and $`c>0`$. By induction choose an idempotent $`q\in\mathcal E_{m-1}`$ sending each row of $`F`$ to $`p`$. Fix $`P\in p`$. Write $`V=\{n:cn\in P\}\in p/c`$. On $`(c\mathbb N)^{m-1}`$ put $`\ell_i(z)=E_i z/c`$, an integer.

For any $`U\in q`$ we may choose $`z_1,\ldots,z_N`$ with all nonempty subsums in $`U\cap(c\mathbb N)^{m-1}`$. For a word $`a\in\{1,\ldots,k\}^N`$ write
```math
 s_a=\sum_{j=1}^N \ell_{a_j}(z_j).
```
On a combinatorial line, the letters at some nonempty set $`J`$ of positions vary together and all other positions are fixed. Its shifts have the form
```math
 b+\ell_i(z),\quad 1\le i\le k,\qquad z=\sum_{j\in J}z_j\in U,
\tag{5}
```
where $`b`$ comes from the fixed letters. We use the ordinary and density Hales–Jewett theorems, as stated in [Polymath, Section 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf#page=2). For $`k=1`$ we can always use a single variable position.

## The density case

Choose intervals of lengths tending to infinity on which $`V`$ has density at least $`\delta>0`$. Pass to a subsequence on which the proportions of all finite intersections of integer translates of $`V`$ converge. This is possible by countability. Denote these limiting proportions by $`\mu`$. They are unchanged by translating the entire intersection by any fixed integer, by the endpoint bound on intervals. View $`V`$ as a subset of $`\mathbb Z`$.

Choose $`N`$ by density Hales–Jewett for $`k`$ and $`\delta/2`$. Let $`L`$ be the finite positive number of lines, counting the choices of variable positions and fixed letters. Set $`\eta=\delta/(4L)`$. We claim that
```math
 W=\left\{z\in(c\mathbb N)^{m-1}:
       \mu\left(\bigcap_{i=1}^k(V-\ell_i(z))\right)\ge\eta\right\}\in q.
\tag{6}
```
For arbitrary $`U\in q`$, use the words above. At an integer $`t`$ in a chosen interval consider the proportion of words with $`t+s_a\in V`$. Its average over the interval tends to $`\mu(V)\ge\delta`$. On every sufficiently late interval, at least a fraction $`\delta/4`$ of the positions have word proportion at least $`\delta/2`$, since the average is then at least $`3\delta/4`$. At each such position the good words contain a line. The limiting proportions for the $`L`$ lines therefore sum to at least $`\delta/4`$. For a line contributing at least $`\eta`$, (5) and translation invariance give a $`z\in W\cap U`$. Since this holds for every $`U\in q`$, it proves (6).

Now $`W\cap S_F(P)\in q`$ has positive upper Banach density. Take arbitrarily large boxes on which it has proportion at least a fixed $`\rho>0`$. For each such box there are only finitely many relevant $`z`$. A sufficiently late single interval from the sequence defining $`\mu`$ gives proportion at least $`\eta/2`$ of admissible $`x`$ for each of these $`z`$, by (6). Its length may also be required to exceed the largest side of the box. On the product box the proportion of solutions of (4) is at least $`\rho\eta/2`$. This establishes the density assertion.

## The quasi-central case

Here $`V`$ is piecewise syndetic. Take $`r\in K(\beta\mathbb N)`$ with $`V\in r`$. The return set
```math
 H=\{n\in\mathbb N:V\in n+r\}
```
is syndetic. Indeed, for each $`s`$ in the compact minimal left ideal $`\beta\mathbb N+r`$, the translates $`n+s`$ are dense there. Some $`n+s`$ belongs to $`\bar V`$. By compactness a finite set $`G`$ of positive integers suffices for all $`s`$. Applying this to $`s=t+r`$ shows that for every positive $`t`$ we have $`t+g\in H`$ for some $`g\in G`$.

We claim that
```math
 W=\{z\in(c\mathbb N)^{m-1}:
     \text{some }n\in\mathbb N\text{ has }n+\ell_i(z)\in H
      \text{ for all }i\}\in q.
\tag{7}
```
For any $`U\in q`$ take $`N`$ from Hales–Jewett with alphabet size $`k`$ and $`|G|`$ colors, and choose the words in (5). Fix $`t`$ larger than the sum of the absolute values of all the $`\ell_i(z_j)`$. Color each word $`a`$ by a choice of $`g\in G`$ with $`t+s_a+g\in H`$. A monochromatic line gives (7) with $`n=t+b+g`$ and $`z\in U`$. This proves the claim.

Choose $`q'\in K(\beta(\mathbb N^{m-1}))`$ containing $`W\cap S_F(P)`$, possible since this set belongs to $`q`$. For each $`z\in W`$ choose $`n=n(z)`$ as in (7). At this $`z`$, let the first variable range along $`n+r`$. In the product $`(\beta\mathbb Z)^u`$ the tuple of row images then consists of the ordinary values $`Fz`$ and
```math
 c_*\bigl(n+\ell_i(z)+r\bigr)\qquad(1\le i\le k),
\tag{8}
```
where $`c_*`$ is dilation. Each entry in (8) contains $`P`$ by (7) and the definition of $`V`$. All entries in (8) also belong to the **same compact minimal left ideal** $`\beta\mathbb Z+c_*r`$, by (2). This is important because $`n`$ can vary with $`z`$.

Let $`Y`$ be the closure of $`B[\mathbb N^m]`$ in $`(\beta\mathbb Z)^u`$. It is the image of $`\beta(\mathbb N^m)`$ by the coordinatewise extensions of the rows. Every tuple just constructed is in $`Y`$, by varying the first variable and keeping $`z`$ fixed. Take their limit along $`q'`$ on $`W\cap S_F(P)`$. The coordinates from (8) stay in the compact ideal and in $`\bar P`$. The other coordinates belong to $`K(\beta\mathbb Z)`$ by (2) applied to the rows of $`F`$, and to $`\bar P`$ by the choice of $`q'`$. Thus the limit lies in
```math
 Y\cap K((\beta\mathbb Z)^u)\cap\bar P^u=K(Y)\cap\bar P^u
```
by (1). Lift this point to the smallest ideal of $`\beta(\mathbb N^m)`$ by the surjective homomorphism onto $`Y`$. The lift contains $`S_B(P)`$, proving piecewise syndeticity and completing the induction.

## Passing to an arbitrary finite matrix

Let $`A`$ be image partition regular. We need a representation that leaves room for a full box in the input variables, even when the rows of $`A`$ are dependent.

Use [Hindman, Leader and Strauss, Theorem 2.2(e)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=7) successively to adjoin to $`A`$ a nonzero rational multiple of each coordinate row, preserving image partition regularity. Each multiplier is positive since inputs and outputs must be positive. Denote the resulting matrix by the stack of $`A`$ and an invertible diagonal matrix $`D`$. By [Theorem 2.2(c)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=6) there is a nonnegative integral first entries matrix, written in corresponding blocks $`B_1,B_2`$ on $`s`$ columns, such that for every $`y\in\mathbb N^s`$ some $`x\in\mathbb N^v`$ satisfies
```math
 Ax=B_1 y,\qquad Dx=B_2 y.
```
Hence $`x=Ry`$ where $`R=D^{-1}B_2`$ is nonnegative and $`AR=B_1`$. The entries of $`R`$ are integers, by taking differences of inputs $`y`$ differing by one coordinate unit.

Choose $`d\in\mathbb N`$ clearing the denominators of $`A`$. Define
```math
 T(y,z)=Ry+dz,\qquad B=(B_1\ \ dA),\qquad
 (y,z)\in\mathbb N^s\times\mathbb N^v.
```
Then $`AT=B`$ and $`B`$ is an integral first entries matrix since the new columns come after all first entries. Take an idempotent $`p`$ witnessing the given property of $`C`$, and an idempotent $`w`$ from (3) for $`B`$. Then $`T_*w`$ is an idempotent containing $`S_A(C)`$.

It remains to see that $`T_*w`$ belongs to the required subsemigroup. It suffices to verify that $`T`$ carries sets of positive upper Banach density to sets of positive upper Banach density, and piecewise syndetic sets to piecewise syndetic sets.

* In a large cube where a set occupies a proportion at least $`\rho`$, fix a $`y`$ for which its $`z`$-slice has proportion at least $`\rho`$. The map $`z\mapsto Ry+dz`$ embeds the slice in a cube of side at most $`d`$ times the original, giving proportion at least $`\rho/d^v`$.
* Suppose a fixed finite family of shifts $`a`$ covers arbitrarily large cubes by translates $`U-a`$ of a set $`U`$. Fix any $`y`$ in the first part of each cube. The corresponding grid $`Ry+d z`$ is covered by the translates $`T(U)-T(a)`$. To cover a whole box use also the shifts $`T(a)+b`$ for $`b\in\{0,\ldots,d-1\}^v`$. Indeed the points $`Ry+dz-b`$ fill a box of side $`d`$ times that of the $`z`$-cube, and adding the indicated shift puts them in $`T(U)`$.

This proves both assertions for $`A`$.
