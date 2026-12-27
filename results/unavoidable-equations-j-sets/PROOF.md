# Unavoidable polynomial equations in J-sets

OpenAI Codex and Cinna Davis, 27 December 2026

## 1. The questions

Work in $`\mathbb N=\{1,2,\ldots\}`$. A **J-set** is a set $`A`$ such that for every finite family $`f_1,\ldots,f_k:\mathbb N\to\mathbb N`$ there are $`a\in\mathbb N`$ and a nonempty finite set $`H`$ of indices with $`a+\sum_{h\in H}f_j(h)\in A`$ for each $`j`$. For a **polynomial J-set** the requirement is
```math
 a+P\left(\sum_{h\in H}f_j(h)\right)\in A
 \qquad(1\le j\le k,\ P\in T)
\tag{1}
```
for each finite nonempty family $`T`$ of nonzero polynomials in one variable with nonnegative integer coefficients and zero constant term. The same $`a,H`$ must work throughout. A **PP-rich set** need only contain $`\{a+P(x):P\in T\}`$ for some $`a,x\in\mathbb N`$ for every such $`T`$.

These are [Definitions 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=4) and [18](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=10) of Goswami, Luperi Baglini and Patra. A polynomial J-set is both a J-set and PP-rich. We give the following answers to their [Questions 20 and 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=11) and [Question 22](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=12).

* **20, yes, and 21, no.** There is a J-set containing no $`b,b+t,b+t^2`$ with $`t\ge1`$. It fails the PP-rich test $`X,2X,X+X^2`$, so also fails (1). It is even a C-set and combinatorially rich.
* **22, no.** There is a PP-rich set whose positive differences miss every nonempty finite subsum of one infinite sequence of positive integers. It fails even the two-column J-set test.

Here a C-set belongs to an additive idempotent ultrafilter all of whose members are J-sets. Replacing J by polynomial J gives the definition of a polynomial C-set. Thus the first example also disproves the inclusion of all C-sets in the polynomial C-sets asserted just after [Definition 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=6). The reverse inclusion follows from (1).

We will prove a more general criterion, then give the second example.

## 2. The criterion

Let $`R\in\mathbb Z[Y_1,\ldots,Y_s]`$ with $`s\ge1`$. A solution in $`A`$ means $`x_0,\ldots,x_s\in A`$, **not all equal**, with
```math
 R(x_1-x_0,\ldots,x_s-x_0)=0 .
\tag{2}
```
The entries may repeat. Finite systems are included by summing squares. By a polynomial curve of degree at most $`d`$ we mean a nonzero tuple $`p\in\mathbb Q[X]^s`$ with $`p(0)=0`$ and all degrees at most $`d`$. Use $`d=\infty`$ for no degree bound.

For $`1\le d\le\infty`$ restrict (1) to polynomials of degree at most $`d`$. Call the resulting condition $`J(d)`$. In particular $`J(1)`$ is the ordinary J-set condition, since multiples of columns and a common positive shift of all columns can be used. More explicitly, include the columns $`1+c f_j`$ for the coefficients $`c`$ in the test, then add $`|H|`$ to the resulting shift.

Let $`U(d)`$ denote the following stronger requirement. Allow integer entries in the sequences and integer coefficients for the polynomials, including the zero polynomial and still requiring vanishing at zero, and require a finite bound on $`\max H`$ depending only on $`A,k,T`$. For $`d=1`$ this is combinatorial richness. Indeed the usual uniform bound on J-set tests applies to a matrix of the required linear expressions after adding the same positive correction to all entries in each row to make them positive. The correction sums into the shift.

**Theorem.** Every $`J(d)`$ set contains a solution of (2) if and only if $`R`$ vanishes identically on a polynomial curve of degree at most $`d`$. If there is no such curve, some solution-free $`A`$ belongs to an additive idempotent ultrafilter all of whose members satisfy $`U(d)`$. For $`d=\infty`$ the same criterion holds with PP-rich sets in place of polynomial J-sets.

The criterion and the answers above hold also if the zero polynomial is allowed in the $`J(d)`$ and PP-rich tests. Sufficiency below uses only nonzero polynomials, and the avoiding example satisfies $`U(d)`$.

Thus for J-sets the condition is a rational line through the origin. For example $`R(Y_1,Y_2)=Y_2-Y_1^2`$ vanishes on no such line. The case $`d=1`$ therefore gives the first example of Section 1, including the prohibition of consecutive pairs arising from $`t=1`$. More generally, $`Y_2-Y_1^{d+1}`$ has a curve of degree $`d+1`$ and none of smaller degree, so the successive degree conditions really differ.

**Sufficiency.** Given $`p`$, replace $`X`$ by a positive integer multiple of $`X`$ to clear denominators. Choose a nonzero coordinate of degree $`h`$. For every positive $`t`$ at least one of $`p(t),p(2t),\ldots,p((h+1)t)`$ is nonzero. Choose a polynomial $`W`$ vanishing at zero so that $`W`$ and all $`W(X)+p_i(jX)`$ for $`1\le j\le h+1`$ have nonnegative integer coefficients and are nonzero, keeping the degree bound. Use this family on the constant sequence one in (1), or directly in the PP-rich condition for $`d=\infty`$. The resulting positive argument $`t`$ gives a solution with $`x_0=a+W(t)`$ and differences $`p_i(jt)`$ for a suitable $`j`$. $`\square`$

## 3. Finite sums on a variety

Assume from now on that $`R`$ vanishes on no such curve. Call a subset of $`\mathbb Z`$ *admissible* if it contains no solution of (2).

**Lemma 1.** Let $`U\subseteq\mathbb Z`$ be finite, nonempty and admissible. Let $`\mathcal G`$ be a finite nonempty family of integer polynomials in $`l`$ variables of degrees at most $`d`$, all zero at the origin. There is a bound $`m`$ such that for any $`v_1,\ldots,v_m\in\mathbb Z^l`$ some nonempty index set $`H`$ gives
```math
 U+\{g(v_H):g\in\mathcal G\}\quad\text{admissible},
 \qquad v_H=\sum_{i\in H}v_i.
\tag{3}
```

*Proof.* Otherwise color a bad $`H`$ by the labels $`u_i\in U`$ and $`g_i\in\mathcal G`$ of one forbidden tuple, for $`0\le i\le s`$. There are a fixed finite number of colors. By the finite unions theorem we can obtain as many pairwise disjoint nonempty index blocks as prescribed, with all nonempty unions the same color, by making $`m`$ sufficiently large. This finite form follows by compactness from the [finite unions theorem on the integers](https://people.dm.unipi.it/dinasso/ULTRABIBLIO/Baumgartner%20-%20A%20short%20proof%20of%20Hindman%27s%20Theorem%20%281974%29.pdf#page=1). If there were bad colorings of arbitrarily long initial intervals, their restrictions would form a finitely branching tree with an infinite branch.

Write $`z_j`$ for the sums on these blocks. With the common labels put
```math
 w=(u_i-u_0)_{i=1}^s,\qquad
 \psi=(g_i-g_0)_{i=1}^s,\qquad F(y)=R(w+\psi(y)).
```
Every nonempty subsum $`z`$ of the $`z_j`$ has $`F(z)=0`$ and $`w+\psi(z)\ne0`$. The degree of $`F`$ is bounded by a fixed integer $`D`$ for all labels, even when $`d=\infty`$ since the family is finite.

With at least $`D+1`$ blocks the alternating sum of $`F(z_I)`$ over the subsets $`I`$ of the first $`D+1`$ block indices, with signs $`(-1)^{|I|}`$, gives $`F(0)=0`$. Indeed in every monomial at least one summand index is unused, so terms cancel in pairs. Hence $`R(w)=0`$, and admissibility of $`U`$ gives $`w=0`$.

For $`j\ge0`$ take the rational span of the polynomials $`F(y+z_I)`$ for $`I\subseteq\{1,\ldots,j\}`$, with $`z_I=\sum_{i\in I}z_i`$. These increasing spaces consist of polynomials vanishing at zero. Their dimensions are at most $`\binom{l+D}{D}`$. Take more than this many blocks as well, so two successive spaces at $`j-1,j`$ agree. Translation by $`z_j`$ sends the first space into the second, hence preserves it. Iterating on $`F`$ shows $`F(nz_j)=0`$ for every positive integer $`n`$. Therefore
```math
 R(\psi(Xz_j))=0
```
identically. The tuple $`\psi(Xz_j)`$ vanishes at zero and is nonzero at one, contradicting the hypothesis on curves. $`\square`$

## 4. A finite family that works for every coloring

**Lemma 2.** Fix $`r,k\ge1`$ and a finite test family $`T`$ of integer polynomials of degrees at most $`d`$ vanishing at zero. There are an integer $`N`$ and a finite nonempty set $`\mathcal G`$ of integer polynomials of degrees at most $`d`$, without constant terms, in variables $`X_{ij}`$ for $`1\le i\le N`$, $`1\le j\le k`$, with the following property. In every $`r`$-coloring of $`\mathcal G`$, for some $`g\in\mathcal G`$ and nonempty $`L\subseteq\{1,\ldots,N\}`$ the polynomials
```math
 g,\qquad g+P\left(\sum_{i\in L}X_{ij}\right)
 \qquad(P\in T,\ 1\le j\le k)
\tag{4}
```
are in $`\mathcal G`$ and all have the same color.

*Proof.* Take countably many rows of variables. Let $`B`$ be the additive group of homogeneous integer linear forms in these variables and $`C`$ the additive group of integer polynomials in them with zero constant term and the degree bound. Both groups are countable. On $`B^k`$ the maps to $`C`$ given by $`(b_1,\ldots,b_k)\mapsto P(b_j)`$ are polynomial maps in the additive sense. Each difference with a fixed increment lowers the degree in the input by at least one. Use the sequence $`(X_{i1},\ldots,X_{ik})`$ in $`B^k`$ in the [finite IP polynomial van der Waerden theorem of Bergelson, Johnson and Moreira, Theorem 2.11](https://arxiv.org/pdf/1501.02408#page=8). It gives the finite set $`\mathcal G\subset C`$. Since there are only finitely many colorings, choose one witness for each and take $`N`$ large enough to include all rows in the witnesses and in $`\mathcal G`$. $`\square`$

## 5. Building an admissible set

Call a finite nonempty $`D_0\subseteq\mathbb N\cup\{0\}`$ with minimum zero a pattern. We build a set in stages. At stage $`i`$ let $`B`$ be the finite set collected so far, initially empty. Maintain that $`B\cup\{0\}`$ is admissible.

**The modulus.** For every nonzero $`e\in\{-1,0,1\}^s`$ the polynomial $`R(Xe)`$ is nonzero, since a line would be a forbidden curve. Choose an integer $`t_e`$ with $`R(t_e e)\ne0`$. Fix $`M`$ greater than one and all $`|R(t_e e)|`$. Thus for every $`w\in M\mathbb Z^s`$,
```math
 R(Xe+w)\quad\text{is a nonzero polynomial}.
\tag{5}
```
Indeed its value at $`t_e`$ is nonzero modulo $`M`$. This precaution only needs the finitely many directions $`e`$ above.

**The stages.** Enumerate all pairs $`(h,D_0)`$ of a positive integer and a pattern contained in $`M\mathbb Z`$, with infinite repetition. Set
```math
 U=\{0\}\cup (B\cap[1,h]).
```
Skip the stage if $`D_0+U`$ is not admissible. Otherwise choose a positive multiple $`T_i`$ of $`M`$ larger than $`\max(B\cup\{0\})`$ and adjoin
```math
 T_i+D_0+U.
\tag{6}
```
We can keep $`B\cup\{0\}`$ admissible. Any tuple with some entries old, including possibly zero, and others new, has difference vector $`T_i e+w`$ as in (5) with $`e\ne0`$. All terms other than the shift are fixed multiples of $`M`$. Thus each such tuple forbids only finitely many choices of $`T_i`$. For tuples entirely new use the test at the start of the stage. This proves the induction.

Let $`A`$ be the union. For each $`h`$ the set $`U`$ eventually equals $`U_h=\{0\}\cup(A\cap[1,h])`$. Thus every pattern $`D_0\subseteq M\mathbb Z`$ with $`D_0+U_h`$ admissible is used infinitely often at parameter $`h`$. In particular there are infinitely many successful stages, since the singleton pattern always works.

**Subsets closed under later sums.** On a successful stage write $`h_i`$ for its parameter and $`D_i`$ for its pattern. For $`m\ge1`$ let $`V_m`$ consist of all sums of the form
```math
 b_1+\cdots+b_l,\quad l\ge1,\qquad
 i_1\lt \cdots\lt i_l,\qquad b_j\in T_{i_j}+D_{i_j},\qquad
 h_{i_j}\ge m+\sum_{a\lt j} b_a .
\tag{7}
```
They belong to $`A`$ since each earlier partial sum is allowed as a member of $`U`$ when the next term is added in (6). The sets decrease with $`m`$. For any $`x\in V_m`$ there is $`n`$ with $`x+V_n\subseteq V_m`$. Indeed choose a representation of $`x`$, take $`n\ge m+x`$ larger than all the parameters through its last stage, and concatenate.

## 6. Passing all tests in a color class

Fix $`m`$. We prove that in every finite coloring of $`V_m`$ some cell satisfies $`U(d)`$. We first prove a uniform statement for a single test, in which the cell can depend on the input.

Given $`r,k,T`$ as in Lemma 2, take its $`\mathcal G,N`$. Use Lemma 1 with $`U=U_m`$, the family $`\mathcal G`$ and $`l=Nk`$ to obtain a bound $`b`$. Start with arbitrary $`k`$ columns of integers. Divide the first $`bNM^k`$ rows into $`bN`$ consecutive blocks of length $`M^k`$. In each block take a nonempty subinterval with sum in $`M\mathbb Z^k`$. Indeed two of the $`M^k+1`$ prefix sums of the block, starting at zero, agree modulo $`M`$. The chosen intervals are disjoint and need not be adjacent.

Group the intervals into $`b`$ groups of $`N`$. For each group record the $`N`$ vectors of column sums as one vector in $`\mathbb Z^{Nk}`$. Lemma 1 selects a nonempty collection of groups whose vector sum $`Y=(Y_{ij})`$ has
```math
 U_m+\{g(Y):g\in\mathcal G\}\quad\text{admissible}.
```
The entries of $`Y`$ and all $`g(Y)`$ are multiples of $`M`$. Subtract the minimum $`c`$ of the $`g(Y)`$ to obtain a pattern $`D_0`$. By translation invariance $`U_m+D_0`$ is admissible.

Take a successful stage at parameter $`m`$ with this pattern. By the one-term case of (7), all $`T_i+g(Y)-c`$ belong to $`V_m`$. Their colors give an $`r`$-coloring of the formal polynomials, whether or not some evaluations coincide. Use (4). With $`a=T_i+g(Y)-c>0`$, the outputs in (1) are all in the same cell, where $`H`$ is the union over the selected groups of the intervals in positions belonging to $`L`$. These intervals are disjoint, so the argument in (4) evaluates to the column sum over $`H`$. The bound $`bNM^k`$ is independent of the input columns and coloring.

If no cell satisfies $`U(d)`$, fix a failing test $`(k_c,T_c)`$ for each cell $`c`$. Use the sum of the column counts and the union of the families in the preceding bound. For that bound we can choose an array defeating each cell's own test. Place these arrays side by side. The common test gives one cell passing even its own test on the chosen array, a contradiction.

## 7. An idempotent

Here is the ultrafilter step in a form also used for the second example. Suppose $`\mathcal L`$ is a family of subsets of $`\mathbb N`$ closed upwards and under positive translations. Suppose $`V_m\subseteq A`$ decrease, with $`x+V_n\subseteq V_m`$ for some $`n`$ whenever $`x\in V_m`$, and every finite coloring of each $`V_m`$ has a cell in $`\mathcal L`$.

There is an ultrafilter containing every $`V_m`$ and all complements of sets outside $`\mathcal L`$. Indeed finitely many sets outside $`\mathcal L`$ cannot cover any $`V_m`$, by coloring each point by one covering set. Thus the required sets have the finite intersection property.

The family of all such ultrafilters is closed in $`\beta\mathbb N`$. It is a subsemigroup under addition, where $`B\in p+q`$ means $`\{x:-x+B\in q\}\in p`$ and $`-x+B=\{y:x+y\in B\}`$. For $`B=V_m`$ this last set of $`x`$ contains $`V_m`$ by the later sums property. For general $`B\in p+q`$ take any $`x`$ with $`-x+B\in q`$. This set belongs to $`\mathcal L`$, so $`B`$ does too. The [Ellis idempotent theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=6) gives an idempotent in the closed subsemigroup.

Apply this to $`\mathcal L`$ consisting of the sets satisfying $`U(d)`$. Upward closure and translation closure are immediate from (1). This completes the proof of the criterion. $`\square`$

## 8. A PP-rich set that fails the J-set test

For the other direction we use a different obstruction. Put $`M_j=2^{(j+1)!}`$ for $`j\ge1`$ and let $`E`$ be all nonempty finite subsums of these numbers with distinct indices. The intervals
```math
 (2M_j,M_{j+1})
```
miss $`E`$ because $`\sum_{i\le j}M_i\lt 2M_j`$. In this section alone call a set admissible if none of its positive differences is in $`E`$.

Use the construction of Section 5 with $`M=1`$ and this meaning of admissibility, again including zero. The choice in (6) is possible because all distances from earlier points to new points can be placed in one of the displayed gaps. Indeed the old and new finite sets are fixed before the shift and the lengths of the gaps are unbounded. The repetition property and (7) hold as before.

Fix $`m`$ and any finite family $`T`$ of integer polynomials vanishing at zero. For all sufficiently large $`j`$, put $`x=M_j^2`$. Then
```math
 U_m+\{P(x):P\in T\}
```
is admissible. Within one translate use admissibility of $`U_m`$. For two distinct polynomials the absolute difference of their values grows at least as a positive constant times $`x`$ and at most as a fixed power of $`x`$ times a constant. Even perturbed by at most $`m`$, it lies strictly between $`2M_j`$ and $`M_{j+1}=M_j^{j+2}`$ for large $`j`$. Subtracting the minimum value of the polynomials gives a usable pattern. Late copies of this pattern in (7) show that $`V_m`$ is PP-rich, even with signed coefficients. The shift is positive by taking a sufficiently late copy.

By [Goswami, Luperi Baglini and Patra, Theorem 19](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=10) every finite coloring of a PP-rich set has a PP-rich cell. Allowing signed coefficients gives the same family. For each finite test add a common polynomial $`W`$ to all its polynomials and include $`W`$ itself, as in Section 2, then absorb $`W(x)`$ into the shift. Thus Section 7 even gives an idempotent all of whose members are PP-rich and which contains the resulting $`A`$.

Finally, for $`f_1(j)=1`$ and $`f_2(j)=1+M_j`$, any successful J-set test in $`A`$ would give a positive difference in $`E`$. This is impossible. $`\square`$
