# Positive upper Banach density under rational systems

OpenAI Codex and Cinna Davis, 27 December 2026

We answer the B-set part of [Hindman and Strauss, Question 5.7](http://www.nhindman.us/research/largeiprpost.pdf#page=16). We specify the condition using part (h) of Theorem 5.6. Throughout $`\mathbb N=\{1,2,\ldots\}`$. In $`\mathbb N^s`$ write $`d^*(U)`$ for upper Banach density, the limiting supremum of proportions of $`U`$ in boxes as the shortest side tends to infinity. Equivalently one may use cubes. Tile each such box by cubes whose side tends to infinity much more slowly than the shortest side, leaving a boundary of negligible proportion.

For a finite rational $`u\times v`$ matrix $`A`$ and $`C\subseteq\mathbb N`$ let
```math
 S_A(C)=\{x\in\mathbb N^v:Ax\in C^u\}.
```

**Theorem.** The following are equivalent.

1. For every $`C`$ with $`d^*(C)>0`$, we have $`d^*(S_A(C))>0`$.
2. For every such $`C`$, we have $`S_A(C)\ne\varnothing`$.
3. The matrix $`A`$ is image partition regular over $`\mathbb N`$ and $`A z=\mathbf 1`$ for some $`z\in\mathbb Z^v`$.

The first condition implies the second. In any finite coloring some color class has positive upper Banach density, so the second implies image partition regularity. Apply it also to $`C=1+l\mathbb N`$ for each positive integer $`l`$. Clearing denominators by $`d`$ shows that the class of $`d\mathbf 1`$ in $`\mathbb Z^u/(dA)\mathbb Z^v`$ belongs to $`l`$ times the group for every $`l`$. By the structure theorem for finitely generated abelian groups this class vanishes, giving the integer solution.

The main difficulty in the converse is that the integer solution can have negative coordinates. Translating a single finite pattern by a large common amount may require a negative input. We find one translation first and then obtain whole boxes of inputs on a much larger scale.

## 1. Choosing a common translate

For $`D\subseteq\mathbb N`$ and positive integer $`s`$ write
```math
 U_s(D)=\{(x_1,\ldots,x_s)\in\mathbb N^s:
       \sum_{i\in I}x_i\in D\ \text{for every nonempty } I\subseteq\{1,\ldots,s\}\}.
```
Write $`C-n=\{x\in\mathbb N:n+x\in C\}`$.

**Lemma 1.** For $`d^*(C)=\delta>0`$ and every $`s\ge1`$ there is an $`n\in C`$ with
```math
 d^*(U_s(C-n))\ge \tfrac12\delta^{2^s}.
\tag{1}
```

*Proof.* Choose intervals $`I_j`$ of lengths tending to infinity with proportions of $`C`$ tending to $`\delta`$. Write $`M_h`$ for averaging the variable $`h`$ on $`I_j`$ and taking the limit along one fixed nonprincipal ultrafilter on the indices $`j`$. This average is positive, normalized and invariant under any fixed positive shift, by the endpoint bound.

For finite $`E\subset\mathbb N`$, including the empty set, put
```math
 F_0(E)=\prod_{n\in E}1_C(n),\qquad
 F_{r+1}(E)=M_h F_r\big(E\cup(E+h)\big).
```
The kernel $`F_r(E\cup E')`$ is positive semidefinite for each $`r`$. It starts as a rank one kernel, and each step takes an average of kernels pulled back by $`E\mapsto E\cup(E+h)`$. Also $`F_r(\varnothing)=1`$. Represent this kernel as inner products of vectors $`v_E`$ in a real Hilbert space, for example by completing the space of formal linear combinations after quotienting by the null space.

Put $`\delta_r=M_n F_r(\{n\})`$. Take $`v`$ to be the weak mean of the vectors $`v_{\{n\}}`$, defined by
```math
 \langle v,w\rangle=M_n\langle v_{\{n\}},w\rangle .
```
This exists by the representation theorem for bounded linear functionals, since the vectors have norm at most one. For fixed $`n`$, the weak mean of $`v_{\{n+h\}}`$ in $`h`$ is again $`v`$. Thus
```math
\begin{aligned}
 \delta_{r+1}
 &=M_n M_h\langle v_{\{n\}},v_{\{n+h\}}\rangle
 =\|v\|^2
 \\ &\ge \langle v,v_\varnothing\rangle^2=\delta_r^2 .
\end{aligned}
```
In particular $`\delta_s\ge\delta^{2^s}`$. No exchange of iterated means is used.

Choose $`n`$ with $`F_s(\{n\})>\frac12\delta^{2^s}`$. This requires $`n\in C`$. Expanding the recursion gives an iterated interval mean of the indicator of $`U_s(C-n)`$ in its $`s`$ variables. For any lower bound on the side lengths, choose the first interval with its inner mean still above the strict threshold, then the second, and so on. At each stage there is only a finite average over the previously fixed coordinates. Hence product boxes of arbitrarily large minimum side have proportion greater than the threshold. This proves (1). $`\square`$

**Lemma 2.** If $`d^*(C)\ge\delta>0`$, define
```math
 \gamma_s=\tfrac12(\delta/2^{s+1})^{2^s}.
```
For each positive integer $`R`$ there is one $`n\in C`$ with
```math
 d^*(U_s(C-n))\ge\gamma_s\qquad (1\le s\le R).
\tag{2}
```

*Proof.* For each $`s`$ the set of $`n\in C`$ failing this inequality has upper Banach density less than $`\delta/2^{s+1}`$. Otherwise applying Lemma 1 to that set gives a point in it satisfying the inequality even for the smaller target. Finite subadditivity leaves a point outside all the exceptional sets. $`\square`$

The thresholds in (2) are chosen independently of $`R`$. This matters because the number of variables needed at each subsequent step will depend on the previous threshold.

## 2. Translated intersections with many parameters

**Lemma 3.** Fix integers $`s,k\ge1`$ and $`\gamma>0`$ with $`\gamma\le1`$. There are $`N\ge1`$ and $`\eta>0`$ with the following property. If $`V\subseteq\mathbb N^s`$ has $`d^*(V)\ge\gamma`$, we can take a sequence of boxes of minimum side tending to infinity such that all finite intersections of integer translates of $`V`$ have limiting proportions $`\nu`$ on these boxes, and whenever $`z_1,\ldots,z_N`$ belong to an abelian group and $`\ell_1,\ldots,\ell_k`$ are homomorphisms to $`\mathbb Z^s`$, some nonempty $`J\subseteq\{1,\ldots,N\}`$ satisfies
```math
 \nu\left(\bigcap_{i=1}^k (V-\ell_i(\sum_{j\in J}z_j))\right)\ge\eta .
\tag{3}
```

*Proof.* Regard $`V`$ as a subset of $`\mathbb Z^s`$ and pass to a diagonal subsequence of boxes realizing its upper Banach density. This works by countability. The limiting proportions are invariant under any fixed shift by the boundary estimate for boxes.

Use the [density Hales–Jewett theorem](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf#page=2) for words of length $`N`$ on $`k`$ letters, with density $`\gamma/2`$. For one letter use length one. Let $`L`$ count the lines, including the choice of variable positions. Set $`\eta=\gamma/(4L)`$.

For $`t`$ in the box, mark a word $`a`$ if
```math
 t+\sum_{j=1}^N \ell_{a_j}(z_j)\in V.
```
The mean marked proportion tends to $`\nu(V)\ge\gamma`$ by shift invariance. In every sufficiently late box at least a fraction $`\gamma/4`$ of the points therefore have marked proportion at least $`\gamma/2`$. Each supplies a marked line. The sum over the lines of their limiting proportions is at least $`\gamma/4`$. A line contributing at least $`\eta`$ gives (3), since its fixed positions contribute a common translation and its variable positions give $`J`$. $`\square`$

## 3. A finite induction

A first entries matrix is an integer matrix with no zero rows, with a positive first nonzero entry in each row, and with a common leading value for all rows starting in any one column. Write $`c_j`$ for this value in column $`j`$, or one if no row starts there. Put $`M(B)=\prod_j c_j`$. The other entries may have either sign.

For such a matrix $`B`$ with $`u`$ rows and $`m`$ columns, a set $`D\subseteq\mathbb N`$, and $`s,g\in\mathbb N`$, define $`\mathcal X(B,D,s,g)`$ to consist of all tuples $`x_1,\ldots,x_s\in(g\mathbb N)^m`$ for which
```math
 B\sum_{i\in I}x_i\in D^u
 \quad\text{for every nonempty }I\subseteq\{1,\ldots,s\}.
```

**Lemma 4.** Fix $`B,s,g`$ and a sequence $`0<\gamma_t\le1`$. There is a finite $`R\ge s`$ such that
```math
 D\subseteq gM(B)\mathbb N,\qquad
 d^*(U_t(D))\ge\gamma_t\quad(1\le t\le R)
 \quad\Longrightarrow\quad
 d^*(\mathcal X(B,D,s,g))>0.
\tag{4}
```

*Proof.* Induct on $`m`$. If there are no rows the assertion is immediate. With one column and at least one row the required set is $`U_s(D)`$ divided coordinatewise by $`c_1`$. Divisibility ensures that the resulting coordinates are multiples of $`g`$. Dividing in this way preserves at least the original upper Banach density, as the number of points in a box is preserved while its side lengths can only decrease. An unused first column can simply range over $`(g\mathbb N)^s`$ while we apply induction to the remaining columns.

Otherwise write the rows as $`Fz`$ and $`cx+E_i z`$ for $`1\le i\le k`$, where $`c=c_1`$, $`x`$ is the first coordinate, and $`z`$ denotes the remaining $`m-1`$ coordinates. Use Lemma 3 with $`s,k,\gamma_s`$ to obtain $`N,\eta`$. Choose $`R`$ by induction for $`F,Ns,cg`$ and the same sequence of thresholds. This is possible since $`M(B)=cM(F)`$.

Assume the hypotheses on $`D`$ in (4). Let
```math
 V=\{a\in\mathbb N^s: cg\,a\in U_s(D)\}.
```
It has density at least $`\gamma_s`$ by division. On $`s`$-tuples $`Z=(z_1,\ldots,z_s)`$ of vectors in $`(cg\mathbb Z)^{m-1}`$ set
```math
 \ell_i(Z)=\frac1{cg}(E_i z_1,\ldots,E_i z_s).
```
Use $`\nu`$ given by Lemma 3 for $`V`$. Call $`Z`$ good if it belongs to $`\mathcal X(F,D,s,cg)`$ and
```math
 \nu\left(\bigcap_{i=1}^k(V-\ell_i(Z))\right)\ge\eta .
\tag{5}
```

By induction, $`\mathcal X(F,D,Ns,cg)`$ has positive upper Banach density. Group its tuples into $`N`$ successive groups $`Z_1,\ldots,Z_N`$ of length $`s`$. Each nonempty sum of groups belongs to $`\mathcal X(F,D,s,cg)`$, since every required subsum expands into a subsum of the original $`Ns`$ vectors. By (3) at least one sum of groups is good. For one fixed nonempty $`J`$ the tuples giving a good sum over $`J`$ still have positive upper Banach density, by finite subadditivity. Their image under summing over $`J`$ has positive upper Banach density. Indeed, in each large cube with a fixed positive proportion of such tuples, choose one index in $`J`$ and fix all other groups at values leaving that proportion or more in the remaining slice. As a function of the remaining group, the sum is a translation. Thus the good $`Z`$ have positive upper Banach density.

Take arbitrarily large cubes with a fixed positive proportion of good $`Z`$. For each such cube a single sufficiently late box defining $`\nu`$ works for every good $`Z`$ in the cube, since there are finitely many. On at least a proportion $`\eta/2`$ of this box the vector $`a`$ belongs to the intersection in (5). We can require the shortest side of the box to exceed the side of the cube. For each such $`a`$ use the $`s`$ inputs $`(g a_j,z_j)`$. For row $`i`$ beginning in the first column the vector of outputs is $`cg(a+\ell_i(Z))\in U_s(D)`$. All remaining rows work by goodness. Dilation of the first $`s`$ coordinates loses at most a factor $`g^s`$ in density on product boxes. This proves (4). $`\square`$

## 4. Arbitrary rational matrices

Suppose condition 3 holds. Use [Hindman, Leader and Strauss, Theorem 2.2(e)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=7) to adjoin a positive rational multiple of each coordinate row, preserving image partition regularity at each step. The multipliers are positive because both inputs and outputs must be positive. Write $`K`$ for this diagonal block. By [Theorem 2.2(c)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=6) a nonnegative integral first entries matrix with corresponding row blocks $`B_1,B_2`$ has the property that for every positive integer vector $`y`$ of the appropriate dimension some positive integer $`x`$ satisfies
```math
 Ax=B_1 y,\qquad Kx=B_2 y.
```
Then $`x=Py`$ for $`P=K^{-1}B_2`$, which is nonnegative and integral by taking unit differences of $`y`$. In particular $`AP=B_1`$.

Choose a positive integer $`d`$ clearing the denominators of $`A`$. Set
```math
 B=(B_1\ \ dA),\qquad T(y,w)=Py+dw .
```
Then $`AT=B`$ and $`B`$ is a first entries matrix since the new columns occur after all the leading coefficients.

Given $`C`$ of positive upper Banach density, choose one residue class modulo $`M(B)`$ whose intersection $`C_0`$ with $`C`$ has density $`\delta>0`$. Use the thresholds of Lemma 2 for $`\delta`$ and choose $`R`$ by Lemma 4 with $`s=g=1`$. Take $`n`$ as in Lemma 2 for $`C_0`$. Then $`D=C_0-n`$ is contained in $`M(B)\mathbb N`$ and meets all the density conditions in (4). Thus $`S_B(D)`$ has positive upper Banach density.

Its image under $`T`$ has positive upper Banach density. On any large cube realizing a positive proportion, fix $`y`$ with a $`w`$-slice of at least that proportion. On the slice $`T`$ is dilation by $`d`$ followed by translation, losing at most a factor $`d^v`$ in density. Finally translate the image by $`n z`$, where $`A z=\mathbf1`$. This fixed integer shift leaves positive upper Banach density after restriction to $`\mathbb N^v`$, since only a bounded strip at the boundary can be lost. Every remaining point belongs to $`S_A(C)`$, as its row values are in $`n+D\subseteq C`$. This proves the theorem. $`\square`$
