# The largest socle degree that forces unimodality

Claude and Cinna Davis, 27 December 2026.

[Migliore, Nagel and Zanello, Section 5, Problem 3](https://arxiv.org/pdf/1204.5247#page=16) ask, for a fixed codimension $`r`$, for the largest socle degree $`e`$ such that all pure $`O`$-sequences of codimension $`r`$ and socle degree $`e`$ are unimodal. The notation is that of the [proof for socle degree four](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/PROOF.md).

**Theorem.** The answer $`e(r)`$ is given by the following table. In each row, all pure $`O`$-sequences of socle degree at most $`e(r)`$ are unimodal, and nonunimodal ones exist in every larger socle degree.

| $`r`$ | $`1,2`$ | $`3`$ | $`4`$ | $`5`$ | $`6`$ to $`12`$ | at least $`13`$ |
| --- | --- | --- | --- | --- | --- | --- |
| $`e(r)`$ | no limit | $`11`$ | $`6`$ | $`5`$ | $`4`$ | $`3`$ |

The entries for $`r\ge5`$ are new. The one for $`r=5`$ needs the computer calculation of Section 3. The others are proved by hand, given Boyle’s theorem below.

## 1. What is used

* In at most two variables all pure $`O`$-sequences are unimodal. Those of socle degree at most three are unimodal in all codimensions. Both facts are explained in [Section 2 of the survey](https://arxiv.org/pdf/1204.5247#page=5).
* Boyle proved unimodality in three variables for $`e\le9`$ and in four variables for $`e\le4`$, and found nonunimodal examples in four or more variables for every $`e\ge7`$. This is [Theorem 2.11 of the survey](https://arxiv.org/pdf/1204.5247#page=5).
* In three variables, [computations by alinamuliak](https://github.com/Okidoki9903/unsolved-science/pull/4880) settle $`e=10,11`$. For every $`e\ge12`$ there are nonunimodal examples of Boij and Zanello, given as Lemma D there.
* In four variables, [computations by Chuang](https://doi.org/10.5281/zenodo.24052129) settle $`e=5,6`$.
* In at most twelve variables all pure $`O`$-sequences of socle degree four are unimodal, and in thirteen or more variables some are not. This is the [theorem for socle degree four](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/PROOF.md).

The entries for $`r=3`$ and $`r=4`$ rest on the cited computations of other authors. The new entries do not use them.

If $`(h_0,\ldots,h_e)`$ is a pure $`O`$-sequence of codimension $`r`$, then $`(h_0,h_1+1,\ldots,h_e+1)`$ is one of codimension $`r+1`$. To see this, add the monomial $`z^e`$ in a new variable $`z`$. So a nonunimodal example in $`r`$ variables gives one in every larger codimension.

## 2. Examples in socle degrees five and six

* **Five variables, socle degree six.** Take all $`28`$ monomials of degree six in $`a,b,c`$ and the two monomials $`a^3b^2x`$ and $`abcx^2y`$. The sequence is $`(1,5,14,25,29,28,30)`$.
* **Six variables, socle degree five.** Take all $`21`$ monomials of degree five in $`a,b,c`$ and the two monomials $`a^2b^2x`$ and $`acxyz`$. The sequence is $`(1,6,16,23,22,23)`$.

In the first example the monomials in $`a,b,c`$ have $`15,21,28`$ divisors of degrees $`4,5,6`$. The monomial $`a^3b^2x`$ adds three divisors of degree four and two of degree five, namely $`a^3x,a^2bx,ab^2x`$ and $`a^3bx,a^2b^2x`$. The monomial $`abcx^2y`$ has $`11`$ divisors of degree four and $`5`$ of degree five. All of them contain $`x`$ or $`y`$, and none divides $`a^3b^2x`$. So the last three entries are
```math
15+3+11=29,\qquad 21+2+5=28,\qquad 28+2=30 .
```
In the second example the same count in degrees $`3,4,5`$ is
```math
10+3+10=23,\qquad 15+2+5=22,\qquad 21+2=23 .
```

*Proof of the theorem for $`r\ge5`$.* For $`5\le r\le12`$ all pure $`O`$-sequences of socle degree at most four are unimodal. For $`r\ge13`$ this holds for socle degree at most three and fails for four. For every $`r\ge5`$ there are nonunimodal ones in socle degree six by the first example and in every socle degree at least seven by Boyle’s theorem. For $`r\ge6`$ there are also some in socle degree five by the second example. The case $`r=5`$, $`e=5`$ is the proposition in the next section. $`\square`$

## 3. Five variables, socle degree five

**Proposition.** All pure $`O`$-sequences of codimension at most five and socle degree five are unimodal.

By Hibi’s inequalities such a sequence satisfies $`h_0\le h_1\le h_2\le h_3`$. So it is nonunimodal if and only if $`h_3>h_4`$ and $`h_4\lt h_5`$. The [program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/five_variables.cpp) shows by a complete search that this does not happen. This section explains why the search is complete.

**Setup.** Let $`S`$ be a set of monomials of degree five in $`a,b,c,d,e`$, called quintics, and let $`A`$ be the set of quartics that divide a member of $`S`$. We may assume that $`S`$ contains every quintic whose divisors of degree four all lie in $`A`$, since adding them changes neither $`h_3`$ nor $`h_4`$. For $`i+j\le4`$ let $`A_{ij}`$ be the set of monomials $`m`$ of degree $`4-i-j`$ in $`a,b,c`$ with $`e^id^jm\in A`$, and let $`A_{ij}=\varnothing`$ for other pairs of nonnegative integers. Let $`\partial`$ denote the set of divisors of degree one less. For $`i+j\le5`$ let $`Q_{ij}`$ be the set of monomials $`w`$ of degree $`5-i-j`$ in $`a,b,c`$ with $`e^id^jw\in S`$, and for $`i+j\le3`$ let $`R_{ij}`$ be the set of monomials $`u`$ of degree $`3-i-j`$ for which $`e^id^ju`$ divides a member of $`A`$. The definitions give

* $`w\in Q_{ij}`$ if and only if $`\partial\{w\}\subseteq A_{ij}`$, and $`w\in A_{i-1,j}`$ if $`i\ge1`$, and $`w\in A_{i,j-1}`$ if $`j\ge1`$,
* $`R_{ij}=\partial A_{ij}\cup A_{i+1,j}\cup A_{i,j+1}`$,
* $`A_{ij}=\partial Q_{ij}\cup Q_{i+1,j}\cup Q_{i,j+1}`$, since every quartic in $`A`$ divides a member of $`S`$.

Conversely, every family of sets $`A_{ij}`$ that satisfies the third condition, with $`Q_{ij}`$ defined by the first, comes from a set $`S`$. We have $`h_4=\sum|A_{ij}|`$, $`h_5=\sum|Q_{ij}|`$ and $`h_3=\sum|R_{ij}|`$.

**Diagonals.** Let the $`k`$-th diagonal consist of the sets $`A_{ij}`$ with $`i+j=k`$. The diagonals $`0,1,2,3,4`$ are subsets of sets with $`15`$, $`20`$, $`18`$, $`12`$ and $`5`$ elements. The sets $`Q_{ij}`$ with $`i+j=k`$ depend only on the diagonals $`k-1`$ and $`k`$, and the $`R_{ij}`$ with $`i+j=k`$ only on the diagonals $`k`$ and $`k+1`$. An element of $`A_{ij}`$ can be covered in two ways in the third condition, by $`Q_{ij}`$ or by the sets $`Q`$ of the next diagonal.

**The search.** Put $`x=h_3-h_4`$ and $`y=h_5-h_4`$. The program works from the last diagonal to the first.

1. For each choice of diagonal $`3`$ it lists the triples (cover, $`x`$, $`y`$) that come from the possible diagonals $`4`$. Here $`x`$ and $`y`$ are the contributions of the diagonals from $`3`$ on, and the cover is the part of diagonal $`3`$ that is covered by the next diagonal. Choices that leave an element of diagonal $`4`$ uncovered are dropped. A triple is also dropped if another one has at least the same cover, $`x`$ and $`y`$, because the other one can replace it in every completion.
2. For each choice of diagonal $`2`$ it does the same with all choices of diagonal $`3`$ and the lists from step 1. A choice of diagonal $`3`$ and a triple from its list fit together if every element of diagonal $`3`$ is covered in one of the two ways. Permuting $`a,b,c`$ and exchanging $`d,e`$ gives $`12`$ symmetries, so it suffices to do this for one member of each of the $`23480`$ classes of diagonals $`2`$.
3. For each of the $`88792`$ classes of diagonals $`1`$ it combines all $`2^{15}`$ diagonals $`0`$ with all $`2^{18}`$ diagonals $`2`$ and the lists from step 2, and looks for a total with $`x\ge X`$ and $`y\ge Y`$ in which every element of diagonal $`1`$ is covered.

For step 3 the program skips a diagonal $`2`$ if one of the inequalities $`w_0x+w_1y\ge w_0X+w_1Y`$, for eight fixed pairs of positive integers $`(w_0,w_1)`$, already fails for upper bounds of $`x`$ and $`y`$. These bounds take the maximum of $`w_0x+w_1y`$ on each side separately and ignore the covering conditions of diagonal $`1`$. In the same way whole groups of diagonals $`2`$ are skipped, with bounds that are maxima over the group. This loses no solution.

With $`X=Y=1`$ the program finds nothing. It takes about $`40`$ seconds on two cores. This proves the proposition for five variables, and for fewer variables because $`z^5`$ can be added in each new variable $`z`$. $`\square`$

## 4. Tests of the program

The search has been tested in the following ways.

* **Formulas.** For $`400`$ random sets $`S`$ the three descriptions of $`Q_{ij}`$, $`R_{ij}`$ and $`A_{ij}`$ above were compared with direct counts of divisors.
* **Known sets.** Simulated annealing produced $`102`$ sets $`S`$ with various values of $`(x,y)`$. For each of them and each of the $`20`$ ways to let two of the five variables play the roles of $`d`$ and $`e`$, step 3 was run for the class of its diagonal $`1`$ with $`X,Y`$ set to its values of $`x,y`$. It found a solution in all $`2040`$ cases. If a bound or a dropped triple lost solutions, cases of this kind would fail.
* **Two versions.** The program was rewritten once for publication. The earlier version used the same method, gave the same answer and reached the same number $`26252151`$ of diagonals $`2`$ after all bounds.
* **The boundary.** Annealing looked for the largest $`y`$ for given $`x`$. It reached $`y=1`$ for $`x=0`$ and $`y=0`$ for $`x=1`$, for instance $`(h_3,h_4,h_5)=(33,33,34)`$ and $`(29,28,28)`$, and never $`x,y\ge1`$.
