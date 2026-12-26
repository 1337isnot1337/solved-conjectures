# Short intervals in sumsets with a linear second moment

OpenAI Codex and Cinna Davis · 26 December 2026

For a set $`A`$ of positive integers, let $`f_{r,A}(m)`$ count the ordered tuples $`(a_1,\ldots,a_r)\in A^r`$ with sum $`m`$. Repetitions are allowed. Write $`rA`$ for the integers with at least one representation. All logarithms below are natural. For large $`x`$ put

```math
L_x=\log\log x,\qquad W(x)=L_x(\log L_x)^r.
```

**Theorem.** Fix an integer $`r\ge 3`$ and a real number $`0\lt\varepsilon\lt 1`$. There is one set $`A`$ of positive integers for which

```math
\sum_{1\le m\le X} f_{r,A}(m)^2\ll_{r,\varepsilon} X
\qquad (X\ge 1).
```

For every sufficiently large integer $`n`$ and **every** integer $`T\ge\lfloor W(n)\rfloor`$ we have

```math
\#\bigl(([n,n+T)\cap\mathbb Z)\setminus rA\bigr)\lt\varepsilon T.
```

Also, for every such $`n`$,

```math
rA\cap [n,n+4(r+2)\sqrt{L_n}]\ne\varnothing.
```

In particular $`|A\cap[1,X]|\asymp_{r,\varepsilon} X^{1/r}`$ for large $`X`$. The same set works at the threshold $`\lfloor L_n^{1+\eta}\rfloor`$ for every fixed $`\eta\gt 0`$, since $`(\log L)^r=o(L^\eta)`$. The starting point can then depend on $`\eta`$.

Erdős problem 1192 asks for a linear second moment together with representation of every sufficiently large integer. That question remains open here. Both the set and the moment constant can depend on $`\varepsilon`$. The theorem gives a fixed error fraction and allows gaps of growing length.

* <https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11>
* <https://www.erdosproblems.com/1192>

The construction starts from Andrew MacKenzie’s cyclic bases. We give the needed part of his proof in Section 2. Each cyclic residue has a block of $`Q^r`$ possible vectors of low digits. We put a short list on one coordinate axis at a time. A property of the lists in one dimension bounds the missing fraction in every block by $`\varepsilon/16`$, even when the translations of the resulting boxes depend on all the labels. A separate construction uses one random digit per cyclic basis element to control the gaps.

## 1. Three counting facts

For a finite set $`F`$ in an abelian group let $`R_F(x)`$ count ordered $`r`$-tuples from $`F`$ summing to $`x`$ in that group. Its energy $`E_r(F)=\sum_x R_F(x)^2`$ counts pairs of tuples with equal sums. For each fixed $`v`$ the number with sums differing by $`v`$ is

```math
\sum_x R_F(x)R_F(x+v)\le E_r(F)
```

by Cauchy–Schwarz.

For finite sets in a finite abelian group or in the integers we will use

```math
E_r\left(\bigcup_{i=1}^s F_i\right)^{1/(2r)}
\le \sum_{i=1}^s E_r(F_i)^{1/(2r)}.
\tag{1}
```

Indeed, the Fourier polynomial $`\sum_{a\in F}\chi(a)`$ has $`L^{2r}`$ norm $`E_r(F)^{1/(2r)}`$ by expanding the power and using character orthogonality. Use probability measure on the dual, with characters $`\chi(a)=e^{2\pi i a\theta}`$ and $`0\le\theta\lt 1`$ for the integers. Assign each point of the union to its first set. Apply the triangle inequality to these disjoint pieces and use monotonicity of energy under inclusion. Translating any one set leaves its energy unchanged.

Finally, suppose $`q\ge 2`$, and encode $`b`$ digits in $`\mathbb Z/q\mathbb Z`$ and a top residue in $`\mathbb Z/M\mathbb Z`$ by

```math
\Phi(g,y)=q^b g+\sum_{i=0}^{b-1}q^i y_i
```

using least nonnegative representatives. We allow $`M=1`$ to omit the top residue. For any set $`S`$ in this product group,

```math
E_r^{\mathbb Z}(\Phi(S))\le (2r+1)^b E_r(S).
\tag{2}
```

In an equality of encoded sums write $`D_i`$ for the difference of the ordinary digit sums in position $`i`$ and $`D_*`$ for the top difference. Reducing the equality modulo $`q`$ and dividing successively by $`q`$ gives carries

```math
B_0=0,\qquad D_i+B_i=qB_{i+1},\qquad D_*=-B_b.
```

Since $`|D_i|\le r(q-1)`$, induction gives $`|B_i|\le r`$. Each carry sequence fixes the difference in the product group, with components $`-B_b\bmod M`$ and $`-B_i\bmod q`$. Apply the correlation bound to each sequence. The encoding is injective, so this counts every pair in the integer energy.

## 2. MacKenzie’s cyclic basis

For every $`M\ge 2`$ there is a set $`B\subseteq G=\mathbb Z/M\mathbb Z`$ satisfying

```math
rB=G,\qquad |B|\ll_r M^{1/r},\qquad
E_r(B)\ll_r M\log\log(10M).
\tag{3}
```

This is part of Theorem 2 of Andrew MacKenzie, “Additive bases of order $`r`$ whose representation function has second moment $`O(x\log\log x)`$”. Here is his tiling argument restricted to the energy we use.

<https://github.com/xyzzyy/erdos-1192/blob/71524cc78f0fbcf4d560f626e16df6a470c95c25/paper/main.tex#L140-L154>

**One step.** In $`(\mathbb Z/q\mathbb Z)^r`$ take sets $`F_0,\ldots,F_{r-1}`$ of size $`q`$ such that every vector is uniquely a sum of one member of each set in the indicated order. Start at $`q_0=2r+2`$ with the coordinate axes. Call the sets colors. For a prime $`r\lt p\le 2q`$, give the colors disjoint pools of $`\lfloor p/r\rfloor`$ labels in $`\mathbb F_p`$. In each color assign its labels as evenly as possible among its $`q`$ points, called parents. Each label has $`O_r(q/p)`$ parents since $`p\le 2q`$.

For a parent $`a`$ in a specified color, let $`s_a`$ be its label, put $`v(s)=(1,s,\ldots,s^{r-1})`$, and choose an independent uniform $`b_a\in\mathbb F_p^r`$. A parent common to two colors gets separate choices. Replace it in its color by the $`p`$ points

```math
\overline a+q\,\overline{b_a+xv(s_a)}
\pmod {qp},\qquad x\in\mathbb F_p,
```

where bars mean coordinatewise least representatives. The new sets have size $`qp`$ since reduction modulo $`q`$ recovers the parent and the line has $`p`$ points. Given a target, reduction modulo $`q`$ determines the unique parents. Subtract their ordinary sum and divide by $`q`$ to get a target modulo $`p`$. The $`r`$ columns $`v(s_a)`$ have distinct labels and form an invertible Vandermonde matrix. Thus every choice of the offsets gives a unique representation. This step also works when $`p`$ divides $`q`$.

**Energy in a color.** Write $`F'`$ for the lift of $`F`$. In a collision of two ordered sums the parents must have equal sums modulo $`q`$. If their two multisets differ, some offset has a nonzero signed multiplicity of absolute value at most $`r\lt p`$. After fixing the parents, all $`2r`$ scalar indices and the other offsets, equality has probability $`p^{-r}`$. The expected contribution is at most $`p^r E_r(F)`$.

If the parent multisets agree and use $`d`$ labels, there are at most $`O_r(q^d(q/p)^{r-d})`$ possible pairs of parent tuples. Choose one left position per used label and its parent, fill the remaining positions from these labels, and permute the left parents on the right. All offsets cancel. The signed matrix on the $`2r`$ scalar slots has rank $`d`$ by the first $`d`$ Vandermonde rows. Hence this contribution for each $`d`$ is at most

```math
O_r\bigl(q^d(q/p)^{r-d}p^{2r-d}\bigr)=O_r((qp)^r).
```

It follows that we can arrange $`E_r(F')/(qp)^r\le E_r(F)/q^r+O_r(1)`$. Choose offsets separately in each color, since the tiling holds for every choice.

**Choice of sizes.** Put $`U=M^{1/r}`$. For large $`M`$, while $`q\lt\sqrt U`$ take a prime $`q\lt p\le 2q`$ by Bertrand’s postulate and replace $`q`$ by $`qp`$. The size more than squares at each step, so after $`O_r(1+\log\log M)`$ steps we have $`\sqrt U\le q\le 2U`$. If $`q\lt U`$ and $`U/q\gt r`$, take a last prime between $`U/q`$ and $`2U/q`$ by applying Bertrand’s postulate to $`\lfloor U/q\rfloor`$. For $`1\lt U/q\le r`$ use a prime in $`(r,2r]`$. In both cases $`p\le 2q`$. Now $`U\le q\ll_r U`$, and each color has energy $`O_r(M\log\log(10M))`$.

**Passage to the cyclic group.** Encode the $`r`$ digits of each color in base $`q`$ with no top residue, obtaining a set $`C_i`$ of integers in $`[0,q^r)`$. By (2) this costs a bounded factor in energy. Reduction modulo $`M`$ costs another bounded factor. Indeed, the ordinary sums lie in $`[0,rq^r)`$, so each residue combines $`O_r(1)`$ possible sums. Cauchy–Schwarz bounds the square of each combined count, and removing duplicate points can only decrease the count.

In $`G`$ take the union over $`0\le i\lt r`$ and $`0\le j\lt r`$ of the reductions of $`C_i-jq^{i+1}`$. For each representative in $`[0,M)`$ take its $`r`$ base-$`q`$ digits and apply the tiling. In position $`i`$ the ordinary digit sum exceeds the target digit by $`j_i q`$ with $`0\le j_i\lt r`$. Subtract $`j_iq^{i+1}`$ from the summand of color $`i`$. The corrected sum equals the representative. This proves coverage. The union has at most $`r^2q`$ points and (1) gives (3). For the finitely many smaller moduli take the entire group and enlarge the constants.

## 3. Lists whose translated products cover most points

Set $`\delta=\varepsilon/(16\cdot 2^r)`$. For a sufficiently large integer $`Q`$ put

```math
R=\mathbb Z/Q\mathbb Z,\qquad V=R^r,\qquad H=Q^r,\qquad
k=\lceil 4\delta^{-1}\log Q\rceil,\qquad
J=\left\lceil\frac{8Q}{\delta k}\right\rceil.
```

Use $`r`$ disjoint sets of $`J`$ labels, one set for each coordinate, again called colors. Let $`i(u)`$ denote the color of label $`u`$. For each label choose $`k`$ independent uniform samples $`z_{u,1},\ldots,z_{u,k}`$ in $`R`$, independently across labels, and let $`Z_u`$ be their set of values.

With probability tending to one, every color and every $`E\subseteq R`$ of size at most $`(1-\delta)Q`$ have the following property. Fewer than $`J/2`$ labels of that color admit any translate of $`Z_u`$ inside $`E`$. Indeed, for one label and a fixed $`E`$ the probability is at most

```math
Q(1-\delta)^k\le \exp(-3\delta k/4).
```

This uses sampling with replacement. A failure requires at least $`\lceil J/2\rceil`$ such labels. By independence and a union bound over colors, subsets of labels and subsets of $`R`$, its probability is at most

```math
r\,2^{Q+J}\exp(-3\delta kJ/8)
\le r\exp((2\log 2-3)Q)=o(1),
```

where $`J\le Q`$ for large $`Q`$ and $`\delta kJ\ge 8Q`$.

Fix lists with this property. Take any $`m`$ different colors, $`1\le m\le r`$. Suppose $`U\subseteq R^m`$ contains a translate of

```math
Z_{u_1}\times\cdots\times Z_{u_m}
```

for every choice of one label from each of these colors. Each translation may depend on the entire tuple of labels. We claim that the missing fraction of $`U`$ is at most $`e_m=(2^m-1)\delta`$.

For $`m=1`$, a set $`U`$ of size at most $`(1-\delta)Q`$ could contain translates for fewer than half the labels, contradicting the hypothesis. In higher dimension let $`E_y=\{x\in R\mid (x,y)\in U\}`$ for $`y\in R^{m-1}`$. For a first-color label $`u`$ let $`U_u`$ consist of those $`y`$ for which $`E_y`$ contains a translate of $`Z_u`$. Fixing $`u`$ and any choice of the other labels, project the corresponding translated box onto its last $`m-1`$ coordinates. Its whole projection lies in $`U_u`$, so induction bounds the number of points outside each $`U_u`$ by $`e_{m-1}Q^{m-1}`$.

Every $`y`$ with $`|E_y|\le (1-\delta)Q`$ lies outside at least $`J/2`$ of the sets $`U_u`$. Counting pairs $`(u,y)`$ with $`y\notin U_u`$ gives at most $`2e_{m-1}Q^{m-1}`$ such slices. Each other slice misses at most a fraction $`\delta`$. This proves the claim since $`\delta+2e_{m-1}=e_m`$. In particular $`e_r\lt\varepsilon/16`$.

## 4. A sumset in the product group

Take $`B\subseteq G`$ as in (3), put $`b=|B|`$ and $`L=\log\log(10M)`$, and use the parameters of Section 3. Assume $`Lk^r\le C H`$ for a fixed constant $`C`$. The number of labels is $`P=rJ`$, so $`Pk\ll_{r,\varepsilon} Q`$. Also $`k^r\le Q`$ for sufficiently large $`Q`$.

Choose independent uniform translations $`t_u\in G`$ for the labels and $`w_{a,u}\in V`$ for the pairs $`(a,u)`$ with $`a\in B`$. Take these variables independent of the lists. Let $`S\subseteq G\times V`$ consist of the points

```math
(a+t_u,\ w_{a,u}+z_{u,j}\mathbf e_{i(u)})
\qquad (a\in B,\ u\text{ a label},\ 1\le j\le k),
```

where $`\mathbf e_i`$ is the coordinate vector. We will choose the variables so that

```math
E_r(S)\ll_{r,\varepsilon,C} MH,\qquad
\#\{y\in V\mid (g,y)\notin rS\}\lt \varepsilon H/16
\quad\text{for every } g\in G.
\tag{4}
```

For coverage fix $`g`$ and one label $`u_i`$ per color. By (3) choose $`a_i\in B`$ with $`\sum_i a_i=g-\sum_i t_{u_i}`$. Keep this choice fixed while varying the list indices independently. In the fiber over $`g`$ this gives the entire product of the $`Z_{u_i}`$ translated by $`\sum_i w_{a_i,u_i}`$. Hence the single event of Section 3 implies the coverage in (4) for all $`g`$ and all translations.

For the energy count collisions of two ordered tuples of indices $`(a,u,j)`$ before removing any duplicate points. This dominates the energy of the set. For any kind of index, call the two sides balanced if their multisets of those indices agree. Take signed multiplicities over the integers. For $`1\le |d|\le r`$, the kernels of multiplication by $`d`$ in $`G`$ and $`V`$ have sizes $`\gcd(d,M)\le r`$ and $`\gcd(d,Q)^r\le r^r`$. These bounds include composite moduli.

**Unbalanced labels.** A nonzero coefficient of $`t_u`$ gives probability at most $`r/M`$ for equality in $`G`$. At least one pair $`(a,u)`$ also has nonzero coefficient, since their coefficients sum over $`a`$ to the label coefficient. Its independent $`w_{a,u}`$ gives probability at most $`r^r/H`$ for equality in $`V`$, even with the lists fixed. This contribution to expected energy is at most

```math
\frac{r^{r+1}(bPk)^{2r}}{MH}\ll_{r,\varepsilon} MH.
```

**Balanced labels and unbalanced pairs.** The $`t_u`$ cancel. There are at most $`r!P^r E_r(B)`$ choices of the labels and coarse entries passing the first equality. Choose the left labels, permute them on the right and use an equal-sum pair from $`B`$. Some $`w_{a,u}`$ still gives the factor $`r^r/H`$. Allowing all scalar indices costs at most

```math
\frac{r!r^r P^r E_r(B) k^{2r}}{H}
\ll_{r,\varepsilon} MLk^r
\ll_C M H.
```

**Balanced pairs.** There are at most $`r!(bP)^r`$ pairs of ordered lists of $`(a,u)`$. The offsets cancel. For each such pattern there are at most $`r!k^r`$ choices of scalar indices with balanced $`(u,j)`$, since the right list of these indices permutes the left list. For every other choice some $`z_{u,j}`$ has nonzero signed multiplicity. Conditioning on all other scalar variables, equality on its own coordinate axis has probability at most $`r/Q`$. This counts repeated scalar values at different indices and tuples using just one color. The contribution is

```math
\ll_r (bP)^r(k^r+k^{2r}/Q)\ll_{r,\varepsilon} MH.
```

These estimates give an unconditional expectation bound. Markov’s inequality gives probability at least $`1/2`$ of energy at most twice the bound. For large $`Q`$ the probability of the list property exceeds $`1/2`$, so some sample has both properties in (4). At each scale we can choose any such finite sample.

## 5. Consecutive intervals

The middle collision estimate in Section 4 costs $`O_{r,\varepsilon}(MLk^r)`$. We choose the block length $`H`$ comparable to $`Lk^r`$, with a small enough prefactor in terms of $`W(N)`$ to control the ends of the interval. For each sufficiently large dyadic integer $`N=2^j`$ set

```math
c=(\varepsilon/256)^{1/r},\qquad
Q=\lfloor c L_N^{1/r}\log L_N\rfloor,\qquad H=Q^r,\qquad
M=\left\lfloor\frac{N}{4rH}\right\rfloor,\qquad
D=\left\lfloor\frac{N}{2r}\right\rfloor.
```

For all large $`N`$,

```math
(c/2)^r W(N)\le H\le c^r W(N),\qquad
\frac{N}{5r}\le MH\le\frac{N}{4r}.
\tag{5}
```

Indeed, the floor in $`Q`$ loses at most half its argument eventually, and the loss in $`MH`$ is at most $`H=o(N)`$. Thus $`\log\log(10M)\sim L_N`$ and $`k\ll_{r,\varepsilon}\log L_N`$. In particular $`Lk^r\ll_{r,\varepsilon} H`$, as needed in Section 4.

Choose $`S`$ as in (4). Use (2) with $`q=Q`$ and $`b=r`$ to give the integer set $`\Phi(S)`$ energy $`O_{r,\varepsilon}(N)`$. For $`N\le m\lt 2N`$ write uniquely

```math
m-rD=aMH+\Phi(g,y).
```

By (5) we have $`2r\le a\le 10r`$, since $`N/2\le m-rD\lt 2N`$. If $`(g,y)\in rS`$, take any witnessing tuple. Its ordinary top sum is $`g+\ell M`$ and its ordinary sums in the lower positions are $`y_i+c_i Q`$, with $`0\le\ell,c_i\lt r`$. These equalities compare digits before carrying. The sum of the encoded witnesses is therefore

```math
\Phi(g,y)+\ell MH+\sum_{i=0}^{r-1} c_i Q^{i+1}.
```

Add $`D`$ to every encoded summand and add to one of them the further shift

```math
(a-\ell)MH-\sum_{i=0}^{r-1} c_i Q^{i+1}.
\tag{6}
```

This gives exactly $`m`$. The shift is nonnegative for large $`N`$ because $`a-\ell\ge r+1`$, $`M\to\infty`$, and the subtracted sum is at most $`2(r-1)H`$. Let $`A_N`$ be the union of $`D+\Phi(S)`$ and all its translates by (6) over the indicated integer ranges. There are only $`O_r(1)`$ translates. Every element is at least $`D`$, and (1) gives $`E_r(A_N)\ll_{r,\varepsilon} N`$.

In $`[N,2N)`$ consider any complete block of $`H`$ consecutive integers starting at an integer congruent to $`rD`$ modulo $`H`$. The quotient $`\lfloor(m-rD)/H\rfloor`$ is constant on this block. Thus $`g`$ stays fixed and $`y`$ runs through all of $`V`$. By (4) and (6) the block has fewer than $`\varepsilon H/16`$ omissions from $`rA_N`$.

Let $`A^{(1)}=\bigcup_N A_N`$. For $`n`$ large and $`T\ge\lfloor W(n)\rfloor`$, split $`[n,n+T)`$ at dyadic boundaries. In each piece the incomplete end blocks cost at most $`2H`$ sites. All complete blocks together contribute at most $`\varepsilon T/16`$ omissions.

* If $`T\le n`$, there are at most two pieces and their scales satisfy $`n/2\lt N\le 2n`$. Eventually $`W(N)\le 2W(n)`$ throughout that range and $`T\ge W(n)/2`$. Hence the total cost of the ends is at most $`4\max H\le 16c^r T=\varepsilon T/16`$.
* If $`T\gt n`$, each scale is at most $`2T`$. Since $`W`$ is eventually increasing, the cost of the ends is $`O_{r,\varepsilon}((1+\log T)W(2T))=o(T)`$. This is at most $`\varepsilon T/16`$ for all $`T\gt n`$ once $`n`$ is large enough.

In both cases the number of omissions is strictly less than $`\varepsilon T`$.

## 6. A hit near every start

For a separate set at each large dyadic scale use

```math
h=\lceil\sqrt{L_N}\rceil,\qquad M=\left\lfloor\frac{N}{4rh}\right\rfloor,
\qquad D=\left\lfloor\frac{N}{2r}\right\rfloor.
```

Now $`N/(5r)\le Mh\le N/(4r)`$. Take $`B`$ from (3) for this $`M`$, using least representatives. Choose one independent uniform integer $`z_b\in[0,h)`$ for each $`b\in B`$, and form

```math
F=\{hb+z_b\mid b\in B\}.
```

In a collision of two ordinary sums from $`F`$, the difference $`v`$ of the two sums of the $`b`$ entries satisfies $`h|v|\le r(h-1)`$, so $`|v|\lt r`$. For each such $`v`$ the number of pairs of coarse tuples is at most $`E_r(B)`$ by reducing the difference modulo $`M`$ and using Section 1. Equal multisets of coarse entries give at most $`r!|B|^r`$ pairs in total. For any other pair condition on all digits except one with nonzero signed multiplicity. The collision equation over the integers determines at most one value for that digit. Consequently

```math
\mathbb E E_r(F)
\le r!|B|^r+\frac{2r-1}{h}E_r(B)
\ll_r M+M L_N/h\ll_r Mh.
```

Fix digits attaining this bound. For $`N\le m\lt 2N`$ write

```math
m-rD=h(aM+g)+s,\qquad
0\le g\lt M,\quad 0\le s\lt h,\quad 2r\le a\le 10r.
```

Use (3) to choose $`b_1,\ldots,b_r`$ whose ordinary sum is $`g+\ell M`$ for some $`0\le\ell\lt r`$. Shift each corresponding member of $`F`$ by $`D`$, and one of them further by $`(a-\ell)Mh`$. Their sum is

```math
m-s+\sum_{i=1}^r z_{b_i}\in [m-(h-1),m+r(h-1)].
```

Let $`A'_N`$ consist of $`D+F`$ and its translates by all these further shifts. All elements are at least $`D`$ and $`E_r(A'_N)\ll_r N`$ by (1). The represented integer can lie outside the stage interval.

Put $`A^{(2)}=\bigcup_N A'_N`$. Given a large $`n`$, take $`u=\lceil\sqrt{L_{2n}}\rceil`$ and apply the approximation at $`m=n+2u`$ in the dyadic interval containing $`m`$. Since $`N\le m\le 2n`$, we have $`h\le u`$. The hit lies in $`[n,n+(r+2)u]`$. Eventually $`u\le 4\sqrt{L_n}`$, which gives the claimed bound uniformly in $`\varepsilon`$.

## 7. One set and its full second moment

Take $`A=A^{(1)}\cup A^{(2)}`$. Both conclusions about represented targets persist under this union. For $`X\ge 1`$ each tuple summing to at most $`X`$ uses only members of $`A\cap[1,X]`$ by positivity. Only stages with $`N\le 2r(X+1)`$ can contribute such members, since their elements are at least $`\lfloor N/(2r)\rfloor`$. Thus (1) gives

```math
\begin{aligned}
\left(\sum_{1\le m\le X} f_{r,A}(m)^2\right)^{1/(2r)}
&\le E_r(A\cap[1,X])^{1/(2r)}
\\ &\ll_{r,\varepsilon}
\sum_{\substack{N\le 2r(X+1)\\ N\ \mathrm{dyadic}}} N^{1/(2r)}
\ll_{r,\varepsilon} X^{1/(2r)}.
\end{aligned}
```

This includes tuples using terms from both constructions and from different scales.

Finally write $`a(X)=|A\cap[1,X]|`$. With $`n=T=\lfloor X/2\rfloor`$ the interval estimate gives $`a(X)^r\ge (1-\varepsilon)n`$ for large $`X`$. In the other direction all tuples from $`A\cap[1,X]`$ sum to at most $`rX`$, so Cauchy–Schwarz gives

```math
a(X)^{2r}\le rX\sum_{1\le m\le rX} f_{r,A}(m)^2
\ll_{r,\varepsilon} X^2.
```

This proves the theorem.
