# A coefficient bound for compatibility integers dividing six

This is a conditional partial result for [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). We use two inputs from [Mıhcı's manuscript, Sections 3–5](https://github.com/firatmihci/quantum-positivity-skew-symmetrizable/blob/3247dc3c6a3d7c11e96824ac4cf9e92187aebdbc/main.tex). These are the transport of cluster monomials to theta functions and the two-alphabet Schur positivity theorem attributed there to [Tang, Theorem 2.1](https://hexagonmath.org/pdf/2610.00587v1) and [Theorem 6.5](https://hexagonmath.org/pdf/2611.00279v3). We have not independently verified those inputs. The argument below changes the local sorting rule of Sections 6 and 7 by keeping certain factors together.

## Statement

Take an integral compatible pair at the **expansion seed** $`T`$, with $`\widetilde B^T\Lambda=(D\mid0)`$, principal matrix $`B`$, and each entry $`d_i`$ of the diagonal $`D`$ a divisor of six. Take any normalized cluster monomial in any seed. Let $`h_T`$ denote its label at $`T`$, obtained by the tropical mutation maps in Section 4 of Mıhcı's manuscript. Consider its coefficient at
```math
 M_T(h_T+\widetilde B u),\qquad u\in\mathbb N^n.
```
The map $`\widetilde B`$ is injective by compatibility. With principal coefficients at $`T`$, $`u`$ is the increase of the frozen exponent from that of the leading term. Set $`r_j(u)=\sum_{i:d_i=j}u_i`$.

**Proposition.** Under the two inputs above the coefficient lies in $`\mathbb N[v^{\pm1}]`$ unless $`(r_1,r_2,r_3,r_6)`$ is at least one of the following four vectors, entry by entry.
```math
 (0,1,1,0),\qquad (9,1,0,2),\qquad
 (8,0,1,3),\qquad (17,0,0,5).
```
In particular when only 1 and 6 occur, positivity holds if $`r_1\le16`$ or $`r_6\le4`$. This includes all total degrees at most 21, in any rank and for arbitrarily long mutation paths. The same statement holds when all the integers are multiplied by the same positive integer $`c`$, using $`v^c`$ for the strings below and multiplying all widths by $`c`$.

The exceptional vectors mark the limits of the proof. We have no example of a negative cluster coefficient.

## Factors and the input on two alphabets

Use $`Z_\alpha=M_T(\widetilde B\alpha)`$, $`\Omega(\alpha,\beta)=\alpha^TDB\beta`$ and $`[m]_z=(z^m-z^{-m})/(z-z^{-1})`$. A charge is a nonzero vector $`\alpha\in\mathbb N^n`$. We allow width $`d`$ at $`\alpha`$ if $`d\mid d_i\alpha_i`$ for every $`i`$. In particular $`d`$ divides every $`\Omega(\alpha,\beta)`$ with integral $`\beta`$.

A polynomial $`P\in\mathbb N[v^{\pm1}]`$ is an alphabet, listing each power of $`v`$ with its multiplicity. For $`\epsilon=0,1`$ put
```math
 A_{d,\epsilon}(P;\alpha)=
 \exp\left(\sum_{\ell\ge1}
 \frac{(-1)^{(\ell-1)\epsilon} P(v^\ell) Z_{\ell\alpha}}
 {\ell(v^{d\ell}-v^{-d\ell})}\right).
```
We can add alphabets by multiplying factors at the same charge, width and type. Directly from the exponent, if $`d\mid L`$ then
```math
 A_{d,\epsilon}(P;\alpha)
 = A_{L,\epsilon}\big(P[L/d]_{v^d};\alpha\big).                 \tag{1}
```
Intermediate widths in this identity need not be allowed.

Take adjacent factors of allowed widths $`d,e`$, charges $`\alpha,\beta`$, alphabets $`P,Q`$ and positive pairing $`K=\Omega(\alpha,\beta)`$. Then $`L=\mathop{\mathrm{lcm}}(d,e)`$ divides $`K`$. Expand both widths to $`L`$ by (1). The two-alphabet theorem with parameter $`v^L`$ and integer pairing $`K/L`$ interchanges the two factors, inserting between them the factors at $`a\alpha+b\beta`$, $`a,b\ge1`$, ordered by increasing $`a/b`$. At such a charge it gives width $`L`$, a single type, and alphabet
```math
 W=\sum_{j,\lambda\vdash a,\mu\vdash b} n_{j\lambda\mu}\,
 v^{Lj}\,s_\lambda\big(P[L/d]_{v^d}\big)
          s_\mu\big(Q[L/e]_{v^e}\big),\qquad n_{j\lambda\mu}\in\mathbb N. \tag{2}
```
Here $`s_\lambda`$ is a Schur function, evaluated on the listed letters. The sums for each $`a,b`$ are finite. The type is $`(K/L)ab+a\epsilon+b\epsilon'`$ modulo two. We retain it through all regroupings. A width dividing both $`ad`$ and $`be`$ is allowed at the output charge.

## Two elementary facts about alphabets

In this proof divisibility of alphabets requires a quotient in $`\mathbb N[v^{\pm1}]`$.

1. For a prime $`p`$, if an alphabet is divisible by $`[p]_{v^t}`$ with $`t\ge1`$, then every Schur function of degree prime to $`p`$ on that alphabet is divisible by the same string. Indeed, separate the alphabet into shifted strings. Apply the Littlewood–Richardson rule for a sum of alphabets. In every summand one of the degrees is prime to $`p`$. For a single string one has the more general [string lemma of Tang](https://arxiv.org/abs/2609.37452), also proved in Section 6 of Mıhcı's manuscript. If $`g=\gcd(m,a)`$ and $`\lambda\vdash a`$, then $`s_\lambda([m]_z)`$ is divisible by $`[m/g]_{z^g}`$. A monomial shift of the input produces just its $`a`$-th power on the output.

2. Put
```math
 R=\frac{[6]_v}{[2]_v[3]_v}=v^2-1+v^{-2}.
```
If $`P`$ and $`RP`$ have nonnegative coefficients, $`P`$ is a sum of shifted copies of $`[2]_v`$ and $`[3]_v`$. To see this, work in each parity separately. Let $`p_i`$ be the coefficient at $`v^{2i+\delta}`$, with $`\delta`$ fixed. At column $`i`$ take $`p_i`$ dots. Connect columns $`i,i+1`$ by a matching of size $`\min(p_i,p_{i+1})`$. The inequality $`p_i\le p_{i-1}+p_{i+1}`$ lets us choose the left and right ends at each column to cover all its dots. Pair the chosen ends arbitrarily across each gap. The components are strings of at least two consecutive dots, one dot per column. Each splits into strings of lengths two and three.

For the rest of the proof let $`p`$ be 2 or 3 and $`q=6/p`$. Suppose the width-six alphabet $`W`$ is divisible separately by $`[q]_{v^p}`$ and $`[q]_v`$. Write $`P=W/[q]_{v^p}`$. Then $`RP=W/[q]_v`$ is also positive. By (1) and fact 2, the factor is a product of width-$`p`$ factors with shifted alphabets $`[p]_v`$ or $`[q]_v`$. Each $`[p]_v`$ gives a single letter at width one by (1). Keep each $`[q]_v`$ together at width $`p`$. We will use this operation only when the width $`p`$ is allowed.

## What can occur in the box

Fix an index $`u`$ satisfying the sufficient condition. Discard charges outside $`0\le\alpha\le u`$ entry by entry. This gives a quotient, since adding a nonnegative vector cannot return a discarded charge to the box. Write $`r_i=r_i(\alpha)`$ for the charge of the factor under discussion. Keep the following factors, requiring in every case that the width is allowed. A shift of any listed alphabet by a power of $`v`$ is understood.

| Width | Alphabet | Required ancestry, expressed by the charge |
| --- | --- | --- |
| 1 | One letter | $`r_1\ge1`$ |
| 6 | One letter | $`r_6\ge1`$ |
| $`p`$ | The whole string $`[q]_v`$ | $`r_1\ge p`$ and $`r_6\ge1`$ |
| 2 | One letter | $`r_2\ge1`$ or both $`r_1\ge8`$ and $`r_6\ge3`$ |
| 3 | One letter | $`r_3\ge1`$ or both $`r_1\ge9`$ and $`r_6\ge2`$ |

Call the third row a group. The input at label $`i`$ is a single letter at width $`d_i`$ and charge $`e_i`$, so the list contains the initial factors. We verify closure under (2) inside the box. When naming two widths we use $`a,b`$ for their respective multiplicities, regardless of their order in the original product. All ancestry inequalities persist under addition of charges, with the appropriate multiplicities.

* **Equal widths 1 or 6.** Split the output into letters at the common width.
* **Widths 1 and 6.** The first alphabet at width six is a shifted $`[6]_v`$. For $`\gcd(a,6)=1`$ the single-string lemma returns width one. For $`6\mid a`$ keep width six. Otherwise put $`p=\gcd(a,6)`$. The initial string is divisible by both $`[q]_v`$ and $`[q]_{v^p}`$, since $`[6]_v=[q]_v[p]_{v^q}=[p]_v[q]_{v^p}`$. Both survive by fact 1 as $`q`$ does not divide $`a`$. Use the regrouping following fact 2. The output has $`r_1\ge a\ge p`$ and $`r_6\ge1`$.
* **Widths $`p`$ and 6.** If $`q\mid a`$ keep width six. Otherwise $`[q]_{v^p}`$ survives from the first alphabet in (2). Return to width $`p`$ by (1). A single letter as first input allows splitting the result into single letters. For a group, $`[q]_v`$ also survives in $`W`$, so use the regrouping following fact 2 instead.
* **Widths $`p`$ and $`p`$.** If either input is a single letter keep single letters. If both are groups and some multiplicity is prime to $`q`$, the corresponding string $`[q]_v`$ survives. Keep groups. If both multiplicities are divisible by $`q`$, split to width six by (1), which is now allowed. The groups supply $`r_6\ge1`$.
* **Widths 1 and $`p`$.** If $`p`$ does not divide $`a`$, the string $`[p]_v`$ survives and gives width one. Otherwise the width $`p`$ is allowed. If the second input is a single letter, retain single letters. If it is a group and $`q`$ does not divide $`b`$, keep groups by fact 1. In the remaining case $`p\mid a`$ and $`q\mid b`$ with a group as second input. Single letters of width $`p`$ are permitted because
```math
 r_1\ge a+bp\ge p+6,\qquad r_6\ge b\ge q.
```
* **Widths 2 and 3.** The two inputs cannot both be single letters for any retained output. Indeed, adding their two ancestry bounds in the four possible ways gives exactly the four excluded vectors or larger ones. At least one input is therefore a group. If $`3\mid a`$ and $`2\mid b`$, width six is allowed and the group supplies $`r_6\ge1`$. If $`3\nmid a`$ and $`2\mid b`$, use the surviving $`[3]_{v^2}`$ to return to width two. For a single letter at width two we can retain single letters. For a group there, $`[3]_v`$ survives as well, so use the regrouping following fact 2. The case $`3\mid a`$ and $`2\nmid b`$ is symmetric. Finally suppose $`3\nmid a`$ and $`2\nmid b`$. If the first input is a group, extract $`[3]_v`$ from the first Schur factor in (2) and $`[2]_{v^3}`$ from the second. Their product is $`[6]_v`$. If the second input is a group, take $`[3]_{v^2}`$ from the first and $`[2]_v`$ from the second. Again the product is $`[6]_v`$. These factorizations work summand by summand and give single letters of width one. A group supplies $`r_1\ge1`$.

## From the local rule to a coefficient

For clarity, apply the induction of Section 7 of Mıhcı's manuscript in the box. A group is one item in the sorting list. Work up to height $`H`$ (sum of charge coordinates). Follow the ray of a primitive charge $`w`$ from the incoming side to a generic point $`x`$ of its wall, along $`x+s\widetilde B w`$ with $`s`$ decreasing from a large value to zero. The incoming data are the initial factors or the identity. At each transverse joint consistency equates the product in incoming angular order with the outgoing product in reverse order.

For the ray being followed one already has a listed factorization through height $`H`$ before the joint. For the other incoming rays take factorizations through height $`H-1`$ by induction. The errors at height $`H`$ are central at this precision, each supported on its own ray. Sort the factor lists using (2) and the closure just proved. Charge pairs whose sums are discarded commute in the quotient. The counts of inverted pairs, listed by increasing sum of heights, decrease lexicographically because each new factor has height at least the sum for the exchanged pair. The sorting terminates. Uniqueness of the ordered product follows by comparing successive heights, since different rays have disjoint supports. Thus the central errors on other rays do not change the outgoing product on the ray being followed. This proves the required factorization there, starting the induction with the empty product at height zero.

Finally use height at least $`\sum_i u_i`$. In the broken-line expansion all changes add nonnegative charges. Only the retained factors can contribute to $`u`$. Along one wall all factors have parallel charges, so the normal pairing with the exponent keeps its sign. Every factor is allowed and therefore acts in the favorable crossing direction by nonnegative Laurent polynomials, by the binomial formulas of Section 3. At this last step we may separate the letters in a group. The theta-function identification gives the asserted cluster coefficient.
