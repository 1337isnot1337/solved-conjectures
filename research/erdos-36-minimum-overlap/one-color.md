# How many cells of each color must stay fixed in Erdős #36?

**Partial theorem. Independent mathematical review pending.** Start with any weak first move, meaning an inward distance direction whose slope is nonpositive at every maximizing shift. It may leave cells fixed and it may have zero slope at every maximum. We put two bounds on how many cells it can leave fixed while still guaranteeing success of the [successive tests](successive-moves.md#the-successive-tests).

* At arbitrary distance ranks it suffices to leave at most $`2n/23`$ cells of **either one** of the colors fixed. There are $`n`$ of each color. There is no count restriction on the other color.
* When the even distance directions span all balanced changes, put $`p=m/n`$ for peak count $`m`$. For $`3/8\le p\le1/2`$ it suffices to leave at most $`(3p-1)n/(2p)`$ of either color fixed, or at most $`(2-1/(2p))n`$ cells fixed **in total**. Thus even the simpler thresholds $`n/6`$ of one color or $`2n/3`$ in total suffice. The preceding total bound was $`m`$. Only one specific even direction needs to be available for the sharper test.

These assertions about the tests do not require the one-cell exchange to have nonpositive slopes. We state separate conditions below for ordinary exchanges at integer shifts and on the full real line. Both examples have complete endpoint coverage. On the second word the one-cell exchange increases three of the maxima to first order.

## Setup

On $`L=2n`$ unit cells let $`a,b`$ be the red and blue indicators of mass $`n`$, extended by zero. Put
```math
 [v,w]_k=\sum_i v_iw_{i+k},\quad C(k)=[a,b]_k,\quad
 m=\max_k C(k),\quad K=\{k:C(k)=m\},\quad \sigma=b-a.
```
Adding $`v`$ to red changes the overlap by $`B_v(k)-A_v(k)`$, where
```math
 B_v(k)=[v,b]_k-[a,v]_k,\qquad A_v(k)=[v,v]_k .
```
We use $`p\ge3/8`$ throughout. Indeed the step profile has normalized real peak $`p`$ by linear interpolation, and [White, Theorem 1 and (2.1)](https://arxiv.org/pdf/2201.05704) gives a lower bound of $`0.379005`$ for the infimum. A strict improvement over the real line by a balanced profile in the unit box rules out finite attainment at this word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000)

For signed $`s`$ let $`F_s(i)=a_{i+s}-a_i`$ when both cells are on the board and zero otherwise. For $`1\le s\lt L`$ define
```math
 V_s=F_s+F_{-s},\qquad D_s=F_s-F_{-s},\qquad
 S=\mathop{\mathrm{span}}\{V_s\},\quad O=\mathop{\mathrm{span}}\{D_s\}.
```
Ordinary exchanges use nonnegative weights on the original word and obey the final box constraint. Real distances use the same formula on the step function. We call $`S,O`$ the even and odd spaces. Each $`V_s`$ is balanced, and $`\sigma=n^{-1}\sum_s V_s`$.

Take $`d\in S`$ with $`\sigma_i d_i\ge0`$ and $`B_d\le0`$ on $`K`$. Call the cells with $`d_i\ne0`$ moving and the others fixed. Let $`f,g`$ be the counts of fixed blue and red cells respectively. Put
```math
 Z=\{k\in K:B_d(k)=0\},\qquad
 T=\{k\in Z:\text{no two moving cells of the same color have distance }|k|\}.
```
The first round can delete everything outside $`T`$. A subsequent inward direction in $`S`$ need only have nonpositive slopes on the remaining shifts. One may add the previous direction to keep its moving cells. Maximizing the moving set and the number of strict inequalities at each step can only help.

Write $`N_k=[a,a]_k+[b,b]_k`$. For $`k\in K`$ we have
```math
 B_\sigma(k)=N_k-2m,\qquad [a,a]_k,\ [b,b]_k\le n-m.
 \tag{1}
```
The first inequality on the counts uses red sources of the $`m`$ maximizing pairs and the second uses blue destinations. If $`p>1/2`$, the uniform direction $`\sigma`$ alone gives strict descent on the full line. We may assume $`p\le1/2`$.

## One color at arbitrary ranks

**Claim.** If $`f\le2n/23`$, then $`N_k\le2m`$ throughout $`T`$. The same holds with $`g`$ in place of $`f`$. Thus a second round with $`\sigma`$ finishes the tests. At equality in (1) with zero slope, a same-color pair exists and every cell now moves.

Fix $`k\in T`$ with $`N_k>2m`$ and write $`j=|k|`$. Read the residue classes modulo $`j`$ along the signed step $`k`$. These chains have lengths $`h,h+1`$ where $`h=\lfloor2n/j\rfloor`$, allowing either length to be absent. The number of adjacent pairs in the chains is $`2n-j\ge N_k+m>3m>n`$, so $`h\ge2`$.

For one chain let $`r,b'`$ count red and blue cells, $`u,v`$ count adjacent red-to-blue and blue-to-red pairs, and $`w`$ count adjacent same-color pairs. Write $`z`$ for the sum of $`\lfloor q/2\rfloor`$ over its maximal blue runs of lengths $`q`$. Disjoint adjacent pairs in each run force at least $`z`$ fixed blue cells. The totals of $`r,b',u,v,w`$ are $`n,n,m,C(-k),N_k`$.

For $`h=2,3`$ use the first line below and for $`h=4`$ the second.
```math
\begin{aligned}
11z&\ge b'+4w-3r && (2\le r+b'\le4),
\\ 23z&\ge 6b'-4r+4w-6u-2v && (4\le r+b'\le5).
\end{aligned}
\tag{2}
```
Here is a finite proof of (2). For each integer length in the indicated range enumerate every binary string of that length. Count $`r`$ by its ones, take $`b'`$ as the remaining length, count substrings `10` and `01` for $`u,v`$, and subtract both counts from length minus one for $`w`$. Split at each one for the zero runs. In increasing length order the minima of left minus right are $`2,0,0`$ for the first line and $`0,0,0`$ for the second, over 28 and 48 strings respectively. [Exact enumeration](check_one_color.py)

The first line gives $`11f\ge4N_k-2n>8m-2n\ge n`$. The second gives $`23f\ge2n+4N_k-6m-2C(-k)>2n`$. Both contradict the assumed bound. The strict comparison with $`2m`$ matters. Four copies of `0110`, one of `00000` and five of `01110` give chain totals $`(23,23,9,9,18)`$ and total $`z=2`$. This is equality for the local count only. We make no claim about all other shifts of an assembled board.

For $`h\ge5`$ we have $`j\le2n/5`$. Write $`Y=[b,b]_k`$. At most $`j`$ blue runs start at chain heads and the other runs start at red-to-blue transitions, so $`Y\ge n-j-m`$. Also $`Y>3m-n`$ by (1). Adding three copies of the first bound and one of the second gives
```math
 8f\ge 4Y>2n-3j\ge4n/5 .
```
Here each fixed blue cell covers at most two adjacent blue pairs. Again $`f>2n/23`$. Swapping the colors and reversing the step proves the second assertion.

## A stronger transfer between the colors

Take one unit of mass uniformly from the moving red cells and send it uniformly to the moving blue cells, with this modification on each side separately. Whenever at least half the cells of that color are fixed, use **all** cells of that color instead. Denote the balanced inward direction by $`x`$. Assume $`x\in S`$, automatic at even rank $`L-1`$. Set
```math
 \phi(t)=
 \begin{cases}
 (t-p)/(1-t),&0\le t\lt1/2,
 \\ 1-2p,&1/2\le t\le1 .
 \end{cases}
```
**Claim.** For every $`k\in T`$,
```math
 B_x(k)\le \phi(f/n)+\phi(g/n).
 \tag{3}
```
Thus a strictly negative right side finishes the tests. Zero also suffices when at least one side uses all its cells.

To prove (3), let $`M`$ be the indicator of moving blue cells and $`P=b-M`$. Their unnormalized blue contribution is
```math
 B_M(k)=[M,P]_k+[a,P]_k-m\le f-m .
```
Indeed $`[M,M]_k=0`$. The two positive terms use **disjoint destinations** among fixed blue cells because the step has a unique predecessor and its source cannot be both red and moving blue. Division by $`n-f`$ gives the first branch. Using all blue cells instead gives $`B_b(k)/n\le 1-2p`$ by (1). The bounds agree at $`f=n/2`$. The red side follows by interchanging colors and reversing $`k`$, with a minus sign on the transferred vector. This proves (3).

If the sum in (3) vanishes and one side uses all its cells, take $`d+x`$ on $`T`$. Any remaining shift would have no same-color pair in that entire color. Then $`N_k\le n-m\lt2m`$, so $`\sigma`$ finishes.

**Count consequences.** Put $`q=(3p-1)/(2p)`$. We have $`1/6\le q\le1/2`$ and $`\phi(q)=-(1-2p)`$. The claim applies if
```math
 \min(f,g)\le nq\qquad\text{or}\qquad f+g\le n(q+1/2).
 \tag{4}
```
For the first assertion use monotonicity and the cap. Equality in the sum requires one side at the cap. For the second, suppose both fractions exceed $`q`$. Both are then below $`1/2`$. Increase their sum to $`q+1/2`$ by increasing one of them, keeping both in the open interval. Strict convexity of $`(t-p)/(1-t)`$ on $`[q,1/2]`$ bounds their sum of values strictly below the sum at the two ends, which is zero. This proves (4).

## Ordinary exchanges and the intervals

We now give the implementation conditions. These apply to movement on the whole board. The tests above allow signed coefficients, but the exchanges in the conclusion have nonnegative weights and can be made arbitrarily small in profile height up to complementation.

**Integer shifts.** In addition to $`d\in S`$, assume $`\sigma d\in O`$, with multiplication coordinatewise. This suffices in the arbitrary-rank count and when (3) has strictly negative right side. For the zero case of (3) with one side using all cells, require also $`\sigma x\in O`$. All these odd-space conditions are automatic at rank $`L-1`$ because $`O\subseteq\sigma^\perp`$.

Indeed, by the [integer alternative (7)](successive-moves.md#an-exact-alternative-at-arbitrary-distance-ranks), failure would give a probability on $`K`$ whose averages, denoted with bars, satisfy
```math
 \overline{B_s}\ge0,\qquad
 \overline{B_s}=0\ \Longrightarrow\
 \overline{A_s+A_o}\le0
```
for $`(s,o)\in S\times O`$ with $`s\pm o`$ inward. A common rescaling handles the unit cap. The pair $`(d,\sigma d)`$ confines this probability to $`T`$. The slope confines it to $`Z`$ first, and the quadratic is twice the sum of the products on moving same-color pairs, all positive. In the strict case of (3), testing $`(x,0)`$ is already a contradiction. In its zero case use $`(x,\sigma x)`$. The support then has $`N_k\lt2m`$ by the all-cells argument, contradicting (1) averaged with $`s=\sigma`$.

For the arbitrary-rank count we must also handle $`N_k=2m`$ **without** assuming $`\mathbf1\in O`$. Since $`N_k\le2m`$ on the support, $`\overline{B_\sigma}=0`$. Every $`\overline{B_{V_j}}`$ vanishes because their sum is zero and each is nonnegative. Choose the smallest positive $`j`$ for which some support shift $`k`$ has $`k+j`$ or $`k-j`$ outside $`K`$. It exists and $`j\le |k|`$ for every support shift since zero is inactive. Apply the [forward inequalities (1) and (2)](forward-exchanges.md#a-simultaneous-correction-on-every-word) there.
```math
 A_{V_j}(k)+A_{D_j}(k)
 \ge 4\big(B_{V_j}(k)+2m-C(k-j)-C(k+j)\big).
```
The average right side is strictly positive, violating the quadratic test for $`(V_j,D_j)`$. The two vectors $`V_j\pm D_j`$ are twice inward differences. Thus the integer improvement holds in all stated cases.

**Full real peak.** In each case it suffices in addition to find $`u\in O`$ supported on the moving cells of $`d`$, with $`\sigma u\in S`$ and
```math
 H_k\cdot u\lt0\qquad (k,k+1\in Z),\qquad
 H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
 \tag{5}
```
In particular isolated zeros need no extra test. This is precisely the [linear sufficient condition for the intervals](jump-distances.md#full-real-peak). Scale $`u`$ down so that $`d\pm\sigma u`$ are inward. The equally weighted pairs $`(d\pm\sigma u,u\pm\sigma d)`$ then have nonnegative aligned quadratics by color separation and means $`d,u`$. This supplies the [interval hypothesis (8)](successive-moves.md#a-sufficient-interval-condition-for-the-same-alternative) for the same integer alternative.

## Two examples with ordinary weights

The words below occur already in [Reflected end strips](reflected-end-strips.md) and [Reflected polynomial](reflected-polynomial.md), respectively. We give different moves to exhibit the two tests. In both examples $`n=13`$, $`m=6`$ and every cell is an endpoint of a maximizing pair. The lines after each word give $`d`$ in cell order. Use $`u=\sigma d`$.

```text
10010000111111101100000110
-10 2 1 0 2 1 1 1 0 0 0 0 -3 0 0 0 0 0 1 1 2 1 8 0 -9 1
```

Both ranks are 24 and $`(f,g)=(1,10)`$. The direction $`x`$ from the stronger test is outside $`S`$. The first test applies since $`23f\lt2n`$. We have $`Z=T=\{-8\}`$ and $`B_\sigma(-8)=-6`$.

```text
11000000110111110110101000
0 -4 1 0 0 1 0 1 0 0 1 0 -1 0 -1 0 1 0 -2 1 0 0 0 1 0 1
```

Both ranks are 25 and $`(f,g)=(5,9)`$. Here $`nq=65/12`$. The unit exchange has positive slopes at $`2,3,5`$. We have $`Z=\{-10,-8,-7,-6,1\}`$ and $`T=\{-10,1\}`$. The uniform slopes on $`T`$ are $`-8,2`$. Instead take $`104x=13M-8a`$ with $`M`$ the moving blue indicator. Its slopes on $`T`$ are $`-63,-18`$.

For a direct implementation add the following on the left and right halves of each cell, respectively, then take the complement.
```math
 t(d-u)+t^3y,\qquad t(d+u)+t^3y .
```
Use $`(t,y)=(2^{-14},\sigma)`$ and $`(2^{-10},104x)`$ respectively. In both cases every tied midpoint has strictly negative first variation. The [checker](check_one_color.py) expands the two coefficients on the half grid, subtracts the signed weights from the uniform complementary weights $`1/26`$ and checks nonnegativity, the exact result, mass and box. It checks every half-grid shift, sufficient by interpolation. The peak decreases from six by $`52772800036852/2^{85}`$ and $`38507904048/2^{61}`$ respectively.

## Scope and checks

Run `python3 -I -O -B check_one_color.py` from this directory. Besides the examples and (2), the script checks the count implication (4) for 422,444 choices of parameters through $`n=80`$. The convexity proof covers all sizes.

The [earlier bound](successive-moves.md#the-successive-tests) used the total number of fixed cells, counting at most two same-color pairs per fixed cell. The [jump argument](jump-distances.md) uses a different hypothesis on the one-cell exchange. Here the new ingredients are the chain bounds for one color and the shared destinations in (3). The bounded comparison for [issue #1278](https://github.com/1337isnot1337/solved-conjectures/issues/1278) covered both branches and open reviews, the primary sources above, [Fang on fixed means](https://hexagonmath.org/pdf/2612.00872v1), [Ercan on local variation and jump repair](https://hexagonmath.org/pdf/2612.07534v1#page=11) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). No matching count result was found. A weak first direction meeting the bounds and the span and interval conditions has not been established for every word. The general ordinary exchange question, finite attainment and the exact constant remain open.
