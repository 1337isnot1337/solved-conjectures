# A fixed tree at each edge count

This proves the lower bound in [the interval theorem](interval.md). Use $`q\ge15`$ and the notation there. Write
```math
 T=\max\{t_1,\min(t_2,t_3-d/2)\},\qquad u=t_1=\lambda/q\le2/15 .
```
Our tree has order $`n^{1-T}`$ edges. There are two choices of initial block Z.

* If $`d/2\ge t_3-t_2`$, set $`s=t_3-T`$. Use three positions in Z with rates $`(0,s,0)`$.
* Otherwise $`T=t_2`$. Set $`s=0`$ and use two positions of rates $`(0,0)`$.

In either case $`s\le d/2`$, so $`\lambda\le 2(1-s)`$. Also $`s\le t_3-t_1\le4/(q(q-2))`$. Set $`b=1/3-s`$. Follow Z by a block B of five positions, then a block X filling all but the last three positions Y. In B the first rate is b and the others zero. In X the first rate is $`1/3-T`$ and the others zero. In Y the rates are $`(b,s,0)`$. These rates are nonnegative and sum to $`1-T`$.

We show that for any nondecreasing supermodular W on the r positions V with empty weight zero, total $`\lambda`$ and increments at most one, there is an ordering with the following property. Denote the ordered positions by $`y_j`$, rates by $`a_j`$ and prefixes by $`S_i`$. Then
```math
 W(y_j\mid S_i)\le 1-\sum_{\ell=i+1}^j a_\ell
 \quad(0\le i\lt j\le r).
 \tag{1}
```
Here $`W(y\mid S)=W(S+y)-W(S)`$. This suffices by [the conditional sampling proof](embedding.md) with [the normalization used below the dense range](sparse.md). In detail, the corrected pointwise profile divided by $`\log n`$ has total $`\lambda+O_r(1/\log n)`$, with every increment at most $`1+O_r(1/\log n)`$. Scale to total $`\lambda`$ and mix in the modular profile $`\lambda |S|/r`$ with coefficient a sufficiently large constant times $`1/\log n`$. Its increments are bounded away from one, and $`1\le\lambda\le2`$, so this gives W as required at cost $`O_r(1/\log n)`$ per value. Inequality (1) gives the needed point probability bounds up to constant factors. Trimming prefixes, sampling and pruning thus embed the same tree in every host, with branching numbers comparable to $`n^{a_j}`$.

## Sufficient conditions for an order

We will arrange the following bounds. Write P for the final pair and z for the first position.

1. If Z is a triple then $`W(x\mid z)\le1-s`$ on its two other positions. Every x outside Z has $`W(x\mid Z)\le2/3`$.
2. Every x in X has $`W(x\mid Z)\le T+1/3`$ and $`W(x\mid Z\cup B)\le T+2/3`$.
3. If Z is a pair, every y in Y has $`W(y\mid Z)\le T`$. If Z is a triple, each y in P has $`W(y\mid z)\le T`$ and $`W(y\mid Z)\le T+s`$, and the first position w of Y has $`W(w\mid z)\le T+s`$ and $`W(w\mid Z)\le T+2s`$.
4. Every y in Y has $`W(y\mid Z\cup B)\le T+1/3`$ and $`W(y\mid V\setminus Y)\le2/3`$. Every y in P has $`W(y\mid V\setminus P)\le1-s`$.

To check sufficiency it is enough to use the longest prefix at each cumulative rate, since conditioning increases increments. Intervals of zero rates use only the increment cap one. For endpoints in Z or B use condition 1. For endpoints in X the smallest caps in (1) for prefixes before B and within B are respectively $`T+1/3`$ and $`T+2/3`$. For endpoints in Y use condition 3 through the end of Z and condition 4 thereafter.

## Choosing Z

Write $`h=|Z|`$. Call a position outside Z low if $`W(y\mid Z)\le T`$. Any three low positions satisfy condition 3 in any order. We first arrange conditions 1 and 3, with the option to change Y later.

If every set of size $`h+1`$ has weight at most $`2/3`$, condition 1 is automatic. Apply the [closure lemma](interval-ends.md) to obtain condition 3. Otherwise let Q be an $`(h+1)`$-set of weight above $`2/3`$. Take $`h-1`$ positions in Q as a prefix. Try to complete it to Z with every outside increment at most $`2/3`$.

* If this succeeds, $`|Q\cup Z|\le h+2`$. For any threshold t, strictly more than
```math
 q+1-(h+2)-(\lambda-2/3)/t
```
  positions outside that union have increment at most t over Z. Indeed the sum of the singleton increments outside the union over that union is at most its remaining weight. For a pair Z take $`t=t_2`$, giving more than $`q-3-2(q-1)/3\ge2`$. For a triple take $`t=T\ge u`$ to obtain more than $`q-4-2q/3\ge1`$, and $`t=t_3`$ to obtain more than $`q-4-2(q-2)/3\ge2`$. Use two low positions for P and one more with increment at most $`t_3=T+s`$ for w.
* If completion fails, the [one-position fact](interval-select.md) on the remaining positions gives a set H, including the prefix, of size at most $`h+3`$ and weight above $`4/3`$. Choose Z afresh using the [two-position fact](interval-select.md) with $`c=2/3`$, after one arbitrary position if $`h=3`$. The same count outside $`H\cup Z`$ gives more than
```math
 q+1-(2h+3)-(\lambda-4/3)/T\ge 2q/3-8\ge2
```
  low positions.

In both cases a triple Z can be reordered to meet the first part of condition 1 by the one-position fact within Z with $`c=1-s`$, since $`\lambda\le2(1-s)`$. The witnesses just obtained meet condition 3 for any such first position.

## Choosing B and the final positions

Let E be the set of low positions, $`M=|E|`$, $`N=r-h`$. On the N positions outside Z use the residual weight
```math
 R(A)=W(Z\cup A)-W(Z)-T|A\setminus E|.
```
It is supermodular and nondecreasing by the definition of E. Its total L satisfies
```math
 L\le\lambda-(N-M)T\le (M+2)u,\qquad L\le2 .
```
Call x mandatory if $`W(x\mid Z)>T+1/3`$. Each costs more than $`1/3`$ in R so there are at most five, all outside E. Put them all in B. This gives the first bound of condition 2.

### At most three low positions

Keep the witnesses Y for condition 3, replacing any nonlow members with unused low positions until Y contains E. These replacements together with the original order maintain condition 3. No member is mandatory since $`2s\lt1/3`$. As
```math
 \lambda-W(V\setminus Y)\le\lambda-(N-3)T\le5u\le2/3 ,
```
both terminal bounds of condition 4 hold. Also $`L\le5u\le2/3`$, so the second bound of condition 2 holds for every B disjoint from Y.

If there is a mandatory position, fill B arbitrarily outside Y. A failure of $`W(y\mid Z\cup B)\le T+1/3`$ would cost more than $`1/3`$ in R in addition to the mandatory cost, impossible. If none is mandatory try two disjoint five-sets outside Z and Y, possible since $`N\ge13`$. Failures for different y again cost more than $`2/3`$ in R. For failures for the same y, the two sets enlarged by y intersect only in y. By supermodularity they would cost in total more than
```math
 \begin{cases}
 2(T+1/3)-T & y\in E,
 \\ 2/3-2s & y\notin E ,
 \end{cases}
```
in R, subtracting at most $`R(y)`$ for the intersection. In the latter case $`M\le2`$, so $`L\le4u\le8/15\lt2/3-2s`$. Thus one trial works.

### Four or more low positions

We complete B so all positions x outside Z and B have $`W(x\mid Z\cup B)\le T+2/3`$. This gives the remaining bound in condition 2. If at least four positions are mandatory, fill B with as many nonlow positions as possible. The bound follows since $`W(Z\cup B)>4/3`$. Otherwise fill the first $`5-m`$ places of B with all mandatory positions and as many other nonlow ones as possible. To choose the last m, use the [selection facts](interval-select.md) with $`c=2/3`$ for R after fixing these $`5-m`$ places.

* For $`L\le4/3`$, take $`m=1`$. The one-position fact gives a last position after which all remaining R increments are at most $`2/3`$.
* For $`L>4/3`$, take $`m=2`$ and use the two-position fact. Here $`M\ge9`$ since $`L\le(M+2)u`$.

In either case the W increments are at most $`T+2/3`$. Let C consist of the positions in $`E\setminus B`$ with $`W(y\mid Z\cup B)\le T+1/3`$. Write j for the number in $`E\setminus B`$ failing this test. Each costs more than $`T+1/3`$ in R over B, hence
```math
 j\lt\frac{(M+2)u}{1/3+u}\le\frac{2(M+2)}7,\qquad j\le5 .
```

There is one choice to specify for $`M=4`$. There are then at least nine nonlow positions. If the one-position fact is used, prefer a nonlow last position. If none qualifies, take a nonlow x outside the first four and a witness y to its failure. Thus with F denoting these four,
```math
 R(y\mid F+x)>2/3 .
```
Taking y last works since an increment above $`2/3`$ over $`F+y`$ would either be at x or at a third position. For the latter, adjoining that position to $`F+x+y`$ would cost more than $`4/3`$ in total. For x itself one must rule out a two-cycle. To do so, choose a second nonlow starting position outside F and the cycle. It must also have an outgoing arc. The arc argument of the one-position fact rules out the two-cycle. Hence y works and is low. Moreover $`j=0`$, since adding a different low position failing the test over $`F+y`$ to $`F+x+y`$ would cost more than $`2/3+T+1/3`$ in total, whereas $`L\le6u\le4/5`$.

It follows that $`|C|\ge3`$. In detail, if filling the initial part of B exhausts the nonlow positions then $`|C|=N-5-j\ge3`$. Otherwise at most one low position is used in B for $`M\le8`$ and at most two in general. For $`M=4`$ we have $`j\le1`$ and the extra choice above. For $`5\le M\le8`$ use $`M-1-j\ge3`$ and for $`M\ge9`$ use $`M-2-j\ge3`$ by the displayed estimate.

Finally we select Y inside C. When $`|C|\ge5`$, use the two-position fact on five candidates, fixing their complement, to leave three with the required increments at most $`2/3`$ over the rest. When $`|C|\le4`$, put
```math
 A=\lambda-W(V\setminus C)\le L-j(T+1/3).
```
Indeed the j failures are already included in the complement and C consists entirely of low positions. If B contains all nonlow positions then $`j=N-5-|C|\ge4`$, so $`A\le2/3`$. Otherwise $`M\le |C|+j+2`$, so
```math
 A\le (|C|+4)u-j/3 .
```
For four candidates this is at most $`4/3`$, so use the one-position fact on those four to leave three. For three candidates and $`j\ge1`$ this is at most $`3/5`$. If there are three and $`j=0`$, then $`M=4`$ and one low position was used in B. In this case $`L\le4/5`$ alone does not suffice. But y was chosen with $`R(y\mid F+x)>2/3`$, where x and y both lie outside C, so $`A\le L-2/3`$. Thus for three candidates take them all.

In all cases condition 3 holds in any order on Y. Apply the one-position fact within Y after fixing its complement with $`c=1-s`$ to choose w and leave the final pair P. This works since $`\lambda\le2(1-s)`$. We have condition 4. Place all unused positions in X, concluding (1) and the lower bound.
