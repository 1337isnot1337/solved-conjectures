# Longer unequal ends and a limit on the transfer method in Erdős #36

**Partial theorem, independent mathematical review pending.** Orient opposite end colors red first and blue last, with the longer solid run on the left. Reversing the word and swapping colors together preserves signed counts. Positive lags count red followed by blue. Write $`q\ge h`$ for the two end lengths, and $`r`$ for the length of the red run immediately before the final blue run.

**If the shorter end has length one, the longer has length three and no three consecutive positive lags maximize, ordinary distance exchanges strictly lower the full real peak.** There is no restriction on the negative ties. The same conclusion holds with positive triples if each interior positive maximum satisfies [the strict color test (15)](reverse-end-transfer.md#the-two-early-exchanges), restated below.

More generally under that test the new range of end lengths includes
```math
 2h\lt q\lt 3h,\qquad r\ge q-2h .
 \tag{1}
```
The [previous ordinary construction](reverse-end-transfer.md) covered this range when $`r\ge h`$ and covered $`(q,h)=(3,1)`$ when $`r\ge2`$. The [one-sided padding result](four-consecutive-shifts.md#one-sided-bound-with-an-unrestricted-opposite-side) already excluded finite attainment without a positive triple. Here we construct actual nonnegative weights on the original partition, allowing fractional distances, and give a more general transfer criterion at unrestricted ratios.

A family of end patterns shows why seeking such transfers near the ends alone cannot prove the general statement. The obstruction holds even for signed weights at arbitrary real distances in the indicated range. A 30-cell instance with every cell in a maximizing pair admits an improvement at distance two.

## A criterion for transferring between the ends

Use the [short continuation notation and identities](short-continuation.md#statement-on-a-fixed-grid). On a chosen grid there are $`L=2n`$ cells, indexed from zero through $`e=L-1`$, with red and blue indicators $`a,b`$ of equal mass, separately zero off the board. Let
```math
 [x,y]_k=\sum_i x_i y_{i+k},\quad C(k)=[a,b]_k,\quad
 m=\max C,\quad F(j)=C(-j)\quad(j\ge0).
```
A contact is an integer lag attaining $`m`$. An ordinary column $`V_s`$ adds $`a_t-a_i`$ at $`i`$ for each on-board neighbor $`t=i\pm s`$. We seek a combination with nonnegative coefficients giving heights in the unit box and lowering the maximum over all real lags. This rules out attainment by the starting word under the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Give every distance through $`h`$ a positive weight $`w_s\lt1/n`$ with $`2\sum w_s\lt1`$. Write
```math
 a^0=a+\sum_{s=1}^h w_sV_s,\qquad
 K=(1-2\sum w_s)\delta_0+\sum_{s=1}^h w_s(\delta_s+\delta_{-s}).
```
Require strict slack below $`m`$ for the overlap of $`a^0`$ at lags $`k\ge-h`$. Elsewhere the [short convolution formula](short-continuation.md#proof) gives at most $`m`$, with equality at $`-j`$ only if $`F=m`$ on $`[j-2h,j+2h]`$.

Let $`J`$ be the **union of whole runs** of negative contact magnitudes of width at least $`4h`$, counting width as last minus first. If empty, we are done. Otherwise set
```math
 p=\min_{j\in J}\min(j,L-j).
```
In fact $`p\ge q+h`$. Prefix cancellation gives
```math
 C(j)-C(-j)=\sum_{i=0}^{j-1}(a_i+b_{e-i}-1).
```
This is positive for $`0\lt j\lt q+h`$, since the first $`h`$ terms equal one, the next through depth $`q-1`$ are nonnegative and each later term is at least minus one. The difference is unchanged at $`L-j`$ by antisymmetry of the summands.

**Transfer test.** Suppose a signed combination $`T`$ of ordinary columns adds amounts $`\tau_i^l\ge0`$ at left depths $`i\lt p`$ and subtracts amounts $`\tau_i^r\ge0`$ at right depths $`i\lt p`$, with no other changes. A cell moved against its original box constraint must have an opposite color within distance $`h`$. For each row below use the indicated depth convention. Write $`E`$ for the set of depths with strictly positive amount in that row.
```math
 \begin{array}{c|ccc}
 & f(v)&c_i&\ell
 \\ \hline
 l & a_v & b_i & q
 \\ r & b_{e-v} & a_{e-i} & h
 \end{array}
 \qquad M(j)=\sum_{\mathrm{rows}}\sum_{i\in E}\tau_i f(j+i).
```

For each row require the integer coverage
```math
 [\ell-h,\ell+h]\ \subseteq\
 \bigcup_{i\in E}[i-\ell,i+\ell].
 \tag{2}
```
In particular one depth in $`[h,2\ell-h]`$ suffices. On the right two depths bracketing $`h`$ and separated by at most $`2h+1`$ suffice.

There is an alternative on the right. Suppose $`h+\delta\in E`$ with $`0\le\delta\le h`$. Either of the following suffices in place of (2) there.

* Every weight of index strictly above $`h-\delta`$ is equal to the minimum weight.
* The original coloring on this grid consists of constant blocks of $`Q`$ cells, $`2\delta\le h+Q`$, and the weights satisfy
```math
 w_u\ge w_v\quad(1\le u\lt v\le h,\ u+v>h).
 \tag{3}
```

Then a nonnegative combination of ordinary exchanges strictly lowers the peak.

### Proof of the transfer test

Take $`a'=a^0+\eta T`$ for sufficiently small $`\eta>0`$. The room condition makes this feasible, since each of the indicated cells has moved strictly inward. At any equality left by the short exchanges, $`j\in J`$ and $`j\pm2h`$ also belong to $`J`$. Hence exterior translates of the transfer by $`j`$ are off the board and interior translates are on the board with their neighborhoods of radius $`h`$. The linear contribution to the change in overlap at $`-j`$ is $`-\eta(K*M)(j)`$. Indeed an increase on the left sees the red height at its translate to the right with a minus sign. A decrease on the right sees the blue height to its left, also giving a loss.

Even if two transfer sites meet at this lag, they cannot create a surviving quadratic increase. Such a pair must have one site in each end strip since $`j\ge p`$. Its left site has strictly positive blue height in $`a^0`$ and its right site has strictly positive red height, by feasibility of the transfer for small $`\eta`$. Thus the linear loss is already strict. Without such a pair the quadratic term is zero. Consequently on all remaining ties
```math
 R(j)\ge2h,\qquad M=0\text{ on }[j-h,j+h],
```
where $`R(j)`$ is the radius of the original run about $`j`$.

Test $`V_s`$ on the changed profile, in order starting at $`s=h+1`$. Before each test the ties under consideration satisfy
```math
 R(j)\ge s+h-1,\qquad M=0\text{ on }[j-s+1,j+s-1].
 \tag{4}
```
By [the slope identity (8)](short-continuation.md#slopes-at-the-changed-profile), with $`\Delta_sF(j)=F(j-s)+F(j+s)-2F(j)`$, the slope at $`-j`$ is
```math
 \begin{aligned}
 &2(K*\Delta_s F)(j)-\eta\big(M(j-s)+M(j+s)\big)
 \\ &\quad +\sum_{\mathrm{rows}}\sum_{i=0}^{s-1}
 c_i\big((K*f)(j+i)-(K*f)(j-s+i)\big).
 \end{aligned}
 \tag{5}
```
For the larger support allowed here, (4) puts $`j\pm(s+h-1)`$ in $`J`$. Thus the inner translates of every transfer site by $`j`$ have room through distance $`s`$. The cross terms with $`V_s`$ there give the two neighbor values of $`M`$ in (5) since $`M(j)=0`$. The count and boundary terms are independent of the transfer. The original bounds $`q\lt j-R(j)`$ and $`j+R(j)\le e-q-h`$ hold by the prefix calculation and the first blue to last red separation.

The count term is nonpositive. Equality extends the radius by one step in (4) because $`K`$ has positive weights at both extremes. In a row satisfying (2), $`c_i=1`$ requires $`s>i\ge\ell`$. By (4) we have $`f(j+v)=0`$ for all offsets within $`s-1`$ of any depth in $`E`$. At $`s=\ell+1`$ this covers all positive samples by (2). Each step enlarges the covered interval by one at both ends, so it covers $`[\ell-h,s+h-1]`$ throughout. The negative samples have favorable sign.

For the alternative on the right, the zeros around $`h+\delta`$ cover the upper end of this same interval. For each $`i\ge h`$ the only possible positive samples left have offsets
```math
 i-h\le v\le H,\qquad H=h+\delta-s.
```
The weight of $`f(j+v)`$ in its difference in (5) is exactly
```math
 w_{i-v}-w_{s-i+v}.
 \tag{6}
```
Indeed $`s-\delta\le i-v\le h`$ and $`1\le s-i+v\le\delta`$. The first alternative therefore suffices term by term.

Under (3) a positive coefficient in (6) requires $`2v>2i-s`$. Pair it with $`v'=2i-s-v`$, which exchanges the two weights. We have
```math
 i-h\le v'\lt v\le H,\qquad H-v'\le2\delta-s\le Q-1 .
```
If $`f(j+v)=1`$, its constant block must end by $`j+H`$, since $`f(j+H+1)=0`$ by (4). Its start is then at most $`j+H-Q+1\le j+v'`$. Thus the negative coefficient sees a one as well. The pairing is injective for each $`i`$. This proves that the whole row is nonpositive.

Equality in (5) consequently forces $`M(j\pm s)=0`$ and extends (4). A finite radius cannot survive forever. If the last distance needed was $`h+t`$, append $`\sum_{i=1}^t u^{t+i}V_{h+i}`$ for sufficiently small $`u>0`$. The first strict slope precedes all new products at every remaining tie. Original colors have positive mass left and the appended columns point inward. Other knots retain slack. The total signed coefficients $`x_s`$ remain strictly below $`1/n`$ by choosing the additions small. The ordinary coefficients $`1/n-x_s`$ produce the complementary profile since $`\sum_s V_s=n(b-a)`$. Complementation reverses the lags, and interpolation between knots controls the full real peak.

## A window of ordinary exchanges

Suppose $`q>2h`$ and $`r\ge q-2h`$. Read the right depths
```math
 I=\{q-h,\ldots,q-1\}.
```
The entire preceding strip from depth $`h`$ through $`q-h-1`$ is red. In [the triangular formula (4)–(5)](reverse-end-transfer.md#signed-ordinary-columns-for-the-transfer) take
```math
 z_i=\begin{cases}a_{e-(q-1-i)}&0\le i\lt h,
 \\ 1&h\le i\lt q,
 \\ 0&i=q,\end{cases}
 \qquad T=\sum_{i=0}^{q-1}(z_{i+1}-z_i)V_{e-i}.
 \tag{7}
```
On the left this adds one at each depth in $`I`$. Indeed at $`i\ge h`$ the increase is $`b_{e-(q-1-i)}`$. At $`i\lt h`$ it is $`z_i-1+b_{e-(q-1-i)}=0`$. On the right each $`v\in I`$ produces one decrease at depth $`v`$ if blue, and at depth $`q-1-v`$ if red. These sites are all blue and within $`h`$ of a red site, either depth $`q-h-1`$ or depth $`h`$. The left sites have the first blue at $`q`$ within range. The left row passes (2).

If both colors occur in $`I`$ and $`q\le3h`$, the right depths bracket $`h`$ with gap at most $`2h`$. If the first color is red the lower depth can be $`h-1`$ and every upper one is at most $`q-1`$. If blue the upper depth can be $`q-h`$ and the lower one is nonnegative. For larger ratios the same test works whenever the selected depths have gap at most $`2h+1`$.

If the window is all red the earlier [single transfer](reverse-end-transfer.md#signed-ordinary-columns-for-the-transfer) applies with the original short seed below $`h`$. If all blue, the right depths start at $`h+\delta`$ with $`\delta=q-2h`$. For $`2h\lt q\lt3h`$ a short seed using distances at most $`3h-q`$ can be completed with a common tiny positive weight at all remaining distances through $`h`$. The first alternative to (2) then applies.

### The positive lags

Return to native units. Assume that whenever $`i-1,i,i+1`$ are positive contacts,
```math
 F(i-1)+F(i+1)-2F(i)\lt0 .
 \tag{8}
```
By [the quarter-cell construction (16)](reverse-end-transfer.md#the-two-early-exchanges), on subdividing into four copies per cell we may start with $`w_2=t,\ w_3=t^3`$ for sufficiently small $`t>0`$. At every nonnegative contact the overlap falls by degree three. All inactive knots keep slack. The near negative lags through the shorter end length are already slack by prefix cancellation. In (1), $`3h-q\ge1`$ in native units, so this seed suffices in all three window cases. For the all-red case one uses the seed directly in the previous reversal theorem [with continuation](short-continuation.md#statement-on-a-fixed-grid).

For $`(q,h)=(3,1)`$, only $`r=1`$ needs a new argument. The window is blue. In quarter cells $`h=4`$, $`\delta=4`$ and $`Q=4`$. Add $`w_1=w_4=t^5`$. Then (3) holds, including the comparison of $`w_2`$ and $`w_3`$. This proves the assertions at the start.

## An obstruction for all real distances in an end strip

It is tempting to search only at distances reaching between the two strips cut off by the first return of the prefix difference to zero. For every integer $`q\ge4`$, consider the following two strings of length $`2q`$ in a board of length $`L\ge4q`$. They specify the red indicator from the left and the **blue** indicator from the right, each read inward.
```math
 A=1^q0^q,\qquad B=10\,1^{q-1}0^{q-1}.
```
The shorter end length is one. The first return is at $`2q`$, since the first term in the prefix sum is one, the sum stays positive through $`q+1`$ and then decreases by one at every step until zero.

**Claim.** No nonzero transfer of the specified signs (increase left, decrease right) can be formed solely from distances in $`[L-2q,L]`$, even with finite signed measures, if it must fit in the box after an arbitrary initial exchange using only distances at most one. The assertion concerns the transfer itself and permits both signs of the distance coefficients. It imposes no condition (2) or (3).

For the reversed column $`-V_{e-d}`$, $`0\le d\lt2q`$, a left depth $`i`$ and right depth $`j`$ with $`i+j=d`$ contribute $`A_i+B_j-1`$ to both the left increase and right decrease. Use the weights
```math
 \begin{aligned}
 y_i&=1-2\mathbf1_{i\lt3}+2\mathbf1_{i=q+2},
 \\ z_i&=1-2\mathbf1_{i\ge3}+2\mathbf1_{i\ge4}
          -2\mathbf1_{i\ge5}+2\mathbf1_{i\ge q}.
 \end{aligned}
```
They satisfy
```math
 \sum_{i+j=d}(y_i+z_j)(A_i+B_j-1)=0\qquad(0\le d\lt2q).
 \tag{9}
```
For verification, use capital letters for the generating polynomials of the respective strings, with $`Y,Z`$ for the weights. Work modulo $`x^{2q}`$ and put $`t=x^q`$. The sums in (9) are the coefficients of
```math
 YB+ZA-\frac{1}{1-x}
 \left(\sum_{i\ge q}y_ix^i+\sum_{j:B_j=0}z_jx^j\right).
```
Multiplying by $`(1-x)^2`$ and using the geometric sums gives
```math
 \begin{aligned}
 &(-1+2x^3+2tx^2(1-x))(1-x+x^2-tx)
 \\ &\quad +(1-2x^3+2x^4-2x^5+2t)(1-t)
 \\ &\quad -t-2tx^2(1-x)-x(1-x)-tx
 =2t^2(x^4-x^3-1).
 \end{aligned}
```
This vanishes modulo $`x^{2q}`$ as required.

For a real distance between successive integers, the cell integrals of its column interpolate between those integer columns by splitting each cell at the translated boundaries. At $`L`$ the column is zero. Thus (9) annihilates the cell integrals of every such transfer. The only negative weights are on left depths zero through two and right depth three and depths five through $`q-1`$ when present. All are surrounded, including the cell itself, by solid red on the left or solid blue on the right through distance one within the board. The initial exchange cannot open room there, so the box forces the corresponding amounts to vanish. Every other weight is strictly positive. The signed identity therefore forces every nonnegative amount to have zero integral, proving the claim up to null sets.

## Checks and scope

Run `python3 -I -O -B check_end_windows.py` in this directory. The [exact checker](check_end_windows.py) verifies the column formula and available room for 7,172 windows through shorter length eight, including 3,514 mixed windows with $`q\le3h`$. It checks the reflection of the exposed samples on 42 index tuples and (9) at all indicated distances for $`4\le q\le80`$.

All four words below have every cell in a maximizing pair. For the first three use quarter cells, $`t=2^{-12}`$, $`w_2=t`$, $`w_3=t^3`$ and weight $`t^5`$ at every other short distance, with $`\eta=t^5`$ in (7). The checker uses exact integer heights and all signed knots, including the final nonnegative coefficients after complementation.

* `11111000101010000000000001111111101111010100` has $`(q,h,r)=(5,2,1)`$ and a mixed window. There is a positive triple at 11 through 13 and a negative run from $`-21`$ through $`-12`$. The transfer uses $`-V_{172}+V_{168}-V_{156}`$ in quarter cells and removes all five ties left by the short move.
* `111010000000010110111001111010` has $`(q,h,r)=(3,1,1)`$. The transfer $`V_{116}-V_{108}`$ removes 16 of 17 ties. At the remaining quarter-grid lag $`-32`$, the right row at distance five has positive samples outside the guaranteed zeros. The pair argument applies. The checker adds the fifth column with weight $`(2^{16}t^{-10})^{-2}`$ before complementation.
* `111010010100000000111110111010` has the same end lengths, a positive triple at three through five and seven consecutive negative maxima. The transfer removes all nine remaining ties.
* `111100000000010111110111100010` has the obstructing ends with $`q=4`$ and negative maxima at magnitudes eight through twelve. Here $`p=8`$, exactly the two strips in the claim. Nevertheless $`a+V_2/32`$ has peak $`8188/1024`$ instead of eight. The obstruction is specific to the transfer strategy.

These are author checks. The [bounded campaign comparison](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8091306807) covers the two branch catalogues, earlier reviews, the primary formulations above, [Ercan's variations](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). We found no matching result in that comparison. The arguments do not supply a short initial move or an ordinary continuation in general. Unrestricted descent, finite attainment and the exact constant remain open.
