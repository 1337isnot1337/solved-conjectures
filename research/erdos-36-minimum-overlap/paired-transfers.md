# Paired transfers at equal red ends in Erdős #36

**Partial theorem. Independent mathematical review pending.** Consider a balanced binary word with the same color at the two ends and equal lengths of the two solid end runs. We give three color tests under which ordinary distance exchanges strictly lower the full real peak. The tests use no rank condition, no affine assumption on the opposite counts and no restriction on the coverage of cells by maximizing pairs.

The difficulty is that a correction at the first unequal reflected pair can leave a tie even when one of the neighboring counts has dropped. We show that a product one step later removes that tie. We also give a version which allows positive first variation at distance one. The tests do not settle unrestricted exchange descent, finite attainment or the exact constant.

## The first two tests on the original cells

Call the end color red. Number the $`L=2n`$ cells from zero through $`e=L-1`$. Write $`a,b`$ for the indicators of red and blue, each of mass $`n`$. Extend both by zero. Set
```math
 [x,y]_k=\sum_i x_i y_{i+k},\qquad C(k)=[a,b]_k,\qquad m=\max C.
```
A contact is a signed knot with count $`m`$. For negative contacts reverse the word and work at the positive magnitude $`j`$. In the chosen orientation put
```math
 P_i=b_i,\qquad R_i=a_{e-i},\qquad z_i=R_i-P_i,\qquad F(i)=z_i-z_{i+h},
```
where $`h`$ is the common length of the solid red end runs. Thus $`z_i`$ records a red pair, a mixed pair or a blue pair by $`1,0,-1`$ and is independent of orientation. A contact has $`j\le e-h-m+1`$ since there must be $`m`$ blue destinations at or after $`j`$.

Write $`j\in Z_v`$ if every knot from $`j-v`$ through $`j+v`$ is a contact in this orientation and $`P`$ is constant on $`[j-v,j+v-1]`$. Thus $`Z_0`$ consists of all contacts on this side. As in [reflected turns](reflected-turns.md), mark the positions in $`Z_h`$.

**Theorem.** Apply the same test on both signs. In both tests require
```math
 j\in Z_h,\quad R_{j-1}\lt R_j \quad\Longrightarrow\quad F(j-1)\lt0 .
 \tag{1}
```
For $`h=1`$ this is automatic. Choose either of the following.

* **Delayed transfer.** The one-cell exchange has nonpositive slope at every contact. At every mark $`j`$ require $`F(j-1)\le0`$ and $`F(j)\le0`$.
* **Early transfer.** Every contact has $`j\ge h`$ and $`F(j)\le0`$. Require $`F(j)\lt0`$ at every contact with positive one-cell slope.

Then a nonnegative combination of ordinary distance exchanges on quarter cells gives a balanced profile in the unit box with peak strictly below $`m`$ in original units. In particular, the word cannot attain the limiting ratio. The one-cell slope is positive precisely at an interior knot of a contact run with $`P_{j-1}\lt P_j`$.

Our convention for distance $`s`$ is to add $`a_t-a_i`$ at cell $`i`$ for each on-board neighbor $`t=i\pm s`$. Write $`V_s`$ for that column, zero outside the board. All columns use the original word. They preserve mass by pairing. For a balanced change $`x`$ in red the exact overlap change is
```math
 B_x(j)-[x,x]_j,\qquad B_x(j)=[x,b]_j-[a,x]_j.
```
Between consecutive grid knots the overlaps interpolate linearly. Hence a strict decrease at each contact for every sufficiently small positive parameter, with the other knots retaining slack, suffices by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Refinement and directions

Repeat every cell four times and reuse all symbols in fine units. In particular $`h,m,n`$ are multiplied by four and $`e=L-1`$ is recomputed. Interpolation stretches contact intervals without creating contacts elsewhere. The unit slope is $`-2g_1+P_j-P_{j-1}`$ with $`g_s=2m-C(j-s)-C(j+s)`$ by the [boundary identities](monotone-runs.md#two-boundary-formulas). A rise of $`P`$ at an interior knot must occur at a multiple of four and comes from an original interior rise.

Let $`c=h`$ for the delayed transfer and $`c=1`$ for the early one. The following assertions now hold.

* At $`i\in Z_{c-1}`$ we have $`i\ge h`$ and $`F(i)\le0`$. In the early case the inequality is strict at every interior rise of $`P`$.
* At $`i\in Z_{h-1}`$ a rise $`R_i\lt R_{i+1}`$ forces $`F(i)\lt0`$.

Indeed let $`h_0`$ be the original length. At $`i=4u+r`$ with $`0\le r\le3`$ the fine $`F(i)`$ is the original $`F(u)`$. In the early case $`u`$ is a contact whenever $`i`$ is. For a fine position in $`Z_{h-1}`$ the interval of knots has endpoints $`4(u-h_0)+r+1`$ and $`4(u+h_0)+r-1`$. For $`r\le2`$ this gives an original mark at $`u`$, using interpolation at the two ends and constancy on the intervening edges. For $`r=3`$ it gives a mark at $`u+1`$. A rise of $`R`$ from $`i`$ to $`i+1`$ requires $`r=3`$, so (1) applies.

Write $`\mathbf e_i`$ for a cell basis vector. Set
```math
 \begin{aligned}
 d&=\min\big(\{i:a_i\ne a_{e-i}\}\cup\{n\}\big),
 & D(s)&=\sum_{i=0}^{s-1}(a_i-a_{e-i}),
 \\ U_s&=V_s+V_{L-s},
 & T&=V_{L-h-1}=-\mathbf e_0+\mathbf e_h+\mathbf e_{e-h}-\mathbf e_e .
 \end{aligned}
```
The identity for $`T`$ follows by listing the pairs at that distance. Only the first blue at each end contributes. Here $`h\ge4`$, $`d\ge h+4`$ and $`d,h`$ are multiples of four. For $`d\lt n`$ put $`J=V_{L-d-1}`$. Use
```math
 \begin{aligned}
 Y_s&=U_s\quad(s\le d),\qquad
 Y_s=U_s-\frac{D(s)}{D(d+1)}J\quad(d\lt s\le n),
 \\ x(t)&=t^{6c-2}T+\sum_{s=1}^n t^{6s+1}Y_s .
 \end{aligned}
 \tag{2}
```
The denominator when used is $`\pm1`$. Reversal preserves the ratio and $`Y_{d+1}=V_{d+1}`$ when this column occurs.

Every cell in the support of $`J`$ is within an end strip of length $`d+1`$ containing both colors. It has already moved strictly inward under some $`U_s`$ with $`s\le d`$ before the signed correction. All other terms are inward or zero. Hence $`a+x(t)`$ stays in the box for sufficiently small $`t>0`$. Write $`x(t)=\sum_s w_s(t)V_s`$. Since $`\sum_s V_s=n(b-a)`$, the weights $`1/n-w_s(t)`$ are nonnegative for small $`t`$ and give the complement of the improved profile with the same peak. [Complement construction](exchange-distances.md#all-real-distances-in-the-first-order-test)

## Which coefficients can survive

At a contact call a degree survived if all changes through that degree vanish. We show the first nonzero coefficient is negative. Group the coefficients at stage $`s`$ in increasing order.

1. At $`s=c`$ use $`B_T`$ at degree $`6c-2`$. For $`s>c`$ use $`-Q(T,Y_{s-c})`$ at degree $`6s-1`$, where $`Q(x,y)=[x,y]+[y,x]`$.
2. At degree $`6s+1`$ use $`B_{Y_s}`$.
3. At degree $`6s+2`$ use $`-\sum_{p+q=s}[Y_p,Y_q]`$, summing over ordered positive pairs.

The square $`-[T,T]`$ at degree $`12c-4`$ cannot hurt a survivor. Its only possible positive contributions at nonzero magnitudes are at $`h`$ and $`e-h`$. The first will already be strict at the transfer slope, and the second exceeds the contact bound since $`m\ge4`$.

Except for one case at $`s=d+1`$ treated below, a survivor through stage $`s`$ satisfies
```math
 \begin{gathered}
 j\in Z_s,\qquad F(i)=0\quad (|i-j|\le s-c),
 \\ R\text{ is constant on }I_s=[j-s+h,j+s-1-h].
 \end{gathered}
 \tag{3}
```
Intervals with the upper endpoint below the lower are empty. Use $`Z_0`$ for the start. Assume (3) through $`s-1`$. Then $`s\le j,L-j`$, so both boundary identities apply.

### The transfer and the new symbols

At $`s=c`$ we have $`j\ge h`$ by the fine conditions. Directly from the four cells,
```math
 B_T(j)=F(j)-\mathbf 1_{\{j=h\}}.
```
The extra subtraction is from $`a_0`$ and $`b_e=0`$. At $`s>c`$ let $`p=s-c`$. Each $`i=j\pm p`$ belongs to $`Z_{c-1}`$ and thus $`i\ge h`$, $`i+h\le e`$. Then
```math
 -Q(T,Y_p)(j)=F(j-p)+F(j+p)-2F(j).
 \tag{4}
```
Indeed $`j>h`$ and the samples of $`Y_p`$ are at $`j,j+h`$ and their reflections. Their depths from either end are at least $`p`$, so they use full second differences of $`a`$, even when the correction in (2) occurs. Substitution gives (4).

The coefficient is nonpositive and survival extends the zero interval for $`F`$ in (3). When $`s>h`$ the string $`R`$ is now nonincreasing on $`I_s`$. For each adjacent pair there, its first index belongs to $`Z_{h-1}`$ by the previous window and has $`F=0`$. Also, **when both new knots are contacts**, $`P`$ is nonincreasing on $`[j-s,j+s-1]`$. In the delayed case this follows from the unit slope. In the early case an interior rise would force $`F\lt0`$ at an index between $`j-s+1`$ and $`j+s-1`$.

### The usual slope

Let $`H=P_j+R_j`$. By [the cyclic identity (2)](monotone-runs.md#two-boundary-formulas) and the previous constant string of $`P`$,
```math
 \begin{aligned}
 B_{U_s}(j)={}&-2g_s+P_{j+s-1}-P_{j-s}-D(s)H
 \\ &+\sum_{i=h}^{s-1}\big(b_i(R_{j+s-1-i}-R_j)
       +b_{e-i}(R_j-R_{j-s+i})\big).
 \end{aligned}
 \tag{5}
```
This works at one too since $`D(1)=0`$. Each summand is nonpositive, and when $`s>h`$ equality at $`i=h`$ forces constancy on $`I_s`$.

For $`s\le d`$ there is no prefix term. For $`s\ge d+2`$ it cancels because
```math
 B_J(j)=-D(d+1)H.
 \tag{6}
```
To see this, the left strip of $`J`$ has total $`-D(d+1)`$ and samples only $`P_{j+i}=P_j`$ for $`0\le i\le d`$. At right depth $`i`$ the coefficient is $`b_{e-i}-b_{d-i}`$ and the slope samples $`-R_{j+i}`$. For $`b_{d-i}=1`$ we have $`i\le d-h`$, so $`j+i\in I_{s-1}`$. For $`b_{e-i}=1`$ we have $`i\ge h`$. Use $`F(j+i-h)=0`$ and constant $`P`$ to replace $`R_{j+i}`$ by $`R_{j+i-h}`$, again in $`I_{s-1}`$. This proves (6).

Thus for $`s\ne d+1`$ the slope is strictly negative at any exit by $`g_s\ge1`$. Otherwise it is nonpositive by monotonicity, and survival gives (3).

### Products of the cyclic columns

For $`p+q=s`$ use [the ordered product identity (4) and (5)](two-long-exchanges.md#identities-for-the-cyclic-columns). With $`\Delta_p f(i)=f(i-p)+f(i+p)-2f(i)`$ the previous window gives
```math
 \begin{aligned}
 -[U_p,U_q]_j={}&-g_s+P_{j+s-1}-P_{j-s}
 \\ &+\sum_{i=h}^{q-1}\big(b_i\Delta_p R(j+q-1-i)
            -b_{e-i}\Delta_p R(j-q+i)\big).
 \end{aligned}
 \tag{7}
```
The left errors vanish since their $`P`$ samples are inside the previous window. In the remaining sum all samples lie in $`I_s`$. When the sum is nonempty the centers are in $`I_{s-1}`$. Only the upper endpoint of $`I_s`$ can be new in an addition and only the lower endpoint in a subtraction. Therefore each summand is nonpositive. At $`p=1,q=s-1`$ and $`s\ge h+2`$, the two terms for $`i=h`$ detect either failure of constancy on $`I_s`$.

If (3) already holds at $`s`$, (7) vanishes and the correction terms also vanish. Indeed a correction in column $`p`$ needs $`p\ge d+1`$. In $`[J,U_q]_j`$ every left depth $`i\le d`$ samples a second difference of the constant $`P`$ at $`j+i`$. In $`[U_q,J]_j`$ each right depth samples a second difference of $`R`$. For $`i\le d-h`$ the three indices lie in $`I_s`$. For a term with $`b_{e-i}=1`$ shift all three indices down by $`h`$ using the zero interval of $`F`$ and constant $`P`$ as in (6). They now lie in $`I_s`$ since $`i\ge h`$ and $`d+q\le s-1`$. Two corrections cannot meet since in that case $`s\ge2d+2`$ and $`s\le j,L-j`$. This proves the product step whenever the slope has given (3).

## The first mismatch and the remaining exit

It remains to cross $`s=d+1`$ when $`d\lt n`$. Use the [ordinary boundary identity (1)](monotone-runs.md#two-boundary-formulas) for $`Y_s=V_s`$. Since $`F(j+i-h)=0`$ for $`h\le i\le d`$, we can replace $`R_{j+i}`$ by $`R_{j+i-h}+P_{j+i}-P_j`$. This gives
```math
 \begin{aligned}
 B_{Y_s}(j)={}&-2g_s+P_j-P_{j-s}
       +(a_d+b_{e-d})(P_{j+d}-P_j)
 \\ &+\sum_{i=h}^d b_{e-i}(R_{j+i-h}-R_{j-s+i}).
 \end{aligned}
 \tag{8}
```
Every summand is nonpositive by monotonicity on $`I_s`$. With no exit the same holds for the two differences of $`P`$. All products at this stage use uncorrected columns, so (7) supplies the two outer symbols of $`P`$ with coefficients of magnitude one and detects any remaining change in $`R`$. Survival therefore gives (3).

At an exit, the two $`P`$ terms together are at most two. To reach two requires $`a_d=b_{e-d}=1`$, $`P_{j+d}=1`$ and $`P_{j-s}=P_j=0`$. The rise at $`j+d`$ rules out $`j+d+1`$ being a contact, by the weak unit slope or by $`F(j+d)=0`$ in the early case. Hence equality requires just this outer exit with loss one. The terms at $`i=h,d`$ in (8) force $`R`$ constant on $`I_s`$. The equation $`F(j+d-h)=0`$ gives $`R_{j+d}=1`$ and $`R_{j+d-h}=0`$. Thus the sole exceptional survivor has
```math
 \begin{gathered}
 C=m\text{ on }[j-d-1,j+d],\qquad C(j+d+1)=m-1,
 \\ P=0\text{ on }[j-d-1,j+d-1],\quad R=0\text{ on }I_s,
 \qquad P_{j+d}=R_{j+d}=1 .
 \end{gathered}
 \tag{9}
```
Here (7) is zero. The rise of $`P`$ puts $`j+d`$ on a multiple of four, hence also $`j`$ and $`j-d`$.

### The next stage kills (9)

Put $`S=d+2`$, which is at most $`n`$ since $`d,n`$ are multiples of four. By interpolation the left knot $`j-S`$ is still a contact, while $`C(j+S)=m-2`$. Indeed the four fine steps ending at $`j-d`$ have equal slope and so do the four starting at $`j+d`$. The new outer $`P`$ symbols are zero on the left and one on the right.

Formula (4) still applies. For $`p=S-c`$ the left probe $`j-p`$ is in $`Z_{c-1}`$. On the right $`F(j+p)=F(j+p-1)=0`$ by repetition, since $`j+d`$ is a multiple of four and $`c`$ equals one or $`h`$. Both centers and the neighbors needed in (4) are on the board with $`j-p\ge h`$ and $`j+p+h\le e`$, using the contact bound at $`j+d`$ and $`m\ge4`$. On survival the zero interval for $`F`$ extends as usual. The new upper entry of $`I_S`$ is zero by repetition. Its new lower entry is nonnegative.

Here $`D(S)=2`$, $`D(d+1)=1`$ and $`B_J=-1`$. In fact, at depth $`d`$ the left coefficient of $`J`$ is zero and the right one is one. At all smaller depths with nonzero coefficient the sampled symbols vanish by (9) and the shift by $`h`$ in (6). In the cyclic boundary identity the two rightmost $`P`$ terms now both contribute one. Thus
```math
 B_{Y_S}=B_{U_S}-2B_J\le -4+2+2=0.
```
The subtraction with $`i=h`$ in (5) forces the new lower entry of $`I_S`$ to be zero on survival.

All uncorrected products at $`p+q=S`$ now vanish. To verify this directly in [the full product identity (4)](two-long-exchanges.md#identities-for-the-cyclic-columns), the $`P`$ errors cannot reach either of the last two exceptional entries since both blue depths are at least four. The $`R`$ errors use only $`I_S`$. The remaining term is $`-\Delta_p\Delta_q A(j)`$ with
```math
 A(v)=[b,b]_v=\sum_{i\ge v} b_i-C(v)\qquad(v\ge0).
```
This is zero because $`A`$ is constant through the whole window. In its last two steps exactly one blue and one unit of count are lost at each step.

Only the pair of distances $`1,d+1`$ has a correction. Its extra contribution at degree $`6S+2`$ is
```math
 Q(U_1,J)(j)=-1.
 \tag{10}
```
At depth $`d`$ only the right entry of $`J`$ contributes, with $`\Delta_1 R(j+d)=-1`$. At depth $`d-1`$ both coefficients of $`J`$ equal $`b_{d-1}=b_{e-d+1}`$ and the samples $`-\Delta_1 P(j+d-1)=-1`$ and $`\Delta_1 R(j+d-1)=1`$ cancel. At smaller depths all left samples vanish. On the right, depths at most $`d-h`$ sample only $`I_S`$. For the other nonzero right coefficients the depth is at least $`h`$, so all three indices shift down by $`h`$ as in (6) and have value zero. This proves (10).

Consequently (9) never survives the extra stage. No contact is in $`Z_n`$ since zero and $`L`$ are inactive, so the induction proves strict descent at every contact.

## A third test allowing the reverse transfer

Suppose the unit slope is nonpositive at every contact. In place of (1) and the two choices above, suppose there is a **single sign** $`\eta\in\{1,-1\}`$ such that at every original mark on either side
```math
 \eta F(i)\le0,\qquad
 R_{i-1}\lt R_i\quad\Longrightarrow\quad \eta F(i)\lt0 .
 \tag{11}
```
The same conclusion holds. Here only the signal at the mark itself is tested. In particular when all the marked signals have one strict sign the directions of the reflected changes are unrestricted.

Keep the same quarter cells and $`Y_s`$ in (2), but use $`\eta t^{6h+2}T`$ in place of $`t^{6c-2}T`$. The four cells of $`T`$ all move inward under $`U_h`$ at degree $`6h+1`$ or earlier, so either sign is feasible. Condition (11) persists at fine marks. A fine mark at $`4u+r`$ implies an original mark at $`u`$, and a rise ending there requires $`r=0`$.

The proof of (3) now uses $`c=h`$ and checks the transfer **after** the slope and ordinary products. Through stage $`h`$ the sums involving $`R`$ in (5) and (7) are empty. At stage $`h`$ the transfer slope joins the ordinary products at degree $`6h+2`$. Those products vanish after slope survival and $`j\in Z_h`$ gives $`j>h`$, so the new coefficient is $`\eta F(j)`$. The square at $`12h+4`$ cannot hurt for the same reason as before.

For $`s>h`$ set $`p=s-h`$. Before the stage, $`F`$ already vanishes at $`|i-j|\le p-1`$. Every adjacent pair of $`I_s`$ has its **second** index in this smaller interval and in $`Z_h`$ by $`j\in Z_{s-1}`$. Thus (11) makes $`R`$ nonincreasing on $`I_s`$ before the slope. This is enough for (5) through (8). In (6) and (8) the shifts by $`h`$ need $`F`$ only through offset $`d-h\le p-1`$ when used. In the correction terms of the products the largest required absolute offset is $`s-1-h=p-1`$. In (8) the unit hypothesis directly forbids an interior rise of $`P`$.

After ordinary survival with $`j\in Z_s`$ both $`j\pm p`$ are fine marks. At degree $`6s+3`$ use (4) multiplied by $`\eta`$, which extends the zero interval as required. In case (9) the left probe is still a mark, and the right probe has $`F(j+d+1-h)=F(j+d-h)=0`$ by repetition. Both probes satisfy the board bounds for (4). At stage $`S`$ the previous zero interval suffices for the slope and (10) without another probe, since the largest offset needed to shift by $`h`$ is $`d+1-h`$. This proves (11).

## Exact checks and scope

Run `python3 -I -O -B check_paired_transfers.py` here. The [checker](check_paired_transfers.py) expands the changes by direct integer correlation and checks the first movement at every changed cell. For leading coefficients it suffices to keep stages through two beyond the largest contact radius, capped at $`n`$, since (9) lasts at most one extra stage.

Among 5,949 balanced words through 18 cells with equal red end lengths, the delayed test covers 5,717 words and 26,052 fine contacts. Of these words 1,166 have adjacent maxima and every cell covered, and 282 fail the [older monotone run hypotheses](monotone-runs.md). The early test covers 4,952 words and 20,018 fine contacts. Six additional words pass the early test, four with every cell covered. Test (11) covers 5,753 words and adds a further 44 words, including 32 with complete coverage. We check both signs whenever available, giving 11,402 paths and 51,450 fine contacts for (11). Together the three tests cover 5,767 of the 5,949 words. Failure of these tests makes no assertion about other moves.

For each example below all cells are endpoints of maximizing pairs. The checker takes $`t=1/16`$, omits directions above the largest leading degree and verifies the actual nonnegative weights, mass, box and full peak using integer arithmetic.

* `10101111100010111101001000001001` has peak eight and a positive run from four to nine. With $`d=8`$ in fine units, at fine knot 28 both slopes at stages nine and ten vanish. The first decrease is $`-t^{62}`$ from (10).
* `11000110000011111011111000000011` has a rise of $`R`$ at a positive mark. At fine knot 36 a transfer product gives $`-t^{53}`$.
* `1010010111111110000000101001` has ties on both signs. At fine knot 40 the first decrease is $`-t^{71}`$ from the transfer paired with the cyclic column at distance eight. At knot 39 the slope at distance twelve uses the prefix correction. With (11) and positive sign the first decrease at 40 is instead $`-t^{75}`$.
* On `10101101100000111001` the original unit slope is one at three. The early transfer gives $`-t^4`$ at fine knot twelve and a product gives $`-t^{17}`$ at ten. The [reflected construction](reflected-turns.md) already covers this example with a span check.
* On `10110000111001` the first two tests fail. With $`\eta=-1`$ in (11) the reverse transfer gives $`-t^{26}`$ at fine knot twelve. The checker also verifies (10) on the first example with the reverse transfer.

**Comparison.** The [campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278) check covered both permanent branches, open reviews, the primary formulations above, [Ercan's variations](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). The cyclic columns and prefix correction come from [monotone runs](monotone-runs.md), the marks from [reflected turns](reflected-turns.md) and the cyclic product calculation from [unequal ends](two-long-exchanges.md). The paired transfer, the resulting propagation of $`F=0`$ and the extra step (10) give an ordinary exchange construction without a span test. We found no matching theorem in that bounded comparison. These are author checks. Arbitrary changes of the paired colors on contact runs remain outside the argument.
