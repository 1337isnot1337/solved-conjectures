# Propagating a change of color along a maximizing run in Erdős #36

**Partial theorem, independent mathematical review pending.** Consider a balanced word whose two ends have different colors. Read pairs of cells inwards from the two ends, starting at depth zero. Let $`p`$ be the depth of the first pair of the same color and call that color red. Assume that every interval of maximizing shifts also maximizes on its reflection. Isolated maxima need no partner.

**If the word attains the limiting ratio, some maximizing run must have a blue-to-red change at least $`p`$ steps from both ends of that run.** More precisely, on a run of magnitudes $`l,\ldots,u`$, read cells $`l,\ldots,u-1`$ from the left for positive shifts and from the right for negative shifts. A change between cells $`h-1,h`$ counts here only if
```math
 l+p\le h\le u-p .
```
The [monotone run argument](monotone-runs.md) already requires a **red-to-blue** change somewhere. Thus both directions of change are necessary, possibly on different runs. If all reflected pairs differ, the [complementary strip argument](reflected-end-strips.md) already excludes attainment.

There is no rank condition for this nonattainment result. The construction gives **ordinary distance exchanges** under the span test below, including an example with thirteen consecutive maxima on each sign and full coverage by maximizing pairs. The argument does not settle unrestricted exchange descent, finite attainment in general or the constant.

## Notation and a version for unpaired runs

Number the $`L=2n`$ cells from zero through $`e=L-1`$. Orient the word with $`a_0=1`$, $`a_e=0`$, where $`a`$ is the red indicator and $`b`$ the blue indicator. Both have sum $`n`$ and are zero off the board. Put
```math
[x,y]_k=\sum_i x_i y_{i+k},\quad C(k)=[a,b]_k,\quad m=\max C,\quad
z_i=a_i+a_{e-i}-1,\quad v_i=a_i-a_{e-i}
```
with the last two definitions on the board and zero elsewhere. Thus $`z_i=0`$ for $`0\le i\lt p`$, and $`z_p=1`$. A contact is an integer $`k`$ with $`C(k)=m`$. Its radius is the largest $`r`$ with contacts from $`k-r`$ through $`k+r`$.

At a negative contact reverse the board for the calculation, so we always evaluate a positive shift $`j=|k|`$ on the resulting word and reverse all changes with it. On a run $`[l,u]`$ of positive width put
```math
P_i=b_i,\qquad R_i=a_{e-i},\qquad H_i=P_i+R_i=1-v_i.
```
It suffices throughout that $`C(-i)`$ is affine for $`l\le i\le u`$ and is at most that affine extension at $`l-1,u+1`$. This holds for paired runs. Indeed for paired runs the affine function is just $`m`$. There is no restriction at a singleton. Since
```math
 C(j)-C(-j)=\sum_{i=0}^{j-1} v_i
```
by cancellation of red autocorrelations, $`v_i`$ and $`H_i`$ are constant on the edges $`l\le i\lt u`$. Write $`H`$ for this constant value of $`H_i`$.

A balanced change $`x`$ in the red profile changes the count at lag $`k`$ by exactly
```math
 B_x(k)-[x,x]_k,\qquad B_x(k)=[x,b]_k-[a,x]_k.
```
Write $`Q(x,y)=[x,y]+[y,x]`$ as functions of the lag. Use the on-board distance directions
```math
 V_s(i)=\sum_{\substack{h=i\pm s\\0\le h\le e}}(a_h-a_i),\qquad
 S=\mathrm{span}_{\mathbb R}\{V_s:1\le s\le e\}.
```
All board directions are extended by zero. Each $`V_s`$ has sum zero by pairwise cancellation.

## An end correction and its test

First suppose $`3\le p\lt n`$. Write $`x^L_i=x_i`$ and $`x^R_i=x_{e-i}`$ for end coordinates. In the following constructions a correction of width $`d`$ is supported at depths $`0,\ldots,d-1`$ and has sum zero **separately on each end**.

Choose a correction $`\Gamma`$ of width $`p-1`$. With $`c_i=\Gamma^L_i+\Gamma^R_i`$ define
```math
 F(j)=\sum_{i=0}^{p-2}c_i P_{j+i}.
```
Use the same $`c`$ in either orientation. At each contact of radius at least $`p-1`$ require
```math
 F(j)\le0,\qquad F(j)=0\ \Longrightarrow\ P_j\ge P_{j+1}.
 \tag{1}
```
For example $`c=(1,-1,0,\ldots)`$ works if $`P_j\le P_{j+1}`$ at these contacts. No restriction on the remaining transitions is needed for this choice.

Use $`Y_s=V_s`$ for $`1\le s\le p`$. For $`p\lt s\le n`$ choose a correction $`J_s`$ of width $`s`$ and put $`Y_s=V_s+J_s`$, with
```math
 J_s^L(i)+J_s^R(i)=z_{s-1-i}-z_i,\qquad
 0\le a_{s-1}+J_s^L(s-1)\le1.
 \tag{2}
```
These conditions also hold with $`J_s=0`$ for $`s\le p`$. In the reversed orientation the last quantity becomes one minus its previous value since $`z_0=0`$.

**Claim.** Use the polynomial change
```math
 x(t)=t^{4p-2}\Gamma+\sum_{s=1}^n t^{4s+1}Y_s .
 \tag{3}
```
If the first nonzero change in each moved cell points inward, this strictly lowers the full peak for all sufficiently small positive $`t`$. If $`\Gamma,J_s\in S`$ it gives ordinary nonnegative distance weights. One may stop after the stage one larger than the greatest contact radius, omitting later powers and their conditions.

Here are explicit choices. Let $`q`$ be the longer of the two initial solid strips. If the lengths agree then $`q\lt p`$. Otherwise the shorter strip has length $`p`$ and is blue. For the simple test above put $`\Gamma^R=(1,-1,0,\ldots)`$, $`\Gamma^L=0`$. In both cases the blue cell at depth zero moves inward under this correction and the cell at depth one has an opposite color within distance $`p-1`$ on the right (if it is red, use depth zero). Thus its earlier movement allows either sign. For $`s>p`$ one may always take
```math
 J_s^L=0,\qquad J_s^R(i)=z_{s-1-i}-z_i.
 \tag{4}
```
Indeed the right strip of length $`s`$ contains both colors. To see the inward condition at later stages, consider a cell in this strip and its first stage $`s>p`$ receiving a nonzero correction. Some ordinary column at a smaller distance has already moved it inward since the strip contains both colors. A previous nonzero $`\Gamma`$ there is harmless by the same first-movement check.

For equal lengths, any split of $`c`$ respecting the separate zero sums is feasible since both initial strips of length $`p`$ contain both colors. In this case take
```math
 J_s= V_{L-s}-D_s V_e,\qquad D_s=\sum_{i=0}^{s-1}v_i,\qquad s>p.
 \tag{5}
```
The left and right entries of $`V_{L-s}`$ at depth $`i`$ are $`a_{e-(s-1-i)}-a_i`$ and $`a_{s-1-i}-a_{e-i}`$. They sum to the required difference in (2), and the left strip sums to $`-D_s`$. Since $`V_e`$ is minus one at zero and plus one at $`e`$, (5) gives separate zero sums. The last quantity in (2) is zero. Only the endpoints can move outward under the signed term in (5), and both moved inward earlier. Thus **only $`\Gamma`$ needs a span test** in this case.

## Proof of the claim

A contact survives to a given degree if every earlier coefficient of the exact overlap change is zero. Stage $`s`$ means the coefficient at degree $`4s+1`$. We show that survival through this stage forces radius at least $`s`$. For $`s>p`$ it also forces $`P`$ constant from $`j-s+p`$ through $`j+s-1-p`$.

### The slope at a stage

Suppose the radius is at least $`s-1`$. Then $`s\le j,L-j`$. Put $`g_\pm=m-C(j\pm s)`$. By the [ordinary boundary formula](monotone-runs.md#two-boundary-formulas), the slope of $`Y_s`$ is
```math
\begin{aligned}
 -2(g_-+g_+)
 &+\sum_{i=0}^{s-1}\big((a_i+J_s^L(i))P_{j+i}+(b_{e-i}-J_s^R(i))R_{j+i}\big)
 \\ &-\sum_{i=0}^{s-1}\big(a_i P_{j-s+i}+b_{e-i}R_{j-s+i}\big).
\end{aligned}
```
In fact each left correction sees $`P_{j+i}`$, and each right correction sees $`-R_{j+i}`$. For a singleton at stage one the two count losses give at most $`-4`$ and the sums cost at most two.

Otherwise substitute $`R=H-P`$ on the edges. The constant parts cancel by the separate zero sums. For a possible exit at either side, the cost of making this substitution is bounded above by $`g_-+g_+`$ in total. At the inner exit the omitted term is $`a_0(H-H_{j-s})`$ and at the outer exit it is $`(a_{s-1}+J_s^L(s-1))(H_{j+s-1}-H)`$, using (2). Each parenthesis involving $`H`$ is the deficit on the maximizing sign minus the deficit on the other sign against its affine extension, by the prefix identity. The latter deficit is nonnegative. Thus
```math
 B_{Y_s}(j)\le -(g_-+g_+)
 +\sum_{i=p}^{s-1} z_i(P_{j+s-1-i}-P_{j-s+i}),
 \tag{6}
```
with equality when neither side exits. In particular the early stages through $`p`$ detect every exit without any color test.

### How the end test reaches other contacts

Just after stage $`p-1`$ the slope of $`\Gamma`$ is $`F(j)`$ on survivors, by the separate zero sums and $`R=H-P`$. For $`s\ge1`$ the product with $`Y_s`$ occurs at degree $`4(s+p)-1`$, between stages $`s+p-1`$ and $`s+p`$. On a survivor of the former stage,
```math
 Q(\Gamma,Y_s)(j)=2F(j)-F(j-s)-F(j+s).
 \tag{7}
```
Indeed only the samples of $`Y_s`$ at $`j+i`$ and their reflections occur, for $`0\le i\le p-2`$. They are away from the correction strips and their neighbors at distance $`s`$ are all on the board. The indices $`j+i,j+i\pm s`$ lie on the edges of the same run. At both reflected samples the value is $`2P_{j+i}-P_{j+i-s}-P_{j+i+s}`$ since $`H`$ is constant. Also both new centers have radius at least $`p-1`$. Thus (7) is nonnegative by (1) and the earlier equality $`F(j)=0`$. Its **negative** enters the change of overlap. Survival forces both new values of $`F`$ to vanish.

Before stage $`r>p`$, all the tests at $`j-(r-p),\ldots,j+(r-p)`$ have therefore vanished. By (1) the symbols $`P`$ are nonincreasing there. In (6) at stage $`r`$, the term with $`i=p`$ is nonpositive since $`z_p=1`$. All terms with $`i>p`$ vanish by the constancy already obtained at stage $`r-1`$ (there are none at $`r=p+1`$). Thus any exit is strict, and survival forces equality of the two outer symbols in the term at $`p`$. This gives precisely the asserted longer interval of constancy.

### Why the remaining products vanish in the induction

It remains to justify using the above coefficients in order. At degree $`4r+2`$ we have products of $`Y_i,Y_h`$ with $`i+h=r`$, **after** stage $`r`$. We show they give zero at any survivor of that stage. We need only consider $`r\lt n`$ since every contact exits by stage $`n`$. The argument extends the [even and odd calculation for short strips](reflected-end-strips.md#the-first-nonzero-quadratic-coefficient).

Use $`\Delta_i f(x)=f(x+i)+f(x-i)-2f(x)`$ on the integer line. Under reflection about the board center, $`z`$ is even and $`v`$ is odd. Their sum on the board is $`2a-1`$. Write the even and odd parts of $`2Y_i`$ as $`\Delta_i z+E_i`$ and $`\Delta_i v+O_i`$, respectively.

* The odd error $`O_i`$ is supported on $`[-i,i-1]`$ and its reflection, since the ordinary column is already the full difference in the interior.
* The even part on the board is the **cyclic** difference of $`z`$. At a left position $`t\lt i`$ the ordinary difference restores $`z_t`$ for a missing neighbor, and (2) adds $`z_{i-1-t}-z_t`$, exactly the wraparound correction. The reflected end is identical. Consequently $`E_i=0`$ for $`i\le p`$. Otherwise its support is in $`[p-i,i-1-p]`$ and the reflected interval. On the exterior the omitted translates can only start at $`p-i`$, and in the board the wrapped entries vanish past $`i-1-p`$.

Even and odd parts cancel against one another in $`Q`$ by reflection. The full differences contribute a multiple of $`\Delta_i\Delta_h([z,z]+[v,v])`$, which vanishes at $`j`$ since
```math
 [z,z]_x+[v,v]_x=L-x-2(C(x)+C(-x)),\qquad 0\le x\le L
```
is affine on $`[j-r,j+r]`$. The identity follows by counting unlike pairs in the spin autocorrelation. No two errors can meet since $`j,L-j>r`$. For an odd error against $`\Delta_h v`$, the latter samples only the interval $`[j-r,j+r-1]`$ or its reflection, where $`v`$ is constant. For an even error the sampled interval shrinks to $`[j-r+p,j+r-1-p]`$ or its reflection. Here $`z=H-2P`$ is constant by stage $`r`$ whenever such an error occurs. Each full difference is therefore zero at all the required samples. The same reasoning applies with the indices exchanged, proving the product assertion, including squares.

Finally the square of $`\Gamma`$ occurs at degree $`8p-4`$, after stage $`2p-2`$ if still relevant. On a survivor $`j,L-j\ge2p-1`$, so two cells in its support cannot be that far apart on the same end or that close across the ends. This accounts for every term. In particular the products in (7) occur at distinct degrees from all the other types of terms.

### From the polynomial to a lower peak

All contacts have a negative leading change, since zero and $`L`$ are inactive. All other integer shifts have slack. A single sufficiently small positive $`t`$ therefore works for all of them and gives a balanced profile in the unit box by the inward condition. Linear interpolation of the overlaps controls every real shift. This excludes attainment by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Under the span test write $`x(t)=\sum_s w_s(t)V_s`$ with polynomial weights vanishing at zero. Since $`\sum_s V_s=n(b-a)`$, weights $`1/n-w_s(t)`$ on the original word give the complement of the improved profile. They are nonnegative for small $`t`$, and complementation preserves the full peak by reversing the lag. [Earlier complement construction](exchange-distances.md#all-real-distances-in-the-first-order-test)

To deduce the opening statement for **every** $`p\ge1`$, repeat every cell three times. On this grid the counts triple at the old knots and interpolate in between. The runs become $`[3l,3u]`$, the affine hypothesis including its two outside inequalities persists, and the first matching depth is $`3p`$. A change from blue to red detectable by the simple test (1) must occur between $`3h-1`$ and $`3h`$ with
```math
 3l+3p-1\le 3h-1\le 3u-3p+1 .
```
This is exactly $`l+p\le h\le u-p`$. If no such change occurs, use the simple correction and (4). Rescaling the improved profile gives strict descent on the original interval. A claim of ordinary exchange descent via this refinement still requires the span condition on the refined grid. Refined distances then divide by three.

## Two checks with complete endpoint coverage

On the following 126-cell word the peak is 28 at magnitudes 11 through 23 on both signs and at the four additional shifts $`-35,-30,3,7`$.
```text
101100100001111000000000000000000010111111111100011101010111101101011111000111111111111001111011100000000000000111100010101010
```
The end lengths are one and $`p=3`$ is the first matching depth. The string on each run is four reds followed by eight blues. This violates the earlier monotonicity hypothesis. The width is $`12=4p`$, so the [sharp range obstruction](reflected-end-strips.md) rules out improvement by distances through three even at finite amplitude.

Put $`d=\mathbf e_0-\mathbf e_1`$ and let $`d^*`$ be its reversal. The ordinary columns have rank 124. Adjoining $`d-d^*`$ gives rank 125, enough to realize $`\Gamma=\lambda d+(1-\lambda)d^*`$ in $`S`$ for some $`\lambda`$. Use (5) through stage seven. At both shifts of magnitude 17, $`B_{Y_6}=1`$ at degree 25 would raise the count. The first change instead comes at degree 23 from the product in (7) with $`s=3`$, with coefficient $`-1`$ since $`F(14)=-1`$ and $`F(17)=F(20)=0`$.

The next word has 86 cells, end lengths six and one, peak 19 and paired runs at magnitudes eight through sixteen, with additional isolated peaks at $`-34,-32,-25,6`$.
```text
11111101111110001010000000001001000000001010100100011011111001101000010001111111111110
```
Here the first matching depth is one. Tripling and (4) give a lower peak. We make no distance representation claim for this second construction. Both examples are tests of the argument and already exceed [Haugland's upper bound](https://arxiv.org/abs/1609.08000).

Run `python3 -I -O -B check_propagating_changes.py` in this folder. The [checker](check_propagating_changes.py) expands the polynomial changes directly, solves the first example's span equation over the rationals and checks every signed knot, the box and mass at $`t=1/16`$ in both examples. It checks the nonnegative weights on the first. It also tests the simple choice with paired runs on all oriented balanced words through 18 cells with $`3\le p\lt n`$ and a red first match. Among the qualifying words 1,392 have equal end lengths and 225 have unequal lengths. All 2,148 contact changes have negative leading coefficients.

**Scope and comparison.** This extends the [monotone run argument](monotone-runs.md) in the opposite-end case by a separate sufficient condition. The proposed new steps are (7), the choice of powers in (3), and the use of (2) to shorten the even boundary errors while retaining a feasible one-sided construction. The [campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278) comparison included both branches, open reviews, the original and continuous formulations above, [Ercan's variations at jumps](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's fixed-mean subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). We found no matching theorem in that bounded check. The argument leaves mixed changes that fail (1), general nonaffine opposite counts and the unrestricted distance-span question open.
