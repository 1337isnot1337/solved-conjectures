# Forward differences remove the spectral exception in Erdős #36

**Partial theorem.** A [separate Codex audit](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8085396928) checked the proof and examples. External review remains open.

A single identity for forward exchanges supplies a strict inequality for quadratic corrections at every maximizing shift of every finite partition. The semidefinite obstruction in [the harmonic argument, (8)](harmonic-correction.md#an-exact-alternative-even-with-a-missing-harmonic) is impossible, even when the first Fourier coefficient vanishes. This removes the spectral and peak-ratio hypotheses from that argument.

For an actual improvement we still need a first move. We give linear tests that allow that move to leave cells fixed. One version only asks it to move cells within a specified distance of the other color. The resulting ordinary exchanges use fixed nonnegative weights and distances that vary affinely. The drop is proportional to the change from the complementary word. We do not know whether every partition admits an improving exchange.

## The problem and notation

Use a red indicator $`a`$ of mass $`n`$ on $`L=2n`$ unit cells numbered from zero, and its on-board complement $`b`$. Extend both by zero. Use integrals for profiles and sums for native vectors at integer shifts. Write
```math
\begin{aligned}
[f,g]_x&=\int f(t)g(t+x)\,dt,\qquad C(x)=[a,b]_x,
\\ m&=\max C,\qquad K=\{k\in\mathbb Z:C(k)=m\},\qquad \sigma=b-a,
\\ B_v(x)&=[v,b]_x-[a,v]_x,\qquad A_v(x)=[v,v]_x.
\end{aligned}
```
Changing red by $`v`$ gives overlap $`C+B_v-A_v`$. The peak of a profile $`f`$ is $`P(f)=\max_x [f,\mathbf1_{\mathrm{board}}-f]_x`$. The original overlap interpolates affinely between integers. In particular zero is inactive and the real maxima consist of the knots in $`K`$ and the intervals joining consecutive ones. A balanced box-valued profile with peak below $`m`$ excludes attainment of the limiting ratio at this partition. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For signed $`s`$ define $`F_s(t)=a(t+s)-a(t)`$ if both points are on the board and zero otherwise. For positive distances put
```math
V_s=F_s+F_{-s},\qquad D_s=F_s-F_{-s}.
```
An ordinary exchange adds a nonnegative combination of the $`V_s`$ to the original word, with final values in the unit box. Denote by $`S,O`$ the respective real spans of $`V_j,D_j`$ for $`1\le j\lt L`$ integral. Every vector in $`S`$ is balanced (sum zero). A vector $`v`$ is inward if $`\sigma_i v_i\ge0`$ for every cell. Each $`F_s`$ is inward.

## A simultaneous correction on every word

Define
```math
G_s(x)=A_{F_s}(x)-B_{V_s}(x).
```
For any real $`0\lt s\lt L`$ and $`|x|\ge s`$ we have
```math
G_s(x)\ge 2C(x)-C(x-s)-C(x+s).
\tag{1}
```
Also
```math
4A_{F_s}(x)=A_{V_s}(x)+A_{D_s}(x).
\tag{2}
```
The second identity holds because $`F_{-s}`$ is the negative of a translate of $`F_s`$. For the first, take the full differences of the zero extensions and write
```math
\delta_s a=F_s+X,\qquad \delta_s b=-F_s+Y,\qquad
\delta_s f(t)=f(t+s)-f(t).
```
The two exterior terms $`X,Y`$ are nonnegative on $`[-s,0)`$, nonpositive on $`[L-s,L)`$, and zero elsewhere. By translation,
```math
B_{V_s}(x)=-[F_s,\delta_s b]_x+[\delta_s a,F_s]_x.
```
Expanding gives
```math
2C(x)-C(x-s)-C(x+s)=[\delta_s a,\delta_s b]_x=G_s(x)+[X,Y]_x .
\tag{3}
```
At separation at least $`s`$, neither exterior interval meets its own translate except possibly at an endpoint. The remaining products have opposite signs, proving (1). This extends the [unit-distance formula](strip-widths.md#statement-and-notation) and retains the correction even when the two exterior intervals can interact.

Let $`Z\subseteq K`$ be nonempty. For $`k\in Z`$ write
```math
r_k=\min\{j\ge1:\{k-j,k+j\}\not\subseteq K\},
\qquad r=\max_{k\in Z} r_k .
```
These are integer distances, measured to the complement of **the original** $`K`$. Since $`r_k\le |k|`$, (1) gives nonnegative $`G_j(k)`$ through $`r_k`$ and at least one at $`j=r_k`$. All $`|G_j|`$ are at most $`3L`$ by the height bounds on $`F_j,V_j`$ and the first-variation kernel. Thus for $`\beta=1/(4L+2)`$
```math
\sum_{j=1}^r\beta^{j-1}G_j(k)>0\qquad(k\in Z).
\tag{4}
```
Indeed the later terms cost at most $`3L\beta/(1-\beta)\lt1`$ times the weight at $`r_k`$. With $`Z=K`$ this also holds on the entire real maximizing set by interpolation. In that case $`r`$ is the ceiling of half the largest number of knots in one run.

### Consequence for the former obstruction

There is no probability $`\lambda`$ on $`K`$ for which
```math
\sum_k\lambda_k B_v(k)=0\quad(v\in S),\qquad
\sum_k\lambda_k A_v(k)\le0\quad(v\in S\ \text{or}\ v\in O).
```
Otherwise (2) makes every weighted $`G_j`$ nonpositive, contradicting (4). In particular the probability from (8) of the harmonic argument cannot exist. Indeed, split its mass equally between each pair of opposite contacts. The mean-magnitude condition gives zero weighted $`A_\sigma`$, since $`A_\sigma(k)=L-4m-|k|`$ at paired contacts. We have $`\sigma=\sum_j V_j/n`$. Polarizing at $`\sigma`$ on $`S`$ gives the required equality for the first variation, as $`[\sigma,v]_k+[v,\sigma]_k=B_v(k)+B_v(-k)`$.

The distinction between (4) and ordinary descent is important. The two terms of $`G_j`$ are of different degrees in a change of color. The following construction realizes them at the same order.

## Linear tests giving ordinary exchanges

Take an inward $`d\in S`$ and put $`M=\{i:d_i\ne0\}`$. Require
```math
\begin{aligned}
B_d(k)&\le0 &&(k\in K),\qquad Z=\{k\in K:B_d(k)=0\},
\\ u&\in O,\qquad u_i=0 &&(i\notin M),
\\ H_k\cdot u&\lt0 &&(k,k+1\in Z),
\\ H_k(i)&=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
\end{aligned}
\tag{5}
```
The last strict inequalities concern only intervals on which both endpoint slopes vanish. There is no rank assumption on either span.

**Distance criterion.** If $`Z`$ is nonempty, take $`r`$ from (4). Suppose every cell within distance $`r`$ of some opposite-color cell belongs to $`M`$. Then ordinary exchanges lower the full peak. This includes any strictly inward $`d`$ satisfying (5), for every peak ratio. If $`Z`$ is empty no extra condition is necessary.

**More generally**, take any set $`J`$ of positive integer distances below $`L`$ with $`V_j`$ supported in $`M`$ for $`j\in J`$. It suffices to find $`c\in S`$ and positive $`\alpha_j`$ with
```math
\sigma_i c_i\ge0\quad(i\notin M),\qquad
B_c(k)\lt\sum_{j\in J}\alpha_j A_{F_j}(k)\quad(k\in Z).
\tag{6}
```
Zero weights may be omitted. For the distance criterion use $`J=\{1,\ldots,r\}`$, $`\alpha_j=\beta^{j-1}`$ and $`c=\sum_j\alpha_j V_j`$. This works by (4). If $`Z`$ is empty take $`J=\varnothing`$ and $`c=0`$.

These are finite linear tests. One can take a single $`d`$ making all achievable cell and slope inequalities strict simultaneously, by summing individual witnesses. Enlarging $`M`$ and shrinking $`Z`$ only relax the remaining tests. In fact (6) can use $`c=0`$ or a signed correction. No sign restriction on its expansion coefficients is needed.

**Quantitative conclusion.** With $`p=|J|`$ the improving path uses at most $`(2p+5)L`$ distances with fixed nonnegative weights. The distances move affinely. Along it $`X=\|f-b\|_1`$ tends to zero and $`m-P(f)\ge c_0 X`$ for a fixed $`c_0>0`$. The reference for this rate is the complementary word. All exchanges act on the original word.

### Realizing the quadratic correction

Use the [reflected half-cell construction](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell). With phase measured from the left of each cell, start with $`w^0=d-\tau u`$ in the first half and $`d+\tau u`$ in the second. Its linear term at $`k+h`$, $`0\le h\le1`$, is
```math
(1-h)B_d(k)+hB_d(k+1)+\tau\min(h,1-h)H_k\cdot u .
```
This follows by splitting the two translated cell integrals at their cuts. Take $`\tau>0`$ sufficiently small. Both vectors are strictly inward on $`M`$, vanish off it, and the displayed slope is strictly negative inside every maximizing interval by (5). When one endpoint slope is negative its interpolated contribution dominates a sufficiently small midpoint term.

Suppose $`p>0`$. Set $`a_*=\sum_j\alpha_j`$. For small positive $`\eta,\delta`$ use the following pieces on the **second quarter** of each cell. The lengths in this list are fractions of that quarter.

* For each $`j\in J`$ in turn, use $`(\eta/\delta)F_{-j}`$ for fraction $`\delta\alpha_j`$.
* For the remaining fraction $`1-\delta a_*`$ use
```math
\frac{d-\tau u-\eta\sum_j\alpha_j F_{-j}}{1-\delta a_*}.
```
On the reflected third quarter replace $`-\tau u`$ by $`+\tau u`$ and $`F_{-j}`$ by $`F_j`$. Keep both outer quarters unchanged. Call this shape $`w`$. Since each summand of $`V_j`$ is inward, both forward and backward terms are supported in $`M`$. The remainder vectors are strictly inward there for sufficiently small $`\eta`$ and $`\delta a_*\lt1/2`$. The average on each quarter is unchanged.

To retain strictness inside all maximizing intervals, first fix $`\tau`$, then take $`\eta`$ small and finally $`\delta`$ small. Indeed $`\|w-w^0\|_1=O(\eta+\delta)`$ by integration over the pieces. This controls the slope error uniformly on the middle halves of the intervals, where the original strict margin has positive minimum if there are any such intervals. On the outer quarters there is no error because the two phase cuts lie outside the modified pieces, whose integrals are unchanged. Thus $`B_w(k)=B_d(k)`$ at all integers and $`B_w`$ stays strictly negative on the open maximizing intervals.

At integer shifts the phases agree. By direct integration,
```math
A_w(k)=q\sum_j\alpha_j A_{F_j}(k)+O(1),\qquad q=\frac{\eta^2}{2\delta}.
```
The bounded term comes from the two remainders and outer quarters. Taking $`\delta`$ sufficiently small gives $`A_w(k)>q B_c(k)`$ on $`Z`$ by (6). When $`p=0`$ leave $`w=w^0`$ and simply choose $`q>0`$ sufficiently large, since then (6) requires negative correction slopes on $`Z`$.

For small $`\epsilon>0`$ put
```math
v=\epsilon w+\epsilon^2 q c .
\tag{7}
```
On $`M`$ a pulse can have zero entries, so a signed $`c`$ could otherwise violate the box at those phases. To avoid this, replace each $`F_{\pm j}`$ **in the piece construction** by $`F_{\pm j}+\xi d`$ with a common sufficiently small $`\xi>0`$. This keeps the quarter averages, the support and the reflected span conditions below. The coefficient of $`q`$ in the autocorrelation changes continuously with $`\xi`$, so choose $`\xi`$ before $`\eta,\delta`$ to retain the strict margin (6). For an inward $`c`$ no replacement is needed. Now $`a+v`$ stays in the box for small $`\epsilon`$, including off $`M`$ by (6). The change is balanced since its means belong to $`S`$. On $`Z`$ the leading overlap change is $`\epsilon^2(qB_c-A_w)\lt0`$. Every other maximizing knot falls to first order.

### From the shape to one ordinary combination

Compress the two halves of $`v`$ into the outer quarters of each cell, leaving zero in the middle. Write $`v'`$ for this compressed change. As in [the complement argument](affine-exchanges.md), each linear and quadratic term is halved at the integers. Inside a maximizing interval the compressed first-order term at phase $`h`$ equals half the old first-order term at phase
```math
\psi(h)=\begin{cases}2h,&0\le h\le 1/4,
\\ 1/2,&1/4\le h\le3/4,
\\ 2h-1,&3/4\le h\le1 .
\end{cases}
```
The two translated integrals split at reflected cuts, which proves this formula. Strict negativity persists throughout the open interval. The piece boundaries are fixed once the parameters other than $`\epsilon`$ are chosen. Overlaps interpolate affinely between differences of boundaries. Thus finitely many strict first-order inequalities, the decreases at integer contacts and the original slack elsewhere give $`P(a+v')\lt m`$ for sufficiently small $`\epsilon`$.

At reflected phases the two change vectors have the form $`z-y,z+y`$ with $`z\in S`$ and $`y\in O`$. This holds for the two orientations of each pulse by definition and hence for the remainders. The [even and odd mask identities](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) give a signed expansion of $`v'`$ using only integer distances and distances with the fractional parts of the new cuts. Explicitly, an outer strip of depth $`h`$ on both sides with even vector $`V_j`$ or opposite signs with odd vector $`D_j`$ is obtained by summing from $`i=0`$ to $`j-1`$ the respective expression
```math
\begin{aligned}
&V_{i+h}-V_i+V_{i+1}-V_{i+1-h},
\\ &V_{i+h}-V_i-V_{i+1}+V_{i+1-h}.
\end{aligned}
```
Subtract nested strips to obtain the pieces. The expansion coefficients are $`O(\epsilon)`$ since the number of pieces and both linear right inverses on the spans are fixed.

To realize $`b-v'`$, use the [uniform reserve](successive-moves.md#nonnegative-weights-on-the-varying-grids) $`\sum_{i=0}^{L-1}V_{i+h}=n\sigma`$ for each phase $`0\le h\lt1`$. At each phase assign the same weight to its $`L`$ distances, large enough to cover the positive coefficients in that phase of the expansion of $`v'`$. This costs $`O(\epsilon)`$ of the available total phase weight $`1/n`$. Put the remaining reserve at phase zero and subtract the expansion. The resulting weights are nonnegative and the peak is unchanged by complementation. There are at most $`p+2`$ cuts in the left half (end of the first piece, ends of the pulses, end of the remainder), their reflections in the right half and phase zero. This gives the claimed distance bound.

Finally apply [the shrinking identity (3)](affine-exchanges.md#shrinking-toward-the-refined-cell-edges) on the original grid. Keeping weights fixed, multiply each distance's offset from its nearest integer by $`0\lt t\le1`$. The change from $`b`$ shrinks toward the edges by that factor. The size scales by $`t`$ and the drop is at least $`t(m-P(b-v'))`$. This proves the quantitative conclusion.

## A necessary condition for a local obstruction

Here consider *arbitrarily small changes in height*, up to complement, and the maximum on just the original integer knots. For the full peak the same implication below holds under [the interval condition (8) of the successive tests](successive-moves.md#a-sufficient-interval-condition-for-the-same-alternative).

If there is no such strict improvement, there are a probability $`\lambda`$ on $`K`$ and nonnegative prices $`p_i`$ with
```math
\sum_k\lambda_k B_v(k)=\sum_i p_i\sigma_i v_i\quad(v\in S).
\tag{8}
```
Some price is positive. Write $`r_*`$ for the least distance from a positive-price cell to any cell of the other color. Then **every** supporting knot $`k`$ satisfies
```math
\{k-r_*+1,\ldots,k+r_*-1\}\subseteq K .
\tag{9}
```
In particular $`r_*\le |k|`$. Every positive-price cell must stay fixed in every inward weak mean on $`K`$.

Indeed the [arbitrary-rank alternative (7)](successive-moves.md#an-exact-alternative-at-arbitrary-distance-ranks) gives a probability with nonnegative weighted first variation on the inward cone of $`S`$. Finite linear duality gives (8), and testing a weak mean gives the fixed-cell assertion. Whenever the right side vanishes for $`V_s`$, use the pair $`(V_s/2,D_s/2)`$ in that alternative. Its two orientations are $`F_s,F_{-s}`$, so both respect the unit cap and have the required signs. Hence the weighted $`A_{F_s}`$ is nonpositive. The weighted $`G_s`$ is then nonpositive as well. If every price vanished this would contradict (4).

For $`1\le s\lt r_*`$ the right side vanishes for $`V_s`$. Induct on $`s`$. Initially all supporting knots have magnitude at least one. If they have magnitude at least $`s`$, (1) shows that the two neighbors at distance $`s`$ of each supporting knot must both maximize, since all deficits are nonnegative and the weighted $`G_s`$ is nonpositive. No supporting knot has magnitude $`s`$ because zero is inactive. This proves the induction and (9). These conditions concern a local obstruction. They do not exclude larger exchanges.

## Exact example and reproduction

Consider the word
```text
111001000010100111
```
Its peak is four and every cell belongs to a maximizing pair. Both distance spans have dimension 13 on 18 cells. Use the following $`d\in S`$.
```text
0 -152 -121 72 72 -72 72 158 72 119 -146 97 -151 72 72 -92 -72 0
```
The slopes and contacts are
```math
\begin{array}{c|rrrrrrrrrrrr}
k&-9&-8&-6&-4&-3&-2&-1&1&2&3&4&6
\\ B_d(k)&-465&-446&-340&0&0&0&-12&-12&-80&-109&-109&-370 .
\end{array}
```
The two end cells stay fixed. At $`-3`$ the autocorrelation of $`d`$ is $`-11161`$, so this direction alone raises that overlap at every nonzero amplitude. Take $`u=-2D_1-D_2`$, with midpoint products $`-2,-9`$ on the two zero edges. Use $`J=\{1,2\}`$, weights $`3,1`$ and $`c=3V_1+V_2`$. The three margins in (6) are $`6,2,4`$. Both distances avoid the fixed cells. The correction itself has **positive** slope at $`-3`$.

The [checker](check_forward_exchanges.py) uses $`\tau=1`$, $`\eta=1/8`$, $`\delta=2^{-24}`$, $`\epsilon=2^{-46}`$ and no pulse adjustment. It computes the signed expansions by rational elimination and checks the resulting ordinary combinations directly. With $`l=1/2`$ or $`1/6`$ denoting the final length of each original cell's two compressed halves combined, it checks 120 nonzero distances, nonnegative weights, every height, balance and every difference of cuts. In both cases the peak is at lag 3 after complementation. The drop exceeds $`l\,2^{-75}`$ and is greater than $`2^{-39}`$ times the change from the complement. The example tests this particular weak mean and its repair. No minimality of the support is claimed.

Run `python3 -I -O -B check_forward_exchanges.py` here. In addition to the example it checks (2), (3) and the exterior sign in 285,446 word, shift and distance cases through twelve cells. The arbitrary-size results are written arguments. No Lean verification is claimed.

**Scope and prior work.** [Fang](https://hexagonmath.org/pdf/2612.00872v1) considers subdivisions at fixed means. [Ercan, sections 5–6](https://hexagonmath.org/pdf/2612.07534v1#page=11) studies variations and repair near jumps. The reflected masks, interval inequalities, pulse argument, uniform reserve and affine path are from the linked earlier work in [the same campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278). The new step uses oriented differences and a correction in the native span to remove the spectral obstruction and allow unmoved cells under (6). The full problem of producing an improving combination on every word, finite attainment and the exact constant remain open.
