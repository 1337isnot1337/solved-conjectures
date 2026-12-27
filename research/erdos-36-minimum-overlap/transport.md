# Shifting a weak first move along a run of maxima

**Partial theorem for Erdős #36. Independent review pending.** At full even rank, once the [successive tests](successive-moves.md#the-successive-tests) on the whole board can move both cells beside each color change, they cannot stall. In particular any weak first direction moving these cells suffices. There is no bound on the number, signs, spacing or lengths of the runs of maximizing shifts.

Equivalently, to pass the tests it suffices to delete just the maxima where the one-cell exchange has **positive** first variation. The deletions can use either negative slopes or same-color pairs, in any number of rounds. We prove this by shifting earlier directions inside the board, keeping an off-board contribution at its source. The argument gives a finite span check when the even rank is deficient.

We distinguish success of the tests from actual improvement at the integer shifts and on the full real line. At full even and odd ranks the assertion gives ordinary nonnegative exchanges lowering the integer maximum. A further condition suffices for the real peak. On the 30-cell example the interval condition fails for the initial support, but a direct quadratic correction using the shifted direction lowers the full peak.

## The tests

Let $`a,b`$ be the red and blue indicators on $`L=2n`$ unit cells of indices $`0,\ldots,e=L-1`$, each of mass $`n`$ and zero off the board. Put
```math
 [v,w]_k=\sum_i v_iw_{i+k},\quad C(k)=[a,b]_k,\quad
 m=\max C,\qquad K=\{k:C(k)=m\},\qquad \sigma=b-a .
```
Call the shifts in $`K`$ contacts. A change $`v`$ in red changes overlap by $`B_v(k)-A_v(k)`$, where
```math
 G_k(i)=b_{i+k}-a_{i-k},\qquad B_v(k)=G_k\cdot v,\qquad A_v(k)=[v,v]_k .
```
The overlap for unit step profiles interpolates linearly. A balanced profile in the unit box lowering the full real peak excludes finite attainment at this word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Let $`F_s(i)=a_{i+s}-a_i`$ if both cells are on the board and zero otherwise. For $`1\le s\lt L`$ define
```math
 V_s=F_s+F_{-s},\qquad D_s=F_s-F_{-s},\qquad
 S=\mathop{\mathrm{span}}\{V_s\},\quad O=\mathop{\mathrm{span}}\{D_s\}.
```
These are the even and odd spaces. A direction $`d\in S`$ is balanced by cancellation in pairs. It is inward if $`\sigma_i d_i\ge0`$ for every cell. Ordinary exchanges use nonnegative weights on the original distance columns and obey the final box constraint. The same definitions with translations of step functions allow real distances.

An allowed list starts with all contacts. Each round takes an inward $`d\in S`$ with $`B_d\le0`$ at the remaining contacts. Delete each remaining $`k`$ for which

* $`B_d(k)\lt0`$, or
* the support of $`d`$ contains a same-color pair at distance $`|k|`$.

Keep earlier moving cells by adding earlier directions. This does not affect slopes on the remaining contacts. We always use these nested supports. An allowed list finishing on the empty set proves success of the successive tests. Indeed choosing every feasible strict inequality at each round only enlarges the supports and shrinks the remaining sets.

Let $`M_s`$ be the cells within distance $`s`$ of the other color. In particular $`M_1`$ consists of both cells beside each interior jump. The new operator $`P_s`$ on cell vectors sends one copy of an entry at $`i`$ to each of $`i-s,i+s`$, leaving a copy at $`i`$ whenever its destination is off the board. Thus $`P_s`$ doubles the sum and preserves the space of balanced vectors.

**Theorem.** Suppose an allowed list $`d_1,\ldots,d_q`$ reaches a support containing $`M_1`$. Put
```math
 R(k)=\min\{s\ge1:k-s\notin K\ \text{or}\ k+s\notin K\},\qquad R=\max_{k\in K} R(k).
```
Assume $`P_s d_i\in S`$ for $`1\le i\le q`$, $`1\le s\lt R`$. Then the tests succeed. Only shifts and directions actually reached in the proof need the span check. At even rank $`L-1`$ it is automatic.

In particular if the list gets rid of all $`k`$ with $`B_{V_1}(k)>0`$, append $`V_1`$ plus the previous direction to reach $`M_1`$, then apply the theorem to the resulting list. The empty starting list is allowed in this corollary. When the one-cell exchange itself has weak slopes the earlier [jump proof](jump-distances.md) needs no rank or span hypothesis for the tests.

## What happens at the board ends

Fix a remaining $`k`$ of magnitude $`j`$, and suppose $`1\le s\lt\min(j,L-j)`$. Let $`M`$ be the current moving set, containing $`M_s`$. Assume it has no same-color pair at distance $`j`$. For an inward $`d`$ supported in $`M`$ we have
```math
 B_{P_s d}(k)\le B_d(k-s)+B_d(k+s).
 \tag{1}
```
In fact an unrestricted translation gives equality by using $`G_k`$ also at the exterior indices. At a source $`i\lt s`$ the correction for the copy kept at $`i`$ is, for either sign of $`k`$,
```math
 d_i(G_k(i)-G_k(i-s))=d_i(a_{i+j-s}-a_{i+j}).
 \tag{2}
```
Both sampled cells lie on the board. If they differ, $`i+j`$ belongs to $`M_s`$. For $`d_i\ne0`$ its color must differ from that of $`i`$. Hence (2) is strictly negative. At $`i+s>e`$ the difference is $`d_i(a_{i-j+s}-a_{i-j})`$ and the argument is the same.

Off $`M`$, the direction $`P_s d`$ is inward since every contributing source lies within $`s`$ of the receiving cell, which is outside $`M_s`$. In particular there is no cancellation there. If its slope is weak on the remaining contacts, we can add a sufficiently large positive multiple of the current direction to make the sum strictly inward on $`M`$. This leaves the slopes unchanged on the remaining contacts. The new support contains $`M`$ and all on-board destinations of moved entries.

## Transferring a deletion

Assume also that no two interior jumps have separation $`j`$. Suppose $`k-s,k+s`$ are contacts with weak slopes for $`d`$. After the round with $`P_s d`$ adjusted as above, survival of $`k`$ requires **both** neighbors to survive the test with $`d`$. A strict slope at either neighbor already suffices by (1).

For the pair test, take two same-color moving sources $`x\lt y`$ of $`d`$ at separation $`j+s`$ or $`j-s`$. In the first case consider their destinations $`x+s,y-s`$ and in the second take $`x-s,y+s`$. Either destination retaining the original color gives a new same-color pair at distance $`j`$ with the other source.

If both destinations are on the board and both change color, align the two traversed intervals in increasing order at separation $`j`$. For separation $`j+s`$ these are $`[x,x+s]`$ and $`[y-s,y]`$. For $`j-s`$ they are $`[x-s,x]`$ and $`[y,y+s]`$. Every cell in them belongs to $`M_s`$ because each interval contains both colors. Hence at every aligned position the two colors differ. They change between the two ends of the intervals, so at some step both change together. This contradicts the absence of two jumps at separation $`j`$.

Only the case $`y-x=j-s`$ can lose a destination. If $`x\lt s`$ then $`y+s=x+j\lt L`$ since $`j+s\lt L`$. If this last cell has changed color from $`y`$, (2) is strict because $`x+j-s=y`$. The right-end case follows by reflection. This proves the transfer including clipped copies.

## Finishing the list

The initial list has reached $`M_1`$. At stage $`s`$ we have reached a moving set containing $`M_s`$, and each remaining $`k`$ satisfies $`R(k)\ge s`$. This holds initially for $`s=1`$. Since $`0,\pm L`$ are inactive, $`s\le\min(|k|,L-|k|)`$.

First use $`V_s`$, adding the preceding direction to retain its support. At a remaining $`k`$ the [forward identity](forward-exchanges.md#a-simultaneous-correction-on-every-word) gives
```math
 B_{V_s}(k)\le A_{F_s}(k)-\big(2m-C(k-s)-C(k+s)\big)\le0 .
 \tag{3}
```
Indeed $`F_s`$ is inward and supported in $`M_s`$. A positive product would need a same-color pair in the moving set. Thus survival requires both neighbors to be contacts, giving $`R(k)>s`$ and the strict range condition used in (1). In particular no shift can survive this step at stage $`R`$.

At stage one survival also requires $`A_{F_1}(k)=0`$. Its terms are all nonpositive, hence all vanish. Since $`F_1(i)=a_{i+1}-a_i`$ except for the zero at the right end, no two interior jumps have separation $`|k|`$. This remains true of every later survivor.

Next use the directions
```math
 P_s d_1,\ P_s d_2,\ \ldots,\ P_s d_q
```
in order, adjusted as in the proof of (1). Before the first of these, both neighbors $`k-s,k+s`$ are in $`K`$. Inductively, for every shift still present before the $`i`$-th direction, its two neighbors survived the first $`i-1`$ rounds of the **original** list. Therefore $`d_i`$ has weak slopes at both, so (1) supplies an allowed direction. The transfer argument proves the induction for the next round. This step accounts for neighbors previously deleted only by a pair, where the original slope alone would give no information.

After the last direction every cell in $`M_{s+1}`$ moves. In fact a cell first reached at distance $`s+1`$ has, along a shortest path to the other color, a cell of its own color at distance $`s`$ beside a jump. That source belongs to the support of $`d_q`$. Its copy cannot cancel at the receiving cell outside $`M_s`$. This completes the construction. Stages where nothing is deleted can be kept for their support or incorporated into later directions.

In particular, at full even rank a nonempty terminal set for the optimized tests must contain a contact with $`B_{V_1}>0`$ and must leave at least one cell beside a jump fixed. In the [positive-price certificate (3)](successive-moves.md#why-a-stalled-set-prevents-every-small-move) the average unit slope must then be **strictly** positive, since the fixed cell contributes with positive price. A mere zero average cannot explain a stall.

## When the tests give ordinary exchanges

One sufficient condition in addition to the even-space assumptions is
```math
 \sigma d_i\in O,\qquad \sigma P_s d_i\in O.
 \tag{4}
```
for the initial directions and copies used. Multiplication by $`\sigma`$ is coordinatewise. No odd-space test is needed on the extra $`V_s`$ from (3). Full odd rank $`L-1`$ suffices, as $`O\subseteq\sigma^\perp`$ by pairing and the tested vectors before multiplication are balanced.

Under (4) there are ordinary exchanges lowering the maximum over the **original integer shifts**, with arbitrarily small changes up to complement. To see this, suppose the [integer obstruction (7)](successive-moves.md#an-exact-alternative-at-arbitrary-distance-ranks) exists. This is a probability on $`K`$ such that for every $`(x,y)\in S\times O`$ with $`x\pm y`$ inward,
```math
 \overline{B_x}\ge0,\qquad
 \overline{B_x}=0\ \Longrightarrow\ \overline{A_x+A_y}\le0 .
```
The bars denote averages and the unit cap can be imposed by rescaling. Each weak slope confines the probability to its zeros on the current set. Whenever $`x`$ is inward with $`\sigma x\in O`$, taking $`y=\sigma x`$ deletes every lag with a moving same-color pair. Indeed the two autocorrelations add on such pairs and cancel on unlike pairs.

Use this argument first with the initial directions. At each occurrence of (3) use $`(V_s,0)`$ to delete the strict slopes. This direction adds no support, so keep the **previous** inward vector for adjusting the next copy. It still has zero slopes on the remaining set. All adjusted copies can therefore be formed with the odd property in (4), by induction. The probability cannot survive the entire construction.

For the **full real peak**, one sufficient additional test is the [interval condition (8)](successive-moves.md#a-sufficient-interval-condition-for-the-same-alternative). For example one may use $`d=d_1`$ and find $`u\in O`$ supported on its moving cells with $`\sigma u\in S`$ and
```math
 H_k\cdot u\lt0,\qquad H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}
```
on each edge $`k,k+1\in K`$ with both $`B_d`$ slopes zero. This is the [two-pair construction](jump-distances.md#full-real-peak). It is automatic if the zero slopes are isolated. For a general balanced change of the profile one may instead use the full balanced space and $`\sigma^\perp`$ for the two spaces. That version with the interval condition also excludes finite attainment, by [separating the colors](successive-moves.md#controlling-the-intervals).

## A second distance that would raise the remaining maximum

Consider
```text
100100011111111110000100110000
```
Both ranks are 29, every cell belongs to a maximizing pair and the peak seven occurs at
```math
 -7,-6,2,4,5,6,7,8,10,11,12,13,14,15.
```
The one-cell exchange has positive slope at 13. Write $`h=\mathbf e_{17}-\mathbf e_7`$ with indices starting at zero. The weak direction $`d=V_1+h`$ moves exactly $`M_1`$. Its zero slopes are at $`4,5,11,12,13`$. Of these only 12 lacks a moving same-color pair. At 12 the slope of $`V_2`$ is **positive one**. The shifted direction $`P_1d`$ has slope zero there, and $`P_1d+5d`$ moves the blue pair at 5 and 17. Thus even the last deletion can be made by a pair.

The midpoint row $`H_{11}`$ vanishes everywhere on $`M_1`$. Here a direct move controls the intervals. Set
```math
 v=V_1+2h,\qquad w=V_2+8P_1h,\qquad
 f=a+t v+\tfrac14 t^2 w .
```
The zero slopes of $`v`$ are at $`4,5,11,12`$ and all other contact slopes are negative. On those four knots, in order,
```math
 B_w-4A_v=(-2,-1,-22,-3).
```
Thus each falls at second order. The direction $`w`$ is inward off the support of $`v`$ because that support contains $`M_1`$. Take $`t=1/128`$. The [checker](check_transport.py) expands $`f-a`$ in the native distance columns and subtracts the coefficients from the uniform weights $`1/15`$ giving the complement. These weights are nonnegative and the resulting profile is exactly $`1-f`$ on the board. It stays balanced and in the box. Its full peak is
```math
 7-\frac{65546}{4294967296}
```
at shift $`-5`$, by the exact counts and linear interpolation.

## Scope and checks

Run `python3 -I -O -B check_transport.py` from this directory. Besides the example it checks the two local arguments on binary words of lengths 4 through 12 up to color swap, without requiring balance. There are 10,154 choices of word, distance and lag magnitude passing the local assumptions for $`M_s`$. Testing feasible single sources on both lag signs gives 194,044 slope comparisons. Of 33,115 eligible pairs, 5,382 need strict boundary loss when a new pair is unavailable. Testing minimal supports suffices here. Enlarging the moving set can only exclude sources by an existing pair or preserve their destinations by the sign argument.

The [successive tests](successive-moves.md), [forward inequalities](forward-exchanges.md) and [unit-start theorem](jump-distances.md) are earlier work for [issue #1278](https://github.com/1337isnot1337/solved-conjectures/issues/1278). The forward criterion required movement through a distance depending on the depth of the remaining contacts. The new argument propagates an arbitrary initial list starting from the cells beside jumps. The bounded comparison included both branches and open reviews, the sources above, [Fang on subdivisions](https://hexagonmath.org/pdf/2612.00872v1), [Ercan on jump repair](https://hexagonmath.org/pdf/2612.07534v1#page=11) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). No matching result was found. We have not proved that every board admits the initial list, that the needed spans are always available, or that every integer improvement extends to the intervals. Unrestricted descent, finite attainment and the exact constant remain open.
