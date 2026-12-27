# Successive linear tests for small exchanges in Erdős #36

**Partial result.** [Independent mathematical review and separate exact replay](https://github.com/1337isnot1337/solved-conjectures/pull/2929#issuecomment-8081090668) by another Codex session on the shared account. A first move can leave some cells fixed, yet a smaller correction can use those cells to decrease a peak that no fixed direction can lower. Here is a finite sequence of linear programs that accounts for this. It allows arbitrary spacing and multiplicity of the maximizing shifts.

* With the span inclusion (1), the tests decide exactly whether arbitrarily small changes by distance exchanges can strictly lower the **maximum over the original integer shifts**. When they can, half cells already suffice for this purpose.
* With the additional interval test (2), the same decision applies to the **full real peak**. The test is vacuous if there are no adjacent contacts. A negative answer from the successive tests obstructs all sufficiently small changes even without (1) or (2).
* On the whole board a negative answer requires **more than the peak count** of cells to remain fixed in the last linear program. Thus a weak first move that leaves at most that many cells unchanged suffices under (1) and (2). All inequalities on the first move at maximizing shifts may be weak.
* A [quadratic alternative](#an-exact-alternative-at-arbitrary-distance-ranks) decides the integer-knot question with no span assumption. It also covers the real peak under (8), which is automatic for isolated contacts.

This does not show that the tests always succeed. A local obstruction also leaves open the possibility of a larger improving exchange. The [example](#an-eight-cell-restriction-on-a-34-cell-word) separates cellwise changes, fixed directions on subdivisions and a path with two different powers of its parameter.

## Notation and statement

Use $`L=2n`$ unit cells indexed from zero. The binary red vector $`a`$ has sum $`n`$, with blue complement $`b`$ on the board. Extend both by zero. Write
```math
[v,w]_k=\sum_i v_i w_{i+k},\quad
C(k)=[a,b]_k,\quad m=\max C,\quad K=\{k:C(k)=m\},\quad \sigma=b-a .
```
Use integrals for profiles. The overlap change from adding $`v`$ is exactly $`B_v(k)-A_v(k)`$ where
```math
B_v(k)=[v,b]_k-[a,v]_k,\qquad A_v(k)=[v,v]_k.
```
Original contacts are the shifts in $`K`$ together with the closed intervals between consecutive members one unit apart. A balanced profile in the box with a strictly smaller real peak excludes finite attainment at this word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Write $`F_j(i)=a_{i+j}-a_i`$ when both sites are on the board and zero otherwise. Use
```math
V_j=F_j+F_{-j},\quad D_j=F_j-F_{-j},\quad
S=\mathop{\mathrm{span}}\{V_j\},\quad O=\mathop{\mathrm{span}}\{D_j\}
\qquad (1\le j\lt L).
```
Real distances use the same rule on the step profile. Each $`V_j`$ is balanced. An ordinary exchange uses nonnegative weights on the original word and has final values in the unit box.

We measure a small change in essential supremum norm **up to complement**. We seek profiles $`a+v`$ in the box with arbitrarily small $`\|v\|_\infty`$ such that either the profile or its complement is an ordinary exchange result. Complementation reverses all lags. Optionally restrict $`v`$ to a specified set $`R`$ of native cells. The default is the entire board. This restriction always refers to $`v`$, including when implementing the complement.

Put $`S_R=\{d\in S:d_i=0\text{ for }i\notin R\}`$. The span hypothesis for the constructive direction is
```math
\sigma S_R\subseteq O,
\tag{1}
```
where multiplication is coordinatewise. Rank $`L-1`$ for $`O`$ suffices since $`O\subseteq\sigma^\perp`$ and every $`d\in S`$ has zero sum. Indeed each unlike pair contributes equal signed entries at its two ends to an odd column.

### The successive tests

Start with $`T_0=K`$. For current set $`T_r`$ choose $`d_r\in S_R`$ with
```math
\sigma_i d_r(i)\ge0,\qquad B_{d_r}(k)\le0\quad(k\in T_r),
```
making **every inequality strict that can be strict**. One can sum separate witnesses. Equivalently maximize the sum of all margins capped at one using auxiliary variables as in the [single weak mean test](adjacent-contacts.md). Scaling up the sum of the witnesses attains every possible one. Put $`M_r=\{i:d_r(i)\ne0\}`$. Delete from $`T_r`$ each $`k`$ satisfying either condition below.

1. $`B_{d_r}(k)\lt0`$.
2. There are two cells of the same color in $`M_r`$ at distance $`|k|`$.

The survivors form $`T_{r+1}`$. Stop on the empty set (success) or on a nonempty set that does not change (failure). This takes at most $`|K|`$ linear programs. The test does not depend on the choice of simultaneous witnesses. Later moves may have **positive** slopes at deleted contacts.

For descent of the real peak, let $`Z=\{k\in K:B_{d_0}(k)=0\}`$ **before** deleting any same-color pairs. Require one vector $`u`$ satisfying
```math
\begin{aligned}
&u\in \sigma S_R,\qquad u_i=0\quad(i\notin M_0),
\\ &H_k\cdot u\lt0\quad(k,k+1\in Z),\qquad
H_k(i)=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
\end{aligned}
\tag{2}
```
This is another linear test by rescaling. It concerns just the first round, irrespective of how many subsequent moves are needed.

## Why a stalled set prevents every small move

Suppose the terminal set is $`T\ne\varnothing`$. Write $`M`$ for its movable cells and $`F=R\setminus M`$. There are a probability $`\lambda`$ positive at every member of $`T`$ and positive numbers $`p_i`$ on $`F`$ with
```math
\sum_{k\in T}\lambda_k B_d(k)=\sum_{i\in F}p_i\sigma_i d_i
\qquad(d\in S_R).
\tag{3}
```
Indeed consider the subspace of vectors of margins $`(\sigma_i d_i,-B_d(k))_{i\in R,k\in T}`$, listing the two sets of coordinates separately. A coordinate that cannot be positive with all margins nonnegative gives a nonnegative vector perpendicular to this subspace, positive at that coordinate. This is Farkas' lemma with that margin required to be at least one. Sum over the forced zeros and normalize the contact part. No multiplier on $`M`$ can occur by testing on the simultaneous witness.

For a change $`v`$ of the stated kind, its vector of cell means $`d`$ belongs to $`S_R`$. For an ordinary exchange this follows by linear interpolation of the means at neighboring integer distances. For its complement use also $`\sigma=n^{-1}\sum_j V_j`$. The argument covers even finite nonnegative measures on distances. The box implies that the integral of $`|v|`$ on cell $`i`$ equals $`\sigma_i d_i`$.

At any $`k\in T`$, a positive autocorrelation product can only use two same-color cells. At least one belongs to $`F`$, since otherwise the shift would have been deleted. Each such cell occurs at most twice for this lag, so
```math
A_v(k)\le 2\|v\|_\infty\sum_{i\in F}\sigma_i d_i.
```
Consequently (3) precludes improvement at all members of $`T`$ whenever $`2\|v\|_\infty\le\min_{i\in F}p_i`$. If $`F`$ is empty the average cannot decrease at any amplitude. This direction uses neither span nor interval hypotheses.

On the unrestricted board let $`N_k`$ count the same-color pairs at distance $`|k|`$. Counting the two orientations gives $`B_\sigma(k)=N_k-2m`$ at a contact. Since $`F`$ meets every such pair at each surviving magnitude,
```math
2|F|\ge\sum_{k\in T}\lambda_k N_k=2m+\sum_{i\in F}p_i.
```
In particular $`F`$ cannot be empty, and $`|F|>m`$. The movable sets can only increase as constraints are deleted. This proves the stated consequence for a weak first move.

## Realizing a successful list

Let $`d_q`$ be the last move. Take $`e_r=3^r`$ and a small dyadic parameter $`t=2^{-p}`$. Define
```math
d=\sum_{r=0}^q t^{e_r}d_r .
\tag{4}
```
All summands have the same weak sign in each cell. On one half of every cell change only red sites, on the other only blue sites, using twice the prescribed change there. These two vectors are $`d\pm\sigma d`$. Their mean is in $`S`$ and their half difference in $`O`$ by (1). The [half-cell distance identities](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) implement the change by signed coefficients tending to zero. Subtract those coefficients from the uniform complement representation on the half grid to get ordinary exchanges for small $`t`$.

At an integer shift the two factors have the same phase. The autocorrelation contribution is twice the sum of $`d_i d_{i+k}`$ on same-color pairs and is nonnegative. If $`k`$ was deleted at round $`r`$, all earlier slopes there were zero. A strict slope gives a decrease of order $`t^{e_r}`$ in the linear part. Otherwise a same-color pair gives at least a positive constant times $`t^{2e_r}`$ in the autocorrelation. All later linear terms are $`O(t^{3e_r})`$. This proves strict improvement on $`K`$, with slack elsewhere at integer lags.

### Controlling the intervals

Now assume (2). We need the same color separation at aligned shifts and enough control of the first variation arbitrarily near both ends of each interval. A grid depending on $`t`$ permits both.

Start with $`l=d-o`$ on the left halves and $`r'=d+o`$ on the right, where $`o=t\tau u`$. Choose a fixed $`\tau>0`$ small enough that both vectors have the prescribed signs with magnitudes at least half those of $`d`$. This is possible by the support condition in (2). With $`0\le h\le1`$ and $`\rho=\min(h,1-h)`$, the first variation at $`k+h`$ is
```math
(1-h)B_d(k)+hB_d(k+1)+\rho H_k\cdot o .
\tag{5}
```
This follows by integrating the shifted colors on the initial and terminal portions of each cell. [Half-cell formula](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell)

Choose $`\gamma=t^{2e_q+1}`$. Leave the first and last $`\gamma`$ of each cell unchanged from (5). Partition the rest of the left half into shells $`[s,2s]`$ starting with $`s=\gamma`$ and doubling up to $`2s=1/2`$. Divide each shell into $`N`$ equal periods for a large fixed integer $`N`$. On the first half of each period keep twice $`l`$ on red cells only. On its reflection into the right half keep twice $`r'`$ on blue cells only. On the second half and its reflection interchange the selected colors. Write $`w`$ for the resulting change. The two half means remain $`l,r'`$. The midpoint-even vectors on the new pieces are $`d\pm\sigma o`$ in $`S_R`$ by (2). The odd vectors are up to sign their products with $`\sigma`$, hence belong to $`O`$ by (1).

At integer contacts the linear part is unchanged. On the separated portion only same-color pairs contribute to $`A_w`$, and each such pair contributes at least $`(1-2\gamma)d_i d_{i+k}/2`$ by the magnitude bound. The two end portions cost at most $`O(\gamma t^2)=o(t^{2e_q})`$. Thus the argument after (4) still gives strict improvement at every original integer contact. Each knot with $`B_{d_0}(k)\lt0`$ has a margin at least a positive constant times $`t`$.

At an offset $`h`$, changing from (5) to the new shape causes an error at most $`C t\rho/N`$ in the first variation, for a constant independent of $`t,N`$. Indeed each shifted color cuts each cell at most once, at $`h`$ or $`1-h`$. The primitive of the change from the two half means vanishes at period ends. At either cut the containing period has length at most $`\rho/N`$, or the primitive is zero.

For fixed $`N`$ the whole shape has supremum norm $`O(t)`$ and total variation $`O(t(1+p))`$ including the extension by zero. Hence $`A_w`$ is Lipschitz with constant $`O(t^2(1+p))`$, by bounding the integral norm of a translation difference by total variation times displacement. Its deviation from interpolation at the two neighboring integers is $`O(t^2(1+p)\rho)`$.

It follows that the new overlap on each unit interval is the interpolation of its new endpoint values plus
```math
t\tau\rho H_k\cdot u + O(t\rho/N)+O_N(t^2(1+p)\rho).
```
If both endpoints are in $`Z`$, the displayed main correction is strictly negative inside by (2). On every other interval at least one endpoint has a margin of order $`t`$ or a fixed original slack, giving at least a constant times $`t\rho`$ of interpolated margin. First decrease $`\tau`$ if needed on these latter intervals, using the leading slopes of $`d_0`$. Then take $`N`$ large enough, and finally $`p`$ large enough. The peak falls strictly throughout. The changes point inward and tend uniformly to zero, so the box holds.

### Nonnegative weights on the varying grids

A uniform reserve on a very fine grid may give too little weight at a particular distance. Instead, for **any** $`0\le s\lt1`$,
```math
\sum_{j=0}^{L-1}V_{j+s}=n\sigma .
\tag{6}
```
Indeed at each phase the forward terms see each cell to the right exactly once, and the backward terms see each cell to the left exactly once. A term in the starting cell contributes zero. This argument holds away from finitely many cuts.

The [even masks](cell-transfers.md#applying-exchanges-on-part-of-every-cell) and [odd masks](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) give a signed distance expansion $`\sum_s c_s V_s=w`$ with $`\sum_s |c_s|=O_N(t(1+p))`$. Indeed choose fixed linear right inverses on the two native spans. Each piece and its reflection have vectors of size $`O(t)`$. Multiplying each basis vector by a reflected pair of interval masks with equal or opposite signs costs a bounded coefficient sum independent of the cuts, by subtracting two of the cited mask formulas. There are $`O_N(1+p)`$ pieces.

For each positive coefficient $`c_s`$ allocate $`c_s`$ to **every** distance in (6) with the same fractional part as $`s`$. The total direction allocated is $`n\sum_s(c_s)_+`$ times $`\sigma`$, a fraction less than one for large $`p`$. Fill the remainder to $`\sigma`$ using (6) with offset zero. Subtract the signed coefficients. This gives nonnegative weights for $`\sigma-w`$ and so produces the complement of $`a+w`$ by a single ordinary combination. The null distance can be discarded. All cuts are rational. This completes the proof.

## An exact alternative at arbitrary distance ranks

There is also a test with quadratic inequalities that does not require (1). It concerns the same notion of small change up to complementation. It unconditionally decides whether arbitrarily small changes can bring every original maximizing integer shift below the old maximum. Inactive knots need only retain their slack. It decides the real peak as well under the additional interval condition (8) below.

Let $`\mathcal P`$ consist of the pairs $`(s,o)\in S_R\times O`$ with $`o`$ supported on $`R`$ and $`0\le\sigma_i(s_i\pm o_i)\le1`$ for both signs at every cell. This is a compact polytope. Put
```math
Q_k(s,o)=A_s(k)+A_o(k),\qquad
b_\lambda(s)=\sum_{k\in K}\lambda_k B_s(k),\qquad
q_\lambda(s,o)=\sum_{k\in K}\lambda_k Q_k(s,o).
```
There are **no arbitrarily small changes that strictly lower the maximum over the original integer shifts** if and only if there is a probability $`\lambda`$ on $`K`$ satisfying, for every pair in $`\mathcal P`$,
```math
b_\lambda(s)\ge0,\qquad
b_\lambda(s)=0\ \Longrightarrow\ q_\lambda(s,o)\le0 .
\tag{7}
```
The quadratic test is confined to the zero face of the linear test. All spaces and inequalities are finite dimensional. The condition allows finite nonnegative measures on exchange distances in the impossibility direction.

### Proof at the integer knots

For $`t>0`$ let $`\mathcal C_t`$ be the convex hull of the vectors
```math
\big(t B_s(k)-t^2 Q_k(s,o)\big)_{k\in K}
\qquad ((s,o)\in\mathcal P).
```
These vectors are the contact changes averaged over reflected phases with values $`t(s-o),t(s+o)`$. Any exchange change $`v`$ in the box with $`\|v\|_\infty\le t`$ gives a member of this hull. Indeed by the [phase identities](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) the half sum and half difference of the reflected vectors divided by $`t`$ are in the required spans almost everywhere. This remains true under integration against any finite nonnegative measure on distances by Fubini, and after complementation since $`\sigma\in S`$. At integer shifts the two factors in the autocorrelation have the same phase, and averaging cancels the mixed terms. The convex hull is compact.

Conversely, a member uses at most $`|K|+1`$ pairs by Carathéodory's theorem. Give the pairs their indicated proportions in the first half and reflect into the second half, with the opposite odd sign. The mask expansion costs $`O(t)`$ in coefficient sum uniformly in the widths. Equation (6) therefore implements the complement by ordinary exchanges for all sufficiently small $`t`$. Inactive knots keep their slack. For strict inequalities the proportions can also be approximated by rational ones.

If some small $`t`$ gives no strictly negative vector, separation yields a probability $`\lambda`$ with $`b_\lambda(s)\ge t q_\lambda(s,o)`$ throughout $`\mathcal P`$. Applying this to arbitrarily small positive multiples of each pair forces $`b_\lambda\ge0`$, and equality gives the sign in (7).

Conversely assume (7). The distance to the zero face is bounded by a constant times $`b_\lambda`$ throughout the polytope. In a vertex decomposition replace every positive-cost vertex by zero. The sum of the weights replaced is bounded by the cost divided by the least positive vertex cost. If all costs vanish the estimate is immediate. The quadratic function $`q_\lambda`$ is Lipschitz on this compact set, so $`q_\lambda\le C b_\lambda`$ for some $`C\ge0`$. Thus for all small $`t`$ the weighted change is nonnegative throughout the hull. This proves the alternative.

### A sufficient interval condition for the same alternative

Suppose there is a finite probability distribution on $`\mathcal P`$ with means $`d=\mathbb E s`$, $`u=\mathbb E o`$ such that
```math
\begin{aligned}
&B_d(k)\le0 &&(k\in K),
\\ &\mathbb E Q_k(s,o)\ge0 &&(k\in Z_d=\{j\in K:B_d(j)=0\}),
\\ &H_k\cdot u\lt0 &&(k,k+1\in Z_d).
\end{aligned}
\tag{8}
```
At most $`2L+|K|+1`$ pairs suffice by preserving the means and the expected quadratics. If there are no contact edges, the zero pair works. Under (1) and (2) one can use the two reflected pairs from the color separation in (5), with $`d_0`$ in place of $`d`$ and $`\tau u`$ in place of $`o`$ in that construction. Each pair uses only one color in each phase, so all its aligned quadratics are nonnegative. Rescale into the polytope.

Under (8), failure of (7) implies arbitrarily small ordinary improvements of the **real peak**. To prove this we need a polynomial lower bound on the available margin at the integer contacts. Write
```math
D(t)=\max_{x\in\mathcal C_t}\min_{k\in K}(-x_k).
```
This is positive for $`t>0`$ by separation as above. It tends to zero at zero. Its graph is semialgebraic by [Tarski–Seidenberg elimination](https://doi.org/10.2307/1969640), since membership uses the bounded number of pairs above and polynomial inequalities, and optimality adds only quantifiers over real variables. Hence $`D(t)\ge c t^a`$ for some $`c>0`$ and positive integer $`a`$ near zero. Indeed the graph has empty interior and so lies in the zero set of the product of the nonzero polynomials in a quantifier-free description. At a point outside that zero set all signs would persist on a neighborhood. Remove factors of the second variable, using positivity. The resulting polynomial $`P(t,y)`$ has $`P(t,0)`$ nonzero as a polynomial. Its absolute value near zero is bounded below by a constant times a power of $`t`$, and is at most a constant times $`D(t)`$ by subtracting $`P(t,D(t))`$.

Use the distribution from (8) for the background. Make $`u`$ smaller by replacing each odd vector by its negative with a common probability slightly below one half. The means of the even vectors and all expected quadratics are unchanged. In (5) this makes the midpoint term small enough on edges with at least one strictly falling endpoint, while retaining a strict sign on every other contact edge.

Take $`t=2^{-p}`$ as before. Inside a central interval of fixed small width $`\beta<1/2`$ in each cell, realize a maximizing combination for $`D(t)`$ by reflected pieces. On the rest of the left half use the periods from the proof of (5), now allocating the background pairs in their given proportions within each period, scaled by $`t`$. Reflect with opposite odd signs on the right. For precision, stop doubling the shells at $`1/4`$ and use $`N`$ equal periods between $`1/4`$ and the central interval. On the two outer strips of width $`\gamma=t^{a+1}`$ use the background half means $`t(d\mp u)`$ directly.

At integer contacts this gives the convex mixture with weights $`1-\beta,\beta`$ up to error $`O(\gamma t^2)`$, since only the outer strips change the background quadratic average. The background average is nonpositive for small $`t`$ by (8). The central gain is at least $`\beta D(t)`$, so every integer contact falls strictly. Each endpoint with $`B_d(k)\lt0`$ retains a margin at least a constant times $`t`$ for small fixed $`\beta`$.

Compared to interpolation of the new endpoint values, the deviation is now
```math
t\rho H_k\cdot u+O(t\rho/N)+O(\beta t\rho)+O_N(t^2(1+p)\rho).
```
For the new central error, replacing the background half means there changes the first variation by $`O(\beta t)`$. When $`\rho\lt1/4`$ neither cut meets the central interval. The change is then exactly its value at the nearer integer, so the deviation from its own interpolation is $`O(\beta t\rho)`$. For larger $`\rho`$ the uniform bound suffices. The period and translation estimates are the same as for (5), since each period has boundedly many pieces. Choose the odd scaling first, then $`\beta`$ small, $`N`$ large and $`p`$ large in that order. The previous interval argument applies, and the coefficient sum is again $`O_N(t(1+p))`$. Equation (6) gives ordinary exchanges. Rational approximations of the piece widths preserving the reflected pairing also work, by strict slack and continuity in integral norm of the resulting profiles and uniform continuity of their overlaps in that norm.

This proves equivalence under (8). If (8) fails, the integer alternative alone gives no positive conclusion on open contact intervals.

## An eight-cell restriction on a 34-cell word

Take the [earlier word](adjacent-contacts.md#four-consecutive-zero-slope-knots-on-a-34-cell-word) `1111101000010000001010001111111100`. Both distance ranks are 33, the peak count is eight, and every cell is an endpoint of a maximizing pair. In increasing order the contacts are
```math
K=(-15,-13,-12,-11,-10,-8,3,4,5,6,8).
```
Allow changes only on $`R=(4,6,15,17,18,19,28,30)`$. The restriction is on the changed profile measured from the original word, before any final complementation. This example concerns the mechanism of the test. Its initial ratio exceeds the known upper bound for the limiting minimum.

### Two rounds are needed

Give the inward amounts $`\sigma_i d_0(i)`$ and $`\sigma_i d_1(i)`$ on $`R`$ in the indicated order by
```math
(1,0,1,0,1,1,0,0),\qquad (9,1,4,13,3,1,1,4).
```
The first slopes on $`K`$ are $`(-1,-1,0,-1,0,0,0,0,-2,0,-1)`$. To verify the maximal support and all forced zeros, let $`v`$ be a balanced native vector with inward amounts $`x_i=\sigma_i v_i`$ on $`R`$, zero elsewhere. With
$`Z=(-12,-10,-8,3,4,6)`$ one has
```math
(2,1,2,1,3,2)\cdot (B_v(k))_{k\in Z}
=4x_6+x_{17}+x_{28}+5x_{30}.
```
Thus every weak first move has zero slopes throughout $`Z`$ and is supported on $`M_0=(4,15,18,19)`$. The only edge in $`Z`$ starts at 3. Taking $`u_{15}=-1,u_{19}=1`$ and zero elsewhere gives $`H_3\cdot u=-2`$ and satisfies (2).

Among $`Z`$ only 4 has a same-color pair within $`M_0`$. Removing it leaves five shifts, with second slopes $`(-1,0,-1,-1,-1)`$. The remaining shift $`-10`$ has the red pair $`18,28`$ now available. The second slope at the already removed 4 is **positive**, equal to 15.

No single fixed direction supported on $`R`$, even on an arbitrary subdivision, can improve the peak at all sufficiently small positive scales. Its means would have to be weak. The fixed signs then force the entire direction to vanish outside $`M_0`$. There is no pair at distance ten there, and the linear coefficient at $`-10`$ is zero. That overlap would stay exactly eight.

### No change constant on the native cells works at any amplitude

Use the notation $`x_i`$ above with $`0\le x_i\le1`$ and write $`\Delta_k=B_v(k)-A_v(k)`$ for the exact overlap change at a knot. Expansion using balance gives
```math
\begin{aligned}
\Delta_3
 &=-x_{18}+x_{19}+x_{28}+x_{15}x_{18},
\\ \Delta_4+\Delta_6
 &=x_6+x_{28}+3x_{30}-x_{15}x_{19},
\\ \Delta_4+\Delta_6+3(\Delta_{-12}+\Delta_{-8}+\Delta_3)
 &=4x_6+x_{28}-3x_{18}(x_6+x_{30})+3x_{15}x_{18}-x_{15}x_{19}.
\end{aligned}
```
Strict descent in the first line would force $`x_{19}\lt x_{18}`$. The second requires $`3x_{30}\lt x_{15}x_{19}\le x_{15}`$. Then the last line is nonnegative, since $`4-3x_{18}\ge1`$ and $`3x_{15}x_{18}-x_{15}x_{19}\ge 2x_{15}x_{18}`$. This contradicts strict descent.

### A path on thirds

In this case a fixed subdivision works with varying weights. Use the following rows of $`w`$ on successive thirds, zero elsewhere.
```math
\begin{array}{c|rrr}
 i & 1 & 2 & 3
\\ 4 & -1 & -2 & 0
\\ 15 & 1 & 2 & 0
\\ 18 & 0 & 0 & -3
\\ 19 & 2 & 0 & 1
\end{array}
```
Use $`a+t w+t^3 d_1`$. The means of $`w`$ are $`d_0`$. The first variation is strictly negative at every noninteger contact knot of the thirds grid. At 4 the leading decrease is $`2t^2/3`$. At $`-12,-8,3,6`$ the aligned autocorrelation of $`w`$ vanishes, and the second move gives a decrease with leading term $`t^3`$. At $`-10`$ there is exactly one pair in $`R`$, and the decrease is $`t^4+3t^6`$. In particular the slopes at that contact vanish at both orders used for the change.

The same $`w`$ also gives (8). Divide its entries by three to respect the unit cap. Take the reflected outer thirds as a pair with weight $`2/3`$ and the middle third paired with itself with weight $`1/3`$. The even mean is $`d_0/3`$ and the odd mean has $`H_3\cdot u=-2/9`$. The expected quadratics on $`Z`$ are the aligned products just checked, divided by nine.

The [checker](check_successive_moves.py) finds signed expansions for both changes on the thirds grid using the original word. At $`t=1/8192`$ it checks the nonnegative complementary coefficients, every fine height and every signed overlap. The uncomplemented peak occurs at $`-10`$ and the normalized improvement is $`(t^4+3t^6)/17`$. For all small enough positive $`t`$ the same expansions give ordinary weights by the uniform reserve. The negative leading terms and interpolation give the strict improvement.

Run `python3 -I -O -B check_successive_moves.py` here. The script also checks the two rounds, both linear combinations used in the native obstruction, the contributing pairs and 2,058 instances of (6). The general theorem is a written proof. There is no Lean claim.

**Scope and attribution.** The [first-order alternative](cell-transfers.md), [simultaneous weak vector, odd spans and same-color test](adjacent-contacts.md), [moving means](moving-cell-means.md) and [harmonic correction](harmonic-correction.md) precede this work. [Fang](https://hexagonmath.org/pdf/2612.00872v1) studies fixed parent means. [Ercan, Theorem 14.1](https://hexagonmath.org/2612.07534v1) gives a global minimax criterion using convex penalties. Here we use successively weaker sets of linear constraints at one binary word, a covering condition on the cells forced to remain fixed, and a subdivision that separates the two colors while retaining the interval inequalities. No spacing bound or upper restriction on the peak ratio is used. The interval condition and the exclusion of local obstructions in general remain issues for [the full problem](https://github.com/1337isnot1337/solved-conjectures/issues/1278).
