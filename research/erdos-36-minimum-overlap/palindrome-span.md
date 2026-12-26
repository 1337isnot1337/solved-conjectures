# Three consecutive maxima and the exchange span on palindromes in Erdős #36

**Partial theorems. Independent mathematical review pending.** The [earlier four-shift theorem](four-consecutive-shifts.md#proof-of-the-three-shift-exclusion) already gives a finite improving exchange whenever no four consecutive shifts maximize. Here we give explicit weights with **strictly negative first variation at every maximizing shift** when there is one triple or a reflected pair of triples and all other maxima are isolated. This works at arbitrarily small positive amplitudes with at most three distances, or two when the end colors match.

For palindromes we also study general runs. Let $`L=4p`$ with $`p`$ an odd prime. On a balanced palindrome whose two halves are not complementary, the ordinary integer distance columns span **every balanced palindromic change of cell heights**. This can hold even when pairing each distance with its reflection loses many directions.

Consequently, for these lengths **any strict first-order improvement of the cell heights** gives ordinary nonnegative exchanges lowering the full real peak. A weak improvement suffices if it is strictly inward everywhere or has strict slopes at the contacts hurt by the unit exchange. Complementary halves give an easy improvement directly. The remaining question is whether a suitable move always exists. Neither general exchange descent nor nonattainment is proved here.

[Problem and normalization](README.md) · [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2) · [Exact checker](check_palindrome_span.py)

## A triple on either or both signs

**Theorem.** Take any balanced binary word. Write $`C(k)=\sum_i a_i b_{i+k}`$ for its overlap at integer shift $`k`$, using zero extensions of the two colors on $`L=2n`$ cells indexed from zero. Call the integer shifts where $`C(k)=m=\max C`$ contacts. Assume all non-singleton runs of contacts are triples with the **same absolute center** $`j`$. Thus there is one triple or a reflected pair, and there can be arbitrarily many isolated contacts on either sign. Then a positive combination of at most three integer distances has strictly negative first variation at every contact and lowers the full peak at every sufficiently small positive amplitude. Two suffice for matching ends.

In fact, one may take the distances $`1,j`$ and possibly $`e=L-1`$. The proof is direct and does not use the rank theorem or a numerical bound on the minimum-overlap constant. It uses the [unit boundary formulas](cyclic-timing.md#checking-just-the-two-distances) and a bound on the slope of the center exchange at neighboring contacts.

Name the first cell red. Complementing a word interchanges the signs of the contacts and carries each exchange to the same exchange on the complement with the direction negated. Let $`V_s(i)`$ be the sum of $`a_u-a_i`$ over on-board neighbors $`u=i\pm s`$. Define
```math
 B_v(k)=\sum_i v_i(b_{i+k}-a_{i-k}),\qquad
 D(k)=2m-C(k-1)-C(k+1).
```
All changes are zero off board. Use $`D`$ here only at contacts. It vanishes in the interior of a run, is at least one at a run end and at least two at a singleton.

### A bound for a different distance

We reuse the [neighbor inequality](plateau-exchanges.md#an-integer-bound-from-all-maximizing-magnitudes), keeping the actual degrees of the endpoints.

For $`s>0`$ write $`h_s(i)`$ for half the number of on-board neighbors at distance $`s`$, and $`P_s f(i)=(f_{i-s}+f_{i+s})/2`$. For any signed contact $`k`$,
```math
 \begin{aligned}
 B_{V_s}(k)
 &\le 2(C(k-s)+C(k+s))
 \\ &\quad -2\sum_i h_s(i)(a_i b_{i+k}+b_i a_{i-k}).
 \end{aligned}
```
Indeed, use $`V_s=2(P_s a-h_s a)`$ in the first term and $`V_s=2(h_s b-P_s b)`$ in the second, both on board. Extend the two nonnegative product sums involving $`P_s`$ to all cells. Reindexing gives the claim. The subtracted term is at least $`2m`$ if $`s\le n`$, since each endpoint has an on-board neighbor. Thus the upper bound is at most $`2m`$ in this case, and at most $`4m`$ always. To attain either respective bound **both** $`k-s,k+s`$ must be contacts. At its own magnitude we have the stronger [diagonal bound](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s)
```math
 B_{V_{|k|}}(k)\le C(2k)-2m\le-m .
```

We will also use
```math
 C(t)-C(-t)=\sum_{i=0}^{t-1}(a_i-a_{e-i})\qquad(0\le t\le L).
```
The red autocorrelations cancel. In particular the difference is 1-Lipschitz. If consecutive positive magnitudes are both represented by contacts, they occur on a common sign. Otherwise this difference goes from at least one to at most minus one or conversely in one step.

### Directions and weights

Begin with $`v=V_1`$, except that for opposite ends and a single triple on the positive side take $`v=V_1+V_e`$. Write $`w=V_j`$. If $`B_v`$ is nonpositive at the centers and strictly negative elsewhere on the contacts, take
```math
 x=(4m+1)v+w .
```
All slopes are integers, so the preceding bounds make $`B_x`$ strictly negative at every contact.

**Opposite ends.** Put $`q_t=b_t+a_{e-t}`$. The [unit formulas](cyclic-timing.md#checking-just-the-two-distances) give, at contacts of the indicated signs,
```math
 \begin{aligned}
 B_{V_1+cV_e}(t)&=-2D(t)-q_{t-1}+(1-c)q_t,
 \\ B_{V_1+cV_e}(-t)&=-2D(-t)+c(2-q_t)\qquad(t>0).
 \end{aligned}
```
For a lone positive triple take $`c=1`$. All negative contacts are isolated, so their slopes are at most $`-2`$. For a lone negative triple take $`c=0`$ and the positive contacts are isolated. In either case the center slope is nonpositive and both ends of the triple are strict. For two triples, the difference formula at $`j-1,j,j+1`$ gives $`q_{j-1}=q_j=1`$. Taking $`c=0`$ makes both center slopes zero. At each positive end one of the two $`q`$ values is one, so their difference is at most one. All noncenters are strict. This proves the first prescription works in all three cases.

**Matching ends.** Use the [unit slope formula](run-propagation.md#the-propagation-step) at positive contacts,
```math
 B_v(t)=-2D(t)-(a_t-a_{t-1}),
```
and read the word backwards for negative contacts. Singletons have slope at most $`-3`$ and run ends at most $`-1`$. If there are two triples, their center slopes agree by the difference formula at $`j-1,j,j+1`$. It remains to handle center slope $`+1`$. At each center the cut drops from red to blue, so neither adjacent cut can drop. Thus the slopes at all run ends are at most $`-2`$.

Let $`\alpha`$ be the minimum of $`-B_w(k)`$ over the centers. We claim
```math
 B_w(k)\le 2\alpha-1\qquad\text{at every run end}.
```
If $`j\le n`$ then $`\alpha\ge m`$ and $`B_w(k)\le2m`$. Equality at $`2\alpha`$ requires $`\alpha=m`$, hence a contact of magnitude $`2j`$ by the diagonal bound. It also requires contacts at $`k\pm j`$, one of magnitude $`2j-1`$ or $`2j+1`$. By the common-sign observation a run would then contain magnitude $`2j`$. This is impossible since $`j\ge2`$ and the prescribed runs end at magnitude $`j+1\lt2j`$. If $`j>n`$ then $`\alpha\ge2m`$ since $`2j>L`$. Attaining $`4m`$ would again require a contact of magnitude at least $`2j-1>L`$. This proves the claim by integrality.

Use the explicit direction
```math
 x=(4\alpha-1)V_1+4V_j .
```
The slopes are at most $`-1`$ at the centers and $`-2`$ at run ends. At isolated contacts $`B_w\le2\alpha`$, so the slopes are at most $`-4\alpha+3\lt0`$.

### Passing to all real shifts

Each direction is balanced and inward since it is a nonnegative combination of exchanges. Put $`M=\max_i |x_i|`$. For instance take $`\epsilon=1/(4L(1+M)^2)`$. The new red heights $`a+\epsilon x`$ stay in the box. At integer lags the exact change is
```math
 \epsilon B_x(k)-\epsilon^2\sum_i x_i x_{i+k}.
```
At contacts the linear drop is at least $`\epsilon`$ and the quadratic error is at most $`\epsilon^2 L M^2\lt\epsilon`$. At inactive knots the initial slack is at least one and the total error is at most $`2\epsilon L M+\epsilon^2 L M^2\lt1`$. Interpolation handles every real lag. This excludes finite attainment in the [continuous formulation](https://arxiv.org/abs/1609.08000).

The [checker](check_palindrome_span.py) replays the directions, the box, and all signed lags for qualifying balanced words through 20 cells, up to complementation. This tests the explicit weights. The [earlier scan through 26 cells](plateau-exchanges.md#exact-replay-and-the-remaining-case) already found improvements by search for the part of this sample with both signs represented.

## The two spans

Let $`L=2n`$, $`e=L-1`$ and let $`a`$ be a binary palindrome on cells $`0,\ldots,e`$ with $`n`$ red ones. Let $`b=1-a`$ on the board. Both are zero elsewhere. Set $`F_s(i)=a_{i+s}-a_i`$ when both cells are on the board, zero otherwise. Use the real spans
```math
 S=\mathop{\mathrm{span}}\{V_s=F_s+F_{-s}\},\qquad
 O=\mathop{\mathrm{span}}\{D_s=F_s-F_{-s}\},\qquad 1\le s\lt L .
```
By reflection, $`S`$ lies in the balanced symmetric space of dimension $`n-1`$ and $`O`$ in the antisymmetric space of dimension $`n`$. Balanced means sum zero. Write
```math
 W_d=1+z+\cdots+z^{d-1},\quad W=W_L,\quad
 A=\sum_i a_i z^i,\quad X=\sum_i x_i z^i,\quad Y=\sum_i a_i x_i z^i .
```

**Kernel identity, any length.** For symmetric $`x`$, orthogonality to $`S`$ is equivalent to
```math
 AX=WY. \tag{1}
```
For antisymmetric $`x`$ the same identity is equivalent to orthogonality to $`O`$.

Indeed, put $`s=e-t>0`$. The dot product with the corresponding column is the sum over $`0\le i\le t`$ of $`(x_i-x_{i+s})(a_{i+s}-a_i)`$ for $`V_s`$, or $`(x_i+x_{i+s})(a_{i+s}-a_i)`$ for $`D_s`$. Either becomes
```math
 \sum_{i=0}^t (x_i-x_{t-i})(a_{t-i}-a_i)=2[z^t](AX-WY).
```
At $`t=e`$ the right side is zero by symmetry of $`a`$. The higher coefficients follow by reversal with the sign of $`x`$.

Constants satisfy (1). After removing the mean, Fourier inversion on the $`L`$ cells shows that $`x`$ is a combination of $`\zeta^{-i}`$ for the nontrivial $`L`$th roots $`\zeta`$ with $`A(\zeta)=0`$. Indeed $`W`$ vanishes there and at every other nontrivial frequency. A symmetric $`x`$ has no alternating component since $`e`$ is odd. These are the frequency restrictions from the [cyclic columns](run-propagation.md#when-the-odd-cuts-are-available). Identity (1) also uses the ends of the board.

### A test at other lengths

A simple elimination is available before computing any ranks. Put $`J_c=a_c-a_{c-1}`$ for $`1\le c\lt L`$. Multiplying (1) by $`1-z`$ gives
```math
 \sum_{1\le c\le i}J_c(x_{i-c}-x_i)=0\qquad(0\le i\lt L).
```
Suppose $`d>0`$ frequencies remain possible after removing the mean. On a run of constant color starting at $`\ell`$, each mode $`\zeta^{-i}`$ is multiplied by the same factor throughout the run,
```math
 \sum_{1\le c\le\ell}J_c(\zeta^c-1)
 =(1-\zeta)\sum_{i\lt\ell}(a_i-a_\ell)\zeta^i .
```
If the run has length at least $`d`$, independence on $`d`$ consecutive indices by the Vandermonde determinant removes every frequency with a nonzero factor. Repeat with the smaller list. An empty list proves full rank in the relevant space.

## Four times an odd prime

**Theorem.** Suppose $`L=4p`$ for an odd prime $`p`$, and $`a_{i+2p}=1-a_i`$ fails for at least one $`0\le i\lt2p`$. Then
```math
 \dim S=2p-1,\qquad \dim O\ge 2p-1 .
```
If $`\Phi_p`$ does not divide $`A`$, then $`\dim O=2p`$. Here $`\Phi_r`$ is the cyclotomic polynomial of order $`r`$.

### Possible frequencies

We use irreducibility of the cyclotomic polynomials over the rationals. Reflection gives $`\Phi_2\mid A`$. Order four is impossible since $`\Phi_2(1)\Phi_4(1)=4`$ does not divide $`A(1)=2p`$.

Order $`4p`$ is also impossible. Otherwise
```math
 \Phi_{4p}=\frac{1+z^{2p}}{1+z^2}=\sum_{j=0}^{p-1}(-z^2)^j
 \quad\text{divides}\quad
 \sum_{i=0}^{2p-1}(a_i-a_{i+2p})z^i .
```
The quotient has degree at most one unless the difference is zero. Thus the differences alternate within each parity. Reversal of the first half negates them and interchanges the parities. If they all vanish, the first half is an even-length palindrome of odd mass $`p`$, impossible. Otherwise all differences have absolute value one, giving complementary halves.

Orders $`p`$ and $`2p`$ cannot both occur. Order $`p`$ requires
```math
 \sum_{j=0}^3 a_{i+jp}=2\qquad(0\le i\lt p)
 \tag{2}
```
by reducing $`A`$ modulo $`z^p-1`$ and using $`\Phi_p=W_p`$ and the total mass. Order $`2p`$ together with order two gives $`1+z^p\mid A`$, so the alternating sum in (2) is zero. Together these force exactly one red cell in each pair of cells $`2p`$ apart.

### Order twice the prime present

Consider any mean-zero solution of (1) of either symmetry. The only possible orders are $`2p`$ and two. Thus $`x_{i+p}=-x_i`$ on the cyclic board. Put $`A=(1+z^p)A_0`$ and $`X=(1-z^p)(1+z^{2p})X_0`$ where $`X_0`$ is the polynomial of the first block of length $`p`$. By (1),
```math
 W_pY=(1-z^p)A_0 X_0,\qquad Y=(1-z)A_0 X_0 .
```
The alternating sums for $`a`$ vanish, so $`Y`$ is zero modulo $`z^p-1`$. As $`W_p`$ divides neither $`1-z`$ nor $`A_0`$, the second identity implies $`W_p\mid X_0`$. Hence $`x`$ is constant on blocks, alternating in sign. If nonzero, rescale the first block to one. Then $`Y=(1-z^p)A_0`$. Comparing $`A+Y=2A_0`$ and $`A-Y=2z^p A_0`$ shows that the first two blocks are identical. This contradicts the odd mass of the first half. Both spans therefore have full rank in this case.

### Prime order present

First exclude the alternating component from consideration, so $`x`$ has period $`p`$. Write $`X=(1+z^p+z^{2p}+z^{3p})X_0`$ as before. Now
```math
 Y=(A/W_p)X_0,\qquad Y\equiv 2X_0\pmod{z^p-1}
```
by (1) and (2). If $`x\ne0`$ has mean zero, $`X_0`$ is nonzero at some primitive $`p`$th root by Fourier inversion. At that root $`A/W_p=2`$. This last polynomial has rational coefficients even if $`x`$ is real. Irreducibility gives
```math
 W_p^2\mid A-2W_p.
```
Write $`A-2W_p=(z^p-1)H`$ using (2). Then $`W_p\mid H`$. Modulo $`z^p-1`$ the coefficients of $`H`$ are
```math
 h_i=a_{i+p}+2a_{i+2p}+3a_{i+3p}\qquad(0\le i\lt p),
```
by expanding $`(z^{jp}-1)/(z^p-1)`$. They must all be equal. Reflection gives $`h_{p-1-i}=6-h_i`$, so all are three. The two occupied positions in each column of (2) must be $`\{0,3\}`$ or $`\{1,2\}`$ in block indices. Again the halves are complementary.

This proves that projection onto the alternating component is injective on mean-zero solutions in this case. It vanishes on the symmetric space, proving both dimension bounds.

### Only order two present

The alternating vector is the only possible mode. For $`x_i=(-1)^i`$, (1) reads $`(1-z)A(z)=(1+z)A(-z)`$. Comparing odd coefficients gives $`a_{2i+1}=a_{2i}`$ for every pair, impossible since the first half has odd mass. This finishes the proof.

## Consequences for actual descent

Put $`[v,w]_k=\sum_i v_i w_{i+k}`$ using zero extensions, $`C(k)=[a,b]_k`$, $`m=\max C`$ and $`K=\{k:C(k)=m\}`$. With $`\sigma=b-a`$, a balanced inward move $`d`$ has $`\sigma_i d_i\ge0`$. Its slopes are
```math
 B_d(k)=[d,b]_k-[a,d]_k .
```
At amplitude $`t`$ the exact overlap change is $`tB_d(k)-t^2[d,d]_k`$. Strictly negative slopes on $`K`$ suffice by finiteness and linear interpolation between integer knots. A balanced box profile with smaller peak excludes attainment by this partition in the [continuous problem](https://arxiv.org/abs/1609.08000).

For every palindrome, $`B_\sigma(k)=L-|k|-4m`$ on $`K`$. If $`m\ge n/2`$ this is strictly negative since zero never maximizes. The identity $`\sum_{s=1}^e V_s=n\sigma`$ realizes the move directly. In particular complementary halves give $`C(n)=n/2`$ and are covered.

For any palindrome with $`\dim S=n-1`$, averaging an inward move with its reflection preserves balance and inward signs, and averages the slopes at opposite contacts. Thus any strict first-order improvement can be taken symmetric and written $`x=\sum_s c_s V_s`$. Use weights
```math
 \frac1n-t c_s\ge0
```
for sufficiently small positive $`t`$. Applied to $`a`$ they give $`b-tx`$, the on-board complement of $`a+tx`$. Complementation reflects lags and preserves the real peak.

The following two weaker tests use earlier results in this campaign. Suppose $`m\lt n/2`$ and a balanced inward $`d`$ satisfies $`B_d\le0`$ on $`K`$. The same symmetrization applies in each test.

* If $`B_d`$ is strictly negative wherever $`B_{V_1}>0`$ on $`K`$, use [propagation from the two ends](run-propagation.md#the-propagation-step). Name the end color red, interchanging colors and negating the move if necessary. Add a small positive multiple of $`V_1`$. The direction now moves both sides of every color change and has strict slopes at all noninterior contacts. The opposite curvature condition is automatic by symmetry. The propagation operator preserves symmetry and balance. Every iterate is therefore in $`S`$, so the resulting strict improvement is ordinary. One can also start from the [odd-cut scalar test](run-propagation.md#a-scalar-test-on-even-shifts) when it passes, without requiring the odd cuts to belong to the cyclic span.
* If $`d`$ is strictly inward everywhere, apply the [forward difference criterion (5)](forward-exchanges.md#linear-tests-giving-ordinary-exchanges). Its support requirement is automatic. On each interval between consecutive contacts the opposite counts agree, so $`u=\sum_s D_s`$ satisfies $`H_k\cdot u=2m-n\lt0`$ by the [half-cell identity](adjacent-contacts.md). This gives ordinary exchanges, allowing fractional distances.

### A necessary condition for failure

For these full symmetric spans a failure of ordinary descent requires **one probability** $`\lambda`$ on the positive contacts with all the following properties. Write $`\sigma_i=0`$ off board.
```math
 \begin{aligned}
 g_i&=\tfrac12\sum_j\lambda_j(\sigma_{i-j}+\sigma_{i+j}),
 &\max_{a_i=1}g_i&\le\min_{a_i=0}g_i,
 \\ \sum_j j\lambda_j&\lt L-4m,
 &\sum_{j:B_{V_1}(j)>0}\lambda_j&>0 .
 \end{aligned}
```
Indeed, every balanced inward direction is a nonnegative sum of transfers from one red cell to one blue cell. Use as the rows of a matrix the contact slopes of each transfer averaged over signs, one row per positive contact. A probability with nonnegative weighted slopes on every transfer gives precisely the separation of $`g_i`$ displayed above.

For any prescribed list of rows, a nonnegative combination of columns weakly decreasing every row and strictly decreasing the listed ones can be rescaled to decrease those by at least one. By Farkas' lemma, failure gives a separating probability charging the list. Averaged slopes are enough since one can reflect and average the direction. Apply this with the list of contacts hurt by $`V_1`$. The first weak test gives the positive-mass conclusion. For the second test, a strictly inward weak move can be rescaled to be $`\sigma`$ plus an inward balanced move and conversely. Failure now gives a separating probability with strictly positive weighted slope on $`\sigma`$, which gives the mean bound. Average these two probabilities. Both have nonnegative weighted slope on $`\sigma`$, so both strict conclusions persist. This condition only screens first moves. Such a probability need not obstruct nonlinear descent.

## A concentration bound on palindromes

**Theorem.** On a balanced palindrome of any length, suppose a nonnegative combination of integer columns has slope at most $`b_0>0`$ at one positive contact $`j`$ and at most $`-2b_0`$ at all the other positive contacts. Then some nonnegative combination has strictly negative slopes at every contact. Apart from the starting combination we need only the uniform direction and the columns at the positive contacts.

We prove a restriction on the concentration of any obstruction. Test just the uniform direction $`\sigma`$ and the columns at the positive contacts. If a probability $`\lambda`$ on the positive contacts makes every one of these weighted slopes nonnegative, then
```math
 \lambda_j\lt 2/3 \quad\text{at each positive contact }j .
 \tag{3}
```
The general claim follows by finite minimax after adding the starting combination. Its average slope would be at most $`(3\lambda_j-2)b_0\lt0`$. All columns are symmetric, so the negative contacts are included. A small positive step preserves the box, and the real peak falls by interpolation.

### Why an atom of two thirds is impossible

Use the [unlike-neighbor counts](contact-averaging.md#a-test-on-the-cells) $`d_s(i)`$ at distance $`s`$ and write $`h_s(i)`$ for half the number of on-board neighbors at that distance. For a positive contact $`s`$ we have $`\sum_i d_s(i)=4m`$ since both signs maximize. Also $`V_s=\sigma d_s`$ entrywise. Averaging the two equal signed slopes gives
```math
 B_{V_s}(k)=\langle d_s,h_k-d_k\rangle .
 \tag{4}
```
A second useful bound for positive contacts is
```math
 B_{V_j}(k)+\langle h_j,d_k\rangle
 \le 2(C(k+j)+C(k-j))\le 4m .
 \tag{5}
```
Indeed, with $`P_j f(i)=(f_{i-j}+f_{i+j})/2`$, on the board we have $`V_j=2(P_j a-h_j a)=2(h_j b-P_j b)`$. Insert the first expression in $`[V_j,b]_k`$ and the second in $`-[a,V_j]_k`$. Average over signs. The subtracted terms give $`\langle h_j,d_k\rangle`$, and extending the two nonnegative product sums to all cells gives the right side of (5). This uses the same intermediate-cell count as the [earlier endpoint inequality](plateau-exchanges.md#a-necessary-condition-on-sums-of-maximizing-shifts).

Suppose $`\lambda_j\ge2/3`$. The uniform slope gives $`2j/3\le L-4m`$. We use $`n/m\lt8/3`$ from [White, Theorem 1](https://arxiv.org/pdf/2201.05704#page=2). Hence $`j\lt n`$. On the outer $`j`$ cells at each end, together denoted by $`E`$, we have $`h_j=1/2`$. Everywhere else on board $`h_j=1`$. Now (5) gives
```math
 B_{V_j}(k)\le 2m,\qquad
 B_{V_j}(k)=2m\ \Longrightarrow\ d_k=0\ \text{off }E .
```
Meanwhile $`B_{V_j}(j)\le-m`$ by the [diagonal bound](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s). Nonnegativity of the weighted slope forces $`\lambda_j=2/3`$ and equality at the diagonal and at each other contact of positive weight.

Here is what diagonal equality requires. In the middle, exactly $`2C(2j)`$ cells have $`d_j=1`$, since their two neighbors differ. Let $`r`$ count those with $`d_j=2`$. On $`E`$ the entries are zero or one with total $`4m-2C(2j)-2r`$. Thus (4) gives
```math
 -m=B_{V_j}(j)=C(2j)-2m-r .
```
Consequently $`r=0`$ and $`C(2j)=m`$. In particular $`\sum_E d_j^2=\sum_E d_j=2m`$, and $`L-2j\ge2m`$ because both signs at distance $`2j`$ maximize. Thus $`j\le n-m\lt5m/3`$.

Let $`\rho`$ be the conditional probability on the other contacts. Put $`d=\sum_k\rho_k d_k`$, $`h=\sum_k\rho_k h_k`$ and $`v=\sum_k\rho_k V_k`$. By equality off the diagonal, $`d`$ is supported in $`E`$ with sum $`4m`$. Three times the weighted slope of $`v`$ is therefore
```math
 \begin{aligned}
 0&\le 2\langle d,h_j-d_j\rangle+\langle d,h-d\rangle
 \\ &\le 8m-2\langle d,d_j\rangle-\langle d,d\rangle
 \\ &=10m-\sum_{i\in E}(d(i)+d_j(i))^2
 \\ &\le 10m-\frac{(6m)^2}{2j}\lt0 .
 \end{aligned}
```
Here we used $`h\le1`$ and then Cauchy–Schwarz. This proves (3), including the strict endpoint.

### An ordinary two-distance example

Take the first half below and append its reversal.
```text
1101111110011111010000010010000100
```
Every cell belongs to a maximizing pair. The positive contacts are $`4,15,16,17,21,34`$ at peak 15. The slopes of $`V_1`$ are $`(-10,-4,1,-7,-4,-18)`$ and those of $`V_{16}`$ are $`(6,-3,-23,-8,-12,-24)`$. Each raises one peak to first order. The combination $`a+(V_1+V_{16})/8`$ has peak $`956/64`$ at $`\pm4`$.

## Two examples with missing cyclic directions

Here $`p=17`$, $`L=68`$. Display the first half of each word, followed implicitly by its reversal. Both have peak 16. Every cell is in a maximizing red-blue pair. The uniform direction has positive slope at the shortest contact in each word.

```text
1101100011110011010111110010000000
1100110111101011110000100001000101
```

Write $`Q`$ for the change from swapping neighbors in the disjoint pairs starting at even indices. Write $`T`$ for the propagation operator in the first weak test. The following data are in increasing order of positive contacts.

* The first word has contacts $`2,8,10,13,14,15,16,17`$. At 16 the unit slope is $`+1`$. Start with $`d=3V_1-Q`$. Its slopes are $`(-27,-17,-32,-10,-1,0,-1,-18)`$. Put $`x=3d+Td`$. The resulting slopes are $`(-119,-41,-46,-30,-13,-2,-21,-34)`$.
* The second has contacts $`1,2,3,4,6,11,13`$. At 2 the unit slope is $`+1`$. Start with $`d=2V_1-Q`$. Its slopes are $`(-48,-4,0,-10,-28,-7,-7)`$. Put $`x=4d+Td`$. The resulting slopes are $`(-96,-64,-14,-16,-69,-18,-22)`$.

For the first word $`\Phi_{17}`$ divides $`A`$, and for the second $`\Phi_{34}`$ divides $`A`$. In each example the corresponding polynomial divides neither $`d`$ nor $`x`$. Every cyclic column $`V_s+V_{L-s}`$ vanishes at those roots. This proves that the displayed directions are unavailable in the cyclic span. We do not rule out other cyclic moves for these words.

Run `python3 -I -O -B check_palindrome_span.py` in this directory. The checker uses rational elimination on the ordinary columns to implement $`b-x/256`$ with nonnegative weights. It recomputes the exact peaks at every signed knot. They are $`1047966/65536`$ at $`\pm15`$ and $`1044918/65536`$ at $`\pm3`$ respectively. The cyclic, ordinary and forward-minus-backward ranks in both examples are 25, 33 and 34 respectively. The checker also tests (1) on symmetry bases for all 350 balanced palindromes of length at most 20. It checks the neighbor inequalities (4) and (5) on those boards, verifies the two-distance example, and checks the rank bounds on the 232 of these covered by the theorem. These finite checks illustrate the argument. They are independent of the proof for general $`p`$.
