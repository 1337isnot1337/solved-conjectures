# Lowering a tied run from its two ends in Erdős #36

**Partial theorem. Independent mathematical review pending.** On a palindromic word, suppose a mixture of cyclic exchanges includes distance one with positive weight. If the slopes are nonpositive at every maximizing shift and strictly negative at the ends of each maximizing run, another such mixture has strictly negative slopes everywhere on the maximizing set. This holds for runs of any length. A singleton counts as both ends.

More generally we allow changes of cell means that leave some cells fixed and need not come from a positive mixture. There is also a version for nonsymmetric words. The proof gives a correction for a boundary term involving the overlap at the **opposite** sign. On a palindrome, separating odd and even cuts gives a test with one real parameter and only even shifts to check.

In the [60-cell example](#four-exchanges-and-two-different-uses-of-parity), the only viable ratio of the two cut weights leaves **five consecutive zero slopes** on each sign and actually raises a maximum at every positive amplitude. Three applications of the correction suffice. On a different word no ratio works, but the same correction turns two cyclic distances into a strict improvement with four. Every cell in these examples belongs to a maximizing pair. We do not know how to obtain the required first move for every partition. Unrestricted descent, finite attainment and the value of the constant remain open.

## The test

Let $`a`$ be the indicator of the red cells of a balanced binary word on $`L=2n`$ cells from zero to $`e=L-1`$. Put $`b=1-a`$ on the board. Extend both by zero and put
```math
\begin{aligned}
[u,v]_k&=\sum_i u_i v_{i+k},\qquad C(k)=[a,b]_k,\qquad m=\max C,
\\ B_x(k)&=[x,b]_k-[a,x]_k,\qquad
\Delta C(k)=C(k-1)+C(k+1)-2C(k).
\end{aligned}
```
A contact is an integer shift with $`C(k)=m`$. It is interior if both neighbors are contacts. The exact overlap change for a change $`x`$ of red heights is $`B_x(k)-[x,x]_k`$. Step profiles interpolate overlaps linearly between knots. Strict descent at all contacts thus lowers the peak over all real shifts for a sufficiently small positive step. A balanced competitor in the unit box with a lower peak excludes finite attainment by this partition. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2)

Suppose the end colors agree and call that color red. Write
```math
 V_s(i)=\sum_{\substack{j=i\pm s\\0\le j\le e}}(a_j-a_i),\qquad
 M=\{i:V_1(i)\ne0\},\qquad S=\mathrm{span}\{V_s:1\le s\le e\}.
```
Thus $`M`$ consists of the cells on both sides of every color change. A balanced inward direction has sum zero and $`(1-2a_i)x_i\ge0`$ at each cell.

**Theorem.** Suppose there is a balanced inward direction $`d`$ such that

1. $`d_i\ne0`$ on $`M`$,
2. $`B_d(k)\le0`$ at every contact, and
3. every contact with $`B_d(k)=0`$ is interior and satisfies $`\Delta C(-k)\le0`$.

Then a balanced inward direction has strictly negative slopes at all contacts. For ordinary exchanges it suffices that $`d,Td,\ldots,T^r d`$ belong to $`S`$, for the operator below and $`r`$ the largest distance of a zero slope to the nearest strictly negative slope in its run. Use $`r=0`$ if there are no zeros. This span condition holds automatically if $`S`$ has dimension $`L-1`$.

The curvature condition is automatic wherever the opposite shift also maximizes. The theorem can start with $`V_1`$ when it has weak slopes and the curvature test holds at its zeros. More generally start with any balanced inward move having weak slopes at contacts and strict slopes wherever the one-cell slope is positive. Add a sufficiently small positive multiple of $`V_1`$. This gives conditions 1 and 2 and removes all noninterior contacts from the zero list, by the unit slope formula below. Only common zeros still need the curvature test.

## The propagation step

Let $`P`$ send one copy of each entry to each neighboring cell, keeping at the source any copy that would leave the board. Define
```math
 Tx=Px-(x_0+x_e)V_1 .
```
Both terms preserve zero total mass. At every interior contact,
```math
 B_{Tx}(k)=B_x(k-1)+B_x(k+1)
 -\begin{cases}
 x_e\Delta C(-k), & k>0,
 \\ x_0\Delta C(-k), & k\lt0 .
 \end{cases}
 \tag{1}
```
In particular the last term is nonpositive under condition 3 for an inward direction, since both endpoint entries are nonpositive.

To verify (1), take $`k=j>0`$ and write $`J_i=a_i-a_{i-1}`$ at the internal cuts, zero elsewhere. Unrestricted translation in both directions gives the sum of the two neighboring slopes by reindexing. In the linear form with coefficient $`b_{i+j}-a_{i-j}`$, keeping the two exterior copies at their sources adds
```math
 -x_0J_j+x_eJ_{L-j}.
```
The [unit boundary formula](monotone-runs.md#matching-end-colors) gives $`B_{V_1}(j)=2\Delta C(j)-J_j`$, strictly negative at any noninterior contact by integrality. At an interior contact subtracting $`(x_0+x_e)V_1`$ leaves a correction of $`x_e(J_j+J_{L-j})`$. But
```math
 C(j)-C(-j)=\sum_{i=0}^{j-1}(a_i-a_{e-i})
```
by cancellation of the red autocorrelation. Taking a second difference gives $`J_j+J_{L-j}=-\Delta C(-j)`$ here. Reversing the board proves the other sign.

Start with $`x=d`$ and replace $`x`$ by $`x+\epsilon Tx`$ for sufficiently small positive $`\epsilon`$, chosen anew each round. Every moving cell keeps its strict inward sign. At any remaining fixed cell, $`V_1`$ vanishes and every on-board neighbor has its color. Thus $`Px`$ has the inward sign there, possibly zero. This proves feasibility of the new direction. Strict slopes stay strict. At each remaining zero, (1) gives a weak decrease and makes it strict if either neighbor was strict. The new zeros are a subset of the old ones. Induction proves the claim in at most $`r`$ steps.

For the distance assertion, the direction after round $`h`$ is a linear combination of $`T^i d`$ for $`0\le i\le h`$. If the final direction is $`x=\sum c_s V_s`$, use the ordinary weights $`1/n-\eta c_s`$. For sufficiently small $`\eta>0`$ they are nonnegative. Since $`\sum V_s=n(b-a)`$, the new profile is exactly the on-board complement of $`a+\eta x`$. Complementing just reflects the lags. This proves the full real peak assertion with the original integer distances.

## Cyclic exchanges on a palindrome

Let $`U_s=V_s+V_{L-s}`$ for $`1\le s\lt L`$, with indices extended periodically and $`U_0=0`$. Thus $`U_n=2V_n`$. Write $`R`$ for the sum of the two neighboring translations on the circle. On a palindrome, $`U_1=V_1`$, each cyclic column is palindromic, and $`Px=Rx`$ on palindromic vectors. Direct expansion gives
```math
 RU_s=U_{s-1}+U_{s+1}-2U_1 .
 \tag{2}
```
Consequently any starting direction in the **real cyclic span** stays there. This proves the ordinary exchange claim without further span tests. If the starting mixture of cyclic columns is nonnegative with positive weight at one, it moves all of $`M`$. Equations (1) and (2) show we can keep the mixture nonnegative throughout. Only the coefficient of $`U_1`$ could receive a negative increment, and it stays positive for a sufficiently small step. No complementation is needed in this case.

For a palindrome this gives an equivalence. A nonnegative cyclic mixture has strictly negative slopes at all contacts for some weights if and only if there is a nonnegative cyclic mixture with weak slopes at all contacts and strict slopes at every **positive one-cell slope**. Necessity is immediate. For sufficiency first add a small positive multiple of $`U_1`$ and then propagate as above. The same equivalence holds within the real cyclic span for balanced inward directions.

## A scalar test on even shifts

Still on a palindrome, consider the direction $`O`$ that exchanges the two cells in each pair $`(0,1),(2,3),\ldots`$. It uses just the odd cuts. Write $`D_j=-\Delta C(j)`$ and put
```math
 W_j=2\sum_{i\ \mathrm{odd}} J_i J_{i+j}.
```
**Corollary.** Find one $`t>-1`$ such that at every **even positive** contact
```math
 -2D_j-J_j+tW_j\le0,\qquad
 \text{with strict inequality if }D_j>0 .
 \tag{3}
```
Then there is strict descent by a change of cell means. For ordinary exchanges it suffices that $`O`$ belongs to the cyclic span. Below we give a polynomial test for this, automatic for a board of length a power of two.

Indeed take $`d=V_1+tO`$. It gives weight one at even cuts and $`1+t`$ at odd cuts, so all cells of $`M`$ move strictly inward. From the [individual cut formula](jump-layers.md#slope-and-first-distance-to-an-interaction),
```math
 B_O(j)=\sum_{i\ \mathrm{odd}}J_i
 (J_{i-j}+J_{i+j}+\mathbf1_{i=j}).
```
At even $`j`$ this is $`W_j`$. At odd $`j`$ every pair of cuts separated by $`j`$ contributes once, so the value is $`\sum_iJ_iJ_{i+j}+J_j=-D_j`$. The last equality follows by summing over all cuts and comparing with the unit boundary formula. Thus at odd noninterior contacts the slope of $`d`$ is at most $`-(2+t)D_j+1\lt0`$.

At an odd interior contact we claim $`J_j=0`$. Write $`A(z)=\sum_{i=0}^e a_i z^i`$ and $`I(z)=\sum_{i=0}^e z^i`$. Reflection identifies $`C(j)`$ with the coefficient of degree $`e-j`$ in $`A(I-A)`$. Since $`A(z)^2\equiv A(z^2)`$ modulo two, subtracting adjacent coefficients gives
```math
 C(j+1)-C(j)\equiv a_j+a_{n-1-\lfloor j/2\rfloor}\pmod 2
 \qquad(0\le j\lt L).
 \tag{4}
```
Here the prefix sum in $`AI`$ loses $`a_{e-j}=a_j`$, and precisely one of the two degrees is even. At an interior contact both adjacent differences vanish. For odd $`j`$ the two half indices agree, giving the claim. For even $`j`$ the same argument gives $`J_{n-j/2}=-J_j`$. This proves that the odd interior slopes vanish. All noninterior slopes are strict by the preceding argument and (3). Reflection supplies both signs, so the theorem applies.

### When the odd cuts are available

Identify vectors with their coefficient polynomials. For a balanced palindromic vector $`v`$ to be in the cyclic span it is necessary and sufficient that $`v(\zeta)=0`$ wherever $`A(\zeta)=0`$ among the $`L`$th roots of unity. Necessity follows from the multipliers $`\zeta^s+\zeta^{-s}-2`$ of $`U_s`$ on $`A`$. For sufficiency take $`v/A`$ where defined, zero otherwise. This function is zero at one and real and invariant under inversion by the common reflection symmetry. Its inverse discrete Fourier transform is real and even. Pairing opposite terms and using the zero value at one expresses the function as a real linear combination of the indicated multipliers.

For $`v=O`$ this asks only that every root with $`A(\zeta)=0`$ and $`\zeta\ne\pm1`$ also satisfy $`A(-\zeta)=0`$. Indeed, with cyclic indices,
```math
 2O_i=U_1(i)+(-1)^i(a_{i+1}-a_{i-1}).
```
At a zero of $`A`$ the remaining term evaluates to $`(\zeta-\zeta^{-1})A(-\zeta)`$. If $`L`$ is a power of two, each root under consideration has order $`2^h`$ with $`h\ge2`$. It has the same minimal polynomial $`z^{2^{h-1}}+1`$ as its negative, by Eisenstein at two after translating by one. This proves the automatic case.

## Four exchanges and two different uses of parity

Use the original cells throughout. Each displayed word is balanced and every cell is covered by a maximizing pair. The [checker](check_run_propagation.py) verifies the overlap counts, solves for rational weights and evaluates all signed lags of the actual exchanges.

### A forced ratio that raises the peak

```text
111111000010010001010001100111111001100010100010010000111111
```

The peak is 14. The positive contacts are 2 and 3, the run from 5 through 11, and 15, 16 and 20. At 6 and 10 the slopes of $`V_1+tO`$ are $`1-2t`$ and $`-1+2t`$, forcing $`t=1/2`$. Set $`d=2V_1+O`$. At 9 we have $`B_d(9)=0`$ and $`[d,d]_9=-1`$, so every positive multiple of this first direction raises the peak.

Use the update $`x\mapsto 8x+Tx`$, starting at $`d`$. The positive zero slopes run from 6 through 10, then 7 through 9, then just 8, then none. The cyclic columns $`U_1,\ldots,U_{29}`$ have rank 29, the dimension of balanced palindromic vectors. For the final $`x`$, implement the complement of $`a+x/65536`$ by nonnegative ordinary weights as above. The peak is $`60128444990/4294967296\lt14`$, at $`\pm8`$.

### A longer run

```text
1111111100000010100000111001110000010100000011111111
```

The positive contacts at peak 12 are 3 through 12 and 14. Now the unit slope is positive at 8 and we use $`d=2V_1-O`$. Two updates suffice. Here the first 25 cyclic columns have rank 25. The complement of $`a+x/8192`$ has peak $`805284842/67108864\lt12`$ at $`\pm6`$.

### Incompatible ratios

```text
101111001111100000000110011000000001111100111101
```

The positive contacts at peak 11 run from 2 through 8. At 4 and 6 the slopes in (3) are $`4t`$ and $`1-2t`$, which cannot both be nonpositive. Instead start with $`d=2U_1+U_3`$. Its seven slopes in order are
```math
 (-27,-21,-8,0,0,-4,-8).
```
Since $`d_0=-2`$, (2) gives
```math
 8d+Td=14U_1+3U_2+8U_3+U_4 .
```
Adding this last combination divided by 64 to the original word lowers the peak to $`42998/4096\lt11`$.

### The opposite sign matters

On `1011011100000001101101` the peak is 5. With $`d=V_1`$, the zero slopes are $`-6,6,7`$ and at 7 the opposite curvature is $`-1`$. The ordinary columns have rank 18 out of a possible 21. Nevertheless the complement of $`a+(8d+Td)/128`$ is implemented by nonnegative ordinary weights and has peak $`81721/16384\lt5`$.

On `100011111010010001` the unit exchange also has weak slopes. Its slopes vanish at 6, 7 and 8 but $`\Delta C(-7)=1`$ and $`d_e=-1`$. Hence $`B_{Td}(7)=1`$. Dropping the curvature term from (1) would incorrectly give zero.

## Scope and checks

Run `python3 -I -O -B check_run_propagation.py` here. In addition to the examples the checker tests (1) on all coordinate vectors at every interior contact of balanced red-ended words through 14 cells, and the parity and odd-cut identities on balanced red-ended palindromes through 28 cells. These finite checks supplement the general proof.

The [transport argument](transport.md) used translated directions on a restricted set of surviving shifts in successive tests. The [monotone run proof](monotone-runs.md) treated palindromes when the unit slopes are weak. The change here is the correction in (1) and its iteration on all remaining zero slopes, even when some of them have positive unit slopes. This gives first-order descent on the native grid and the even-shift test (3). The examples test the construction at ratios above the best known upper bound.

For [issue #1278](https://github.com/1337isnot1337/solved-conjectures/issues/1278) the bounded comparison covered both permanent branches, earlier exchange notes and review records, and searches for first variations and palindromic partitions. [Ercan, Theorem 1.6 and section 13](https://hexagonmath.org/pdf/2612.07534v1) discusses contact intervals and palindromic approximation. The saturation alternative in Theorem 1.6 already holds on binary words. We found no prior resolution of the universal distance question in this comparison. No Lean verification or independent review of this argument is claimed.
