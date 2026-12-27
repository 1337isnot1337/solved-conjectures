# Two adjacent tied intervals after the one-cell exchange

**Partial result for Erdős #36.** A [separate Codex review](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8100333008) checked the argument and replayed the verifier. This was an internal review. Suppose the two ends agree and the one-cell distance exchange has nonpositive first variation at every maximum. Make a small positive move at this distance. The following two hypotheses suffice to exclude attainment at the original word.

* Each surviving maximizing knot is the difference of two cells made fractional by the move.
* After identifying reflected intervals, all surviving unit intervals of maxima lie in a single interval of length two. There can be arbitrarily many isolated maximizing knots.

The proof handles the case where two consecutive midpoint rows are exact negatives. A separate deletion rule allows longer runs. We give sufficient conditions for ordinary nonnegative distance exchanges and explicit examples with every cell covered by maximizing pairs. We have no general proof that the required corrections belong to the distance spaces or that the two hypotheses always hold.

[Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2) · [Fang, Theorem 1, Proposition 2 and §4](https://hexagonmath.org/pdf/2612.00872v1#page=2) · [Exact checks](check_jump_intervals.py)

Fang proves the free-pair criterion for zero or one active edge, provides a second-order correction principle, and asks about several consecutive plateaus. Here we exploit the special form of the parent obtained by a one-cell exchange. The new steps are the choice of two coordinates at an extreme cut and the construction at a dependence of the two rows. We also give a [restriction for arbitrary fractional parents](#two-vanishing-rows-on-a-general-parent). Neither the general refinement question nor the minimum-overlap problem is settled.

## What survives the first move

Use a balanced binary word $`a`$ on $`L=2n`$ cells numbered from zero to $`e=L-1`$. Name the common end color red, with indicator $`a`$. For any profile $`f`$ write $`b^f=1-f`$ on the board. Extend both by zero. Put
```math
\begin{aligned}
[x,y]_k&=\sum_i x_i y_{i+k},\qquad C_f(k)=[f,b^f]_k,\qquad m=\max C_a,
\\ G^f_k(i)&=b^f_{i+k}-f_{i-k},\qquad B^f_x(k)=G^f_k\cdot x,\qquad A_x(k)=[x,x]_k .
\end{aligned}
```
Thus $`C_{f+x}=C_f+B^f_x-A_x`$. Overlaps at real shifts interpolate linearly. A balanced profile with values in the box and peak strictly below $`m`$ excludes attainment by this word via the [continuous formulation](https://arxiv.org/abs/1609.08000).

Write $`K=\{k:C_a(k)=m\}`$. Use internal jumps $`J_c=a_c-a_{c-1}`$ for $`1\le c\le e`$, zero elsewhere. Let $`I`$ be the support of $`J`$. The one-cell exchange $`V_i=J_{i+1}-J_i`$ has support $`M=I\cup(I-1)`$, is balanced and points strictly inward there. Assume $`B^a_V\le0`$ on $`K`$. Set
```math
 Z=\{k\in K:B^a_V(k)=A_V(k)=0\},\qquad
 E=\{j\ge1:\{j,j+1\}\subseteq Z\ \text{or}\ \{-j,-j-1\}\subseteq Z\}.
```
Our pair hypothesis is $`Z\subseteq M-M`$ and the short interval hypothesis is $`E\subseteq\{j,j+1\}`$ for some $`j`$.

For $`k\in K`$ put $`h=|k|`$, $`D=2m-C_a(k-1)-C_a(k+1)`$ and $`T_h=[J,J]_h`$. At positive contacts the [jump identity](jump-layers.md#slope-and-first-distance-to-an-interaction) gives
```math
 T_h=-D-J_h,\qquad B^a_V(k)=T_h-D.
```
At negative contacts replace $`J_h`$ by $`-J_{L-h}`$ by reversal. Hence $`T_h\le0`$ by integrality if $`D>0`$, and by hypothesis otherwise. Zero slope forces $`T_h=D=0`$ and the indicated boundary jump vanishes. Then $`h\ge2`$ since zero is not a maximum, and $`A_V(k)=2T_h-T_{h-1}-T_{h+1}\ge0`$ since both neighbors are contacts. Consequently for every sufficiently small $`t>0`$, the parent $`f=a+tV`$ has peak at most $`m`$, with equality precisely on the knots in $`Z`$ and between consecutive such knots.

## The two rows at an interval

With $`f`$ fixed, the odd and even rows at the interval starting at $`k`$ are
```math
 H_k(i)=b^f_{i+k+1}-b^f_{i+k}+f_{i-k-1}-f_{i-k},\qquad
 W_k=G^f_{k+1}-G^f_k .
```
For each label $`j\in E`$ put
```math
\begin{aligned}
 P_c&=(1-2t)J_c+t(J_{c-1}+J_{c+1}),
\\ R_j(i)&=P_{i+j+1}+P_{i-j},\qquad Q_j(i)=P_{i-j}-P_{i+j+1}.
\end{aligned}
```
On $`M`$ the pair $`(H_k,W_k)`$ is $`(-R_j,Q_j)`$ for an active interval starting at $`j`$, and $`(-R_j,-Q_j)`$ for one starting at $`-j-1`$. Indeed the full jumps of $`f`$ are $`P+\mathbf e_0-\mathbf e_L`$ and those of its blue complement are $`-P`$. The possible extra coordinate on a positive interval is $`i=j`$, excluded from $`M`$ by $`J_j=J_{j+1}=0`$. For a negative interval it is $`i=e-j`$, excluded by $`J_{L-j}=J_{L-j-1}=0`$.

If there is a vector $`u`$ supported on $`M`$ with $`R_j\cdot u>0`$ for every label then a refinement strictly lowers the peak. Indeed the pair hypothesis gives $`A_z>0`$ on $`Z`$ for any vector $`z`$ supported and strictly positive on $`M`$. Apply the [midpoint construction](moving-cell-means.md#an-exact-test-after-the-cell-means-move) with these two vectors, allowing arbitrary changes within the fractional cells. In brief, use opposite halves $`-u,u`$ to give negative slopes throughout the open intervals. Short pairs of opposite pulses in direction $`z`$, reflected with opposite sign, give arbitrarily large aligned autocorrelations with arbitrarily small primitive supported away from the ends. This keeps the interior slopes strict. Scale the resulting finite-grid direction down for the box and the knots with slack.

### Eliminating labels at the ends

A label $`j`$ uses the pairs of cuts in $`I`$ separated by $`j-1,j,j+1,j+2`$. It has at least one pair since each cell in $`M`$ abuts a cut and the pair hypothesis applies at magnitude $`j`$. With any nonempty set of labels left, take the leftmost cut $`c`$ in any of their pairs. At the two cells $`c-1,c`$ all backward terms vanish by minimality. The two entries of $`R_j`$ are
```math
 (P_{c+j},P_{c+j+1}).
```
This vector is nonzero as a polynomial exactly for incident labels. Indeed if both entries vanish identically their constant terms vanish, and then their linear coefficients force both outer jumps to vanish too.

Delete a sole incident label or two incident labels whose two vectors have nonzero polynomial determinant. One may use the rightmost cut instead by reversal, which reverses the coordinates and negates the rows. If this empties the set then all rows are independent for sufficiently small positive $`t`$. In any relation the two coordinates first force the deleted coefficients to be zero, and induction finishes. This proves the strict inequalities by surjectivity, with no bound on the number of labels.

Suppose exactly two labels $`j,j+1`$ are left and both are incident. Write $`v=c+j`$. The determinant is
```math
 P_v P_{v+2}-P_{v+1}^2 .
```
It vanishes identically exactly when the five jumps at $`v-1,\ldots,v+3`$ are all nonzero and alternate. To see this, if $`J_{v+1}\ne0`$ the constant term forces the three central jumps to alternate. The two outer polynomials $`P_v,P_{v+2}`$ must both be negatives of $`P_{v+1}`$ by the product identity and their constant terms, forcing the other jumps. If $`J_{v+1}=0`$, one of $`J_v,J_{v+2}`$ vanishes. If just one vanishes the linear coefficient forces that polynomial factor to vanish identically, so the middle polynomial would vanish too, contrary to incidence. If both vanish the middle polynomial is zero and both factors are nonzero by incidence. The converse follows by substitution.

## When two consecutive rows cancel

For a single label the elimination always works. For two consecutive labels, if the rows are independent at the chosen small $`t`$, we are done. Otherwise take $`c`$ from the left. Both labels must be incident and the determinant must vanish identically, taking $`t`$ sufficiently small to avoid isolated roots. Hence at $`c-1,c`$ the two rows are negatives with opposite, nonzero entries of magnitude $`1-4t`$ in each row. Dependence implies
```math
 R_j+R_{j+1}=0\quad\text{on }M .
```
The two even rows $`Q_j,Q_{j+1}`$ are independent there. They are negatives on the first two cells under consideration, but at $`i=v`$ their sum is $`2(P_c+P_{c-1})`$ by the displayed relation. Its constant term is nonzero since $`J_c\ne0`$ and $`J_{c-1}=0`$ by minimality, using the pair with $`v`$.

Take $`x=\mathbf e_{c-1}+\mathbf e_c`$. Both even rows kill $`x`$, and $`A_x(k)=0`$ on $`Z`$. We can choose $`y`$ supported and strictly positive on $`M`$ with
```math
 R_j\cdot y=0,\qquad N_j-N_{j+2}>0,\qquad N_h=[x,y]_h-[y,x]_h .
```
Indeed the backward partners of the two cells at distances $`j,j+2`$ lie outside $`M`$. An incident cut there would have distance between $`j-1`$ and $`j+3`$ from $`c`$, contradicting minimality. Thus the difference is
$`y_{v-1}+y_v-y_{v+1}-y_{v+2}`$. Increase $`y_{v-1}`$ to make it positive, then increase one of $`y_{c-1},y_c`$ to enforce the equality. These choices are disjoint since $`j\ge2`$.

On thirds of every cell use the mean-zero vector
```math
 h_i=x_i(1,-2,1)+\delta y_i(1,0,-1),\qquad \delta>0 .
```
Count in fine units, multiplying native overlaps by three. For a correction $`g_i=r_i(1,-2,1)+s_i(1,0,-1)`$ the two interior linear changes at outward distances $`l+1/3,l+2/3`$ are
```math
 Q_l\cdot r+R_l\cdot s,\qquad -Q_l\cdot r+R_l\cdot s .
```
This follows by taking the first and last thirds crossing a cell boundary in the backward and forward terms. The reversed interval has the same values in outward order. Hence all first variations for $`h`$ vanish on the active set, including the aligned knots by zero mean.

The aligned autocorrelations are $`6A_x(k)+2\delta^2 A_y(k)>0`$ on $`Z`$. For label $`l`$ the sum of the two interior autocorrelations is
```math
 -3(A_x(l)+A_x(l+1))-\delta^2(A_y(l)+A_y(l+1))+\delta(N_l-N_{l+1}) .
```
Indeed the two mixed coefficients of $`\delta`$ are $`2N_l+N_{l+1}`$ and $`-N_l-2N_{l+1}`$. Summing over both labels gives a strictly positive total for small enough $`\delta`$ by the choice of $`x,y`$. Count each label once even if both signs occur.

The four linear changes for $`g`$ range over the entire hyperplane of sum zero. Use $`r`$ for the two independent differences and $`s`$ for the opposite sums. Prescribe each change to be the corresponding interior autocorrelation of $`h`$ minus the average of the four. Then
```math
 f+\eta h+\eta^2g
```
has strictly negative second-order changes at all active fine knots, including the aligned ones. Here $`r,s`$ are supported on $`M`$ and each native cell retains its mean. The box and all strict inequalities hold for sufficiently small positive $`\eta`$, by finiteness. Interpolation finishes the proof.

## When the improvement uses ordinary distances

Use the [distance spaces of the original word](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell). Write $`S`$ for the span of the forward plus backward exchanges, $`O`$ for the span of their differences, and restrict to vectors supported on $`M`$ by a subscript $`M`$.

* For the midpoint proof it suffices to find $`u,z`$ as above in $`O_M`$. There is a useful test at rank $`L-2`$, the largest possible for $`O`$ here since the longest column vanishes. Put $`\sigma=1-2a`$. Then $`O^\perp`$ has a basis $`\sigma,p`$ with $`p\cdot V=0`$. Indeed each opposite-color pair contributes the same entry at both ends to a difference column, giving $`\sigma\in O^\perp`$, and $`\sigma\cdot V>0`$. Each $`R_j\cdot V=0`$ by summing $`J_i(R_j(i-1)-R_j(i))`$ and using the evenness of $`[J,P]_k`$ in $`k`$. Consequently a linear combination of the rows annihilates $`O_M`$ exactly when on $`M`$ it is a multiple of $`p`$. Indeed it must be the restriction of an element of $`O^\perp`$, and testing against $`V`$ removes the $`\sigma`$ component. Thus independent rows stay independent if $`p`$ vanishes on $`M`$ or its restriction lies outside their span. For $`z`$ it suffices that the sums $`p_i+p_l`$ over red-blue pairs in $`M`$ either have both signs or are all zero. Choose strictly positive weights on all those pairs with weighted sum zero and add their endpoint indicators with these weights.
* In the dependent case it suffices that the two even rows remain independent on $`S_M`$, the odd row is nonzero on $`O_M`$, and there are $`x\in S_M,y\in O_M`$ with the properties used above. Explicitly, require both even rows to kill $`x`$, $`A_x=0`$ on $`Z`$, $`y>0`$ on $`M`$, $`R_j\cdot y=0`$ and $`N_j>N_{j+2}`$. Then choose $`r\in S_M,s\in O_M`$. The two-cell $`x`$ used in the unrestricted proof itself has nonzero sum and cannot belong to $`S`$.

In each case the even and odd parts have a signed distance expansion on the common subdivision of factor $`d`$. Reserve $`1/L`$ at every positive native distance below $`L`$ and $`1/(Ld)`$ at every positive fine distance below $`L`$ in native units. Together these give the complement direction. Subtract $`t`$ at distance one and subtract the signed corrections at sufficiently small scale. This gives ordinary nonnegative coefficients producing the complement of the improved profile. Complementation reflects shifts and preserves the peak.

## Two vanishing rows on a general parent

Let $`f`$ be any box-valued parent and $`F`$ its fractional cells. If $`H_k,H_{k+1}`$ both vanish identically on $`F`$ for $`k\ge1`$, then **none** of $`k,k+1,k+2`$ belongs to $`F-F`$. Reversal gives the negative version. The statement does not require balance or active intervals.

For this proof alone extend $`p=f`$ by zero on the left and one on the right, and put $`d_i=p_i-p_{i-1}`$. Then $`H_l(i)=-d_{i+l+1}-d_{i-l}`$ for $`i\in F,l>0`$. Suppose a fractional pair occurs and let $`u`$ be the least participating cell over the three distances. Its three backward partners are integral. Vanishing says $`p_{u+l}-p_{u-l}`$ is constant for $`l=k,k+1,k+2`$. Thus the three forward cells are fractional with equal values.

Take $`P\ge2`$ maximal with $`u+k,\ldots,u+k+P`$ fractional. At these cells the two equations read
```math
 d_{u+2k+p+1}=-d_{u+p},\qquad d_{u+2k+p+2}=-d_{u+p-1}\qquad(0\le p\le P).
```
The overlap gives $`d_{u+p+1}=d_{u+p-1}`$ for $`0\le p\lt P`$. The cells $`u-1,u-2`$ are integral by minimality, pairing with $`u+k`$. So $`\alpha=d_u\ne0`$ and $`d_{u+1}=d_{u-1}`$ is an integer of absolute value less than one. The jumps from $`u`$ to $`u+P`$ alternate $`\alpha,0`$. Hence $`P\le k+1`$, since the jumps at $`u+k+1,u+k+2`$ are both zero.

The cell $`w=u+P-1`$ is integral. Otherwise $`H_{k+1}(w)=0`$ equates the nonintegral jump at $`u+k+P+1`$ to the negative of the jump at $`w-k-1\le u-1`$. That jump is integral by minimality, pairing its two cells with $`w`$. The monotone walk from $`u-1`$ to $`w`$ therefore travels exactly one unit. If $`P`$ is even, the next jump is $`\alpha`$, impossible. If $`P`$ is odd, the upper jumps from $`u+2k+1`$ to $`u+2k+P+2`$ are the negatives of those from $`u`$ through $`u+P`$ followed by $`-\alpha`$. Their sum has magnitude greater than one, also impossible.

## A family requiring more than the odd correction at these means

The dependence occurs at genuine maxima. For any $`j\ge8`$ put
```math
 L=4j-2,\qquad c=j+3,\qquad v=c+j,\qquad d=c+2j+2.
```
Take red cells $`0,\ldots,c-1`$, the three singletons $`v-1,v+1,v+3`$ and the suffix from $`d`$ to the end. The suffix has length $`j-7`$, giving balance.

Negative lags have count at most $`j-4`$ since the prefix contributes nothing. For $`0\le k\le j-3`$ the count is at most $`k+3`$. At $`j-2,\ldots,j+3`$ it is exactly $`j+1`$. Indeed the prefix contributes $`k`$ less the respective losses $`0,0,1,1,2,2`$, and the singleton contributions are $`3,2,2,1,1,0`$. For $`j+4\le k\le 2j+2`$ the prefix image contains the three singletons, leaving at most $`c-3=j`$ blue partners. Beyond this range the part of its image before $`d`$ only shrinks. The singletons have stopped contributing.

At the six contacts the one-cell slopes are $`(-2,0,0,0,0,-1)`$. Indeed the cuts are $`c,v-1,\ldots,v+4,d`$ with alternating signs starting negative. At distances $`j-2,\ldots,j+3`$ their correlations are $`(-1,0,0,0,0,0)`$, by pairing contributions from the two ends. The autocorrelations of $`V`$ on the four zero slopes are therefore $`(1,0,0,0)`$. Exactly $`j,j+1,j+2`$ survive and each has a pair in $`M`$.

On the two cells beside each extreme cut, the two rows $`R_j,R_{j+1}`$ cancel by alternation in the middle. At a middle cell $`i=v+h`$, $`-2\le h\le4`$, their sum is
```math
 P_{d+h-1}+P_{d+h}+P_{c+h}+P_{c+h-1}=0
```
because the extreme jumps are isolated and opposite. The rows are nonzero. Thus the [necessary midpoint inequalities](moving-cell-means.md#an-exact-test-after-the-cell-means-move) are incompatible even allowing all odd vectors. The thirds construction strictly improves these same means. This separates the refinements at a prescribed parent. Other changes of means are allowed in the original problem.

### Nonnegative distance exchanges in the dependent case

Take $`j=9`$, so $`L=34`$. The binary word has peak ten at 7 through 12. After $`t=1/32`$ the only maximizing knots are 9, 10, 11. Use the following entries in order on $`M`$, zero elsewhere.
```math
\begin{aligned}
 M&=\{11,12,19,20,21,22,23,24,25,31,32\},
\\ x&=(0,0,3870,-146,-3891,4020,-3853,0,0,0,0),
\\ y&=(1,2,1,9,47,47,9,2,1,2,3).
\end{aligned}
```
Here $`x\in S_M`$, $`y\in O_M`$. Use $`\delta=1`$. The aligned autocorrelations on thirds are $`448,752,448`$. The four interior values are $`8571,-4891,-8245,16053`$, with average 2872. Thus two interior knots would rise without the second-order correction. Solve for $`g`$ in the stated spaces by rational elimination, with the off-support entries constrained to vanish. At $`\eta=2^{-22}`$ the final peak is below ten by more than $`8\cdot10^{-12}`$. The smallest ordinary weight in the checker's expansion is $`204095/213909504`$. The example concerns these fixed means. Some cells of this word are outside every original maximizing pair.

## Two ordinary implementations on halves

Both words below have every cell in a maximizing pair. Here $`t=1/32`$. For each, the checker gives an integer vector $`u\in O_M`$ strictly positive on $`M`$. Add $`(-u_i,u_i)/D`$ on the halves of cell $`i`$ of the parent. The checker expresses the complement of this profile using nonnegative coefficients on half-grid distances from the original binary word and checks every signed fine knot.

```text
10100011111111000010010001
100001001111101111110000000101
```

* On 26 cells $`Z=\{4,8,9,10,11,12,13\}`$. Cut 1 eliminates labels 11 and 12. Cuts 2, 3 and 6 eliminate 10, 9 and 8 respectively. The row rank on $`M`$ rises from four to five after the first move. In increasing label order $`32R_j\cdot u`$ gives $`(31,2,33,94,27)`$. With $`D=32768`$ the peak falls from six to $`6-15/2^{30}`$.
* On 30 cells $`Z=\{-6,10,11,12\}`$. Cut 1 eliminates both labels. The row rank on $`M`$ rises from one to two and $`32R_j\cdot u`$ gives $`(7,29)`$. With $`D=16384`$ the peak falls from seven to $`7-5/2^{28}`$.

Both odd spaces have rank $`L-2`$ and restricting the final rows to $`O_M`$ preserves their rank. From this directory run

```sh
python3 -I -O -B check_jump_intervals.py
```

The [checker](check_jump_intervals.py) also checks the local determinant on 58 incident patterns and the double-vanishing implication on all parents with values in $`\{0,1/2,1\}`$ of lengths three through nine. It verifies the family identities for labels 8 through 32 and constructs the full ordinary exchange on thirds at label 9, including every signed fine knot.
