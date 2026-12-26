# Lowering tied peaks by weighting the jumps in Erdős #36

**Partial theorem. Independent mathematical review pending.** Suppose a balanced binary word has matching end colors and the one-cell exchange has nonpositive slope at every maximizing shift. If this word attains the limiting ratio, **a nonempty collection of distances between internal color changes must balance at every such change** in the sense below. Only distances giving interior maxima with exactly cancelling jump products may participate.

The proof constructs an improvement on the original cells if this balance is impossible. There is no limit on the number or lengths of the runs, no pairing assumption, and no restriction on the order of the colors seen from the other end of a run. For **ordinary distance exchanges** we give a span test. It holds at full native rank and also works on the three rank-deficient examples below. A version for opposite ends uses two explicit hypotheses in place of the one-cell test.

The [earlier jump argument](jump-distances.md) used same-color pairs at later stages and needed an interval test to control the real peak. Here we use products of two transfers next to jumps. A weight depending on the position of the jump accounts for a transfer that goes off the board. No separate interval test is needed. Existence of an improving exchange for every partition, finite attainment and the minimum-overlap constant remain open.

## Which distances must balance?

Take $`L=2n`$ cells, indexed from zero to $`e=L-1`$, with red and blue indicators $`a,b`$ of mass $`n`$ each. Name the first color red. Extend both colors by zero. Put
```math
 [x,y]_k=\sum_i x_i y_{i+k},\qquad C(k)=[a,b]_k,\qquad
 m=\max C,\quad K=\{k:C(k)=m\}.
```
A contact is a signed shift in $`K`$. It is interior if both neighbors belong to $`K`$. For $`1\le i\lt L`$ put $`J_i=a_i-a_{i-1}`$. Set $`J_i=0`$ elsewhere. Use
```math
 I=\{i:J_i\ne0\},\qquad
 E_j=\{(i,u)\in I^2:u-i=j\},\qquad
 T_j=\sum_{(i,u)\in E_j}J_iJ_u\quad(j>0).
```

Use the following list of positive distances $`j`$.

* At least one of $`j,-j`$ is an interior contact.
* $`E_j`$ is nonempty and $`T_j=0`$.

The test is to find real weights $`w_i`$ on $`I`$ such that
```math
 M_j(w)=\sum_{(i,u)\in E_j}J_iJ_u(w_i+w_u)\lt0
 \qquad\text{for every listed }j .
 \tag{1}
```
An empty list passes with zero weights. By separation, failure means there are numbers $`\lambda_j\ge0`$ on the list, of sum one, with
```math
 \sum_j\lambda_j J_i(J_{i-j}+J_{i+j})=0\qquad(i\in I).
 \tag{2}
```
Thus at each jump the incident weights connecting it to jumps of the same sign equal those connecting it to jumps of the opposite sign. The weight is shared by **all** pairs at a distance. A quick sufficient condition for (1) is that the graph of the listed pairs has no closed walk alternating between the two types of pair. Indeed on the positive-weight edges (2) allows continuation with the opposite type at every step. Repetition of a vertex with the same next type closes such a walk.

**Theorem.** With matching ends and weak one-cell slopes as above, (1) gives a balanced profile in the box with peak strictly below $`m`$ at **all real lags**. Thus (2) is necessary for finite attainment in this class. The [ordinary exchange test](#implementation-by-ordinary-exchanges) is sufficient to realize the decrease by nonnegative combinations of integer distances on the original coloring.

Here are the more general hypotheses for this conclusion. When calculating at a negative contact reverse the board and all vectors, including the order of the jump weights, so the calculation is at $`j=|k|`$ in that orientation. Keep the names of the colors. Jumps in the reversed orientation are $`-J_{L-i}`$ at $`i`$. Neither $`T_j`$ nor $`M_j(w)`$ changes.

1. $`T_j\le0`$ at every contact.
2. At an interior contact with $`T_j=0`$ require both $`a_0J_j=0`$ and $`b_e J_{L-j}=0`$ in the indicated orientation.

For matching red ends these two hypotheses together are equivalent to weak one-cell slopes. For opposite ends the second only removes the possibility of two cancelling boundary contributions. The first can also impose an extra restriction at a run endpoint.

## Slope and first distance to an interaction

For a change $`x`$ in red, the exact overlap change is $`B_x(k)-[x,x]_k`$, where
```math
 B_x(k)=G_k\cdot x,\qquad G_k(i)=b_{i+k}-a_{i-k}.
```
Use the balanced transfer $`D_c=\mathbf e_{c-1}-\mathbf e_c`$ across cut $`1\le c\lt L`$. At a positive magnitude in the chosen orientation,
```math
 B_{D_c}(j)=J_{c+j}+J_{c-j}
             +a_0\mathbf1_{c=j}+b_e\mathbf1_{c=L-j}.
 \tag{3}
```
This follows by subtracting adjacent entries of $`G_j`$, including the two zero-extension terms. The one-cell exchange is $`V_1=\sum_{i\in I}J_iD_i`$. At a contact put $`\ell_j=2m-C(j-1)-C(j+1)`$. Then
```math
 B_{V_1}(j)=2T_j+a_0J_j+b_eJ_{L-j}=T_j-\ell_j .
 \tag{4}
```
The second equality follows by summing the products of the full jumps of the two zero-extended colors at separation $`j`$, which gives $`\ell_j`$. Internal products give $`-T_j`$ and the two others contribute $`-a_0J_j-b_eJ_{L-j}`$. This is also the [half-cell identity](half-cell-range.md#two-neighboring-jumps-at-a-real-lag). With matching red ends only $`J_j`$ occurs. At a noninterior contact $`\ell_j\ge1`$ then gives $`T_j\le0`$. At an interior contact the slope is $`T_j=-J_j`$. This proves the equivalence in the statement.

Call a contact marked if $`E_j`$ is nonempty or at least one of the two boundary terms $`a_0J_j,b_e J_{L-j}`$ is nonzero. An unmarked contact is interior by (4). Define $`r(k)`$ to be the smallest distance from $`k`$ to a marked contact, including distance zero. This exists since the endpoints of every run are marked. Writing $`r=r(k)`$, all shifts at distance at most $`r`$ are contacts on the same sign, so
```math
 r\lt\min(j,L-j).
```
For $`r>0`$, no jump separation lies strictly between $`j-r`$ and $`j+r`$. Neither boundary term can occur in that open range.

## The layers of transfers

Let $`l=\min I`$ and $`h=\max I`$. In the original orientation use the first layer
```math
 X_1=\sum_{i\in I}J_i(1+\epsilon^3 w_i)D_i .
```
For $`2\le s\le1+\max_k r(k)`$ put
```math
 \alpha_s=\begin{cases}l&l\lt s,\\0&l\ge s,\end{cases}
 \qquad
 \beta_s=\begin{cases}h&L-h\lt s,\\L&L-h\ge s.\end{cases}
```
Use the following left and right weights, and define one vector $`Y_s`$ per layer.
```math
 \begin{aligned}
 f_s(i)&=i-\alpha_s+\theta(w_i-w_l),
 \\ g_s(i)&=\beta_s-i+\theta(w_i-w_h),
 \\ Y_s&=\sum_{i\in I}J_i\big(f_s(i)D_{i-s+1}+g_s(i)D_{i+s-1}\big).
 \end{aligned}
 \tag{5}
```
Omit every transfer whose cut is off the board, including cuts zero and $`L`$. Reversal interchanges the two weights at reflected jumps. Both $`J_i`$ and the basis transfer change sign, so (5) holds in either orientation. Finally set
```math
 X_s=\epsilon\delta^{s-2}Y_s\quad(s\ge2),\qquad
 x(t)=\sum_s t^s X_s .
 \tag{6}
```
Choose successively small positive $`\delta,\theta,\epsilon,t`$ in that order.

Each retained transfer in (5) has positive weight for small $`\theta`$. For example a retained left move has $`i\ge s`$ and $`\alpha_s\lt s`$. Write $`F_s`$ for the cells within distance $`s`$ of the opposite color, and $`F_0=\varnothing`$. These are the unions of the intervals $`[i-s,i+s-1]`$ about jumps $`i`$, restricted to board cells. Layer $`s`$ is supported on $`F_s`$ and moves every cell in $`F_s\setminus F_{s-1}`$ strictly inward. At a newly reached cell the contributing jumps are nearest ones, at their outermost offsets. There is no intervening jump so each contributes with the inward sign. This proves the box condition for small $`t`$, and balance follows from the transfers.

## The leading change at a contact

We show that the first nonzero change at $`k`$ is strictly negative at degree $`r(k)+1`$. At a marked contact (4) gives a strict first-order decrease unless $`T_j=\ell_j=0`$. In that case there are no boundary terms by hypothesis 2. The contact is marked by pairs and (3) gives $`B_{X_1}(j)=\epsilon^3 M_j(w)\lt0`$.

Fix an unmarked contact and write $`r=r(k)\ge1`$. In (3) a transfer in layer $`s`$ can only see pairs or boundary terms at magnitudes $`j\pm(s-1)`$. Thus slopes through layer $`r`$ vanish. For products $`[X_p,X_q]_j`$, the possible jump separations differ from $`j`$ by at most $`p+q-1`$ by the support intervals. All products through degree $`r`$ vanish as well.

### The weights on the first pairs

Write $`d_+=j+r`$ and $`d_-=j-r`$. For $`s=r+1`$ the pair contribution to $`B_{Y_s}(j)`$ is
```math
 \begin{aligned}
 P_s(\theta)={}&\sum_{(i,u)\in E_{d_+}}J_iJ_u(g_s(i)+f_s(u))
 \\ &+\sum_{(i,u)\in E_{d_-}}J_iJ_u(f_s(i)+g_s(u)).
 \end{aligned}
 \tag{7}
```
Indeed to reach a pair farther apart than $`j`$ we shift the left cut to the right or the right cut to the left. For a closer pair the two shifts point outwards.

For $`r\ge2`$, the very same expression with $`s=r`$ equals
```math
 -[V_1,Y_r]_j-[Y_r,V_1]_j .
 \tag{8}
```
Only the outermost entries can meet. For a farther pair the contribution from the cell immediately after $`i`$ and the cell $`u-r`$ is $`-J_iJ_u f_r(u)`$ before the minus sign. The sites $`i+r-1,u-1`$ give $`-J_iJ_u g_r(i)`$. For a closer pair the corresponding sites are $`i-r,u`$ and $`i-1,u+r-1`$, giving the second line. For $`r=1`$ the single square instead gives $`-[V_1,V_1]_j=T_{d_+}+T_{d_-}`$ since $`T_j=0`$.

**Why omitted transfers do not change (7) or (8).** For a farther pair both inward-facing cuts are available. If the left cut of a closer pair is unavailable, then $`i\lt s`$, with $`s\le r+1`$. Any jump earlier than $`i`$ would form with $`u`$ a separation strictly between $`d_-`$ and $`j`$, since the difference of jump positions would be at most $`i-1\lt r`$. Hence $`i=l`$ and (5) assigns this missing term weight zero. Similarly a missing right cut forces $`u=h`$ and has weight zero. This is why we change the origins $`\alpha_s,\beta_s`$ when the board cuts off a transfer.

With $`W_s=\beta_s-\alpha_s`$ this yields
```math
 P_s(\theta)=\sum_{\nu=\pm1}
 \left((W_s+\nu d_\nu)T_{d_\nu}
 +\theta\big(M_{d_\nu}(w)-(w_l+w_h)T_{d_\nu}\big)\right),
 \tag{9}
```
where $`M_j`$ is given by the formula in (1) at any distance. For a nonempty set of pairs the constant multiplier of $`T`$ is nonnegative because $`d_\nu\le h-l\le W_s`$.

In (8) this multiplier is **strictly positive** even for a closer pair. Equality would require $`d_-=h-l`$, $`l\lt r`$ and $`L-h\lt r`$. If $`a_0=1`$ in this orientation, the jump at $`h=d_-+l`$ marks a contact strictly inside the window. If $`b_e=1`$, the same holds for the boundary term at magnitude $`L-l=d_-+(L-h)`$. Either is impossible. In the remaining orientation the word starts blue and ends red. Its first red is at $`l`$ and its last blue at $`h-1`$, so $`j\le h-l-1`$, also impossible.

### Comparing the coefficients

The coefficient of degree $`r+1`$ is
```math
 B_{X_{r+1}}(j)-\sum_{p+q=r+1}[X_p,X_q]_j .
 \tag{10}
```
For $`r\ge2`$, divide by $`\epsilon\delta^{r-2}`$ and let $`\epsilon`$ decrease to zero at fixed $`\delta,\theta`$. Products with both indices at least two disappear. The limit is
```math
 P_r(\theta)+\delta B_{Y_{r+1}}(j).
 \tag{11}
```
If either outer value of $`T`$ is negative, (9) and strict positivity for (8) give $`P_r(0)\lt0`$. Choose $`\delta`$ sufficiently small and then $`\theta`$ sufficiently small. When $`r=1`$ and either value is negative, (10) itself has strictly negative limit by the square identity.

It remains to handle $`T_{d_+}=T_{d_-}=0`$. The boundary part of $`B_{Y_{r+1}}(j)`$ comes from (3). At each outer magnitude $`d`$ the terms are $`a_0J_d`$ and $`b_eJ_{L-d}`$, each multiplied by the corresponding weight in (5). These cuts are actually present, since their target is $`j`$ or $`L-j`$. At an interior contact both terms vanish by hypothesis 2. At a noninterior contact their sum is $`-\ell_d\lt0`$ by (4). Each is zero or minus one there, since both belong to $`\{-1,0,1\}`$. Thus if either outer contact is noninterior, the boundary part is strictly negative at $`\theta=0`$. All pair terms in (9) vanish at zero. This proves strict negativity of (11) for small $`\theta`$.

If both outer contacts are interior there are no boundary terms. At least one has a pair since some outer contact is marked. Equation (9) for either layer is then $`\theta(M_{d_+}(w)+M_{d_-}(w))\lt0`$. This proves the required sign in (11) as well.

For $`r=1`$ and both outer values of $`T`$ zero, (10) divided by $`\epsilon`$ tends to $`B_{Y_2}(j)`$ because $`X_1-V_1=O(\epsilon^3)`$. This slope has just been shown strictly negative, by the boundary term or by (1).

All choices can be common to the finitely many contacts. Taking $`t>0`$ sufficiently small now proves strict descent at all integer lags, since inactive knots have slack. Step overlaps interpolate linearly between consecutive integer lags. The strict decrease on the real line excludes attainment by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Implementation by ordinary exchanges

Let $`V_j(i)`$ sum $`a_t-a_i`$ over on-board neighbors at distance $`j`$. Let $`S`$ be the real span of the columns $`V_j`$, $`1\le j\lt L`$. Require
```math
 \sum_{i\in I}w_iJ_i D_i\in S .
```
For each $`s\ge2`$ used in (6), take the constant and linear coefficients of $`Y_s`$ in $`\theta`$ separately. For each coefficient find a member of $`S`$ that agrees

* on the cells outside $`F_{s-1}`$, and
* in its slopes at all original signed contacts $`k`$ with $`r(k)\ge s-1`$.

These are linear equations, automatic when $`S`$ has rank $`L-1`$. Replace the coefficients by these representatives. The first change on each cell and each relevant slope is unchanged. In a product at degree $`p+q`$ a correction supported on $`F_{p-1}`$ instead of $`F_p`$ can see only separations differing from $`j`$ by at most $`p+q-2`$. Thus every product through the leading degree at every contact is also unchanged.

Expand the resulting $`x(t)=\sum c_j(t)V_j`$ with coefficients tending to zero. Since $`\sum V_j=n(b-a)`$, the weights $`1/n-c_j(t)`$ at the integer distances are nonnegative for small $`t`$ and give the complement of the improved profile. Complementation reflects the lags. This uses the [ordinary complement identity](exchange-distances.md#all-real-distances-in-the-first-order-test).

## Checks and scope

Run `python3 -I -O -B check_jump_layers.py` in this directory. The [checker](check_jump_layers.py) uses exact integers and fractions. It keeps the word starting red from each pair related by a color swap. Of 125,476 balanced words through twenty cells, the counts are

| Ends | Satisfy hypotheses 1 and 2 | Also satisfy (1) |
|---|---:|---:|
| Matching | 56,515 | 56,515 |
| Opposite | 62,058 | 62,052 |

The checker solves for all listed responses equal to minus one. For the six unsuccessful systems it verifies an obstruction (2) with weights proportional to $`1,2,1`$ on three rows. For each success it checks either strict one-cell slopes directly or all coefficients through the first decrease in (6) at one explicit parameter choice. These counts concern profile changes. The maximum degree needed in this sample is three.

**Ordinary implementations.** Every cell of each of the next three words occurs in a maximizing pair. The distance ranks are 15, 18 and 27 respectively. Use $`\epsilon=1/64`$, $`\delta=1/4`$, $`\theta=1/16`$. The checker takes the representatives above by elimination in increasing distance order with free coefficients zero. It verifies each leading sign and also the entire finite exchange, including the nonnegative weights, the exact complementary heights, mass, box and peak over all signed shifts.

```text
100011111010010001
10000001111011111000
100000011111111011110010000001
```

Use jump weights in increasing position order.

| Cells | Weights | Parameter $`t`$ | Peak lag before complement | Leading change there |
|---:|---|---:|---:|---:|
| 18 | $`(0,14,-3,-22,14,11,0,14)/14`$ | $`2^{-4}`$ | 8 | $`-t/262144`$ |
| 20 | $`(0,-1,-3,0,0)`$ | $`2^{-4}`$ | −8 | $`-40985t^3/8388608`$ |
| 30 | $`(0,657,-1532,838,1495,1495,0,657)/657`$ | $`2^{-25}`$ | 11 | $`-53846123t^3/22045261824`$ |

The fourth column is the unique maximizing lag of the improved profile before complementation. The 18-cell word shows both [reflected turns](reflected-turns.md) on one sign. The 30-cell word has peak seven at the three negative shifts from $`-8`$ through $`-6`$ and at all ten positive shifts from 6 through 15. At 11 the closer separation is nine. One pair is $`(20,29)`$. Its outgoing right transfer at layer two is missing, and $`\beta_2=29`$ gives it weight zero as required.

**Limitation.** On `111000111110100000000111` all cells are covered, the ends match and one-cell slopes are weak. But $`M_8+2M_9+M_{10}=0`$ as linear forms. This prevents the new test from settling this example. It gives no obstruction to other exchanges. All examples have ratios above the known upper bound for the constant.

The [monotonicity theorem](monotone-runs.md) treats paired intervals by a different propagation argument. The [five-tie test](five-ties.md) uses a denominator restriction and counts residual knots or intervals. The [successive tests](successive-moves.md) allowed positive later slopes on knots already removed. Here the new condition concerns a single list of jump distances, and we control the real peak on the original cells. See the [source comparison](review.md), [earlier comparison for jump distances](jump-distances.md#checks-comparison-and-scope) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278). The proof and computations await independent mathematical review.
