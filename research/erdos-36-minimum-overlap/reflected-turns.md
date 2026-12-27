# Reflected color changes at tied maxima in Erdős #36

**Partial theorem, independent mathematical review pending.** Suppose a balanced word has the same color at both ends. Call that color red. Suppose also that the one-cell exchange has nonpositive slope at every maximizing shift. We give a necessary condition for finite attainment involving only the colors near the maximizing shifts. It allows unpaired intervals, nonlinear counts on their opposite sides and arbitrarily long runs of ties.

For each sign separately, reverse the word for the negative sign so we can use positive magnitudes. Let $`h`$ be the length of the solid red run at the **right** end in this orientation. Number cells starting at zero. Mark a magnitude $`i`$ if

* every shift from $`i-h`$ through $`i+h`$ maximizes on this sign, and
* the cells $`i-h,\ldots,i+h-1`$ counted from the **left** all have the same color.

At each mark compare cells $`i-1,i`$ counted from the **right**.

**If the word attains the limiting ratio, on at least one sign the marks must show both a red-to-blue and a blue-to-red change.** They may occur on different maximizing runs. For exclusion it suffices that each sign misses at least one type of change. The missing types may differ.

The [earlier monotonicity argument](monotone-runs.md) needed the opposite counts to be affine along each maximizing run and tested the counts just outside it. The [successive tests](jump-distances.md) with a weak one-cell move work without those assumptions, but needed another condition on intervals for a conclusion about the full peak. Here the new construction lowers the **full real peak** under the stated color test without any rank hypothesis. We also give a sufficient span condition for **ordinary distance exchanges** and an extension allowing some positive one-cell slopes. We do not settle general descent, finite attainment or the exact constant.

## Counts and reflected moves

Let $`L=2n`$, $`e=L-1`$, and let $`a,b`$ be the red and blue indicators of mass $`n`$, extended by zero. Write
```math
 [v,w]_k=\sum_i v_iw_{i+k},\quad C(k)=[a,b]_k,\quad
 m=\max C,\quad K=\{k:C(k)=m\}.
```
An element of $`K`$ is a contact. Neither zero nor $`\pm e`$ can be contacts. Adding a balanced vector $`v`$ to red changes overlap by
```math
 B_v(k)-[v,v]_k,\qquad B_v(k)=[v,b]_k-[a,v]_k .
```
The overlaps interpolate affinely between integer knots. A balanced profile in the unit box with peak below $`m`$ excludes attainment of the limiting ratio at this word by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

At a contact reverse all vectors if necessary, so calculations are at a positive $`j=|k|`$ in the resulting orientation. In this orientation put
```math
 P_i=b_i,\qquad R_i=a_{e-i},\qquad h=\min\{i:R_i=0\}.
```
Write $`Z_s`$ for the contacts with all shifts from $`j-s`$ through $`j+s`$ maximizing in this orientation and $`P`$ constant on $`[j-s,j+s-1]`$. Thus $`Z_0=K`$. The marks in the statement are exactly the contacts in $`Z_h`$ with this choice of sign.

The ordinary column $`V_s`$ adds $`a_t-a_i`$ at cell $`i`$ for each on-board neighbor $`t=i\pm s`$. Define $`Y_s`$ by the same rule using **both** neighbors, reflecting a missing index $`-1-i`$ to $`i`$ and $`L+i`$ to $`e-i`$. We use $`1\le s\le n`$. This adds a reversal of each end strip of length $`s`$ minus that strip, so the column is balanced and inward wherever nonzero. In particular $`Y_1=V_1`$.

For $`s\le\min(j,L-j)`$ put $`D_s W=W_{j+s-1}-W_{j-s}`$ for a string $`W`$. At a contact set $`g_\pm=m-C(j\pm s)`$. Then
```math
 B_{Y_s}(j)=-2(g_-+g_+)+D_sP
 +\sum_{i=1}^{s-1}\left(b_{e-i}D_{s-i}R+a_iD_{s-i}P\right).
 \tag{1}
```
Indeed, in [the ordinary boundary formula (1)](monotone-runs.md#two-boundary-formulas) the left reversal adds $`\sum_{i=0}^{s-1}(a_{s-1-i}-a_i)P_{j+i}`$. The right one adds $`\sum_{i=0}^{s-1}(b_{e-(s-1-i)}-b_{e-i})R_{j+i}`$. Reindexing gives the sum of $`a_iD_{s-i}P+b_{e-i}D_{s-i}R`$ from zero to $`s-1`$ in addition to the count losses. Since $`a_0=a_e=1`$, this is (1). At one cell the slope is strictly negative at any exit and otherwise equals $`P_j-P_{j-1}`$. Thus the weak one-cell condition in the opening statement is equivalent to $`P`$ being nonincreasing along the edges of each maximizing run.

## A test with end corrections

The following stronger test also works on the original grid. Put $`r`$ equal to one plus the largest contact radius, where the radius counts how many consecutive contacts there are on **each** side of a contact. Thus $`r\le n`$.

At each end we may choose to subtract one unit from the end cell and add it to the next cell inwards. Group the chosen moves by the length $`d`$ of the solid red run at their own end, writing $`\Gamma_d`$ for their sum, zero if neither is chosen at this depth. In any orientation write $`\alpha_d,\beta_d`$ for the indicators that the left and right moves occur in this group. At a positive magnitude put
```math
 F_d(j)=\alpha_d(P_{j+1}-P_j)+\beta_d(R_j-R_{j+1}).
```
For $`1\le j\le L-2`$ this equals $`B_{\Gamma_d}(j)`$ except at $`j=1`$, where the actual slope is $`F_d(1)-\alpha_d`$. This follows by evaluating the four end entries. At $`j=1`$ the additional backward neighbor is red and the additional forward neighbor has blue value zero.

Use the following requirements through $`d=r`$ in both orientations.

1. On $`Z_{d-1}`$ require $`F_d(j)\le0`$. When $`d=h`$, require **strict** negativity there if $`P_j=P_{j+1}`$ and $`R_j\lt R_{j+1}`$. This applies even to an omitted correction, whose signal is zero.
2. Require $`F_1(j)\lt0`$ at every contact with $`B_{V_1}(j)>0`$. If $`\Gamma_1\ne0`$, also require this strict inequality at contacts of magnitudes $`1,L-3,L-2`$.

**Claim.** With these requirements a balanced change lowering the real peak is
```math
 x(t)=\sum_{s=1}^r t^{4s+1}Y_s+\sum_{d=1}^r t^{4d-2}\Gamma_d
 \qquad(0\lt t\text{ sufficiently small}).
 \tag{2}
```
One may omit all terms of degree greater than the last leading degree needed for the contact decreases.

All first nonzero changes of cells point inward. The end cell loses red in the correction. When $`d=1`$ its neighbor is blue. For $`d>1`$ the neighbor already loses red under $`Y_{d-1}`$ since it sees the first blue. This earlier move has degree $`4d-3`$.

### How the end tests reach neighboring shifts

A contact survives a degree if every coefficient through that degree in the overlap change vanishes. Stage $`s`$ is the slope of $`Y_s`$ at degree $`4s+1`$, with stage zero empty. We prove by induction that every coefficient on a survivor is nonpositive until the contact is removed. Survival of stage $`s`$ forces membership in $`Z_s`$ and also constancy of $`R`$ on
```math
 [j-s+h,j+s-1-h]\qquad(s>h).
 \tag{3}
```

At degree $`4d-2`$ the end slope is nonpositive by requirement 1 and survival of stage $`d-1`$. Survival therefore forces $`F_d(j)=0`$. Products of two end moves cannot interfere. Their possible nonzero lags in magnitude are zero, one and $`L-3,L-2,L-1`$. With a nonzero first correction the exceptional contacts have already fallen at degree two by requirement 2. Otherwise the earliest product has degree twelve, after stage two. A contact surviving that stage has radius at least two, excluding all these lags since zero and $`\pm(L-1)`$ are inactive.

For $`p\ge1`$ the product of $`Y_p`$ with $`\Gamma_d`$ occurs at degree $`4(p+d)-1`$, just before stage $`p+d`$. On a survivor of stage $`p+d-1`$ its contribution is
```math
 -[Y_p,\Gamma_d]_j-[\Gamma_d,Y_p]_j
 =F_d(j-p)+F_d(j+p)-2F_d(j).
 \tag{4}
```
Indeed $`j-p\ge1`$ and $`j+p\le L-2`$. Only values of $`Y_p`$ at $`j,j+1`$ and their reflections enter. All their neighbors at distance $`p`$ are on the board. Thus substituting the ordinary second differences gives the formula, including at $`j-p=1`$ where it is the string value $`F_d(1)`$ that occurs.

Both new centers lie in $`Z_{d-1}`$, and the middle signal has vanished. Consequently (4) is nonpositive. Even when several products coincide in degree, survival forces every one of their two new signals to vanish. In particular just before stage $`s`$ on a survivor we have
```math
 F_d(i)=0\qquad(1\le d\le s,\ |i-j|\le s-d).
 \tag{5}
```
This includes the central end tests. Each off-center test came from (4) at its own earlier degree.

### Slopes and the remaining products

At stage $`s`$ the preceding stage gives $`Z_{s-1}`$. If $`s>h`$, (5) and requirement 1 imply that $`R`$ is nonincreasing on (3). Indeed both consecutive $`P`$ symbols at each comparison are inside the old constant window, and the comparison center belongs to $`Z_{h-1}`$. Thus in (1) all internal $`P`$ differences vanish and the $`R`$ terms are nonpositive, since their first possible index is $`i=h`$. For $`s\le h`$ there are no such terms.

If either outer knot exits, the count loss is at least two and $`D_sP\le1`$, so descent is strict. Otherwise all comparisons between the two outer $`P`$ symbols are at interior contacts. Their unit slopes are nonpositive by (5) for $`d=1`$ and requirement 2. Therefore $`D_sP\le0`$. Survival forces the entire $`P`$ window constant. For $`s>h`$ the term with $`i=h`$ in (1) has coefficient one and forces equality of the end values of (3), hence constancy. This proves the induction assertions at this stage.

Finally the products of $`Y_p,Y_q`$ with $`p+q=s`$ occur at degree $`4s+2`$, after stage $`s`$. Each ordered product vanishes on every survivor of that stage. To see this let $`\Delta_p`$ denote the centered full-line second difference of step $`p`$. Write
```math
 Y_p=-\Delta_p b+E_p .
```
On the right the error is supported on cells of depths from $`h-p`$ to $`p-1-h`$, including negative depths outside the board. Indeed exterior translated blue values and the reflected blue values inside the board can only come from depths at least $`h`$. The same bound with the other end length holds on the left.

In a product at lag $`j`$, two errors cannot meet, since $`s\lt j`$ and $`j+s\le L-2`$. A left error of width at most $`p`$ sees only full differences of $`b`$ inside the constant $`P`$ window $`[j-s,j+s-1]`$. A right error of width at most $`q-h`$ sees only full differences of the reflected blue string inside (3). Indeed a right depth $`i`$ sees depths $`j+i,j+i\pm p`$ there, and no right error occurs for $`q\le h`$. This eliminates the mixed products. The full differences give
```math
 [\Delta_p b,\Delta_q b]_j=\Delta_p\Delta_q[b,b]_j=0
```
because $`[b,b]_u=\sum_{i\ge u}b_i-C(u)`$ is affine throughout $`[j-s,j+s]`$. This completes the induction. Nothing survives stage $`r`$. All inactive knots retain slack for sufficiently small positive $`t`$, proving the claim including truncation.

## Deduction of the marked condition

Suppose the one-cell slope is weak and on each sign the marks miss at least one direction of change. Replace every cell by three copies. The contact intervals triple in length by affine interpolation and the weak one-cell test persists by monotonicity of $`P`$. End lengths become $`3h`$.

On a given sign choose the move at its right end if the original marks show any increase in $`R`$. Thus in this case none shows a decrease. These choices are made once at the two physical ends. In the fine test $`d=3h`$, the left move, if present, has zero signal on $`Z_{d-1}`$ because $`d\ge3`$ and $`P`$ is constant there through $`j+1`$. The same reasoning handles the other depth if the end lengths differ.

On $`Z_{3h-1}`$ a change between $`R_j,R_{j+1}`$ can occur only at $`j=3i-1`$. The fine contact window then runs from $`3(i-h)`$ to $`3(i+h)-2`$. Its last point lies strictly inside the last native edge, so both native endpoints there maximize. The constant fine $`P`$ window covers at least one copy of every native cell from $`i-h`$ through $`i+h-1`$. Thus $`i`$ is marked. With the right move chosen we obtain $`R_j-R_{j+1}\le0`$, strictly at every increase. Without the move there is no such increase. This verifies requirement 1. The first correction is empty and the weak unit test gives requirement 2. Rescaling the improved profile back proves the opening statement.

## Ordinary exchanges and exact examples

For ordinary exchanges require each retained vector in (2) to belong to the real span of $`V_1,\ldots,V_{L-1}`$ on the grid used. Indeed write $`x(t)=\sum_s c_s(t)V_s`$ using coefficients tending to zero. Since $`\sum_s V_s=n(b-a)`$, the weights $`1/n-c_s(t)`$ give the complement of the improved profile. They are nonnegative for sufficiently small positive $`t`$ and complementation only reverses the lags. On the tripled board divide the distances by three on returning to native units. The span condition for the corrections is a genuine additional test.

All three words below have every cell covered by maximizing pairs. In the first and third examples take the sum $`\Gamma`$ of the two end moves, both at depth one. The calculations use $`t=1/16`$.

* On `100110011111110000100001` the peak six occurs at $`-2,2,6,\ldots,12`$. At ten the slope of $`Y_2`$ is **positive one**. The product of $`\Gamma`$ with $`Y_1`$ has already given a change of **minus one** at degree seven. The three terms $`t^2\Gamma+t^5Y_1+t^9Y_2`$ suffice and lie in the ordinary span of rank 21.
* On `11100000001100111111100001` the peak seven occurs at $`-12,-11,-7,3,\ldots,7`$. The left and right lengths are three and one. The marks on the positive side show only an increase in $`R`$ among actual changes. On the negative side there are no marks. On tripling use the right correction only. At 15 the coefficient at degree 15 is minus one before a positive slope of $`Y_4`$ at degree 17. This is a fractional profile conclusion.
* On `10101101100000111001` the peak five occurs at $`-4,-2,-1,1,2,3,4`$. At three the one-cell slope is **positive one**. The end move has slope minus one there. The two terms $`t^2\Gamma+t^5Y_1`$ suffice, in an ordinary span of rank 18. This illustrates the extension outside the weak one-cell assumption.

Run `python3 -I -O -B check_reflected_turns.py` in this directory. The [checker](check_reflected_turns.py) expands the polynomials directly, verifies the box, mass and strict peak decrease at every knot in the three examples, and solves the first and third span tests over the rationals, checking the actual nonnegative weights. Among 4,081 balanced words of lengths four through sixteen with red ends, 3,807 have weak unit slope. The marked condition excludes 3,803, including 218 outside the [earlier test](monotone-runs.md). It verifies 12,638 leading decreases on the tripled grids, including 28 by a product with an end correction. The other four words each have strict descent already by $`V_2`$.

**Scope and comparison.** The [campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278) comparison included both permanent branches and open reviews, the primary formulations above, [Ercan's variations](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). The timing of the end products adapts the [different-end proof](propagating-changes.md). The new steps use two separately reflected strips in (1), carry a test at each end length separately and control the full products using just the shorter window (3) for the reflected string. We found no matching statement in that bounded comparison. The examples illustrate the construction and give no new numerical bound on the constant.
