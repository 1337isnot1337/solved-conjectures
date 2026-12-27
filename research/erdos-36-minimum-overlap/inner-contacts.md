# Equal first weights and the far end of a negative run

**Partial theorem for Erdős #36.** On a balanced word of at least eight cells, suppose the end colors differ. Orient them red at the left and blue at the right. Suppose exchanging at distance one and at the longest integer distance, with equal weights, gives nonpositive first variation at every maximizing shift. Ordinary distance exchanges strictly lower the peak over **all real shifts** unless there is a run of **at least three** consecutive negative maxima with the specific outer endpoint in (1) below.

This allows arbitrarily many ties of arbitrary length, a tight constraint at the inner end of any negative run, and tight constraints at *both* ends of a two-member run. There is no rank hypothesis. An [open interval of feasible initial ratios](additive-depths.md) was already enough. Here the new case is when **only equal weights** work. The theorem leaves an obstruction to this construction. It does not assert that the obstruction prevents descent.

## Precise statement

Use $`L=2n\ge8`$ unit cells, $`e=L-1`$, red bits $`a_i`$ and blue bits $`b_i=1-a_i`$, each of mass $`n`$. Assume $`a_0=b_e=1`$. Extend the two separately by zero. Set
```math
 [x,y]_k=\sum_i x_i y_{i+k},\quad C(k)=[a,b]_k,\quad m=\max C,
 \quad g_j=a_j+b_{e-j},\quad h_j=2-g_j\quad(0\le j\le e).
```
A contact is an integer $`k`$ with $`C(k)=m`$. An interior contact has both neighbors in the contact set. Use the following two hypotheses.

* Every interior negative contact $`-j`$ satisfies $`g_j=0`$.
* There is **no** $`j`$ with
```math
 C(-j+2)=C(-j+1)=C(-j)=m,\qquad
 C(-j-1)=m-1,\qquad g_j=2.
 \tag{1}
```

Under these hypotheses we give a nonnegative combination of distance exchanges, on a common subdivision, whose resulting red heights lie in the unit box and whose peak is strictly less than $`m`$. This excludes attainment by any such word via the [continuous formulation](https://arxiv.org/pdf/2201.05704#page=2) of [Erdős's problem, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11). [Earlier two-distance test](cyclic-timing.md#checking-just-the-two-distances) · [Exact examples](check_inner_contacts.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)

Here is the main device. Inside each half of a cell add a short pulse with zero integral. The integral of its square can be made large while its integral in absolute value is small. At a contact the pulse square reads off the correlation of two jumps. At every interval left flat by the first variation, the pulse's self-correlation vanishes **identically**, because of the order of the two directed moves. A second, bounded change inside the cells lets the same construction handle tight constraints at both ends of a pair.

## Notation and path

Let $`F_s(i)=a_{i+s}-a_i`$ if both cells are on board and zero otherwise. Use the same rule for the step function at real distances. Write
```math
 V_s=F_s+F_{-s},\quad D_s=F_s-F_{-s},\quad U_s=V_s+V_{L-s},\quad T=V_e.
```
Here $`V_s`$ is an ordinary exchange and $`U_s`$ a cyclic exchange. Coincident columns are added. Define
```math
 B_x=[x,b]-[a,x],\quad P_y=[y,b]+[a,y],\quad A_x=[x,x],
 \quad Q(x,y)=[x,y]+[y,x],\quad N(x,y)=[x,y]-[y,x].
```
Use integrals for real profiles. A red change $`x`$ changes the overlap by $`B_x-A_x`$. For a contact $`k=\pm j`$, $`j>0`$, put $`d_s=2m-C(k-s)-C(k+s)`$. Let $`r`$ be the largest radius such that all $`k-r,\ldots,k+r`$ are contacts, requiring on the positive side also $`h_i=0`$ throughout $`j-r\le i\le j+r-1`$. Thus $`r+1\le\min(j,L-j)`$. On the negative side $`g_i=0`$ for $`j-r+1\le i\le j+r-1`$.

Use $`x\in[0,1)`$ for the position inside a cell. Let $`S`$ be $`-1`$ on the first half and $`1`$ on the second. Choose the odd mask $`w(1-x)=-w(x)`$ by taking $`+1`$ on $`[1/8,3/16)`$, $`-1`$ on $`[3/16,1/4)`$ and zero elsewhere on the first half. Endpoint values are immaterial. Each half has integral zero and every terminal integral $`\int_{1-h}^1 w`$ is nonpositive.

Take $`v=1/8`$, $`M=64L`$ and $`\tau=M^3`$. Use a rational step function $`f`$ symmetric about the midpoint, supported inside $`[5/16,3/8]`$ and its reflection, with
```math
 \int_0^{1/2} f=0,\qquad f\ge-1/8,\qquad \int_0^1 f^2=\tau.
```
Its $`L^1`$ norm can be arbitrarily small. On an interval of rational length $`b'`$ in the indicated first-half strip, use heights $`-1/8,H`$ in length ratio $`8H:1`$, where $`H=4\tau/b'`$. Reflect and put zero elsewhere. Going inwards from either end its cumulative integral on that half is nonpositive.

Use the following changes, with each mask evaluated at $`x`$ and each vector at the cell index.
```math
\begin{aligned}
 Z_1&=U_1+S(uD_1+vD_e)+\eta w D_1+f(V_1+S D_1),\\
 Z_2&=M U_2-3\tau T+\xi S D_2,\\
 Z_s&=U_s+\xi S D_s\qquad(s\ge3),\\
 z(t)&=\sum_{s=1}^{\max(2,1+\max r)} t^{q_s}Z_s,\qquad
 q_1=4,\quad q_s=3s+2\quad(s\ge2).
\end{aligned}
\tag{2}
```
Choose $`\xi>0`$ small, then $`\eta>0`$ small, then $`u\lt0`$ sufficiently close to zero, then $`\|f\|_1`$ small. Finally take $`t>0`$ small. All choices can be rational.

**Feasibility.** The first nonzero change at each point is inward. Indeed $`|D_s|\le |V_s|`$, and the negative part of $`f`$ costs at most $`|V_1|/4`$. The positive part adds only an inward directed exchange. Both ends have moved strictly before the term $`-3\tau T`$. Thus the box holds for sufficiently small $`t`$ on the common finite grid.

The [mask identities](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) implement the odd masks by signed real-distance columns. For the last term of $`Z_1`$ use, for $`0<\alpha\le1/2`$,
```math
 \sum_{d=1}^e(V_d-V_{d+\alpha})=
 \mathbf1_{x<\alpha} F_{-1}+\mathbf1_{x\ge1-\alpha} F_1.
```
This telescopes the two directed differences. Subtract two such formulas and multiply by twice the desired height. All signed coefficients tend to zero with $`t`$. On a subdivision with $`N`$ fine cells of each color, assigning weight $`1/N`$ to every positive fine distance below $`L`$ gives $`b-a`$ by counting unlike neighbors. Subtracting the signed coefficients from these weights implements $`b-z(t)`$ with nonnegative weights for small $`t`$. All changes preserve mass. Complementation reverses the lags, so we prove descent for $`a+z(t)`$.

## First variation

For a native vector $`X`$, an even mask $`c`$ and an odd mask $`o`$, the slopes at $`k+h`$ for $`0\le h\le1`$ are
```math
\begin{aligned}
 B_{cX}(k+h)&= B_X(k)\int_0^{1-h}c+B_X(k+1)\int_{1-h}^1 c,\\
 B_{oX}(k+h)&=(P_X(k+1)-P_X(k))\int_{1-h}^1 o.
\end{aligned}
```
Split the red and blue slots at the translated cell boundaries and reflect the second slot. In particular $`S`$ gives the triangular factor $`\min(h,1-h)`$.

The [unit slopes](cyclic-timing.md#checking-just-the-two-distances) are
```math
 B_{U_1}(j)=-2d_1-h_{j-1},\qquad B_{U_1}(-j)=-2d_1+g_j,\qquad
 B_T(j)=-h_j,\quad B_T(-j)=g_j.
```
The first hypothesis is equivalent to weakness of $`U_1`$ by integrality. Call the following zero-slope contacts **marked**.

* A positive interior contact with $`h_{j-1}=0\lt h_j`$.
* A negative endpoint with $`d_1=1`$ and $`g_j=2`$.

All other zero-slope contacts have $`r\ge1`$, and conversely. Call them unmarked. We have $`m\ge2`$ since $`n^2>4n-2`$ pairs contribute at nonzero lags. Thus zero-slope contacts have $`2\le j\le L-2`$.

Write $`p_i=(a_i,b_{e-i})`$, $`z_i=(b_i,a_{e-i})`$ for boundary bits, distinct from the path $`z(t)`$. For $`1\le s\le\min(j,L-j)`$,
```math
 P_{D_s}(j)=2(C(j-s)-C(j+s))
 -\sum_{i=0}^{s-1}p_i\cdot(z_{j-s+i}+z_{j+i}).
 \tag{3}
```
Replace $`D_s,-D_s`$ by the centered differences $`a_{i+s}-a_{i-s},b_{i+s}-b_{i-s}`$ of the zero extensions. Subtract the left red errors at offsets $`i-s,i`$, both $`a_i`$, and account for the right blue errors there in reflected coordinates, both $`-b_{e-i}`$. This gives (3). For the negative lag swap colors on the right and negate the result. In particular $`P_{D_s}=0`$ through $`s=r`$ on either sign. The possible lower boundary term at negative lags has swapped $`p_0=0`$. Also $`P_{D_e}(j)=-h_j`$ and $`P_{D_e}(-j)=-g_j`$.

Consider an edge of contacts at magnitudes $`j,j+1`$ on one sign. Let $`l,b'`$ be the deficits from $`m`$ at magnitudes $`j-1,j+2`$ on that sign. Omitting $`w,f`$, twice the slope at the midpoint for $`Z_1`$ is
```math
\begin{cases}
 -(1-u)(2(l+b')+h_{j-1})-(1-v)h_j-(u+v)h_{j+1}
   &\text{positive},\\
 -2(1-u)(l+b')+(1-v)g_j+(1+v)g_{j+1}
   &\text{negative}.
\end{cases}
```
For a negative run of length at least three, $`g_j\le2l`$ and $`g_{j+1}\le b'`$ by the hypotheses. Thus the negative line is at most $`-2(v-u)l-(1-2u-v)b'`$. For a run of length two use $`l,b'\ge1`$, giving at most $`4u<0`$. On either sign the midpoint slope is strictly negative unless both endpoints are unmarked. This holds already at $`u=0`$ except possibly for a negative pair with both endpoints marked.

On an unmarked edge both extra masks have zero slope by (3) and $`B_{V_1}=0`$ at both ends. On a negative pair with both endpoints marked, $`B_{V_1}=-2`$ at both ends and the difference of the $`P_{D_1}`$ values in **increasing signed order** is four. Hence the even $`f`$ term has zero slope there, and the two extra odd masks help or vanish since both $`w`$ and $`Sf`$ have nonpositive terminal integrals. On every other edge with a marked or strictly decreasing endpoint, the strict midpoint inequality at $`u=0`$ and linear interpolation give strictness throughout the open edge. The extra terms vanish near the ends by support and the half integrals. On the remaining compact part they are uniformly small for small $`\eta,|u|,\|f\|_1`$. Thus only the marked knots and the closed unmarked edges and knots still need attention.

## The pulse at the marked knots

Let $`J_i=a_i-a_{i-1}`$ for $`1\le i\le e`$, zero elsewhere, and $`R_k=[J,J]_k`$. The [unit jump identity](jump-distances.md#proof-by-jump-distances) gives $`R_k=B_{V_1}(k)+d_1`$. Thus $`R_k=h_j`$ at positive marks, $`-1`$ at negative marks and zero at unmarked contacts.

The pulse $`Z^*=f(V_1+S D_1)`$ is $`-2fJ_i`$ on the first half and $`2fJ_{i+1}`$ on the second. At an integer shift its autocorrelation is $`4\tau R_k`$ and all mixed terms with the rest of $`Z_1`$ vanish by disjoint support or the half integrals. At degree eight measure the **gain**, the old overlap minus the new one. At either mark the large terms are
```math
 4\tau R_k + 3\tau B_T(k)=
 \begin{cases}\tau h_j&\text{positive},\\ 2\tau&\text{negative}.\end{cases}
```
The remaining terms have magnitude at most $`16L+4LM`$ since $`|Z_1-Z^*|\le4`$ and $`|U_2|\le2`$. This proves strict gain.

On an unmarked edge $`[k,k+1]`$ we have $`A_{Z^*}=0`$ at **every** shift. Indeed the same halves sample $`R_k`$ or $`R_{k+1}`$. From first half to second there is no wrap of the within-cell coordinate, so the jump separation is $`k+1`$. From second to first there is a wrap, giving separation $`k`$. Both correlations are zero. This also proves the required zero at isolated unmarked knots. No estimate in terms of the size of the pulse square is needed.

## The first possible gain at positive radius

At an unmarked knot use its radius $`r`$. On an unmarked edge use the smaller of its two radii. First note two cancellations.

**Linear terms.** All slopes through column $`r`$ vanish. For the even terms this is the [cyclic boundary calculation](cyclic-timing.md#where-the-next-cyclic-slope-acts) and $`B_T=0`$. For the odd terms use (3). At column $`r+1`$ the native cyclic slopes at a knot of radius $`r`$ are
```math
 \begin{aligned}
 B_{U_{r+1}}(j)&=-2d_{r+1}-h_{j-r-1},\\
 B_{U_{r+1}}(-j)&=-2d_{r+1}+g_{j+r}
             -b_1a_{j-r}-a_{e-1}b_{e-j+r}.
 \end{aligned}
 \tag{4}
```
The negative line is strictly negative. There $`d_{r+1}\ge1`$, and equality of the slope to zero would force $`d_{r+1}=1`$ and $`g_{j+r}=2`$. That end of the run cannot be interior by the first hypothesis. It would therefore realize (1). The positive slope vanishes only in the **critical** case
```math
 d_{r+1}=h_{j-r-1}=0,\qquad h_{j+r}>0,
 \tag{5}
```
where the last inequality follows by maximality of the radius. A critical knot can only be the right endpoint of an edge of minimum radius $`r`$, since its right neighbor has smaller radius. At this knot (3) gives $`P_{D_{r+1}}=-p_r\cdot z_{j+r}\le0`$.

**Products.** Every product of columns $`i,s`$ with $`i+s\le r`$ vanishes, even before summing the two orders. Here are details to include the varying within-cell factors. At either endpoint fix the two phases. Pair each native vector of the first column in red with the negative of a vector of the second column in blue. For negative lags reverse the order of the factors and swap colors. Each $`U_i,V_i,D_i`$ is the corresponding full-line second or centered difference plus errors at offsets $`-i,\ldots,i-1`$ from either end. A pure $`T`$ or $`D_e`$ is just an error at depth zero. If both vectors use full differences, these differences pair to zero since the sampled values of $`C`$ are constant through distance $`i+s`$. Error strips cannot meet at this lag since $`r+1\le j,L-j`$. For a left red error at offset $`t`$, the blue difference samples indices in $`[j+t-s,j+t+s]`$. A right blue error sees the reflected red block in the same way. Only these two ends have partners. All those bits vanish by the radius blocks. For negative lags the possible extra lower index $`j-r`$ would need $`t=-i`$, whose error coefficient is zero because the swapped outer red and reflected blue bits are zero. The same reasoning works with the two distances exchanged. Integrating over phases uses only the two native endpoint separations on an edge.

In particular, no earlier product intervenes at degree $`q_{r+1}=3r+5`$. At $`r=1`$ the square of the first column also enters at this degree. The next possible degree for $`r\ge2`$ is $`q_r+4=3r+6`$, from the pair $`1,r`$. Indeed a pair of indices at least two with sum at least $`r+1`$ has degree at least $`3r+7`$, and column $`r+2`$ comes later still.

### Half-grid calculation

Temporarily set $`u=\eta=0`$ and omit $`Z^*`$ on unmarked knots and edges. For native $`X,Y`$, the autocorrelation of $`X+S Y`$ at an integer is $`A_X+A_Y`$. At the midpoint of $`k,k+1`$ it is
```math
 \tfrac12\left(\sum_{\ell=k,k+1}(A_X-A_Y)(\ell)
       +N(X,Y)(k)-N(X,Y)(k+1)\right).
 \tag{6}
```
This is the [two-phase formula](additive-depths.md#the-half-cell-terms).

At an unmarked integer of radius $`r`$ with strict slope in (4), the leading gain is positive. The same holds at the midpoint if at least one endpoint of minimum radius has a strict slope. At radius one the even slope gives at least $`M/2`$ at such a midpoint, more than the possible $`16L`$ cost of the square. At every radius the term with $`\xi`$ in the slope can be made arbitrarily small. The $`T`$ correction has zero slope.

It remains to check a critical knot $`j`$ and, if present, the midpoint just to its left with the other endpoint of radius at least $`r`$. If the latter has radius exactly $`r`$, its slope is strict by (5) and the midpoint is settled. Otherwise the other endpoint contributes zero at all degrees considered below. At degree $`q_{r+1}`$ the odd slope on this edge helps or vanishes by (3) and (5).

For $`r=1`$ we have
```math
 A_{U_1}(j)=0,\quad A_{D_e}(j)=0,\quad
 N(U_1,D_e)(j)=-h_{j+1},\qquad A_{D_1}(j)=h_{j+1}.
 \tag{7}
```
The first identity follows from [the cyclic product formula (4)](cyclic-propagation.md#the-first-surviving-product). For the next two use $`D_e=-\mathbf e_0-\mathbf e_e`$ and the constant block in (5). For the last, $`D_1(i)=J_i+J_{i+1}`$, and $`R_{j-1}=R_j=0`$, $`R_{j+1}=h_{j+1}`$ by the unit jump identity. Consequently the midpoint has strictly positive gain at degree eight, at least $`v h_{j+1}/2`$ by (6). The critical **integer** still needs a gain, supplied below by $`w`$.

For $`r\ge2`$ put $`X_r=U_r`$ except for $`X_2=M U_2-3\tau T`$, and let $`\mu_r=1`$ except for $`\mu_2=M`$. At the critical knot,
```math
 Q(U_1,X_r)=0,\qquad Q(D_e,D_r)=h_{j+r},\qquad
 N(X_r,D_e)=-\mu_r h_{j+r}.
```
The first follows from the same cyclic product formula, since $`Q(U_1,T)=0`$ by the constant block. The other two follow by evaluating the columns at $`j,e-j`$. The $`T`$ term is zero there. Thus the gain at the integer at degree $`q_r+4`$ is $`v\xi h_{j+r}>0`$. Twice the midpoint gain at that degree, by polarizing (6), is
```math
 -v\xi h_{j+r}+v\mu_r h_{j+r}-\xi N(U_1,D_r)(j)>0
```
for sufficiently small $`\xi>0`$. This last comparison is needed only if the earlier odd slope vanished.

### Restoring the within-cell changes

Fix $`\xi`$ satisfying the finitely many strict comparisons. On each unmarked edge the preceding half-grid calculation found a degree giving strict gain throughout the open edge. Earlier coefficients vanish there. Indeed the coefficients interpolate linearly on the two halves and at the chosen degree the midpoint is strictly positive and the endpoints nonnegative. The only possible delay at a critical edge with $`r\ge2`$ is when the slope at degree $`q_{r+1}`$ vanishes throughout the edge. Which degree is used is unchanged by the first-column masks because of the two cancellations above.

First restore $`\eta w D_1`$, keeping $`u=0`$. At a critical integer of radius one this adds
```math
 \eta^2 h_{j+1}\int_0^1 w^2>0
```
at degree eight, by (7) and the zero half integrals. On a fixed neighborhood of any integer, mixed products of this mask with the half-constant columns vanish exactly, since its support stays away from the cuts and each half integral is zero. For a sufficiently small offset $`\theta`$ the square contributes $`\eta^2 A_{D_1}(j)\int w(x)w(x+\theta)\,dx`$, extending the mask by zero. The integral is positive near zero. At a higher-radius endpoint the square is zero by the product cancellation. At a strict radius-one endpoint ordinary continuity preserves the strict gain. On closed portions away from the integer ends the gain at the chosen degree has a positive minimum, so a small $`\eta>0`$ suffices. This proves the required signs including for edges with a deeper endpoint.

Now choose $`u<0`$ sufficiently close to zero. The masks so far have a fixed finite rational grid. At its knots all strict gains persist. At deeper endpoints the earlier coefficients remain identically zero by the cancellations. This also gives the first-degree signs above, including at the midpoint of a two-member negative run.

Finally restore $`Z^*`$. Its self-correlation vanishes identically on the unmarked edges and knots. Mixed products with the other columns vanish on fixed neighborhoods of the integers by the support separation from $`w`$ and the zero half integrals. Elsewhere the mixed products are bounded uniformly by a fixed constant times $`\|f\|_1`$. After the other choices this can be made smaller than the positive minima on the remaining compact portions. All earlier zero products still vanish by cancellation 2. The first-degree estimates on other edges were uniform as well.

We now have strict leading gain at every originally maximizing knot of the final common grid. Every other knot has slack at zero. A single sufficiently small $`t>0`$ works for all these finitely many knots and the box. Linear interpolation between them proves strict descent over the entire real line.

## Reproduction and scope

Run `python3 -I -O -B check_inner_contacts.py` with Python 3.12 from this directory. The [checker](check_inner_contacts.py) uses $`\xi=2^{-20}`$, $`\eta=2^{-7}`$, $`u=-2^{-26}`$, pulse width $`2^{-40}`$ starting at $`5/16`$ and $`t=2^{-80}`$ in (2). These numerical choices are for the examples only. It builds the signed distance coefficients, verifies that subtraction from the uniform weights leaves positive coefficients, computes the resulting changes and checks them against the masks. It checks the box, mass and peak exactly. To avoid expanding the fine grid, the checker sweeps the changes of overlap slope. A red jump at $`x`$ and a blue jump at $`y`$ change that slope at $`y-x`$ by minus their product, as follows by differentiating the two factors once each.

Every cell of each example belongs to a maximizing pair. In the first five rows there are marks on both signs, so only equal weights work in the initial two-distance test. The last row repeats each bit of `111010000110` five times to test the later product at radius two. The column $`p`$ gives a raw peak drop in $`[2^{-p},2^{1-p})`$.

| Word or length | Peak | Negative marks | Positive marks | Critical knots (shift, radius) | $`p`$ |
| --- | ---: | --- | --- | --- | ---: |
| `10011100111110000010` | 5 | −3 | 6 | (5, 1) | 657 |
| `10000011111111011000110000` | 6 | −6, −7 | 9 | none | 629 |
| `1001111000111111010000000110` | 7 | −3, −4 | 7 | (6, 1) | 657 |
| `1100010000010111010111101100` | 7 | −11 | 2 | none | 627 |
| `100101011110011111010000000110` | 7 | −3 | 10 | (9, 1) | 657 |
| 60 cells | 15 | none | 25 | (23, 2), (24, 1) | 984 |

The second row is the [earlier example D](cyclic-slopes.md#exact-checks) where the geometric test with a variable longest distance fails. A single different distance was already known to work there. The point here is a sufficient condition at arbitrary lengths. These drops are deliberately small and give no new estimate of the limiting constant.

A separate Codex session developed the inner-end argument for $`g_1=0`$ without a pulse. The construction above removes that restriction and treats two-member runs with both ends marked. A separate Codex mathematical review checked the written proof, including the signed edge orientations, pulse cancellation, degree comparison, restoration of the masks and final feasibility. The example replay is an author check. There is no Lean verification or external review. The general exchange problem and Erdős #36 remain open. In particular the two-distance argument leaves (1) and interior negative contacts with $`g_j>0`$, as well as the separate matching-end problem.
