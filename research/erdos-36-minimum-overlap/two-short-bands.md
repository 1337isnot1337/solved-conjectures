# Two bands of short maxima and unrestricted longer shifts

**Partial theorem for Erdős #36, independent review pending.** Suppose the maximizing magnitudes below half the board can be covered by two sufficiently narrow intervals. A nonnegative mixture of ordinary distance exchanges then lowers the whole peak. In particular **two arbitrary short magnitudes suffice**, regardless of how many longer magnitudes maximize, on which signs or in how many separate runs. No endpoint or rank hypothesis is used.

The [earlier dispersion theorem](short-shift-dispersion.md) permits one short interval and has a larger admissible width there. The [related-triple theorem](three-related-distances.md) uses a sum relation. The argument below combines global bounds on prefix masses with a finite check involving two short contacts and one long contact. The full finite problem, universal exchange question and exact limiting constant remain open.

## Statement and notation

On $`L=2n`$ unit cells put $`a_i=1`$ on the $`n`$ red cells and zero on the others. Put $`b_i=1-a_i`$ on the board and extend both colors by zero. Write $`C(k)=\sum_i a_i b_{i+k}`$, $`m=\max C`$ and call each signed maximizing integer $`k`$ a contact. A contact is short if $`|k|\lt n`$ and long otherwise. Zero is inactive. Define on the board
```math
V_s(i)=\sum_{\substack{j\text{ on board}\\|i-j|=s}}(a_j-a_i),\qquad
W_s=\frac{2V_s+V_{L-s}}{3},\qquad
G=1-2a=\frac1n\sum_{j=1}^{L-1}V_j .
```
The last sum counts every cell of opposite color once. Write $`B_v(k)=\sum_i v_i(b_{i+k}-a_{i-k})`$ for the first variation.

**Theorem.** Let $`s_1,s_2`$ be positive integer distances at most $`n`$, possibly equal. Suppose
```math
\min_{j=1,2}\|W_{|k|}-W_{s_j}\|_1\le m/2048
\qquad\text{at every short contact } k .
\tag{1}
```
Some convex combination of $`W_{s_1},W_{s_2},G`$ has strictly negative variation at every contact. A convenient sufficient condition is that every short magnitude lies within $`r`$ of one of the centers and
```math
4096(J+1)r\le m,
```
where $`J`$ counts changes between adjacent cells. Indeed for distances differing by $`h`$ each neighbor direction costs at most $`h+C(h)+C(-h)\le(J+1)h`$ in the sum of absolute differences. This applies also to the complementary distances. [Distance comparison](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s)

The conclusion gives a balanced fractional competitor. For a mixture $`v`$ as above, $`a+\epsilon v`$ has feasible heights for $`0\le\epsilon\le1/2`$ and overlap
```math
C(k)+\epsilon B_v(k)-\epsilon^2\sum_i v_i v_{i+k}.
```
For small positive $`\epsilon`$, strict negativity and the slack at inactive knots lower the maximum. The overlap of a unit step profile interpolates all integer knots affinely, so the decrease holds for the full real peak. This excludes finite attainment by the continuous characterization. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## Information from the whole board

Put $`H(s)=C(s)-C(-s)`$ and $`d_k=m-C(-k)`$ at a contact. As a difference of prefix and suffix red masses, $`H`$ is 1-Lipschitz with $`H(L-s)=H(s)`$. For every contact,
```math
B_G(k)=L-|k|-4m+d_k,\qquad d_k=\mathop{\mathrm{sgn}}(k) H(|k|).
```
The [prefix imbalance inequalities](prefix-imbalance.md) applied after dividing all lengths by $`n`$ give the following constraints on any set of contacts.

* For two opposite signs $`i,j`$, $`d_i+d_j\le m`$. Apply the equal-strip bound (2) there after folding the magnitudes into $`[0,n]`$.
* For a long contact $`\ell`$, $`d_\ell\le|H(n)|+|\ell|-n`$, so
  $`100B_G(\ell)+129n\le250m`$.
* For a short $`k`$ and a long $`\ell`$ of opposite signs,
  $`d_k+d_\ell\le|H(|k|)-H(n)|+|\ell|-n`$. Thus
  $`25(B_G(k)+B_G(\ell)+|k|)\le4n`$.

In particular a probability on contacts with nonnegative average slope on every exchange must put **more than two fifths** of its mass on short contacts. Otherwise use $`B_G(k)\le2n-4m`$ for short contacts, since $`d_k\le |k|`$, and the second bullet for long ones. If $`n\lt2m`$, the short bound is negative and the long contacts satisfy $`B_G(\ell)\le n-3m\lt0`$. For $`n\ge2m`$ the larger bound is the short one, and the resulting average is at most $`13n/500-m/10\lt0`$, using $`n/m\lt66/25`$ from [White, Theorem 1](https://arxiv.org/pdf/2201.05704). The [previous mass bound](shift-distribution.md) was $`9/41`$.

## Local comparisons imply the theorem

Here are the three comparisons proved below. In each row some convex mixture of the indicated directions has slope **strictly below** $`-m/2048`$ at all listed contacts. Letters $`k,k'`$ denote short contacts and $`\ell`$ denotes a long one. Repetitions and equal magnitudes are allowed.

| Contacts tested | Directions |
|---|---|
| $`k,k'`$ | $`W_{\lvert k\rvert},W_{\lvert k'\rvert}`$ |
| $`k,\ell`$ | $`W_{\lvert k\rvert},G`$ |
| $`k,k',\ell`$ | $`W_{\lvert k\rvert},W_{\lvert k'\rvert},G`$ |

Replace the directions for short contacts by the corresponding centers in (1). Each mixture's variation changes by at most $`m/2048`$ at **any** contact, since the gradient entries have absolute value at most one. The resulting inequalities are strict at zero.

Consider the region of coefficients on the three directions of the theorem that give negative slope at a specified contact. These regions are convex subsets of a triangle. By planar Helly it suffices to treat any three contacts, allowing repeats. For three short contacts restrict to the edge of the two short directions. The first comparison gives pairwise intersection of the three intervals on that edge. For two short contacts and one long contact use the third comparison. For just one short contact restrict to the edge joining its center and $`G`$. The second comparison handles each short and long pair. The long contacts share $`G`$, since $`B_G(\ell)\le n-3m\lt0`$. This also settles three long contacts. The interval arguments use only the finite intersection property for pairwise intersecting intervals. This proves the theorem.

## Integer proof of the comparisons

### Encoding the contacts

For $`q`$ marked contacts ($`q=2,3`$), sort their folded distances $`u=\min(|k|,L-|k|)`$. Record which index, if any, is long. Reflect to make the sign at the first index positive. At each center $`x`$ read the red bits at the cyclic offsets
```math
0,u_1,\ldots,u_q,L-u_q,\ldots,L-u_1
```
on the board modulo $`L`$. Also record the number of slots before wrapping. These give 160 patterns for two contacts or 896 for three. Ties can use either order. In an actual population the bits at coinciding sites agree. Let $`X`$ be pattern counts divided by $`m`$, so $`X\ge0`$ and $`\sum X=L/m\le132/25`$.

The [verifier](check_two_short_bands.py) uses the five-slot population from [the first dispersion proof](short-shift-dispersion.md#finite-proof-of-the-pair-inequality) and its seven-slot extension. The center is balanced with normalized red mass at most $`66/25`$. All slots have the same red mass. For each complementary pair of offsets the sum of the two wrap counts is the population size.

For two different slot indices $`i,j`$ starting at zero, mark the bits and whether the directed arc crosses the cut. With $`w`$ slots before wrapping, the crossing indicator is
```math
\mathbf1_{\{j\ge w\}}-\mathbf1_{\{i\ge w\}}+\mathbf1_{\{j\lt i\}} .
```
These marked counts agree at equal formal displacements, using the vectors $`0,e_1,\ldots,e_q,-e_q,\ldots,-e_1`$. Translating the center aligns the two origins, and the formal displacement fixes the directed arc modulo the board length. At strict spacings each such arc has length strictly between zero and the board length, so equal formal displacements give equal arc lengths. Continuity of these ordered lengths preserves equality at ties, even if the limit is zero or the whole board length. The red-blue count with a specified crossing status is at most one, since the actual signed displacement is fixed.

The marked contact counts equal one. Append the three constraints from the whole board whenever the indicated contacts are present. For a positive displacement retain the forward residue only before wrapping and the backward residue only after wrapping. Reverse the tests for a negative displacement. Thus the two contact counts, forward and reverse, and the gradient are read from the bits at opposite offsets. The inward sign $`1-2a_x`$ times the gradient gives the entry of the uniform column. Multiply this entry by twice the number of unlike neighbors at distance $`s`$ plus the number at $`L-s`$ to obtain the column for $`3W_s`$.

### Covering the contact probabilities

Form the matrix $`M(X)`$ with rows the tested contacts and columns their indicated directions, with entries $`B_v(k)/m`$. They are linear in $`X`$. By finite minimax it suffices for every probability $`p`$ on the tested contacts to give a column mixture $`w`$ with $`p^\mathsf{T}M(X)w\lt-1/2048`$. The simplex and its vertices below describe **contact probabilities**.

There are six pair cases (two relative signs and three choices for the long index, including none) and twelve triple cases (four relative sign patterns and three long indices). The [certificate](two-short-bands.json) starts at the unit simplex in each case. A branch bisects the named edge, replacing one endpoint by the midpoint in each child. These two closed simplices cover their parent. At a terminal simplex let $`p_i`$ be its vertices. The file specifies a column mixture $`w_i`$ for each vertex in units of $`10^{-6}`$. For every $`i\le j`$ the verifier proves
```math
\frac{p_i^\mathsf{T}M(X)w_j+p_j^\mathsf{T}M(X)w_i}{2}\lt-1/2048.
\tag{3}
```
Indeed, for $`p=\sum_i t_i p_i`$ take $`w=\sum_i t_i w_i`$. The desired value is the convex combination of (3) with coefficients $`t_i^2`$ on the diagonal and $`2t_it_j`$ off it. This proves each comparison for every actual population.

Write the left side of (3) as $`cX`$. For constraints $`A_iX\le b_i`$, use the supplied multipliers $`y_i`$ in units of $`10^{-10}`$, nonnegative except on equalities. A rigorous upper bound is
```math
\sum_i y_i b_i+\frac{132}{25}\max\left(0,\ \max_j\left(c_j-\sum_i y_i A_{ij}\right)\right).
```
This follows from nonnegativity and the population size bound. All strict comparisons use integers after clearing denominators. The 65 terminal simplices have 360 dual checks in total. For reproduction one can search for the vertex mixtures by imposing (3) on a growing list of candidate populations, maximizing each left side over the linear constraints to obtain the next population or its dual. Bisect when no common choices are found. Only the stored feasible choices and bounds are used in the proof.

## Two separated short groups and a long plateau

Use the following 120 bits in order.
```text
101010110011101101101010110001111111100011110111101111011100
010000000000000000000100000111001000011111001110101100011011
```
Replace each bit by $`d`$ copies and interchange the first $`h`$ cells of blocks 69 and 87, numbered from zero. For integers $`d\ge4h`$, $`h\ge1`$, the word has $`60d`$ cells per color, 50 changes, and
```math
m=28d,\qquad K=[-24d-h,-24d]\cup\{-3d,3d\}\cup[60d,62d]
```
at the integer knots. Every cell is an endpoint of a maximizing pair. For $`d\ge8192h`$ the two centers $`3d,24d`$ with radius $`h`$ satisfy the theorem. The short diameter already exceeds the single-band threshold. The choice $`d=8192h+1`$ gives unbounded ties without a common dilation factor, since a change occurs at $`d`$ and another at $`69d+h`$.

In the entire range $`d\ge4h`$, adding $`(W_{3d}+W_{24d})/8`$ gives peak $`(15721d-18h)/576`$ at $`9d`$. The checker tests $`(d,h)=(4,1),(1,0)`$. Original and moved heights are fixed on the two parts of each block. The breakpoints $`jd,jd\pm h`$ keep their order, with ties at $`h=0`$. All overlap values there are homogeneous linear forms in $`d,h`$, since intersections of translated block pieces have lengths of this form. The two tests therefore verify the peak and its decrease throughout the cone. For the precise original maximizing set use the strict gaps on the first ray and the fact that each claimed active breakpoint collapses to a maximizer on the second. Partner incidences at the active breakpoints are constant on the four residue classes cut out by $`0,h,2h,d-h,d`$, so the first ray also checks full endpoint coverage.

```sh
python3 -I -O -B check_two_short_bands.py
```

This command includes the 297 [prefix certificates](prefix-imbalance.json), the 360 exchange certificates, direct comparisons of the cyclic coding with signed counts and slopes on 14,804 small cases, and the example checks. The example illustrates the exchange theorem. Its normalized peak exceeds the known upper bound.

**Scope and attribution.** The mass test and the five-slot encoding build on [shift distribution](shift-distribution.md) and [short-shift dispersion](short-shift-dispersion.md). The moment identities, comparison of nearby distances and Helly arguments have the antecedents linked above and in [two active distances](two-active-distances.md). The prefix bounds, joint comparison with a long contact and two-band conclusion are submitted for independent review. The December 23 bounded search checked the primary sources, [problem record](https://www.erdosproblems.com/36), [optimization catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html), both permanent branches and [campaign history](https://github.com/1337isnot1337/solved-conjectures/issues/1278). No matching resolution was found.
