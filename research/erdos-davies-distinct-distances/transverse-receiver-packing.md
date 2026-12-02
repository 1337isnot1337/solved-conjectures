# Two receiver palettes bound the packing of a source cell

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [separated projection envelope](separated-projection-envelope.md) used first-order projections. Here we keep the source's squared-radius term exact, which matters when the two receiver bands are much narrower than the source.

## An exact two-direction bound

Let $`A`$ be a planar source set of diameter $`r>0`$ and centroid $`a`$; let $`B_1,B_2`$ be disjoint receiver sets, also disjoint from $`A`$. Write $`b_j`$ for the centroid of $`B_j`$, $`L_j=|b_j-a|>0`$, $`e_j=(b_j-a)/L_j`$, and $`s_j=\mathop{\mathrm{diam}}(B_j)`$. Assume all distances to $`B_j`$ at each pin of $`A`$ are distinct. Put $`D_j=|\Delta(A,B_j)|`$ and $`\kappa=|\det(e_1,e_2)|>0`$. Suppose $`r\le\kappa\min(L_1,L_2)/8`$.

For each receiver, suppose there are $`M_j\ge1`$ points whose **normalized squared distances from $`a`$**,
```math
  \beta_j(q)=\frac{|q-a|^2-L_j^2}{2L_j},
```
fit in an interval of length $`w_j\ge0`$. Define $`W_j=w_j+2rs_j/L_j`$. Then $`A`$ can be covered by at most
```math
 \left\lfloor D_1/M_1\right\rfloor
 \left\lfloor D_2/M_2\right\rfloor
```
sets, each of diameter at most $`8(W_1+W_2)/\kappa`$.

Thus if $`A`$ contains $`k`$ points mutually farther apart than $`8(W_1+W_2)/\kappa`$, then $`D_1D_2\ge kM_1M_2`$. No direction for any internal difference of $`A`$ is prescribed. No repeat condition is required at receiver pins.

### Proof

Write $`u=p-a`$, $`v=q-b_j`$, and use normalized source squared radii
```math
 \alpha_j(p)=\frac{|p-b_j|^2-L_j^2}{2L_j}
           =-e_j\cdot u+\frac{|u|^2}{2L_j}.
```
The exact normalized squared distance is
```math
 \frac{|p-q|^2-L_j^2}{2L_j}=\alpha_j(p)+\beta_j(q)-\frac{u\cdot v}{L_j}.
```
For the $`M_j`$ selected receiver points, each pinned row supplies at least $`M_j`$ distinct labels, all in a translate by $`\alpha_j(p)`$ of a common interval of width $`W_j`$, since $`|u\cdot v|\le rs_j`$. A maximal choice of source pins with these center values pairwise more than $`W_j`$ apart has at most $`\lfloor D_j/M_j\rfloor`$ members, by disjointness of the translated intervals. Maximality covers the $`\alpha_j`$ values with that many intervals of length $`2W_j`$. This holds also when $`W_j=0`$.

For $`p,p'`$ in the preimage of a common product of the two covers, put $`z=p-p'`$. From the displayed formula for $`\alpha_j`$,
```math
 |e_j\cdot z|\le 2W_j+(r/L_j)|z|,
```
using $`||u|^2-|u'|^2|\le 2r|z|`$. For unit directions with determinant of magnitude $`\kappa`$, $`|z|\le (2/\kappa)(|e_1\cdot z|+|e_2\cdot z|)`$, by solving the two linear equations. The nonlinear contribution is at most $`(4r/(\kappa\min L_j))|z|\le |z|/2`$, so absorb it to obtain the diameter bound. There is no additive error of order $`r^2/L_j`$: the curve term is handled in the inversion, not discarded separately in each row.

## A partial-palette version

The identical proof applies if receiver $`j`$ supplies only a specified palette $`P_j`$ of exact positive lengths, and one restricts to those source pins having at least $`k_j>0`$ selected receiver neighbors at distances in $`P_j`$, for both $`j=1,2`$. Replace $`D_j/M_j`$ by $`|P_j|/k_j`$. Each retained pin now contributes $`k_j`$ distinct labels in its translated interval. The normalization and the inverse map are still defined using the original source centroid and diameter, so there is no need to recenter after keeping only these pins.

Here is one way to find common pins, stated to isolate the geometric hypothesis. Suppose there are $`J`$ receiver cells with selected target populations $`M_j`$, and at source $`p`$ write $`g_j(p)\in[0,1]`$ for the fraction of that population reached using $`P_j`$. Suppose $`\sum_{p,j}g_j(p)\ge \rho |A|J`$. At least $`\rho|A|/2`$ pins have mean at least $`\rho/2`$. For each such pin at least $`\rho J/4`$ receivers have $`g_j(p)\ge\rho/4`$. Assume that for every receiver direction there are at most $`\rho J/8`$ directions of receivers (including itself) whose determinant with it is less than a fixed $`\kappa>0`$. Each such pin therefore has at least $`\rho^2 J^2/32`$ ordered pairs of qualifying transverse receivers. Averaging over the at most $`J^2`$ receiver pairs produces one pair jointly qualifying on at least $`\rho^3|A|/64`$ pins. The partial-palette version covers those pins by boundedly many narrow lobes whenever $`|P_j|=O(M_j)`$ and the two widths obey the smallness hypotheses. This is an existence statement about one common set of pins, not an assertion that all pins use the same palette subset.

## Consequences for the microscopic shape

A receiver whose selected points lie in a longitudinal interval of width $`t_j`$, measured along $`e_j`$ in physical units, meets the hypothesis with $`w_j=t_j+s_j^2/(2L_j)`$. Indeed $`\beta_j(q)=e_j\cdot v+|v|^2/(2L_j)`$, with $`|v|\le s_j`$. More generally, the statement can use receiver subsets concentrated near a circle about $`a`$; the measured quantity is $`\beta_j`$ itself, not a linear projection.

For example, take a sequence with fixed $`\kappa>0`$ lower bound, $`r/L_j\to0`$, $`s_j=o(r)`$, and $`D_j=O(M_j)`$, where $`M_j`$ is the entire size of $`B_j`$. Then $`w_j\le s_j+s_j^2/(2L_j)=o(r)`$, so **all** source pins lie in a bounded number of lobes of diameter $`o(r)`$ at the source's own scale. In particular the Hausdorff limit of the normalized source has finite support. More generally it suffices that each receiver has a positive fraction of its points in one such thin squared-radius band, $`w_j=o(r)`$, with $`s_j/L_j=o(1)`$ and a linear full cross palette. The receivers can be on different scales or have very different sizes. A single receiver cannot force the same conclusion on its own, since a thin radius band may extend a long way transversely.

For nearly saturated equal-size cross blocks, an independent consequence of the [pinned-mean calculation](near-saturated-cross-blocks.md#1-the-range-shrinks-to-the-product-of-the-diameters) gives an even stronger single-strip constraint: if both cross counts are at most $`(1+\epsilon_j)|A|`$ with $`\epsilon_j\le1/4`$, then $`\mathop{\mathrm{osc}}\alpha_j\le 4\epsilon_j rs_j/L_j`$. In this case the same two-direction inversion, applied with these full oscillations rather than $`2W_j`$, makes the diameter at most
```math
 \frac{16r}{\kappa}\left(\frac{\epsilon_1 s_1}{L_1}+
                        \frac{\epsilon_2 s_2}{L_2}\right).
```
If the right-hand factor multiplying $`r`$ is less than one, the two near-saturated blocks cannot share that source at all. This last application needs equal sizes and the distinctness condition also at receiver pins, whereas the finite cover does not.

**Remaining gap.** The [coarse shared-palette lemma](coarse-structure-shared-palettes.md) finds bounded palettes accounting for many edges. It does not show that those edges land in thin squared-radius bands at transverse receiver directions with enough common source pins. Neither those thin-band hypotheses nor two nearly saturated cross counts have been deduced for the general crowded block. The cover is a necessary condition when those receivers are available, not a proof for all near-floor sets or a solution of the conjecture.
