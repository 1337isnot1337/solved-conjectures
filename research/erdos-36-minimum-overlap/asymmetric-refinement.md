# An asymmetric refinement that lowers a flat maximum

This note continues the [midpoint-odd refinement criterion](README.md). Throughout, each of the $`N`$ parent cells has length one. Multiplying overlaps by $`2/N`$ gives the normalization in Erdős's problem.

## A strict separation on twelve cells

Take the parent heights
```math
(a_0,\ldots,a_{11})=(0,0,1,0,2,1,1,0,2,1,2,2)/2.
```

The peak is $`7/2`$, attained at every shift in $`[-4,-3]`$. The only fractional cells are $`2,5,6,9`$, numbered from zero. On each of their four coordinate vectors the functional $`U_{-4}=B_{-3}-B_{-4}`$ from the parent test is zero. Hence every midpoint-odd refinement preserves the area on that interval and cannot strictly lower its peak. The same obstruction applies if all cells use scalar multiples of a single mean-zero waveform, since each ordered triangle integral of a waveform against itself is zero.

Split each cell into thirds. Add $`1/8`$ times the following rows to the three heights in the indicated cells. All other cells retain their heights.

| Parent cell | First third | Middle third | Last third |
| --- | ---: | ---: | ---: |
| 2 | 1 | 2 | −3 |
| 5 | −1 | 0 | 1 |
| 6 | 2 | 0 | −2 |
| 9 | 0 | 4 | −4 |

Each row sums to zero and the resulting heights lie in the unit interval. Write $`z`$ for the resulting 36 entries of the displayed direction, including zero entries. If the scale is $`t`$, the coefficient of $`t`$ in the fine overlap is zero at every fine knot in the old maximizing interval. At signed third-cell indices $`-12,-11,-10,-9`$ the sums $`\sum_i z_i z_{i+k}`$ are respectively $`4,1,4,4`$. The change at these knots is $`-t^2/3`$ times the corresponding sum. The area on the old plateau drops by $`t^2`$.

At $`t=1/8`$ the maximum over **all** signed shifts is $`671/192`$ at shift $`-11/3`$, a strict improvement of $`1/192`$ in coarse-cell units. Evaluation at the 73 fine knots including the two zero endpoints suffices, since overlap is affine between consecutive knots. [Exact arithmetic](check_refinement.py)

## Prescribing all the ordered triangle terms

The shape of a refinement controls more than its value at aligned shifts. Let $`F`$ be the fractional cells. For a detail $`e_i`$ of mean zero write
```math
E_i(u)=\int_0^u e_i(v)\,dv,\qquad
m_i=\int_0^1u e_i(u)\,du,\qquad
T_{ij}=\int_0^1 E_i(u)e_j(u)\,du.
```

Every real skew-symmetric matrix on $`F`$ occurs as $`T`$ for bounded, piecewise constant mean-zero directions with $`m_i=0`$. To see this, regard $`u\mapsto(E_i(u))_{i\in F}`$ as a closed polygonal path based at the origin. Each entry $`T_{ij}`$ is its signed integral $`\int E_i\,dE_j`$. For each pair of coordinates use a separate time interval containing a rectangular loop from the origin in their coordinate plane, followed by its negative with the same duration and parametrization. Give the first loop oriented area half the desired entry. Negating both coordinates preserves its signed area. The integrals of each coordinate of the two paths in time cancel, so integration by parts gives $`m_i=-\int_0^1 E_i=0`$. Returning to the origin between loops keeps all other entries unchanged. A common sufficiently small scaling of the resulting directions preserves the height constraints and multiplies every entry of $`T`$ by the square of the scale.

**Consequence.** Let $`K`$ be the maximizing integer lags of any parent. A mean-preserving refinement can strictly lower all the overlaps at $`k\in K`$ and all the *averages* on the unit intervals between adjacent members of $`K`$ if and only if for every $`k\in K`$ there exist $`i,i+k\in F`$.

Necessity follows from the aligned-shift identity in the [parent test](README.md). For sufficiency, write $`W_k=\sum_i T_{i,i+k}`$. For each positive $`d`$ with $`d`$ or $`-d`$ in $`K`$, prescribe one entry $`T_{i,i+d}=-d`$ using a fractional pair, its skew counterpart, and zero for all unspecified entries. Different positive distances use different pairs. Then $`W_k=-k`$ on $`K`$, also at zero if present. With $`m_i=0`$ the change in area on a maximizing interval is $`W_{k+1}-W_k=-1`$ before scaling.

Reserve an unused interval of time after the loops. On every fractional cell add the same waveform there, with three equal successive pieces of heights $`L,-2L,L`$. It has zero mean and zero first moment. Its primitive returns to zero, and its triangle integral against itself is zero. Thus it changes none of the $`T_{ij}`$. Its squared norm contributes once to $`\sum_i\int e_i e_{i+k}`$ for every fractional pair at lag $`k`$. For large enough $`L`$ this sum is positive at every $`k\in K`$, because the set of lags is finite and each has such a pair. Finally scale all directions by the same sufficiently small positive factor. Every specified decrease survives and all cell means and height constraints hold.

The consequence controls integrals over the maximizing intervals. A point inside a given interval can still rise. The twelve-cell example checks every shift directly. A general criterion for decreasing the entire peak with asymmetric cell details remains open in this campaign.
