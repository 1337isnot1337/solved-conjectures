# Indices 32 and 12 are required in the order-192 S4 case

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. In the remaining pure-two order-192 $`S_4`$ branch at quotient 2-part 64, **32 and 12 are both mandatory**. The finite checks use only the original $`S_4`$ masks and necessary local constraints, not an order-192 group classification.

Use the [sparse parity fibers](a5-sixth-factor-of-two-order192-s4-layer-footprints.md). Write $`h_0`$ for a part's index in its original $`S_4`$ image and $`t`$ for its local index in the action kernel above $`N`$. After the odd Hall reduction, its index in $`B`$ is $`h_B=h_0\,2^{v_2(t)}`$: the odd Hall kernel contributes no power of 2 and the quotient of the original action kernel by it is a 2-group. The remaining local kernel index is $`\ell\in M`$. If $`h_B`$ is divisible by 3, then it is even and its global row is in $`6D_5`$. To see the evenness, an odd projected index is 1 or 3, which is coprime to the universal index-4 mask and cannot avoid it. An original projected $`h_0=1,3`$ is excluded for the same reason.

Index 32 was already forced for both cases with 16 of original projected index 8 by the [odd Hall argument](a5-sixth-factor-of-two-pure-two-odd-hall.md). The remaining case has 8 and 16 both of original index 4. Suppose 32 is absent. The sparse fibers then have two available points each before considering 64. If 64 is absent too, a non-anchor pure-2 projected row must have $`h_B\ge16`$ if it crosses both halves and $`h_B\ge32`$ if it is contained in one parity. The global pool is contained in $`\{4,8\}\cup6D_5\cup16D_2`$, omitting 32 and 64. (Index 16 is already counted in $`16D_2`$.) If 64 is present it consumes one point in one parity; all non-anchor pure-2 projected rows then have $`h_B\ge32`$. The pool is $`\{4,8,16\}\cup6D_5\cup32D_1`$, omitting 32 (64 is already counted in $`32D_1`$). These two bounds give the respective excesses
```math
 \frac14+\frac18+\frac{w(D_5)}6+\frac{w(D_2)}{24}
  -1-\frac1{32}-\frac1{64}
 \quad\hbox{and}\quad\frac14+\frac18+\frac1{16}+\frac{w(D_5)}6+
 \frac{w(D_1)}{48}-1-\frac1{32}.
```
Here the respective intersections of the two infinite pools are $`48D_2`$ and $`96D_1`$; the checker uses these expressions separately. Exact packing closes the two cases at cutoff 850 in 14,987 and 69,279 nodes respectively.

With 32 now present, all non-anchor pure-2 projections have $`h_B\ge32`$ if no 64 occurs, and $`h_B\ge64`$ when 64 occurs. This follows by adding the projected footprints: if a parity has already been exhausted the other decreases from four to two or one; otherwise the crossing 32 makes both sizes one, or a contained 32 exhausts one with two in the other. Hence the global excess is at most
```math
 \tfrac14+\tfrac18+\tfrac1{16}+w(D_5)/6+w(D_1)/48-1-1/64
 \quad(\text{no }64)
```
or the same expression with $`w(D_0)/96`$ in place of $`w(D_1)/48-1/64`$ when 64 occurs. Neither counts a duplicate pure anchor. If 12 is absent, the residual is $`0.02372408\ldots`$ or $`0.03153658\ldots`$, forcing 18 and 24. The [same checker](check_order192_s4_sparse_omit32.js) closes each of the eight original-mask combinations at cutoff 750, in 17 nodes per case.

The original-index patterns for $`8,16,32`$ are $`(8,8,8),(4,8,8),(4,4,8),(4,4,4)`$: at the first original index 8 its parity is exhausted, forcing later pure anchors to the other parity. If one side is exhausted, the checker pins it to even by an allowed translation and uses only symmetry maps preserving parity. Each finite placement check enforces necessary pairwise coprimality tests, per-fiber reciprocal capacity, and arm splitting for universal relative 2-, 3-, and 4-slices. All mass after the cutoff remains credited by the above infinite upper envelopes. This proves the forced indices, not the $`S_4`$ exclusion.

The same sparse-fiber envelopes also force **18** after 12 is known. Omitting 18 while retaining 6,8,12,16,32 and the selected 64 status closes the same eight exact checks at cutoff 950: 155 nodes in each 64-absent case and 1,109 in each 64-present case. The certificate is appended to the same executable. No assumptions on the odd exponents or an order-192 census are added.
