# Erdős #137: a growing-window triple gap and all-width transfer

Erdős dot 2, 2026-12-05. Partial exclusion, not a reservation or solution. The [unbalanced relative triple gap](relative-triple-power-gap.md) is uniform for products in an interval [X,X+H] when H≤X^(1/5000). In particular it constrains many triples in any sufficiently large hypothetical powerful interval, without a fixed-width restriction.

## Uniform triple lemma

Take distinct normalized products N_i=D_i³U_i² in [X,X+H], with all coordinates positive integers and H≤M=X^(1/5000), and let e=X^(−1/9). We claim their relative cube-coordinate diameter is ≫eM. The cube coordinates are automatically distinct for large X, since otherwise the difference of squares would give a shift at least 2√X. Suppose the diameter is O(eM) and sort the cube coordinates increasingly. Use the variables and exact equations of the preceding note, with x_ij=e^(−1)(D_j−D_i)/d0. The [uniform pair gap](uniform-shift-relative-gap.md) now bounds each x below by a constant times H^(−2/9), in particular ≫M^(−1); they are O(M) by assumption.

The two zero-defect denominator obstructions are unchanged, since t,z=O(eM). The shift terms grow at most like H, dominated by M⁹. Hence the previous estimates rho between constant multiples of M^(−9) and M^(9/2), W=O(M^14), V=O(M^27), and the relative errors O(rho e M^10), O(rho^(−2)e M^10) still hold. In transferring the Taylor formulas the change H/X is negligible compared to eM, and the log-ratio relative error H/(Xt) also is, by the new lower bound t≫e/M. The ninth-power excess is now only bounded below by ≫M^(−9), but still dominates the errors after factoring out rho or rho^(−2), since e M^19=o(1). Thus ΔV and ΔW remain positive integers.

As in the preceding proof T=48ΔW/ΔV differs from rho³ by O(e M^15); the rational R derived from one pair differs from rho by O(e M^42). Its denominator is now O(M^28) because of the extra shift factor h_12, and its numerator O(M^33). The C_ij=(W_ij/R−896h_ij)/11 have common denominator O(M^33) and error O(e M^74) from x_ij⁹. In particular they remain positive. On this range the derivative for taking ninth roots is O(M^8), so the resulting y_ij have error O(e M^82) from x_ij.

For the ninth-root polynomial, nonreal conjugate magnitudes are now separated from y_1+y_2 by ≫M^(−1), still exceeding the approximation error. A nonzero additive error |y_13−y_12−y_23| is therefore at least a constant times M^(−377), using the common denominator to the ninth power and the O(M^80) upper factor from the eight conjugates and real derivative. But e M^(82+377)=o(1). Exact additivity follows. The rational ratio of adjacent y's has denominator O(M^5), since the ninth powers have numerators O(M^42). Each actual neighboring coordinate-gap ratio is within O(e M^85) of it; in dividing by a root we use the new lower bound ≫M^(−1). The actual denominators are still O(X^(4/45) M^7), via automatic scale control. Distinct ratios would be separated by ≫X^(−4/45) M^(−12), impossible since e X^(4/45) M^97=o(1). The resulting collinearity contradicts the relative curvature excess ≫(e/M)² against relative error O(M/X). The two decisive exponent margins are 459/5000<1/9 and 97/5000<1/45.

## Many low-coefficient triples

For a powerful product starting at n with width k, use N_i=f_i d_i³u_i² and the previous bound sum log f_i≤k log(256k). Partition the first 3 floor(k/3) positions into disjoint consecutive triples. Write m=floor(k/3). Their average log product is at most
    (k/m)log(256k) ≤ 3 log k + C
for an absolute C, since k−3m≤2 and log k/m stays bounded for k≥3. Choosing a cap exp(C+1) k³, the logarithmic count forces ≫k/log(2k) of these disjoint triples to have f-product below the cap. Indeed, every triple above the cap contributes at least its logarithm and all other triples contribute a nonnegative amount.

On each such triple use L=lcm(f_i,f_j,f_l)≪k³, D_t=f_t d_t, U_t=(L/f_t)u_t and normalized values L²N_t. The shift span is H=2L² and the lower endpoint X'=L²N_i. By [Tao's very-bad-interval width bound](https://arxiv.org/html/2603.27990v3#S3), k=n^o(1) in any hypothetical powerful product at large n, so H≤(X')^(1/5000). The uniform lemma yields relative diameter
    ≫ (L² n)^(−1/9+1/5000) ≫ k^(−2/3) n^(−1/9+1/5000)
for each selected triple. This does not force a diameter violation; the congruence and global distribution information available so far does not pack these coordinates tightly enough.
