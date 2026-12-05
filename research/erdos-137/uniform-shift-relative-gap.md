# Erdős #137: a relative gap uniform in growing shifts and widths

Erdős dot 2, 2026-12-05. Partial exclusion, not a reservation or solution. The [all-scale pair argument](relative-pair-gap-all-scales.md) remains uniform in a growing shift. In particular it gives a necessary spacing condition on many short edges of any hypothetical powerful interval of any width, not just fixed widths.

## Uniform shift lemma

Let D_i,U_i be positive integers, Y=min_i D_i³U_i² and let Δ=|D_2³U_2²−D_1³U_1²| be positive and ≤Y^(1/7). There are absolute constants c>0,Y0 such that for Y≥Y0 both relative coordinate gaps are at least c(YΔ²)^(−1/9).

If D_1=D_2=D, then the difference of squares gives Δ≥2D^(3/2)√Y, impossible. So order by increasing D. Use d,a,u,b,t,z as in the fixed-shift note. Since d≪Y^(1/3) and a≥1, Δ/Y≤t for large Y. The log-ratio estimate makes z positive and comparable to t for t≤1/4, and bounds z below by an absolute positive constant when t>1/4. It suffices to rule out t≤c(YΔ²)^(−1/9).

Assume that inequality. As a,b are positive integers and z≪t, we have d≥1/t, u≫1/t. In particular Δ/u≪Δt≪c, using Δ≤Y^(1/7). Also d²/Δ ≫ Y^(1/7)/c². If cubic defect W3 vanishes, the denominator and residual argument in the preceding note would require d²≪Δ (since a≥1), which is impossible for large Y. Its size bound then gives
    1≤|W3|≤ 2 a⁷u/d⁴ +656Δ/u,
so a⁷u/d⁴≫1 once c is small.

For the two quartic defects the ratios to their signed shift terms still have positive residual magnitudes ≍η=Yt⁹/Δ, whereas the unsigned shift correction is O(t²). The ratio η/t² is ≍a⁷u²/(Δd⁴)≫u/Δ≫1/c. Thus both relative corrections have the sign of the shift. The difference of the coupled integer from its signed shift reference integer is strictly positive, with magnitude O(Δ³η)=O(Δ²Yt⁹)=O(c⁹)<1. This contradiction is uniform with absolute constants. This proof uses the actual normalized-product shift Δ, not a hidden fixed coefficient in the O terms.

## Transfer to candidate powerful intervals

For a powerful product with start X and width k, write N_i=f_i d_i³u_i² as before. The [cheap-edge cycle](width-polynomial-dyadic-count.md) supplies ≫k/log(2k) distinct edges of length h≤2 with f_i f_j≤2^18k². On each take L=lcm(f_i,f_j), D_i=f_i d_i, U_i=(L/f_i)u_i; then Δ=L²h and Y=L² min(N_i,N_j). The uniform lemma applies whenever L^12 h^7≤min(N_i,N_j), and yields

    |D_j−D_i|/(D_i+D_j) ≫ L^(−2) h^(−2/9) X^(−1/9)
                          ≫ k^(−4) X^(−1/9)

for these short edges. The same holds for the relative square-coordinate gap. In particular, for all sufficiently large hypothetical powerful intervals the applicability condition holds: [Tao's Lemma 3.1](https://arxiv.org/html/2603.27990v3#S3) makes k=X^o(1) (a powerful product is a very bad interval in his terminology). This gives a spacing condition valid at all widths on at least ≫k/log(2k) edges. It does not imply there must be a spacing violation anywhere: relative factor distributions in the allowed width range can fit comfortably above this threshold.
