# Noisy decoding forces centroid alignment at the internal diameter scale

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Work in the retained regular-polygon alternative of [the noisy decoder theorem](noisy-offset-decoder.md), with $`N\to\infty`$, $`N-o(N)`$ occupied sites, sizes $`m+o(m)`$, a nonzero maximum site diameter $`h`$, and fit $`o(1)`$ to its assigned unit vertices. The exact palette slack is $`o(Nm)`$ and every pin has $`o(Nm)`$ wrongly decoded partners, uniformly. These are conclusions of the previous trimming, not additional assumptions on its input.

**Result.** The site centroids are within $`O(h)`$, uniformly over all occupied sites, of a single translated, rotated and scaled copy of the assigned regular polygon. This compares the fit error to the actual cluster diameter, even when both are much larger than the site spacing. It improves the previous $`o(1)`$ fit alone and does not require exclusive distance bands.

## 1. An anchor sees the full offset palette in an interval of width $`O(h)`$

Take a fixed pair $`p_*,p_*'`$ realizing $`h`$ at a maximum-diameter site. For all but $`o(N)`$ unsigned shifts in any fixed bulk interval, both partners are retained, the global decoded palette $`\mathcal L_k`$ has size at most $`2m+o(m)`$, and both pins decode all but $`o(m)`$ of their true partners correctly, by [the previous label budget](noisy-offset-decoder.md#2-the-exact-label-budget-with-misassignments). For such shifts consider the hull intervals of the squared distances from **both** anchor pins to each of the two branches. The widths are $`O(h)`$ by the diameter bound. If they are disjoint, the one-sided cancellation argument yields two transverse projection bounds of size $`o(h)`$ for $`p_*-p_*'`$; this is impossible at fixed bulk angles. Thus the intervals meet. Their union, $`I_k`$, covers $`2m-o(m)`$ exact correctly decoded labels just from $`p_*`$, leaving only $`o(m)`$ of $`\mathcal L_k`$ outside $`I_k`$.

At any occupied site $`i`$, choose a representative pin $`p_i`$. For all but $`o(N)`$ unsigned shifts, uniformly for each $`i`$, both partners are present and $`p_i`$ makes only $`o(m)`$ errors to the two true partners. The bound follows by partitioning its $`o(Nm)`$ errors by their true shift. Whenever one of those shifts is an anchor shift, **each branch** from $`p_i`$ shares at least one correctly decoded label with $`I_k`$: it contributes $`m-o(m)`$ labels to a palette with only $`o(m)`$ outside $`I_k`$. As all clusters have diameter at most $`h`$, the squared centroid chord in each direction differs by $`O(h)`$ from that witness label. Writing $`a_i`$ for the actual centroid and $`\ell_k`$ for the midpoint of $`I_k`$, we obtain
```math
 \big||a_i-a_{i\pm k}|^2-\ell_k\big|\le C h. \tag{1}
```
For each fixed $`i`$ this holds at all but $`o(N)`$ shifts on fixed bulk intervals, uniformly, and the same $`\ell_k`$ works for every admissible $`i`$. Choose endpoint margins tending to zero sufficiently slowly to extend this density assertion to the full signed grid (use the same $`\ell_k`$ for both signs). The constant in (1) is absolute: transversality is used only to rule out disjointness at each fixed bulk cutoff, not in bounding the width when the intervals meet.

## 2. Signed first moments eliminate the alternating kernel

Minimize $`D=\max_{i:\,A_i\ne\varnothing}|a_i-z_i|`$ over one-phase models $`z_i=u+r e^{\mathrm{i}\theta}w_i`$, where $`w_i`$ are the assigned unit vertices and $`r>0`$. The original fit supplies $`D=o(1)`$. In that sublevel, evaluations at two well-separated occupied sites give $`u=o(1)`$ and $`r e^{\mathrm{i}\theta}=1+o(1)`$, uniformly, so a minimum exists by compactness. If $`D=0`$ we are done. Otherwise write $`a_i-z_i=x_i w_i+y_i J w_i`$, with $`J`$ a quarter-turn, filling both arrays by zero at holes. Linearizing the **signed** squared centroid chord at shift $`k`$, after subtracting the model chord and replacing the linear coefficients by those from $`w_i`$, gives
```math
 V_k(i)=2(1-\cos\alpha)(x_i+x_{i+k})+
        2\sin\alpha(y_{i+k}-y_i),\qquad \alpha=2\pi k/N,
```
with uniform error $`o(D)+O(D^2)=o(D)`$ wherever both sites exist. In particular $`V_k`$ is uniformly $`O(D)`$.

At all but $`o(N)`$ signed shifts, (1) applies for all but $`o(N)`$ sites; this follows from the per-site exceptional count, by double counting and a slowly vanishing threshold. On those shifts subtract the all-index mean $`\bar V_k`$. Comparison to a common constant on the valid sites and boundedness $`O(D)`$ on their complement give
```math
 |V_k(i)-\bar V_k|\le O(h)+o(D)
```
at every valid site. The complementary row-shift pairs occupy $`o(N^2)`$ of all pairs. Thus the centered operator has normalized squared $`\ell^2`$ norm $`O(h^2)+o(D^2)`$.

The average $`(V_k+V_{-k})/2`$ is exactly the [pooled operator](global-centroid-spectrum.md#2-coercivity-of-the-discrete-fourier-multipliers), so its uniform Fourier coercivity gives, up to a residual of normalized $`\ell^2`$ norm $`O(h)+o(D)`$, the displacement modes comprising a translation, a common radius change, a common angle change and, only for even $`N`$, the alternating tangent mode $`S(-1)^i`$. The first three modes give a constant signed chord derivative for every shift and are killed by centering. The last mode gives $`2S\sin\alpha((-1)^{i+k}-(-1)^i)`$, with normalized $`\ell^2`$ norm bounded below by an absolute constant times $`|S|`$ for large even $`N`$ (average over odd $`k`$ in a fixed bulk interval). The signed operator and its centering have bounded normalized $`\ell^2`$ operator norms by the triangle inequality and translation invariance of the grid average. Thus $`|S|=O(h)+o(D)`$; drop that mode. The resulting residual arrays $`X,Y`$, after subtracting only a single similarity displacement, have joint normalized $`\ell^2`$ norm $`M=O(h)+o(D)`$. The removed similarity coefficients are $`O(D)`$, by orthogonal projection onto the constant and first harmonic modes.

## 3. Upgrade to all sites without a diagonal noise assumption

Centering the signed operator on $`X,Y`$ gives exactly the same centered values as before. Its mean is $`4(1-\cos\alpha)\overline X`$, of size $`O(M)`$. For each *fixed* occupied $`i`$, choose shifts in $`[N/10,N/5]`$ for which (1) applies to **both branches from $`i`$** and both signed shifts have good global averages. There are $`\gg N`$ choices, by the uniform per-site exceptions and the global double count. For these $`k`$, both residual signed equations have right sides $`O(M+h)+o(D)`$. Their terms involving $`X_i,Y_i`$ are
```math
 2(1-\cos\alpha)X_i\mp 2\sin\alpha\,Y_i
```
for the two signs, respectively. Adding, and then subtracting, the two equations isolates the radial and tangential coordinates with coefficients bounded below on the chosen interval. For every term at a shifted site $`i\pm k`$, its mean absolute value over the selected $`k`$ is $`O(M)`$ by injectivity and Cauchy–Schwarz. Averaging gives $`|X_i|+|Y_i|=O(M+h)+o(D)`$, uniformly. This uses only outgoing errors from the fixed site. It does not infer that a diagonal family of row-shift pairs is well decoded from a global density statement.

Absorb the similarity displacement by changing $`u,r,\theta`$. The old similarity is $`o(1)`$ from the identity, and the increments are $`O(D)`$, so the error in realizing its linear update is $`o(D)+O(D^2)=o(D)`$. The new fit therefore has sup residual $`O(h)+o(D)`$, whence $`D=O(h)`$ by minimality.

**Next gap.** The conclusion puts every offset's true squared chord rows in an $`O(h)`$ interval around a common model chord. It makes second-moment comparisons scale correctly even if nominal bands strongly overlap. A remaining step is to exploit them without assuming that every row at a chosen extremal site is correctly decoded at one common shift. Neither the construction of a low-error decoder for an unrestricted configuration nor the full conjecture is established.
