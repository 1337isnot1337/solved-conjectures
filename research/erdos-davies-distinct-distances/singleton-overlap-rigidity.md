# Exact two-phase rigidity for singleton sites with fixed-scale overlap

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Unlike the [tight-grid result](parity-free-grid-stopping.md), the fit here is a small fixed multiple of the site spacing, and we deliberately leave the endpoint distance bands uncontrolled. At singleton sites, the exact paired first moments suffice; no separate signed palette or sparse rank argument is needed.

**Theorem.** There are absolute $`c,\eta>0`$ such that for all sufficiently large $`N`$, the following holds. Put $`w_j=e^{2\pi \mathrm{i}j/N}`$, identifying the plane with $`\mathbb C`$. Let $`I\subset\mathbb Z/N\mathbb Z`$ omit at most $`\eta N`$ indices, with one point $`p_j`$ per occupied site, $`|p_j-w_j|\le c/N`$. If the points are isosceles-free and $`n=|I|`$, then $`\Delta-(n-1)>\eta N`$. The original conjecture does not assume any grid fitting.

## 1. Exact paired means on most shifts

Fix a small constant $`\epsilon>0`$, to be chosen independently of $`N`$. Keep unsigned steps $`k`$ with $`\epsilon N\le k\le(1/2-\epsilon)N`$. Their reference squared chords are $`2-2\cos(2\pi k/N)`$; by monotonicity and the mean value theorem, the gap to any other unsigned reference squared chord (including the nearest outside the retained range) is $`\gg\epsilon/N`$, for large $`N`$. Every realized squared chord differs from its reference by at most $`8c/N+4c^2/N^2`$. Choose $`c`$ sufficiently small relative to $`\epsilon`$; then each retained band's labels are exclusive to its unsigned offset and all retained bands are disjoint. No disjointness is asserted between the discarded bands.

Let $`L_k`$ be the number of labels in the retained band. Some occupied pin has both partners occupied (at most $`3\eta N`$ indices fail), so $`L_k\ge2`$ by the isosceles-free hypothesis. For **any** occupied pin at most two labels in each band are incident to it. Every pin misses exactly $`\sigma=\Delta-(n-1)`$ labels in total, whence $`\sum_k(L_k-2)\le \sigma`$. If $`\sigma\le\eta N`$, all but at most $`\eta N`$ retained unsigned steps have $`L_k=2`$. Include both signs of these good shifts into $`G`$; it omits $`O((\epsilon+\eta)N+1)`$ shifts. If $`j,j\pm k\in I`$ and $`k\in G`$, the exact average of the two squared distances does not depend on the choice of such a pin $`j`$.

## 2. Fit the exact kernel before linearizing

Use the comparison family
```math
 z_j=u+r\,e^{i\theta_{P(j)}}w_j,\qquad r>0,
```
with one class $`P`$ if $`N`$ is odd and the two parity classes if $`N`$ is even. Minimize $`D=\max_{j\in I}|p_j-z_j|`$. A minimizer exists: the original grid is an eligible fit of error $`c/N`$; within this sublevel, two well-separated occupied sites in each class show $`r e^{i\theta_P}=1+O(c/N)`$ by subtraction, then $`u=O(c/N)`$. The sublevel is therefore compact in $`u`$ and the complex multipliers of common modulus, away from radius zero. In particular $`z_j=w_j+O(c/N)`$ uniformly, even on holes. If $`D=0`$, three consecutive indices with stride one for odd $`N`$, stride two for even $`N`$, are occupied since $`\eta<1/3`$ (use the union bound for starts). They give an isosceles triple. Assume $`D>0`$.

Crucially the exact paired squared mean at a fixed shift is constant in $`j`$ **on the comparison model itself**, even if the phase difference is large compared to $`D`$. For odd shifts of an even grid the angular gaps are the pair $`\alpha\pm(\theta_{\rm odd}-\theta_{\rm even})`$ up to signs and permutation; same-class shifts have a single chord value. Put $`p_j-z_j=x_j w_j+y_j Jw_j`$ on $`I`$, with $`J`$ the quarter-turn, and fill $`x_j,y_j`$ with zero outside $`I`$. Expanding the paired mean at $`z`$, and replacing $`z`$ by $`w`$ only in its linear coefficients, gives
```math
 U_k(j)=(1-\cos\alpha)(2x_j+x_{j+k}+x_{j-k})
            +\sin\alpha(y_{j+k}-y_{j-k}),\quad \alpha=2\pi k/N,
```
with error $`O((c/N)D+D^2)=O(D/N)`$. Thus for each $`k\in G`$, $`U_k(j)`$ is constant up to $`O(D/N)`$ on admissible indices $`j,j\pm k\in I`$. Subtracting the mean over all indices costs at most $`O(\eta D+D/N)`$ there, since there are at most $`3\eta N`$ inadmissible indices and $`|U_k(j)|\ll D`$. Including the omitted shifts and the inadmissible pins in the squared average gives
```math
 \frac1{N^2}\sum_{k,j}\left|U_k(j)-\overline U_k\right|^2
 \ll(\epsilon+\eta+1/N)D^2 .
```
In particular there is **no** $`O((c/N)^2)`$ absolute error independent of $`D`$.

## 3. An $`\ell^2`$-to-sup upgrade on occupied sites

Apply the uniform [Fourier coercivity of this operator](global-centroid-spectrum.md#2-coercivity-of-the-discrete-fourier-multipliers). Subtract a kernel vector
```math
 (x_j^0,y_j^0)=
 (v\cdot w_j+R,\ v\cdot Jw_j+T+S(-1)^j)
```
with $`S=0`$ for odd $`N`$. Its coefficients are $`O(D)`$ (take the orthogonal projection; the constant, first harmonic, and alternating frequencies are separated). The remaining arrays $`X=x-x^0,Y=y-y^0`$ have normalized joint $`\ell^2`$ norm $`M\ll\sqrt{\epsilon+\eta+1/N}\,D`$. The centered equations are unchanged since the subtracted vector yields $`U_k(j)`$ constant over $`j`$. On each admissible row at $`k\in G`$, the new left side $`U_k(X,Y)(j)`$ has absolute value $`O(M+\eta D+D/N)`$: its centered part obeys the estimate in Section 2, and its mean equals $`4(1-\cos\alpha)\overline X`$.

For each fixed $`j\in I`$, average the radial equation over good $`k\in[N/10,N/5]`$ with $`j\pm k\in I`$. For small enough $`\epsilon,\eta`$, there are $`\gg N`$ such shifts, and the coefficient of $`X_j`$ has a fixed positive lower bound. Each other term averages to $`O(M)`$ in absolute value by Cauchy–Schwarz and injectivity of $`k\mapsto j\pm k`$. Hence $`|X_j|\ll M+\eta D+D/N`$. To obtain the tangential bound at $`j`$, use the equation at pin $`j-k`$ with partners $`j,j-2k`$, over the same interval of good shifts. Again there are $`\gg N`$ eligible shifts: $`k\mapsto j-2k`$ has at most two preimages. The coefficient of $`Y_j`$ is bounded below, and the averaged terms at the other indices cost $`O(M)`$ by bounded multiplicity. Thus the same bound holds for $`|Y_j|`$. All constants in this sup upgrade are absolute; division by a shrinking endpoint angle is not used.

## 4. Contradict optimality

Absorb the kernel part of the displacement by changing $`u`$ by $`v`$, $`r`$ by $`R`$, and the class angles by $`T+S(-1)^j`$ (or by $`T`$ in the odd case). Because the old radius differs from 1 by $`O(c/N)`$, the old angles from 0 by $`O(c/N)`$, and the increments are $`O(D)`$, the actual change in $`z_j`$ differs from $`x_j^0w_j+y_j^0Jw_j`$ by $`O(D/N+D^2)`$. The updated model therefore has sup error
```math
 \ll (\sqrt{\epsilon+\eta+1/N}+\eta+1/N)D.
```
Choose $`\epsilon`$ small, then $`\eta`$ small, and $`c`$ small enough for Section 1. For sufficiently large $`N`$ this is strictly less than $`D`$, a contradiction.

**Limit of this argument.** The scheme tolerates overlapping bands at the discarded offsets, and gives a fixed linear excess in this particular geometry. It does not yet treat arbitrary fixed multiples of the site spacing: if almost every bulk band overlaps its neighbors, the exact paired-mean identity is not justified. For populations $`m>1`$, $`o(m)`$ unused labels do not give the exact identity used to linearize around the minimizing model. Neither case follows by rounding coordinates.
