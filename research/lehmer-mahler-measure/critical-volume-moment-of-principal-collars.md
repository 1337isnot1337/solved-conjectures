# A critical volume moment for disjoint principal collars

Use the principal binary slice of the even-degree Salem model in which the totally definite quaternion algebra splits at all finite primes. Write $`d=[F:\mathbb Q]`$, $`D=|\mathrm{disc}(F)|`$ and $`\delta=(\lambda-\lambda^{-1})^2`$. On the geometric records use the probability $`\pi`$ obtained by pushing forward the proper quaternion genus probability under reversal. Let $`s_i`$ be radii for which all the selected lifted open tubes are mutually disjoint, including distinct lifts of the same record. Give omitted records radius zero. Define
```math
 V_4(s)=2\pi^2\int_0^s\sinh^3 t\,dt,\qquad
 c_F=\frac{3}{8\pi^2}\left(\frac{2\pi^2}{3}\right)^d
 \frac{\displaystyle\prod_{\mathfrak p\nmid(\delta)}
       (1+(N\mathfrak p)^{-2})}{D^2|N_{F/\mathbb Q}\delta|^2}.
```
Then the full volume moment and the one-form tube factor satisfy
```math
 c_F\,\mathbb E_\pi V_4(s_i)\le1,\qquad
 \mathbb E_\pi A_5(s_i)^{3/2}\le\frac{3\pi}{2c_F}.                    \tag{CV1}
```
The earlier shell estimate bounds the tail of the collar radii at this critical exponent. Integrating that tail at the critical exponent incurs a logarithmic loss. Here the harmonic mean-value identity sums the volumes of the unequal balls directly. [Disjoint lifts and shell packing](sphere-packing-for-selected-principal-records.md). [Tube factor AX6](integral-norm-plane-projections-and-explicit-collars.md#4-the-tube-estimate-with-explicit-radius).

## Lower intensity with the source weight

At a fixed target take the constructed incoming planes LR2. Each has a foot in the hyperbolic four-space perpendicular to $`1_E`$. Its distance $`r`$ from the common origin satisfies $`w_0=\cosh r`$, where $`w=1+2\delta k`$ and $`k\in O_F`$. The different pairs consisting of $`k`$ and a quaternion vector of norm $`\nu=k(1+\delta k)`$ give distinct points. Assign a point the weight $`u_i`$ of its **source** geometric record, for any fixed nonnegative weights. Let $`N_u(R)`$ be the number of points with these weights in the ball of radius $`R`$, averaged over targets with law $`\pi`$. We claim, at each fixed field,
```math
 \liminf_{R\to\infty}\frac{N_u(R)}{V_4(R)}
                 \ge c_F\mathbb E_\pi u_i .                            \tag{CV2}
```
Reversal preserves the constructed family at each individual $`k`$ and preserves stabilizer weights. Consequently the mean source-weighted count for that $`k`$ equals $`\sum_i\pi_i u_i r_i(\nu)`$, where $`r_i`$ counts vectors with their physical multiplicities. Both averages here use the same probability on geometric targets. [Reversal and multiplicities](sphere-packing-for-selected-principal-records.md#a-reversible-family-of-ordered-perpendiculars). [Distinct centers in LR2](realized-rank-one-perpendiculars.md#completing-a-binary-embedding-to-a-marked-record).

Fix $`0<a<1`$ and keep $`|w_\sigma|\le a`$ at all compact places. In this window $`N\nu`$ tends to infinity with $`w_0`$. Uniformly over records and all such parameters, $`r_i(\nu)=(1+o_F(1))m_\nu`$ with
```math
 m_\nu=\frac{(4\pi^2)^d}{D^{3/2}\zeta_F(2)}\sigma_1((\nu)),\qquad
 N\nu=\frac{(w_0^2-1)\prod_{\sigma\ne0}(1-w_\sigma^2)}
               {4^d |N\delta|}.
```
Indeed the centered relative variance for one norm is bounded by $`C_F\tau_F((\nu))^2/N\nu`$, and the finitely many positive atoms at this field have a positive minimum. The ideal divisor bound at a fixed field is $`\tau_F(\mathfrak n)\ll_{F,\epsilon}(N\mathfrak n)^\epsilon`$. [Fixed-field use of the Brandt estimate](sphere-packing-for-selected-principal-records.md#packing-selected-endpoints-in-one-hyperbolic-four-space).

In $`\sigma_1((\nu))=N\nu\sum_{\mathfrak l\mid(\nu)}1/N\mathfrak l`$ first keep a finite set of ideals $`\mathfrak l`$. For each such ideal let $`h(\mathfrak l)`$ count the roots of $`k(1+\delta k)=0`$ modulo $`\mathfrak l`$. In each of those residue classes the embedding lattice for $`w`$ has covolume $`2^d|N\delta|\sqrt D\,N\mathfrak l`$. Its density in long primary intervals and a fixed compact window is the reciprocal covolume against Lebesgue measure.

For this last assertion, the primary coordinate line is equidistributed on the real torus modulo the lattice. Every nonzero character belongs to a fractional codifferent and has nonzero primary coordinate, so its average along that line tends to zero by direct integration. Periodizing a product of a smooth unit-integral bump in the primary direction and a continuous compactly supported function in the other directions then proves the asserted density. Endpoint smoothing in the primary direction changes the sum by a bounded quantity at fixed field and fixed window, since any translate of a bounded box contains uniformly finitely many lattice points. Approximation from above and below gives the rectangular window, whose boundary has measure zero. Partial summation supplies the primary weight $`w_0^2-1`$.

Write $`q=N\mathfrak p`$. At each prime power $`\mathfrak p^j`$ with $`j\ge1`$, the two factors of the polynomial are coprime. There are two roots if $`\mathfrak p\nmid(\delta)`$ and one otherwise. The Chinese remainder theorem and positivity therefore give
```math
 \sum_{\mathfrak l}\frac{h(\mathfrak l)}{(N\mathfrak l)^2}
     =\zeta_F(2)\prod_{\mathfrak p\nmid(\delta)}(1+q^{-2}).
```
Take the lower limit at fixed compact window and finite divisor set first. Exhaust the ideals and let $`a\uparrow1`$. The compact integral becomes $`(4/3)^{d-1}`$. The remaining factor $`(w_0^2-1)\,dw_0=\sinh^3 r\,dr`$ equals the radial volume element divided by $`2\pi^2`$. Multiplying the covolume, norm and mean factors now gives precisely CV2. The argument uses a lower limit and positivity throughout, so it needs no upper estimate on the divisor tail.

## Summing the volumes of the unequal balls

At each target, distinct lifted source planes in this family are at mutual distance equal to the distance of their feet in the four-space. The open balls about these feet, with radii assigned to their source records, are therefore disjoint. This holds across sources and for different lifts of one source. [Distance between the planes](sphere-packing-for-selected-principal-records.md#packing-selected-endpoints-in-one-hyperbolic-four-space).

Let $`s_*=\max_i s_i`$ at this fixed field, truncating the radii first if necessary. Put $`G(r)=\int_r^\infty\sinh^{-3}t\,dt`$. This is harmonic away from the origin by the radial Laplacian. Its integral over a ball centered at distance $`r>s_*`$ is exactly its value $`G(r)`$ times that ball's volume. Indeed, the divergence theorem makes the integral of the radial derivative on every concentric sphere vanish when the ball misses the pole. The spherical average is constant and its limit at zero is the value at the center. Integration in the radius gives the ball identity. [Mean values on hyperbolic spaces](https://www.heldermann-verlag.de/jlt/jlt08/TARABAMS.PDF).

Take $`u_i=V_4(s_i)`$, fix $`r_0>s_*`$ and sum over centers with $`r_0<r\le R`$. Their balls fit in the ball of radius $`R+s_*`$. Averaging over targets and integrating by parts gives
```math
 \begin{aligned}
 G(R)N_u(R)-G(r_0)N_u(r_0)
  +\int_{r_0}^{R}\frac{N_u(t)}{\sinh^3 t}\,dt
 &\le 2\pi^2\int_0^{R+s_*}G(t)\sinh^3t\,dt .
 \end{aligned}
```
As $`t\to\infty`$, $`G(t)\sinh^3t\to1/3`$ and $`V_4(t)/\sinh^3t\to2\pi^2/3`$. The integral on the right is finite at the origin. Divide by $`R`$ and apply CV2 to the integral on the left, dropping the nonnegative boundary term at $`R`$. This gives the first inequality of CV1.

For the second put $`x=\cosh s`$. Then $`3V_4(s)/(2\pi^2)=x^3-3x+2`$ and $`A_5(s)/\pi^2=x^2-1-2\log x`$. Both sides of
```math
 x^2-1-2\log x\le (x^3-3x+2)^{2/3}
```
vanish at one. For $`x>1`$ the derivative on the right is $`2(x^2-1)/(x^3-3x+2)^{1/3}`$, at least the derivative $`2(x^2-1)/x`$ on the left. Raising to the power $`3/2`$ and averaging proves CV1. In particular Hölder bounds $`\mathbb E_\pi[A_5(s_i)|f_i|^2]`$ by $`(3\pi/(2c_F))^{2/3}\|f\|_{L^6(\pi)}^2`$ for every input on the principal records. This gives an explicit upper bound on the tube contribution. A uniform lower bound for the full Mahler measure remains open.
