# An exact Fourier formula when the modulus divides the target

Let $a=r+1$, $b=r$, $s=r+1$, $m=2s$, $D=a+b$ and $F=\sum_i u_i^a v_i^b$. Fix $q=p^h$, $h\ge2$, $p\nmid 2ab$. In the torus (all coordinates units) consider the zero fibre and its transform

```math
K_h(0;\xi)=\sum_{x\bmod q,\ F(x)=0,\ p\nmid \prod x_i}e_q(\xi\cdot x).
```

A frequency is primitive if some coordinate is a unit. Write its pairs as $(H_i,L_i)$ and put $W_i=H_i^aL_i^b$. For $j\ge1$ let $T_j(\xi)=0$ when any frequency coordinate is divisible by $p$. Otherwise let $T_j$ count the tuples $z_1,\ldots,z_{s-1}$ modulo $p^j$ satisfying

```math
z_i^{2r}=W_i/W_s,\qquad 1+z_1+\cdots+z_{s-1}=0\pmod {p^j}.
```

Then, for every primitive frequency, the signed transform is the integer

```math
K_h(0;\xi)=\varepsilon_h q^{(m-2)/2}
 \left(qT_h(\xi)-\frac qp T_{h-1}(\xi)\right).
```

Here $\varepsilon_h=1$ for even $h$. For odd $h$ it is the Legendre symbol of $(2(r+1))^s$ at $p$. In particular the transform vanishes unless all coordinates are units and the displayed equations hold through $p^{h-1}$. This applies also when $p\mid D$. It concerns the case where the target vanishes modulo the whole prime power.

### Projective charts and contact

Separate $x=t y$ with $t=v_s$ and $y_{v_s}=1$. The cone equation becomes $F(y)=0$ independent of the unit $t$. Set $L(y)=\xi\cdot y$. Summing over $t$ kills any residue chart with $L(y)\not\equiv0\pmod p$. Within any remaining chart the derivative of $F$ with respect to $u_s$ is a unit. Thus the projective fibre is a smooth chart of dimension $d=m-2$ over the $p$-adics. Stationarity of the phase on this chart means $\xi=\lambda\nabla F(y)+\rho e_{v_s}$ modulo $p$. Dotting with $y$ gives $\rho=L(y)$ by Euler's identity and $F(y)=0$. Consequently the only surviving charts have $\xi=\lambda\nabla F(y)$ with $\lambda$ a unit. Every gradient entry is a unit. Nonstationary charts cancel by summing the translations spaced by $p^{h-1}$ in a free coordinate.

The same contact equations make sense modulo every $p^j$. Write $w_i=u_i^a v_i^b$. In the normalized chart $v_s=1$, contact determines $u_s=aL_s/(bH_s)$, $w_s=u_s^a$ and $\lambda=L_s/(b w_s)$. With $z_i=w_i/w_s$, $z_s=1$, substitution in $u_i=\lambda a w_i/H_i$, $v_i=\lambda b w_i/L_i$ gives exactly the equations defining $T_j$. Conversely these formulas construct the unique contact point and multiplier for each admissible list. Since $p\nmid 2r$, there are at most $(2r)^{s-1}$ lists at every level.

### The stationary phase sign

Let $B=\nabla^2 F(y)$ at a contact modulo $p$. Its determinant is
$(-ab(D-1))^s\prod_i u_i^{2a-2}v_i^{2b-2}$, a unit. The radial vector $y$ is isotropic for $B$, and $By=(D-1)\nabla F(y)$. Its orthogonal hyperplane is the affine tangent hyperplane. The tangent space in the normalized chart is a complement to the radial line inside that hyperplane. The resulting nondegenerate form has determinant of square class $-\det B$: splitting off a hyperbolic plane through $y$ gives this class on the quotient by the radial line. The Hessian of $L$ in chart coordinates is $-\lambda$ times this tangent form. Its dimension $d$ is even, so its determinant has the same square class.

Each stationary point modulo $p$ under consideration therefore lifts uniquely to a critical point $`y_*`$ of $L$ on the chart over the $p$-adics. The lift is independent of the unit scalar $t$. Splitting the variables at half the conductor as in the [unit-target calculation](dual-frequency.md) gives, for this one chart and fixed $t$, the value $`q^{d/2}e_q(tL(y_*))`$ times a sign. At even conductor exponent that sign is one. At odd conductor exponent the nonsingular quadratic Gauss sum has sign equal to the Legendre symbol of $(-1)^{d/2}\det(\nabla^2L)$. The unit scalar and the Taylor coefficient $1/2$ enter to even powers. The preceding determinant calculation reduces the square class to $(ab(D-1))^s$, or $(2(r+1))^s$.

Summing over $t$ now gives the Ramanujan sum $`q1_{q\mid L(y_*)}-(q/p)1_{q/p\mid L(y_*)}`$. The critical point on the chart satisfies $`\xi=\lambda\nabla F(y_*)+L(y_*)e_{v_s}`$ at every precision. It contributes to the first indicator exactly at a contact modulo $q$ and to the second exactly at a contact modulo $q/p$. Uniqueness of the critical lift identifies the counts with $T_h$ and $T_{h-1}$.

### How much arithmetic cancellation this gives

For $d_j=p^j$, at most $O_r(d_j^{m-2})$ normalized unit points lie on the projective fibre: at the first level choose the free coordinates and solve a polynomial of degree $a$ for $u_s$, then lift smoothly. Each point contributes at most $d_j$ multipliers. Counting their lifts in frequency space gives $\sum_{\xi\bmod q}^{\rm primitive}T_j(\xi)\ll_r q^m/d_j$. Therefore at most $O_r(pq^{m-1})$ primitive frequencies can survive, and

```math
\sum_{\xi\bmod q}^{\rm primitive}|K_h(0;\xi)|\asymp_r q^{3m/2-1}.
```

For the lower bound, the affine unit fibre has size comparable to $q^{m-1}$. At $p$ each unit monomial value has $p-1$ preimages, and each list of the first $s-2$ unit values has at least $p-2$ ways to finish with two units summing to the prescribed residue. Smooth lifting gives the assertion for $q$. By Parseval the total squared transform is $q^m$ times the fibre size. The nonprimitive frequencies account for exactly $1/p$ of that energy by smooth reduction to $q/p$. Since the exact formula gives $|K_h|\ll_r q^{m/2}$ at every primitive frequency, division proves the lower bound.

For the integer problem a box of side $H$ with totals between zero and $2q$ would turn the congruence $F=0\pmod q$ into $F=q$. Completion weights the preceding difference of contact counts by the Fourier transform of this box. At $H\asymp q^{1/(2r+1)}$ the signed difference over the resulting frequency ranges remains uncontrolled. For targets with squarefree modulus there is also a first-conductor calculation outside the stated prime-power formula.

The [exact checker](check_dual.py) compares the projective formula with direct convolution of the primal monomial histograms. Unit dilation makes the answer an ordinary integer. Evaluating the histogram polynomial at an integer $B$ modulo the cyclotomic value $\Phi_q(B)$ recovers it exactly once the modulus exceeds twice the number of tuples.
