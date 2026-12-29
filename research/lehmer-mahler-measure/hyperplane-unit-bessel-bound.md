# A combined positive-unit Bessel bound with exponential base below three

This strengthens the [translated positive-unit estimate](uniform-positive-unit-bessel-sum.md)
by integrating its actual product majorant on the logarithmic
hyperplane. It retains arbitrary archimedean arguments and the
literal positive-unit and finite square-class indices. At
$`\delta=49/100`$, their combined factor has a certified
degree-exponential base strictly below three.

Only this factor of a Hilbert Petersson formula is bounded.
The other ideal sums, finite Kloosterman terms and actual source
projection remain separate. No lower genus-theta correlation or
Salem gap follows from this estimate alone.

Let $`F`$ be totally real of degree $`d`$, let
$`U^+=O_F^{\times,+}`$, and put
```math
 \phi=\frac{1+\sqrt5}{2},\qquad a=\log\phi,\qquad
 H=\{u\in\mathbb R^d:\sum_j u_j=0\},\qquad
 \Lambda=\log U^+.
```
Use Euclidean surface measure on $`H`$ and the restricted
$`\ell^1`$ norm. The classical positive-unit gap, proved
in UP1, gives separation at least $`2ad`$ in $`\Lambda`$.
The actual combined indices
```math
 \lambda=\tfrac12\log\epsilon-\log\eta,\qquad
 \epsilon\in U^+/O_F^{\times2},\quad\eta\in U^+,
```
with one fixed representative for each square class, are
distinct points of $`\tfrac12\Lambda`$. Indeed equality
forces the representatives to differ by the square of a
positive unit, hence to be the same representative; then
the positive units agree. Their separation is at least
$`ad`$.

For positive $`x_j`$ write
```math
 t=\left(\prod_j\frac{x_j}{2}\right)^{1/d},\qquad
 h=\log t,\qquad v_j=\log(x_j/2)-h.
```
Thus $`v\in H`$. The elementary Bessel majorant bounds
the product at index $`\lambda`$ by
```math
 F_h(v+\lambda),\qquad
 F_h(u)=\prod_j\min(e^{u_j+h},1).
```

## 1. Exact hyperplane ball volume

Assume $`d\ge2`$ and write $`r=d-1`$. Let
$`V_r=\mathop{\mathrm{vol}}_H\{u:\|u\|_1<1\}`$.
Radial integration gives
```math
 \int_H e^{-s\|u\|_1}\,du=\frac{V_rr!}{s^r}
 \qquad(s>0).
```
Compute the integral by orthants. In an orthant with
$`k`$ positive and $`d-k`$ negative coordinates, both
coordinate totals equal some $`z\ge0`$. Coarea contributes
$`\sqrt d`$, since the gradient of $`u\mapsto\sum u_j`$
has this norm. The orthant integral is
```math
 \begin{aligned}
 &\sqrt d\int_0^\infty e^{-2sz}
       \frac{z^{k-1}}{(k-1)!}
       \frac{z^{d-k-1}}{(d-k-1)!}\,dz
 \\ &\hspace{2em}
   =\frac{\sqrt d}{(2s)^{d-1}}\binom{d-2}{k-1}.
 \end{aligned}
```
There are $`\binom dk`$ such orthants; their boundaries
have surface measure zero. Vandermonde's identity gives
```math
 \sum_{k=1}^{d-1}\binom dk\binom{d-2}{k-1}
        =\binom{2d-2}{d-1}.
```
Consequently
```math
 V_r=\frac{\sqrt d}{2^rr!}\binom{2r}{r}.
 \tag{HC1}
```

## 2. Integrate the product majorant directly

On $`H`$ the exact identity
```math
 \log F_h(u)=\frac{dh-\|u+h\mathbf1\|_1}{2}
```
shows that $`\log F_h`$ is $`1/2`$-Lipschitz in
$`\ell^1`$. Open balls of radius $`R=ad/2`$
centered at $`v+\lambda`$ are disjoint. On each ball,
```math
 F_h(v+\lambda)\le e^{R/2}F_h(u).
```
Integrate over the balls and enlarge their union to $`H`$:
```math
 \sum_\lambda F_h(v+\lambda)
 \le\frac{e^{ad/4}}{V_r(ad/2)^r}\int_HF_h(u)\,du.
 \tag{HC2}
```
This applies to the full half lattice or any subset,
uniformly for every $`v\in H`$.

For $`0<\delta<1`$ define
```math
 f_\delta(s)=
 \begin{cases}
 e^{\delta s},&s\le0,
 \\ e^{-(1-\delta)s},&s\ge0.
 \end{cases}
```
Its supremum is one, and
$`\|f_\delta\|_1=[\delta(1-\delta)]^{-1}`$.
The identity
$`\min(e^s,1)=e^{(1-\delta)s}f_\delta(s)`$
gives
```math
 \int_HF_h(u)\,du
 =t^{(1-\delta)d}\sqrt d\,f_\delta^{*d}(dh).
```
Translation by $`h\mathbf1`$ is an isometry onto the
hyperplane with coordinate sum $`dh`$; coarea gives
the factor $`\sqrt d`$. Since
$`\|f*g\|_\infty\le\|f\|_\infty\|g\|_1`$,
```math
 \int_HF_h(u)\,du
 \le\sqrt d[\delta(1-\delta)]^{-r}t^{(1-\delta)d}.
 \tag{HC3}
```
Tonelli and this bound justify all integrals in HC2.
It holds for every $`t>0`$, without a
$`\max(1,t)`$ factor.

## 3. The first combined bound and its exact constant

Using $`|J_1(x)|\le\min(x/2,1)`$, HC1–HC3 imply
```math
 \begin{aligned}
 &\sum_{\epsilon\in U^+/O_F^{\times2}}
    \sum_{\eta\in U^+}
    \prod_j\left|
       J_1\!\left(\frac{x_j\sqrt{\sigma_j(\epsilon)}}
                        {\sigma_j(\eta)}\right)\right|
 \\ &\hspace{2em}\le Q_\delta(d)t^{(1-\delta)d},
 \\ &Q_\delta(d)=e^{ad/4}
       \frac{(d-1)!}{\binom{2d-2}{d-1}}
       \left[\frac4{ad\,\delta(1-\delta)}\right]^{d-1}.
 \end{aligned}
 \tag{HC4}
```
The first sum uses the chosen representatives. When
$`d=1`$, the positive unit and square-class sets are
trivial. The inequality
$`\min(t,1)\le t^{1-\delta}`$ proves HC4 with
$`Q_\delta(1)=1`$.

For fixed $`\delta`$, Stirling gives
```math
 Q_\delta(d)=B_\delta^d\exp(O_\delta(\log(d+1))),
 \qquad
 B_\delta=\frac{e^{a/4-1}}{a\delta(1-\delta)}.
 \tag{HC5}
```
Indeed $`r=d-1`$ and
$`(r/d)^r=\exp(-1+O(1/d))`$; missing single powers
and square-root factors contribute only logarithmically.

Set $`\delta=49/100<1/2`$. As in UP,
$`\phi>21/13`$ and
$`\log x\ge2(x-1)/(x+1)`$ give $`a>8/17`$.
Also $`\phi<13/8<e^{1/2}`$, so $`a<1/2`$.
The exponential series gives
$`e^{a/4}<8/7`$ and $`e>8/3`$. Thus already
```math
 B_\delta
 <\frac87\frac38\frac{17}8\frac{10000}{2499}
 =\frac{510000}{139944}<4.
 \tag{HC6}
```
The next step improves this further using the actual
Bessel function.

## 4. Parseval and the certified base below three

The $`n`$th Fourier coefficient of
$`e^{ix\sin\theta}`$ is $`J_n(x)`$.
This function has absolute value one, so circle Parseval
with probability measure gives
$`\sum_{n\in\mathbb Z}|J_n(x)|^2=1`$.
The same integral gives $`J_{-1}(x)=-J_1(x)`$.
Retaining these two terms yields
$`|J_1(x)|\le2^{-1/2}=:\kappa`$.

Hence $`|J_1(x)|\le\min(x/2,\kappa)`$.
Apply the product-majorant calculation HC2–HC4 to
$`x_j/\kappa`$ and multiply by $`\kappa^d`$.
This uses the majorant, not an inequality comparing
$`J_1(x)`$ to $`J_1(x/\kappa)`$. The new geometric
mean is $`t/\kappa`$, so
```math
 \boxed{\quad
 \sum_{\epsilon\in U^+/O_F^{\times2}}
    \sum_{\eta\in U^+}
    \prod_j\left|
       J_1\!\left(\frac{x_j\sqrt{\sigma_j(\epsilon)}}
                        {\sigma_j(\eta)}\right)\right|
 \le2^{-\delta d/2}Q_\delta(d)t^{(1-\delta)d}.
 \quad}
 \tag{HC7}
```
For $`d=1`$, the direct inequality
$`\min(t,\kappa)\le\kappa^\delta t^{1-\delta}`$
gives the same conclusion. Every $`t>0`$ and
$`0<\delta<1`$ are allowed.

The exponential base is
```math
 \widetilde B_\delta
 =\frac{\exp(a/4-1-(\delta/2)\log2)}
        {a\delta(1-\delta)}.
```
Here is an exact certificate at $`\delta=49/100`$.
The inequality $`\phi>144/89`$ follows from
$`5-(199/89)^2=4/7921>0`$.
With $`t_0=55/233`$, the logarithm series gives
```math
 a>2(t_0+t_0^3/3)>\frac{12}{25}.
```
The difference in the second inequality is
$`826868/948700275>0`$. The same series gives
$`\log2>2/3`$. Since $`e^{a/4}/a`$ decreases
for $`0<a<4`$, one obtains
```math
 \widetilde B_\delta
 <\frac{e^{-313/300}}{(12/25)(2499/10000)}.
```
Finally,
$`e^{313/300}>(8/3)(1+13/300)=626/225`$.
Therefore
```math
 \boxed{\quad
 \widetilde B_{49/100}
 <\frac{56250000}{18772488}<3.
 \quad}
 \tag{HC8}
```
The final strict inequality has integer margin
$`3\cdot18772488-56250000=67464`$.
Thus the coefficient multiplying $`t^{(1-\delta)d}`$
in HC7 is at most
$`C^d\exp(O(\log(d+1)))`$ for a certified $`C<3`$,
with the strict $`\delta<1/2`$ needed by the cited
Petersson ideal estimate.

## 5. Application scope and written-proof review

The relevant external setting is
[Hamieh–Tanabe's author version of March 3, 2016](https://tildesites.bowdoin.edu/~ntanabe/level-aspect.pdf),
Proposition 1.3 and Section 6.2. Their all-component formula
has trivial central character and $`K_0`$ level.
HC7 replaces the positive-unit balancing estimate in
that part of the formula. It does not identify its
finite type with the actual cyclic source, sum the
remaining ideal terms or prove a projected spectral
moment. The [actual cusp and Whittaker factors](cusp-and-whittaker-source-cost.md)
and the [genus-theta correlation](auxiliary-genus-theta-correlation.md)
remain explicit.

The coordinating researcher derived and read the complete
HC1–HC6 proof and HC7–HC8 addendum. The tensor researcher
independently read both actual files and checked the
orthant coarea, exact ball volume, index injectivity,
Lipschitz packing direction, convolution, all-argument
range, Bessel Parseval and rational certificates.
Both had actually read the Hamieh–Tanabe setup and
Proposition 1.3 on printed pp. 3–6 and Section 6.2
on pp. 13–14. No full-paper proof audit is asserted.
The present strengthening uses no new external analytic
theorem. The three-flow researcher also independently
read both complete drafts and the saved UP proof, checking
the same exact identities and constants. The tensor
researcher read the complete saved integration.
The coordinating and three-flow researchers then read
the complete saved proof and both navigation changes.
The coordinating review's final precision explicitly
identifies the bounded factor as the coefficient of
$`t^{(1-\delta)d}`$ in HC7.
No Lean verification or numerical test is claimed.
