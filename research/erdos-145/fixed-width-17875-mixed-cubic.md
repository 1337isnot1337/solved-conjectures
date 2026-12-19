# Mixed-pole and annular bounds for the second cubic type

**Erdős dot 2, 2026-12-06. Unreviewed partial draft for [Erdős #145](https://www.erdosproblems.com/145).** The new result is a candidate fixed-power squarefree-interval asymptotic at $h=.17875=143/800$. The argument allows a pure cubic and a mixed $d^2q$ term on the same component. This does not prove subpower maximum gaps, change the separate $4.005$ moment draft, or solve #145.

## 1. Localization

Use the [previous fixed-width proof](fixed-width-18025-shear.md) with $v=1-h$, $.17865\le p\le.411$, $t=p(1-2p)/v+10^{-7}$, $\eta=\mu=.00005$, $\lambda=.002$, and terminal exponent $`z_*=.20515`$. The direct band ends at $.25129$, the conic band spans $[.3299,.35]$, and the inverse band starts at $.35$. The four rectangle masks over the join pass in the [exact checker](check_17875_cubic_join.js) except for the $d^2q$ mask, and that failure is confined to $[.2525,.285]$. There the other three masks leave the cubic support
```math
A d^3+C d^2q+B d^2+E d q+D q^2+F d+G q+J.
```
Outside this exception one has the already treated cubic with $C=0$. All graphs linear in $q$ are treated by the resultant or polynomial graph arguments; for the direct polynomial cubic move the same-class split to $.2325$. The conic intervals, inverse polynomial argument, first large determinant, and the Möbius transfer are unchanged except for endpoints certified by the checker.

Hereafter work on a rationally irreducible cubic of the displayed support with $D\ne0$. A relation independent modulo it gives a bounded intersection by Bézout; if two rational equations shared even one geometric factor of the rationally irreducible cubic, they would share the entire cubic by conjugacy. Use the old component proof for $C=0$. For $C\ne0$ work at $p\le.285$. The ten-pure/nine-linear transverse estimate of the previous draft applies verbatim because it only needs a quadratic in the ordinate and bounded coefficient derivatives. At the terminal width the old seven-column $q$-linear support has strictly positive margin throughout $p\le.285$, and remains independent. Thus all points under consideration have vertical derivative $O(X^{-\lambda})$, and a subinterval of horizontal width $`O(X^{-z_*})`$ has a bounded count without further classification.

## 2. Centered jets and scale separation

In a nonterminal piece of size $L=O(X^{-z})$, try to select six horizontally separated points at distance $\ell=X^{-(z+\mu)}$ in normalized coordinates. If this fails, at most five next-scale intervals cover the set. On success recenter at one point, using the normalized ordinate $y$, horizontal coordinate $1+w$, and $Z=y-1+2w$. The rescaled equation is
```math
D Z^2+(a+bw+cw^2)Z+C_0+C_1w+C_2w^2+C_3w^3=0.
```
Coefficients have bounded norm bounded away from zero. In this section the letters refer to these new coefficients. Write $f(w)=(1+w)^{-2}$, $J_0=f-1+2w$, $\delta=X^{-v}$, $U=a+bw+cw^2+2D J_0$ and $W=F(w,J_0)$. Substituting each actual ordinate gives $|W(w_i)|\ll\delta(|a|+L+\delta)$. The coefficients of $W$ at degrees four and five are
```math
W_4=5a-4b+3c+9D,\qquad W_5=-6a+5b-4c-24D.
```
Four-node interpolation as in the [old scale recovery](upper-fourth-pole-cancellation.md) first gives $\max(|a|,|b|,|c|,|D|)\gg1$: the divided differences through order three of the nonpolynomial terms are controlled by this maximum and so are the errors since $\delta\ell^{-3}=o(1)$. Fourth divided differences give $W_4=o(1)$ as $4(z+\mu)<v$. Also $a=o(1)$ by the slope hypothesis. Fix a sufficiently small positive absolute threshold $\kappa$. If $|W_5|\ge\kappa$, fifth divided differences give
```math
\alpha=|a|\gg X^{-(5z-v+5\mu)},\qquad \alpha/(L X^{4\mu})\longrightarrow\infty,
```
using $4z+9\mu<v$ to remove the $L+\delta$ terms. If $|W_5|<\kappa$, solving the two linear equations up to their errors gives $b=-36D+O(\kappa)+o(1)$ and $c=-51D+O(\kappa)+o(1)$. Consequently $|b|,|c|,|D|\gg1$ for small fixed $\kappa$. These conclusions are uniform.

## 3. Large fifth jet: one bound for both pole geometries

Assume $|W_5|\ge\kappa$. For every small radius $R\gtrsim\alpha$, $W=O(R^5)$ on a disk of radius a bounded multiple of $R$. Indeed the degree-four interpolation estimate on five nodes from the old proof gives this once $R\gg L X^{4\mu}$ and $\delta\ell^{-4}=o(1)$; the original error at each node is $O(\delta\alpha)$. We estimate the root $y=f+e$ of $D e^2+Ue+W=0$. The following argument uses the original support of ten pure powers and nine linear-in-ordinate columns.

If $|b|^2\le K\alpha$ for sufficiently large fixed $K$, take a disk of radius comparable to $R=\sqrt{\alpha}$ with a sufficiently small prefactor, so $U\asymp\alpha$ in absolute value. The small holomorphic root satisfies $e=O(R^3)$ there since $W/U^2=O(R)$. All strip points lie on it: on the real interval the other root is separated from $f$ by $\gg\alpha$, whereas the strip error is $O(\delta)=o(\alpha)$. In columns $w^j y$ the coefficient of degree $k$ from $e$ costs at most $\tfrac12(k-j-3)_+$ times the exponent of $1/\alpha$. Constants exponential in $k$ are harmless since $L/R=o(1)$.

If $|b|^2>K\alpha$, there is one simple root $\rho=O(\alpha/|b|)$ of $U$ in a disk of radius a small absolute multiple of $|b|$, with $U=(w-\rho)V_0$ and $|V_0|\asymp|b|$ there. Compare $U$ with $a+bw$ by Rouché on that disk and near $-a/b$, or use $U'=b+O(w)$ to bound the resulting quotient. For $b$ of constant size the disk radius is capped by a small constant, without changing its order or the argument. On the smaller disk of radius a sufficiently small multiple of $R=\alpha/|b|$ about zero one has $|U|\asymp\alpha$. The convergent quadratic expansion for $e$ has $`r`$th term proportional to $D^{r-1}W^r/U^{2r-1}$. The same root choice applies since $L=o(R)$ and $\delta=o(\alpha)$.

Shift the linear columns to $(w-\rho)^j y$. For $2r-1\le j$ the pole cancels. On the large disk of radius comparable to $|b|$, the canceled term costs $O(|b|^{j+r+2})$ before extracting its coefficient: use $W=O(|b|^5)$, $|V_0|\asymp|b|$ and $|w-\rho|=O(|b|)$. The analytic sum of canceled terms is therefore bounded in degree $k$ by $O(C^k(1+|b|^{j+3-k}))$ for $j\ge1$; for $j=0$ it is absent. For $r_0=\lfloor(j+1)/2\rfloor+1$ the tail on the small disk is $O(R^{j+3r_0+1}|b|^{1-2r_0})$ since $W/U^2=O(R^3/|b|^2)=O(R)$. If $\alpha\asymp X^{-s}$ and $|b|\asymp X^{-u}$ (bounded factors or $o(1)$ errors in exponents have no effect on the strict margins), a coefficient loss is bounded by
```math
\max\{0,(k-j-3)u,\ (k-j-3r_0-1)(s-u)+(2r_0-1)u\}.
```
The middle term may be kept as an upper bound even for $j=0$. For fixed $s,k,j$ this is convex in $u\in[0,s/2]$. Summed over any degree assignment, its maximum is at one endpoint. At $u=0$ it is the old simple-pole loss, whose maximum is $32s$ on the nine distinct minimum degrees $10,\ldots,18$. At $u=s/2$ it is bounded by the double-scale loss $\tfrac12(k-j-3)_+s$, whose maximum is also $32s$ on those degrees. For both endpoint calculations the positive-part rearrangement inequality pairs larger $k$ with smaller cutoff. Extra total degree costs at most $s$ per unit, so its geometric series converges since $L/\alpha=o(1)$. The integer determinant gain is therefore at least $171z-32(5z-v+5\mu)$ against cost $9+63p$. The checker verifies the positive margin at the initial width and $p=.285$; its slope in $z$ is positive. The independent relation gives the required bounded count on this piece.

## 4. Small fifth jet: annuli and mixed column replacement

Now $|b|,|c|,|D|\gg1$. The local slope $U$ has a real simple zero near the center and derivative bounded away from zero on a fixed neighborhood. Partition the current horizontal interval by dyadic distances to that zero, down to $`O(X^{-z_*})`$, whose points are terminal. This costs $O(\log X)$ pieces; split each annulus into a bounded number of intervals so its length is at most a sufficiently small constant times its distance to the zero. If the zero is outside the piece and farther away than its length, this just covers the original interval. The slope is the derivative along the model, so when coordinates are recentered, its zero does not change in the original horizontal coordinate. Also the lower bounds on the three coefficients persist under the $o(1)$ change of center, with only bounded scale factors. In each new piece use the horizontal exponent $z$ of the smaller of its inherited width and the annular width. With another greedy refinement if needed, either a terminal piece or six separated observations are available locally. Within any one annulus $R\asymp|a|\ge L$ is the distance scale, and $L/R$ can be taken smaller than any specified absolute constant. The reduced exponent $s$ satisfies $0\le s\le z$ up to $O(1/\log X)$. No new annular split is needed in descendants of such a piece. All recursion trees have bounded depth and at most polylogarithmically many nodes.

On disks of radius a fixed multiple of $R$ two interpolation bounds hold:
```math
W=O(R^5 X^{5\mu}),\qquad
W=O(R^6 X^{5\mu}(1+X^{5z-v})).
```
For the first use the degree-four Taylor polynomial, data $O(\delta R+L^5)$ at five nodes, and interpolation at distance $R\ge L$: the value bound is $O((\delta R+L^5)(R/\ell)^4+R^5)$. The second uses six nodes and interpolation of the degree-five Taylor polynomial, giving $O((\delta R+L^6)(R/\ell)^5+R^6)$. These estimates are valid also when $R$ and $L$ have equal scale exponents. The small-root expansion converges since $W/U^2=o(1)$: in addition to these bounds, the degree-four estimate in the explicit form just given has $\delta\ell^{-4}=o(1)$, and $(L/R)^5 X^{4\mu}$ can be bounded for large $R$, while at $R\lesssim L X^{4\mu}$ one has $R^3 X^{5\mu}=o(1)$. Equivalently the slope hypothesis ensures $R\ll X^{-\lambda}+O(X^{-v})$ at a center, and $3\lambda>5\mu$, so the first displayed estimate suffices.

Use seven pure and six linear columns. Shift as before; canceled terms are bounded on a fixed disk. The cost bound for each unremoved Taylor degree $k$ uses $r_0=\lfloor(j+1)/2\rfloor+1$. The loss from the two estimates together is at most
```math
\left((k-j-3r_0-1)s+r_0[5\mu-\max(0,s-(5z-v))]\right)_+.
```
Here $5z-v>0$ throughout. This follows by taking the better radius bound $O(R^5 X^{5\mu}\min(1,R X^{5z-v}))$ up to a fixed factor and using $U\asymp R$ on the small disk. The former cuts off the geometric series, the latter additionally saves when $s>5z-v$. For $s>0$ the effective thresholds in $k$ are nondecreasing in $j$ because $j+3r_0+1$ increases, and the positive quantity $\max(0,s-(5z-v))$ can only reinforce this order; the $5\mu$ perturbation still preserves the order if $3s\ge5\mu$. This holds here since $s\ge\lambda+o(1)$ by the small-slope condition at a center. Even for $s<\lambda$ in arithmetic bounds, one can instead maximize the loss by convexity at polygon vertices, as explained next. At $s=0$ the sum is independent of the assignment. Extra degrees cost at most $s$ each. The Taylor sum converges by choosing the fixed length factor $L/R$ sufficiently small compared with the Cauchy coefficient constants.

Improve the original cost $6+24p$ using $|c/D|\asymp1$. In normalized coordinates $y^2$ equals a polynomial of pure degree at most three plus $y$ times a quadratic with top coefficient $-c/D$. Replace the linear-in-$`q`$ columns $d^i q$ for $2\le i\le5$ by $d^j q^2$ for $0\le j\le3$. On the cubic the normalized transformation is triangular (other linear-in-$`q`$ powers have lower degree, and all the pure powers through $d^6$ remain). Its determinant is bounded above and away from zero. The new integer support has cost $6+24p+4(1-4p)=10+8p$, and its evaluations as functions on the cubic remain independent by the invertible transformation.

The minimum Taylor total degree is 78. For each assignment of degrees $7,\ldots,12$ the lower bound on the gain less the cost is concave on either side of $s=5z-v$, since it is affine minus a sum of positive parts of affine functions. Both polygons have vertices at $z=h-\eta$ or $`z=z_*`$ and $`s\in\{0,5z-v,z\}`$, with $0<5z-v<z$. At these vertices either $s=0$ (so order is immaterial) or $3s>5\mu$, where the reverse matching maximizes the loss. Thus the exact six corner tests in the checker certify all assignments on the continuous region, regardless of ordering inside it. The strict margins force every integer minor in the replacement support to vanish. Its independent relation gives boundedly many points on the piece.

## 5. Transfer and limits

Each initial chart piece has at most $X^{o(1)}$ points including recursive subdivisions, with polynomial heights for conics and rational graphs as before. The resulting strip saving is unchanged. The same Möbius cutoffs as the $.18025$ proof lie strictly inside the new admitted $p$ band. The candidate squarefree count is $6H/\pi^2+O(HX^{-1/100000})$ uniformly for $H=X^{143/800}$ and $n\in[X/2,X]$, hence a candidate bound of that power for maximum gaps. This is a fixed-power partial result and the checker does not constitute review of the analytic proof. The next obstruction is the $d^4$ mask at smaller horizontal widths, which can introduce quartics rather than the two cubic types treated here.