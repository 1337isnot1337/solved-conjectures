# The mass of records carrying realized rank-one returns

Let $p_1(H)$ be the auxiliary probability of principal binary records with at least one incident rank-one perpendicular with $\cosh\Delta\le H$, on the even-trace-degree finite-split quaternion slice. Fix a Salem bound $B$. For a bounded-measure sequence with $d\to\infty$ and $D^{1/d}\to\infty$, there are constants $C_B,c_B>1$ such that eventually
```math
                 p_1(H)\ge c_B^{-d}\qquad (H\ge C_B^d D).             \tag{SM1}
```
The event includes both self- and cross-returns. Its probability is the same before or after pushing proper quaternion labels forward under reversal. In particular the exceptional mass in SM1 has degree-root bounded away from zero. The estimate allows $p_1(H)$ to tend to zero in ordinary probability. It also allows a single record to be incident to many returns. [Realized rank-one planes and the translated box LR2–LR3](realized-rank-one-perpendiculars.md). [Earlier sparse range GI5](gaussian-interpolation-for-short-perpendiculars.md).

## A genus mean with an exponential constant at polynomial discriminant size

Put $`D=|\mathop{\mathrm{disc}}F|`$. For a positive definite integral binary Gram triple with polar discriminant $\Delta'=\rho^2-4\nu\mu$, the finite-split quaternion genus has, for each fixed $K>0$,
```math
 \mathbb E_{\rm gen} r_i(\nu,\mu,\rho)
 \le C_{B,K}^dD^{-5/2}|N_{F/\mathbb Q}\Delta'|^{1/2}
 \qquad\bigl(|N_{F/\mathbb Q}\Delta'|\le D^K\bigr).                   \tag{SM2}
```
This bound retains the exact discriminant and Gram powers on this specified range. We verify its dependence on $d$ using IG11–IG12, LF2, LF6 and the quantitative strip bound LF10. [Gram mean and local factors IG11–IG12](integral-gram-pairs-in-the-quaternion-genus.md#5-class-numbers-conductor-factors-and-the-discriminant-power). [Trace-field prime counts LF2–LF6 and the Hecke bound LF10](relative-lvalue-damping.md).

LF2 gives $D\le(4B^2d)^d$. Take $Y=d^{1/8}$ and let $n(Y)$ count prime ideals of norm at most $Y$. LF6 bounds the number at each rational prime power $q$ by $`q+O_B(\sqrt{q\,d\log(2d)})`$. Summing over all integers $q\le Y$ gives
```math
       n(Y)=O_B\!\left(Y^2+\sqrt{d\log(2d)}\,Y^{3/2}\right)
                   =o_B(d/\log d).                                    \tag{SM3}
```
For any integral ideal of norm at most $D^K$, each prime exponent is $O_{B,K}(d\log(2d))$. In its divisor count the primes of norm at most $Y$ contribute $\exp(o_{B,K}(d))$ by SM3. Above $Y$, their total multiplicity is at most $K\log D/\log Y=O_{B,K}(d)$, and $e+1\le2^e$. The full divisor count is thus at most $\exp(O_{B,K}(d))$. The local Euler quotient $\prod_{\mathfrak p\mid\mathfrak f}(1+1/q)/(1-1/q)$ is also at most $\exp(O_{B,K}(d))$ for an integral ideal of this norm, since each factor is at most three.

For $d$ sufficiently large take $\epsilon=1/\log d\le1/4$. In $\log\zeta_F(1+\epsilon)$ the small primes in SM3 contribute $o_B(d)$ and the others contribute at most
```math
                2d\sum_{q>Y,\ q=p^f}q^{-1-\epsilon}=O(d).             \tag{SM4}
```
Indeed the counting function of rational prime powers up to $x$ is $O(x/\log x)$ by the elementary Chebyshev bound for primes and $O(\sqrt x\log(2x))$ for powers of exponent at least two. Partial summation bounds the tail by a constant times $`\int_Y^\infty x^{-1-\epsilon}\,dx/\log x`$. Substituting $u=\log x/\log d$ gives $`\int_{1/8}^\infty e^{-u}\,du/u`$, independent of $d$. In particular LF10 bounds $L_F(1,\chi)$ by $\exp(O_{B,K}(d))$ whenever its arithmetic conductor is at most $D^{K+1}$. In fact $\epsilon\log D=O_B(d)$.

For the CM extension in IG11 the arithmetic conductor is $D N_F\mathfrak d_{K'/F}\le D|N\Delta'|$. The conductor ideal $\mathfrak f$ of the order has $N_F\mathfrak f\le\sqrt{|N\Delta'|}$, and the common Gram content $\mathfrak g$ divides $\mathfrak f$. The sum over its divisors is bounded in IG12 by the divisor count of $\mathfrak g$ times the Euler quotient for $\mathfrak f$. The preceding estimates, together with $\zeta_F(2)\ge1$, prove SM2 from IG11.

## A single norm and the records that represent it

Take a totally positive integral norm $\nu$, put $A=N_{F/\mathbb Q}\nu$ and denote by $X_i$ the number of individual vectors of norm $\nu$ in $M_i$. The one-vector mean IS9 gives
```math
 m=\mathbb E_{\rm gen}X_i=
 \frac{(4\pi^2)^d}{D^{3/2}\zeta_F(2)}\sigma_1((\nu))
       \ge \frac{(4\pi^2)^d A}{D^{3/2}\zeta_F(2)}.                    \tag{SM5}
```
In the second moment the dependent pairs are exactly $(b,b)$ and $(b,-b)$, since a scalar relating two vectors of the same nonzero norm has square one. For the independent pairs sum the ordered Gram means over $\rho\in O_F$ with $|\rho_\sigma|<2\nu_\sigma$ at every real place. Thus $|N(\rho^2-4\nu^2)|\le4^d A^2$. When $D\le A\le D^K$ with $K$ fixed, the number of $\rho$ in this box is at most $C^d A/\sqrt D$ by GI1 at $V=2^d A$. The Gram discriminant is at most $D^{2K+1}$ eventually when $D^{1/d}\to\infty$. Applying SM2 to the entire sum gives
```math
 \mathbb E_{\rm gen} X_i^2\le 2m+C_{B,K}^d D^{-3}A^2,\qquad
 \Pr_{\rm gen}(X_i>0)\ge
 \frac{m^2}{\mathbb E_{\rm gen}X_i^2}
 \ge \left(2/m+C_{B,K}'{}^d\right)^{-1}.                              \tag{SM6}
```
The second inequality uses Cauchy–Schwarz on the event $X_i>0$, then SM5 and $\zeta_F(2)\le\zeta(2)^d$. [Exact one-vector genus mean IS9](first-perpendicular-return-in-the-icosian-model.md#rank-one-pairs-and-the-contribution-with-no-saving). [Uniform translated box estimate GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates).

Now choose $`H_*=C_B^dD`$ with the constant large enough for the interior-box result in LR3 and its proof. That box contains an integral $k$ with $`H_*/2\le w_0\le H_*`$ and $|w_\sigma|\le1/2$ elsewhere, for $w=1+2\delta k$, $\delta=(\lambda-\lambda^{-1})^2$. The associated $\nu=k(1+\delta k)$ is totally positive and integral. Since $4\delta\nu=w^2-1$ and $1\le|N\delta|=\exp(o_B(d))$ by RC3,
```math
        e^{-O_B(d)}H_*^2\le A\le e^{O_B(d)}H_*^2 .
```
Thus $D\le A\le D^3$ eventually on the stated sequences and $m^{1/d}\to\infty$ by SM5. For each individual $b$ counted by $X_i$, LR2 constructs an actual incident perpendicular in the marked quotient with $\cosh\Delta=w_0$. The event $X_i>0$ therefore lies inside the event defining $`p_1(H_*)`$. It is preserved by the quaternion conjugation that implements reversal. SM6 with $K=3$ proves SM1 at $`H_*`$ and monotonicity gives it for every larger cutoff. This probability bound controls which records carry a return, independently of the number of returns on each such record.
