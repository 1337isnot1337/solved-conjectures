# A semicircle estimate for the probability of rank-one returns

Let $p_1(H)$ be the auxiliary probability on the principal binary slice of an incident rank-one perpendicular with $\cosh\Delta\le H$, including self- and cross-returns. In the even-trace-degree finite-split quaternion model, let $d=[F:\mathbb Q]$, $`D=|\mathop{\mathrm{disc}}F|`$ and $r=D^{1/d}$. Along any sequence of Salem numbers bounded by $B$ with $d\to\infty$, $r\to\infty$ and $\log r=o(\log d)$, there is a constant $C_B$ such that
```math
              p_1(H)^{1/d}\longrightarrow1
              \qquad\text{for every }H=H_d\ge C_B^d D.                \tag{SC1}
```
Equivalently, the logarithm of the incident mass is $-o(d)$. Ordinary probability tending to zero is compatible with SC1, for example at the rate $e^{-\sqrt d}$. [Earlier second-moment estimate SM1–SM6](second-moment-of-realized-rank-one-returns.md). [Geometric realization LR2–LR3](realized-rank-one-perpendiculars.md).

## Arithmetic factors in the two-vector mean

Fix $K>0$. The exact Gram genus mean IG11 gives the following sharper estimate uniformly for all totally positive definite integral Gram triples of discriminant $\Delta'=\rho^2-4\nu\mu$ satisfying $|N_{F/\mathbb Q}\Delta'|\le D^K$ on the stated sequences:
```math
 \mathbb E_{\rm gen} r_i(\nu,\mu,\rho)\le
 \frac{(8\pi^3)^d}{D^{5/2}\zeta_F(2)^2}\,
              |N_{F/\mathbb Q}\Delta'|^{1/2}\exp(o(d)).               \tag{SC2}
```
To see this, take $Y=d^{1/8}$. SM3 counts $o_B(d/\log d)$ prime ideals of norm at most $Y$. For integral ideals of norm at most $D^K$ their prime exponents are $O_{B,K}(d\log(2d))$ by LF2. The primes below $Y$ thus cost $o(d)$ in the logarithm of each ideal-divisor count. The total multiplicity of primes above $Y$ is at most $K\log D/\log Y=8Kd\log r/\log d=o(d)$. Hence the divisor count and the local Euler quotient in IG12 are both at most $\exp(o(d))$, the latter because each factor is at most three. IG11–IG12 apply these bounds to ideals of norm at most $\sqrt{|N\Delta'|}$.

For the CM character in IG11, the arithmetic conductor $Q$ is at most $D^{K+1}$. Choose
```math
 \epsilon=\bigl((1+\log r)\log d\bigr)^{-1/2}.
```
Then $\epsilon\log r\to0$ and $\epsilon\log Y\to\infty$. The contribution of prime ideals of norm at most $Y$ to $\log\zeta_F(1+\epsilon)$ is $o(d)$ by SM3. Above $Y$, the prime-power partial summation in SM4 bounds the contribution divided by $d$ by an absolute constant times $`\int_{\epsilon\log Y}^\infty e^{-u}\,du/u`$, which tends to zero. Consequently $\log\zeta_F(1+\epsilon)=o(d)$. In LF10, $\epsilon\log Q\le(K+1)d\epsilon\log r=o(d)$ and the archimedean strip loss also has logarithm $O(\epsilon d)=o(d)$. Thus $L_F(1,\chi)\le\exp(o(d))$ uniformly in these Gram data. Keeping the displayed constants of IG11 proves SC2. [Exact genus mean and Euler factors IG11–IG12](integral-gram-pairs-in-the-quaternion-genus.md#5-class-numbers-conductor-factors-and-the-discriminant-power). [Hecke strip bound LF10](relative-lvalue-damping.md#4-a-near-one-convexity-bound-retaining-the-field-euler-product).

## The semicircle integral in the Gram sum

Take $`H_*=C_B^dD`$ as in SM1. The interior-box construction in LR3 and the last paragraph of SM6 supply a totally positive integral $\nu$ with $`A=N_{F/\mathbb Q}\nu=H_*^2\exp(O_B(d))`$. Every representation of $\nu$ on a quaternion record produces an actual incident rank-one return of height at most $`H_*`$. Set $\psi(u)=\sqrt{\max(0,1-u^2)}$. For the independent pairs of vectors of norm $\nu$ the required sum of Gram discriminant weights is
```math
 S=\sum_{\substack{\rho\in O_F\\|\rho_\sigma|<2\nu_\sigma\ \forall\sigma}}
        |N(\rho^2-4\nu^2)|^{1/2}
   =V\sum_{x\in\Lambda}\prod_{\sigma}\psi(x_\sigma),
 \qquad V=2^d A,\quad
 \Lambda=\mathop{\mathrm{diag}}((2\nu_\sigma)^{-1})\sigma(O_F).
```
The determinant of $\Lambda$ is $\sqrt D/V$ and each nonzero dual vector has absolute coordinate product at least $J=V/D$. In particular $J^{1/d}\to\infty$.

For fixed $`\eta>0`$ choose a nonnegative compactly supported smooth majorant $`g_\eta\ge\psi`$ with $`I_\eta=\int_{\mathbb R}g_\eta\le\pi/2+\eta`$. This is possible since $`\psi`$ is continuous, supported on $`[-1,1]`$, and its integral is $`\pi/2`$: one may mollify $`\psi`$ and add its uniform approximation error times a smooth cutoff equal to one on $`[-1,1]`$. The product test has Fourier decay in each coordinate $`|\widehat g_\eta(u)|/I_\eta\le C_\eta(1+|u|)^{-4}`$. The dyadic shell argument in the proof of LR3 bounds the absolute sum over all nonzero dual vectors of this normalized product by $`(C'_\eta)^d J^{-3}`$. Indeed a shell with coordinate exponents $`a_j\ge0`$ and sum $`s`$ requires $`2^s\ge J`$ and has at most $`1+2^{d+s}/J`$ points by coordinate-product separation. The normalized Fourier weights cost at most $`(C_\eta'')^d2^{-4s}`$ per point. Summing with $`\sum_{a\in\mathbb Z_{\ge0}^d}2^{-\sum a_j}=2^d`$ gives the bound. Poisson summation and $`J^{1/d}\to\infty`$ now yield
```math
 S\le \frac{V^2}{\sqrt D} I_\eta^d
                 \bigl(1+C'_\eta{}^d J^{-3}\bigr).
```
First take the degree-root upper limit and then let $\eta\downarrow0$. Since $V^2=4^d A^2$, the result is
```math
                   S\le (2\pi)^d A^2 D^{-1/2}\exp(o(d)).             \tag{SC3}
```
[Dual product bound and Poisson shell count](realized-rank-one-perpendiculars.md#a-uniform-lower-estimate-in-a-translated-box).

## The probability bound

Put $`X_i=\#\{b\in M_i:N_B(b)=\nu\}`$ and $m=\mathbb E_{\rm gen}X_i$. The mean in SM5 gives $m\ge (4\pi^2)^d A/(D^{3/2}\zeta_F(2))$ and $m^{1/d}\to\infty$. Each independent pair in its second moment has Gram discriminant of norm at most $4^d A^2\le D^7$ eventually, since $A\le D^3$ and $r\to\infty$. The dependent ordered pairs contribute exactly $2m$. Summing SC2 over the remaining Gram entries with SC3 yields
```math
 \mathbb E_{\rm gen}X_i^2
 \le 2m+
 \frac{(8\pi^3)^d(2\pi)^d}{D^3\zeta_F(2)^2}\,A^2\exp(o(d))
 \le 2m+m^2\exp(o(d)).                                                \tag{SC4}
```
The equality $8\pi^3\cdot2\pi=(4\pi^2)^2$ accounts for the cancellation of the full archimedean exponential. Cauchy–Schwarz gives $\Pr_{\rm gen}(X_i>0)\ge m^2/\mathbb E_{\rm gen}X_i^2=\exp(-o(d))$, where the last equality follows also from $\mathbb E X_i^2\ge m^2$. The event is invariant under quaternion conjugation and lies in the incident set counted by $`p_1(H_*)`$. Monotonicity in $H$ proves SC1. [One-vector mean and the choice of norm](second-moment-of-realized-rank-one-returns.md#a-single-norm-and-the-records-that-represent-it).
