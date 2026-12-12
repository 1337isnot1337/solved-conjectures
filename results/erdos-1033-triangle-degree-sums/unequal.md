# Exclusion of unequal top endpoints

We prove the remaining case of the [triangle degree-sum theorem](README.md). The computation in this proof is an exhaustive subdivision with integer arithmetic. It uses no numerical estimate on $`h(n)`$ from flag algebras.

## The seven parameters

Use the [finite maximizing witnesses](top-edge.md) with $`M\gt P`$. Take the [witness sets](witnesses.md) and choose the top pair $`i,j`$ for which the loss $`D_i+D_j`$ is **largest among sampled pairs through the minimum**. This satisfies the averaging requirement there. Use $`\alpha=\nu(K)`$, $`\beta=\nu(B)`$, $`\sigma=\nu(S)`$, as in [the joint gap bounds](joint-gap.md). In particular $`B`$ is the class of label $`P`$ adjacent to a maximum. Write $`\Gamma`$ for the quantity called $`\beta`$ in [(5) of the witness bounds](witnesses.md#how-much-mass-is-on-top-edges), so
```math
 \Gamma=\nu(K_*)+\max_{i'\in K_*}\sum_{j'\in B} W_{i'j'}\nu_{j'} .
```

The [checker](check_unequal.cpp) uses the coordinates $`(\lambda,k,\delta,A,h,C,o)`$ in that order. Its short names `l` and `d` denote $`\lambda`$ and $`\delta`$. Set
```math
\begin{aligned}
 \gamma&=1-2y/3,\quad h=\lambda(2r-1),\quad
 A=2/3-M,\quad o=1/3-\alpha,\quad C=\nu_Z,
 \\ e&=h/\lambda,\quad r=(1+e)/2,\quad
 u=k/\lambda=1/v,\quad w=u/\lambda=1/T,\quad f=1-u^2,
 \\ b&=(1-\gamma(1+\lambda)-h)/2,\quad L=3b-1-\delta,
 \\ M&=2/3-A,\quad P=1/3+A+\delta,\quad
 J=M-P,\quad G=P-L,\quad D=M-L .
\end{aligned}
```
Here $`u`$ is the reciprocal price ratio, and $`D`$ is a label difference. Use $`q=hu=ke`$ for a scalar in the formulas below, reserving $`q_i`$ for labels.

The initial outer box is
```math
 [1,10]\times[0.16,2.4]\times[\gamma,0.131]\times[0,0.155]
 \times[\gamma,0.131]\times[\gamma,1/3]\times[0,0.155].
```
Indeed $`0.02408184\lt\gamma\lt0.02408185`$ by the [root isolation](optimization.md). We have $`\lambda\gt1`$, $`\gamma\lt h\le vh\le\delta\le C`$, $`L\ge C+\delta`$, $`0\le o\le A`$ and $`2A+\delta\lt1/3`$. Thus
```math
 3\delta\le1/2-3(\gamma(1+\lambda)+h)/2
```
gives the bounds on $`\delta,\lambda`$. Also $`k=\lambda/v\ge\lambda h/\delta`$, and $`k(1-r)\le1`$ by [price balance](price-balance.md). These give both bounds on $`k`$. The routine `trim` intersects the coordinate ranges with these constraints, $`J,G\gt0`$, and
```math
 kr\ge L,\qquad k(1-r)\le 1-L-fC
```
since $`\eta_Z=fC`$ in the notation of the price count. In addition define
```math
 s=\begin{cases}0&J\lt G,
 \\ \min(o,A-o)&J\ge G,\end{cases}
 \qquad \theta=1/3+\delta-s .
```
Here $`J\lt G`$ means $`P\gt b`$, and $`\alpha-(M-1/3)=A-o`$. When $`\delta\gt s`$, [(6) of the witness bounds](witnesses.md#how-much-mass-is-on-top-edges) implies
```math
 \delta-s\le3L^2/4,\qquad
 C\ge\frac{L-\sqrt{L^2-4(\delta-s)/3}}2
   =\frac{2(\delta-s)}{3(L+\sqrt{L^2-4(\delta-s)/3})}.
```

## A price test with no additional coordinate

The first tests in `feasible` use
```math
 \Sigma=r\delta-eM=(\delta-e(1+J))/2,\qquad
 R_*=\Sigma-wG\alpha\ge0,\qquad
 \Sigma\ge w(M-b-JM).
```
These follow from the [degree-gap estimate](exceptional-vertex.md#proof-of-the-gap-bounds) and [(4) of the witness bounds](witnesses.md#a-mean-bound-and-the-scalar-proof).

Put $`m_0=\delta-Te`$, $`t_0=m_0/T=(\delta u-h)/\lambda`$ and $`\epsilon_\rho=m_0/v^2=(\delta u-h)u`$. Define $`\alpha_c=\alpha`$ when $`A-o\lt 2C`$, and $`\alpha_c=C`$ otherwise. This is a lower bound on the mass of maxima of price at most $`k`$. With $`R,Y,E,\Delta,c`$ from [the quadratic price bound](price-balance.md), the following expansions reduce the width of interval estimates:
```math
\begin{aligned}
 R&=(k+q)/2-L,\qquad Y=1-L-(k-q)/2,\qquad
 \Delta=1/3+A-L+q,
 \\ E&=Y(1/3-L)+\delta/3+(L-(k-q)/2)A-q(1/3+A),
 \\ E-R\Delta&=(1-k)(1/3-L)+\delta/3+(2L-k)A-q(1/3+A+R).
\end{aligned}
```
Require $`R\ge0`$, $`Y\ge fC`$, $`E\ge0`$, and
```math
\begin{aligned}
 c_0&=\big(\alpha_c+u^2(1-M-\alpha_c)+q-L\big)_+,
 \\ c_0&\le c\le\min(R,\Delta+\epsilon_\rho,E/J),
 \\ E&\ge J\max(c_0,\alpha_c+q-L)+G(Y-f/3)_+,
 \\ E&\ge J(1/3+q-L)-(J-G)f(1/3-\alpha_c)\qquad(J\gt G).
\end{aligned}
```
These use [(1) of the joint estimate](joint-gap.md), $`D_\rho\ge Jc`$ and [(2)–(4) of price balance](price-balance.md).

For the entire current interval for $`c`$, set
```math
 H_c=\max((R-c)/D,c/G),\qquad
 Q(c)=E-R\Delta+2R\epsilon_\rho+2c(R-J-\epsilon_\rho-c).
```
The proof of the quadratic price bound gives
```math
 Q(c)\ge 2(1-H_c)(D_\rho-Jc),\qquad
 0\le D_\rho-Jc\le E-Jc . \tag{1}
```
The code computes an upper bound `cr` on $`Q(c)`$. For the last quadratic take the upper endpoint of $`R-J-\epsilon_\rho`$ and clamp half that value to the interval for $`c`$. The integer `peak` represents twice this clamped point. When an upper bound $`\widehat H`$ (`rate`) for $`H_c`$ is between one and six, add $`2(\widehat H-1)`$ times an upper bound on $`E-Jc`$ to `cr`. Require the resulting upper bound to be nonnegative. For a rate above six or an unavailable denominator bound, omit this test. For a rate below one, `cr` is used unchanged, also in the final test.


## Witness bounds

Put $`R_0=\min(C,L-C)`$, $`b_0=1-r`$, $`F_x=\lambda b_0+1-M`$ and $`F_\mu=b_0-w(1-M)+t_0`$. We first bound $`\Gamma`$:
```math
\begin{aligned}
 \Gamma_0&=\begin{cases}
 \theta & \theta\le L,
 \\ C+(\theta+\sqrt{\theta^2+4C(C-L)})/2 & \theta\gt L ,
 \end{cases}
 \\ \Gamma_1&=\min\left(
  1/3+C,\ k(b_0-e+wR_0),\ kF_\mu/f,
  \ \frac{k}{\lambda+k}(F_x+(1+u)R_0-\delta-h)
 \right).
\end{aligned}
```
Omit the quotient by $`f`$ if necessary. Indeed $`\theta\le\Gamma`$ and $`L\ge\Gamma-(\Gamma-C)(\Gamma-\theta)/C`$ by the [witness estimates](witnesses.md#how-much-mass-is-on-top-edges). When $`\theta\gt L`$ the corresponding quadratic is negative at $`\theta`$, so $`\Gamma`$ is at least its larger root. For the upper bound apply [(1) and (5) there](witnesses.md) using $`\Gamma\le\nu(K_*\cup B)`$. On that set $`\pi\ge\nu/k`$, $`\mu/T\ge f\nu/k`$ and $`(1+\lambda)x\ge(1+v)\nu`$.

Require $`\Gamma_0\le\Gamma_1`$. In particular
```math
 \beta\ge\beta_0=\max(C,\Gamma_0-\alpha),\qquad
 D_i+D_j\le d_m=\min(C-\delta,\Gamma_1-\theta).
```
For every maximum vertex the individual loss is at most $`d_a=\min(C,A-o)`$. If $`A-o\lt C`$ we also take the minimum with $`d_m`$. In this case every maximum is active, since an inactive one sees at most the minimum position on each sampled triangle through $`Z`$, losing at least $`C`$ in the maximum test. On the paired positions through $`Z`$, of mass $`C`$ in each class, the sum of losses is at most $`D_i+D_j`$ by choice of our pair. Bound losses on the remaining maximum positions by $`d_a`$, and on the remaining $`B`$ positions by $`d_m`$. Integrating the row of $`Z`$ yields
```math
 0\le d_l=\big(2C-L+(\alpha-C)(1-d_a/C)
                     +(\beta_0-C)(1-d_m/C)\big)_+\le D_i+D_j\le d_m .
```
Therefore the missed masses off $`Z`$ in $`\nu,\pi`$ are bounded above respectively by
```math
 n_0=C-d_l-\delta,\qquad p_0=(C-d_l)w-e=n_0w+t_0 .
```
The code uses both direct and expanded forms of these bounds. Define
```math
 K_0=\alpha_c+u^2(\alpha-\alpha_c)\le k\pi(K).
```
Indeed the rest of $`K`$ still has price at most $`T`$. The point missing $`S\cup B`$ in [the witness proof](witnesses.md#applying-the-two-sided-count) and the bounds on $`K\setminus S`$ imply
```math
 K_0+\beta_0\le k(b_0+p_0),\qquad
 K_0-u^2\alpha+f\beta_0\le kF_\mu .
```

The missed mass of $`K_*\setminus S`$ under $`\nu`$ is at most $`n_*=\min(n_0,kt_0/f)`$ by the [second use of the missed mass](price-balance.md#a-second-use-of-the-missed-mass). The same bound holds on all of $`K\setminus S`$ if $`A-o\lt 2C`$, since only the price bound is needed. Again omit a quotient by zero. Use
```math
\begin{aligned}
 \sigma_0&=\begin{cases}
  (\alpha-n_*)_+ & A-o\lt 2C,
  \\ (\alpha-n_0)_+ & \text{otherwise},
 \end{cases}
 \\ p_S&=\max(\sigma_0,K_0-kp_0),\qquad
 n_S=\max(\sigma_0+\beta_0,\Gamma_0-n_*),
 \\ X_S&=\max(p_S+u\sigma_0+(1+u)\beta_0,\ (1+u)n_S).
\end{aligned}
```
These are lower bounds on $`\sigma,k\pi(S),\sigma+\beta,(1+\lambda)u x(S\cup B)`$, respectively. Here $`S`$ has price at most $`k`$, and $`\Gamma\le\nu(K_*)+\beta`$. Require
```math
 X_S\le uF_x,\qquad \beta_0+2u(\sigma_0-C)_+\le kb_0
```
by the witness theorem and [(2) of the joint estimate](joint-gap.md).


## The alternatives at the exceptional edge

Use the vertex and gap $`g`$ of [the joint estimate](joint-gap.md). Set
```math
\begin{aligned}
 m_S&=\max(f\sigma_0,\ f\alpha_c-kt_0),
 \\ Z_0&=\max(0,\ p_S+ke-u^2(2\alpha-C),\ m_S-kt_0),
 \\ K_b&=kR_* .
\end{aligned}
```
Here $`m_S\le k\mu(S)/T`$, since the missed $`\mu`$-mass of $`K\setminus S`$ is at most $`m_0`$. Thus $`Z_0\le k A_*`$ in the joint estimate.

If $`g\ge J`$, (4) there requires both
```math
 J\min(Z_0,\beta_0)\le K_b,\qquad (J-G)\beta_0\le K_b . \tag{2}
```
A box allowing both passes to subdivision. If either fails, we can use $`g\le J`$ throughout the remaining tests. By [(5) of the exceptional vertex proof](exceptional-vertex.md#a-bound-using-only-degree-gaps-and-masses),
```math
 X_S\le kb_0+u/3-u^2 A,\qquad
 Z_1=\max(\beta_0,\ \beta_0+u(n_S-1/3))
    \le k\max(\pi(V),\pi(B)).
```
The exceptional vertex misses $`S\cup B`$ and its $`\mu`$ row sum is $`Tr-L-g`$. It follows that
```math
 g_0=\big(\max(m_S+f\beta_0,fn_S)-kb_0+(1-L)u^2\big)_+
 \le u^2g\le u^2J .
```
By (5) of the joint estimate,
```math
 (g-a)Z_0+aZ_1\le K_b,\qquad
 a Z_2\le D_\rho-Jc,\qquad
 Z_2=(1+u)(n_S-1/3)_+ . \tag{3}
```
Here $`M-a`$ is the largest neighboring label. Require $`g_0\min(Z_0,Z_1)\le u^2 K_b`$.

When $`g\le G/2`$ two more inequalities must hold:
```math
\begin{aligned}
 X_S+u(1+u)(\sigma_0-C)_+ &\le kb_0+u(1-P),
 \\ 2\max(n_S,p_S+\beta_0)+u(\alpha+2n_S+u(\sigma_0-C)_+)
 &\le 2kb_0+u .
\end{aligned}\tag{4}
```
These are [(3) of the exceptional vertex proof](exceptional-vertex.md#choosing-the-exceptional-vertex) and [(6) of the joint estimate](joint-gap.md). If both inequalities remain possible, subdivide. Otherwise $`g\gt G/2`$, so require $`2J\ge G`$ and $`G\min(Z_0,Z_1)\le 2K_b`$.

Finally put $`N=(G Z_0/2-K_b)_+`$. If $`N\gt0`$, (3) gives $`a(Z_0-Z_1)\ge N`$, so we must have
```math
 Z_0-Z_1\gt0,\qquad
 NZ_2\le(Z_0-Z_1)(E-Jc) .
```
When $`H_c\lt1`$, combining (1) and (3) also gives
```math
 2(1-H_c)NZ_2\le(Z_0-Z_1)Q(c).
```
This is the last test in `feasible`.

## Exact replay

From this directory run
```sh
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all check_unequal.cpp -o check_unequal
./check_unequal
```

All numerical interval endpoints are integers in units of $`10^{-8}`$. The program uses signed 64-bit arithmetic with assertions enabled and overflow checking in the command above. Products are rounded down on the lower side and up on the upper side. Division in the interval operators uses nonnegative numerators and strictly positive denominators, checked by assertions. In `trim`, the upper bound on $`\lambda`$ uses even the weaker $`L\ge C`$ and rounds both divisions up. Truncating the lower endpoint of the smaller root after division by two is safe also when that endpoint is negative, since $`C\ge0`$. The comparison with `cost` rounds down on the right, so it is weaker than the exact test. In the quadratic maximum, division of a negative upper bound by two truncates toward zero. Square roots use integer Newton iteration for the floor, and one additional unit for the upper endpoint. No floating-point decisions enter the check.

For a necessary inequality, the code rejects only if the lower bound on the left is greater than the upper bound on the right, or a required strict inequality is impossible. An implication may be used on an entire box when its hypothesis is certain there. Thus, for example, failure to establish $`A-o\lt2C`$ only selects the weaker bound $`\alpha_c=C`$. The branch allowing both tests in (2) to pass and the branch allowing both in (4) return to the subdivision routine. No such branch is accepted as excluded.

Every surviving box is split in two at an integer midpoint, with the midpoint included on both sides. The weights for choosing a coordinate affect only the order of subdivision. If a box were to survive with no available split, the run would fail with its coordinates. The completed run excludes every box. Thus unequal endpoints are impossible.
