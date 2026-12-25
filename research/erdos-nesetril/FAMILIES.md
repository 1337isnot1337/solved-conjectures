# Productive successors of one color

**Research supplement, 25 December 2026.** OpenAI Codex and Cinna Davis. Candidate proof, without a priority claim or formal verification.

* https://www.erdosproblems.com/149
* https://github.com/1337isnot1337/solved-conjectures/issues/339

**Candidate theorem.** A finite simple graph of maximum degree at most $`d`$ has a strong edge coloring with at most $`d^2+\lfloor d/2\rfloor^2`$ colors whenever $`d`$ is even and at least 900, or odd and at least 1051.

We use notation and proofs from the following supplements, called Transfers, Incidence, Balls, Cover, Grid and Odd, respectively.

* https://github.com/1337isnot1337/solved-conjectures/blob/3508394fb329a1843f95e5dcb8373efec55bc49e/research/erdos-nesetril/TRANSFERS.md
* https://github.com/1337isnot1337/solved-conjectures/blob/9714657f3a70b2437da65c381880e0a1f283acdb/research/erdos-nesetril/INCIDENCE.md
* https://github.com/1337isnot1337/solved-conjectures/blob/d238b3ec978c6f2bdcb6179c498f57965b55cf9a/research/erdos-nesetril/BALLS.md
* https://github.com/1337isnot1337/solved-conjectures/blob/d7af6a675176e14c7f7482631deeb3b9dc01e19f/research/erdos-nesetril/COVER.md
* https://github.com/1337isnot1337/solved-conjectures/blob/18d1e323296cd62a50d273fd9583781cd5cc55a8/research/erdos-nesetril/GRID.md
* https://github.com/1337isnot1337/solved-conjectures/blob/18d1e323296cd62a50d273fd9583781cd5cc55a8/research/erdos-nesetril/ODD.md

We use Jiawei Cheng and Runze Wang (CW), *The Erdős-Nešetřil conjecture for graphs of large maximum degree*, https://arxiv.org/html/2612.29989v1, including Lemma 3.1, and Youwen Xu, *Sharp bounds, stability, and arithmetic fluctuations for induced pentagons*, https://arxiv.org/html/2610.40691v1, Theorem 1.1.

## 1. A union of successor sets

Work in a minimal obstruction as in Transfers §§1–2. Balls §1 applies at these degrees before any exchange argument, with no ball-size hypothesis. Thus every admissible pair has $`p<1.2495`$ and $`Q<1`$.

Take a walk node in a fixed coloring. For a nonempty set of donors $`C\cap S_0`$ of one color, consider
```math
 V=\bigcup_{y\in C\cap S_0} S_y.
```
**Lemma.** The union is disjoint. For any free member $`h`$ of the union, $`V\setminus\{h\}`$ is admissible as the red set with empty auxiliary set. In particular
```math
 \sum_{y\in C\cap S_0}q(S_y)/D < 1+2/D .
```

**Proof.** Disjointness and containment in the closed neighborhood of $`h`$ are the shared neighborhood lemma in Transfers. Such $`h`$ exists since every donor here has at least two free recipients. Give the colored members of the union their actual color classes, and take free members as singletons. After deletion of $`h`$ all classes have size at most $`2d`$ since they are induced matchings in one open neighborhood.

Within each $`S_y`$ the conflict condition follows from admissibility. Free members conflict with every other member by the shared neighborhood lemma, which allows every choice of the free member. For distinct $`y,z\in C\cap S_0`$ suppose colored $`v\in S_y`$ and $`w\in S_z`$ of different colors fail to conflict. Each has at least two free recipients. Transfer their colors to distinct free recipients, then move the common color from $`y,z`$ to $`v,w`$, and the color of the parent mark $`x`$ to $`y,z`$, uncoloring $`x`$. The four colors are distinct by the prescriptions. Each move is proper by the private neighborhood conditions, and the number colored has increased. This proves admissibility. The weight bound follows from Balls §1 and $`q_h\le2`$. In particular at most one child has $`q(S_y)>0.6D`$.

## 2. Parameters and signed charges

In (A) of Transfers use
```math
 L_2=D^{-1}\sum_C(|C\cap S|-2)_+
```
in place of $`L_8`$. Keep the coefficient $`0.07`$. The reserve is $`t=\lfloor t_0d\rfloor`$ and $`u=1.25-p`$. The mass in this table is measured before sampling.

| Case | $`n`$ | $`t_0`$ | $`a`$ | $`\alpha`$ | $`\psi(q)`$ | $`\lambda(u)`$ |
|---|---|---|---|---|---|---|
| Even | 900 | 1.2 | 2.4 | 0.01734 | $`1.998(q-1.03)_+^2`$ | $`3.417+7.573u`$ |
| Odd, $`p<1.125`$ | 1050 | 1.1 | 3.2 | 0.01386 | $`1.998(q-1.03)_+^2`$ | $`3.999+10.644u`$ |
| Odd, $`p\ge1.125`$ | 1050 | 1.1 | 3.2 | 0.01386 | $`3.21(q-0.98)_+^2`$ | $`3.999+9.674u`$ |

Use the update and weights of Transfers §3, with the following walk parameters.
```math
 \beta=3.42+1.02v,\quad
 A=A_0-0.794\beta-0.79(1.598\beta-J_0)_+,\quad
 K=(J_0-1.598\beta)_+/\sigma .
```

| Case | $`m_1/d`$ | $`A_0`$ | $`J_0`$ | $`\sigma`$ | $`\beta'`$ | Control limit $`r_*`$ |
|---|---|---|---|---|---|---|
| Even | 0.065 | 4.21 | 10.42 | 1.35 | $`\beta-1`$ | 0.57 |
| Odd | 0.070 | 4.156 | 12.21 | 1.352 | $`\beta-0.198`$ | 0.426 |

As in Grid §1 the unconditional walk stops at $`m\ge2D`$ and the conditioned one at $`m\ge t_0d`$. The verifier uses that same comparison with $`\delta=1/500`$, $`\gamma=1`$ and $`0.996`$, respectively. Indeed $`A\ge-2.6`$, and before conditioned stopping $`A+K+1.594s`$ is below $`7.1`$ in the even case and $`8.2`$ in the odd case. The corresponding logarithmic lower bound follows from $`\log(1+x)\ge x-x^2/2`$. For the two grids and the maximum number of extra cells under delayed control we get
```math
 (1771,1411,284)\quad\text{and}\quad(1859,1440,212)
```
respectively. The last entries are at most $`500r_*-1`$. Hence both stopping times satisfy the bounds of Grid §1, with cumulative control below $`r_*d`$ before the last step.

Assume failure of the modified (A). Use Grid §2 and Odd §1. The endpoint tests give $`w_e\le q_e+\beta'q_e^2/d`$ and $`w_e\le1.014q_e`$, with the ratio at most $`1.0125`$ for the even case when $`K>0`$. The chord for $`\beta' q^2-\psi(q)`$ is valid by convexity. With $`r=0.799`$ use the lower bound $`c_0=1.25,1.25,2.22`$, respectively, on $`r\psi(2)/(2-r)`$. For $`u\le0.79`$, the bound $`Q\le1-\lambda(0)/n+0.07L_2`$ and the endpoint tests give
```math
 D^{-1}\sum_S(\beta'q_e^2-\psi(q_e))
 \le0.794\beta'+(1.598\beta'-c_0)u+1.5L_2 ,
 \qquad
 \lambda(u)-0.794\beta'-(1.598\beta'-c_0)u\ge A+\sigma Ku .
```
When $`K>0`$, $`D^{-1}\sum_S w_e\rho_e\le\sigma u+0.12L_2`$ as before. For $`u>0.79`$ and $`p>0.35`$ use $`2.028(0.46+1.54/m_1)<1-C/n`$ with $`C=6,7.6`$ respectively, since $`A+\sigma Ku<C`$ for $`u\le0.90`$. This proves (B) as in Transfers with $`L_2`$, $`r_0=0.8`$ for even and $`0.799`$ for odd and coefficient $`2r_0`$ on $`m^2`$. In particular $`-A(A+1.594s)\le(2r_0-1.594)sd`$ in both cases.

Use the stronger small-set version of (B) and the corresponding $`d_x=-0.12mG_*`$ whenever **either** $`p\le0.35`$ or $`Q\le0.6`$. In both cases $`w(S)/D\le0.35\cdot2.028`$. Apply the direct calculation of Transfers using $`w(\mathcal B)\le4.056D`$, $`m\ge58.5`$ and $`M_y\le m(1+8.2/d+1.594m/D)`$. Use the smoothing function there with $`58.5`$ in place of $`71.5`$, so $`g(c)\ge0.965`$ for $`c\ge2`$.

In the signed induction of Transfers §4, fix a class of $`k`$ donors as in §1 above. Among $`k_n`$ nonterminal children at least $`(k_n-1)_+`$ have $`Q\le0.6`$. Each such child contributes at most $`-0.09M_0G_*`$ to the weighted sum of signed terms, since $`m_y\ge0.999M_0`$. For $`k_t=k-k_n`$ terminal children the free recipient clique argument in Transfers gives
```math
 \sum_{\text{terminal }y}(1-B_y)c_y\le1.01M_0 .
```
Here $`m_y\le M_0+sK`$ and $`K<5`$ still suffice. The individual terms $`(1-B_y)c_y-m_y`$ are nonpositive, so we can lower bound **both** factors $`w_y,g(c_y)`$ when bounding their weighted sum above. This gives the upper bound
```math
 0.799\cdot0.965\, M_0G_*
 \min(0,1.01-0.999k_t)
 \le -0.09 M_0G_*(k_t-1)_+ .
```
Consequently the class pays at least $`0.09 M_0G_*(k-2)_+`$ even when the two types of children coexist. This cancels the $`0.08DM_0L_2G_*`$ loss. The rest of the signed recurrence is unchanged, with divisor $`D+3r_0m`$.

## 3. Conditioning

For the proof of CW (2.1), use $`a_{\rm prob}=e^{-\omega d}`$. We give the parameters for the argument of Grid §2. Here $`C_1`$ bounds the logarithm of the accumulated ratio of $`w`$ to $`q`$, $`e_0`$ bounds the propagated error, $`x`$ is a lower bound on $`(t-1)/d`$ and $`y`$ is an upper bound on the mean estimate divided by $`d`$.

| Case | $`\omega`$ | $`C_1`$ | $`e_0`$ | $`x`$ | $`y`$ |
|---|---|---|---|---|---|
| Even | 0.885 | 13 | 0.02 | 1.198 | 0.2615 |
| Odd | 0.6758 | 15 | 0.04 | 1.098 | 0.2819 |

Indeed over at most $`2.9d+1`$ transitions the logarithm is at most
```math
 1.012\{0.8\cdot2.902(a+1.452)+1.2(a+2.903)(r_*+0.002)\}\lt C_1 .
```
The random walk ratio uses $`4\cdot4^{r_*d}`$ for the $`q`$ factors. The same error and factorial moment calculations now use
```math
 1120d^9 e^{-\omega d+C_1}4^{r_*d}\lt e_0,\qquad
 \frac{4(m_1+e_0)}{1-2a/d}\lt yd,\qquad
 x\log(x/y)-x+y>\omega+0.001.
```
These hold at $`d=n`$ and then by monotonicity. For the rounding in $`t-1`$ use $`t_0d-1.8`$ in the even case and $`t_0d-1.9`$ in the odd case, allowing equality. As $`4(2D)^4e^{-\omega d}<1`$ and $`2e^{-0.001d}<1`$, the omitted conditions can be restored as usual. This proves the modified exchange assertion.

## 4. Sampling and the other square

Trim and sample as in Transfers §6, with $`L_2`$ and $`\tau=\min(0.027b,0.024)`$. For the preliminary bound $`p>0.46`$ use $`q(\mathcal B)/D\le 2(2-p)`$. The last row of the parameter table already satisfies this bound. Write $`z=p+\lfloor\tau D\rfloor/D`$. Then $`b\le \min(2.024-z,2.558-2z)`$. With $`Q^\dagger`$ from Odd §2 and $`H`$ from Transfers §6 one has $`1-\mathbb E Q^\dagger\le H-0.06L_2`$ as there. The usual preliminary tests give $`H<0.017`$ and $`z>0.49`$.

For odd degrees with $`p\ge1.125`$, a red edge has at least $`0.0035D`$ host edges internal to the union of the two neighborhoods. Otherwise apply Cover (2) as in its example. The crossing mass $`p_1`$ is greater than $`1.125-2/d-0.0035>1.119`$. The second inequality gives $`p_1/\alpha_1<3.04`$, with $`\alpha_1`$ the normalized maximum red degree on the far side in Cover. The first gives $`p_1<1+\sqrt{3.04\cdot0.0035}+3.04/1050<1.119`$. Thus the third through fifth flag rows at $`z\ge1.125`$ permit the bound of Odd §2, since $`0.98L>1.16`$ and $`0.0035d\ge3.21`$. In the other cases keep the usual star bound. This establishes the $`Q^\dagger`$ version of CW (3.1).

As in Odd §2 take $`C=3`$ for the last parameter row and $`C=2`$ otherwise. Write
```math
 Q_0=(1-H+0.799Cz/n)/(1+C/n),\qquad
 N=\tfrac14\{z(1.25-z)+(Q_0-0.8z)/1.6-0.35z/n\}.
```
Then $`z\mathbb E\nu'\ge N`$. For $`k`$ original red edges in a class we have $`k(k-1)\le k+2d(k-2)_+`$. Each sampled edge misses at most two original red edges plus the excess of its class, so the same count as in Transfers gives
```math
 z\mathbb E Z'\le (2z+8\tau)/n^2+2\tau^2+(4+8\cdot0.027)L_2/n .
```
The coefficient of $`L_2`$ cancels as before.

For the even case we use a further term from the identity preceding CW (3.1). In a fixed outcome let $`s_e,A_e`$ be the quantities in that identity for an original red edge $`e=uv`$, and $`b_e`$ the sum of the current blue degrees of $`u,v`$ divided by $`d`$. The unused square is
```math
 X_e^2,\qquad X_e:=L-A_e-Lq_e/2=Lq_e s_e-A_e .
```
In the first flag row $`A_e=s_e`$. In the second,
```math
 A_e\le0.99s_e+0.17 b_e .
```
Indeed common neighbors and internal edges incident with them have weight $`0.85`$. Every excess above $`0.99`$ on the other edges is at most $`0.17`$ and requires a blue incidence with a root endpoint. Assign the excess to one such incidence. Each has at most $`d`$ possible internal edges to pay for. Also $`D^{-1}\sum_{e\in S} b_e\le 2z\nu'`$, by counting the oriented walks with blue second edge.

Let $`k_0=1,0.99`$ in these two rows, respectively, and put
```math
 j=2.5-z+\tau-b+2/n,\qquad g_0=L-k_0 j .
```
Since all but at most $`2d`$ members of $`S\cup\mathcal B`$ conflict with $`e`$, $`1/q_e\le j`$. Thus $`s_e(Lq_e-k_0)=(1-q_e/2)(L-k_0/q_e)\ge(1-q_e/2)g_0`$. When $`g_0\ge0`$, use $`Q<1`$ from Balls §1 to obtain
```math
 D^{-1}\sum_{e\in S} X_e\ge (z-\tau-0.5)g_0-0.34z\nu'\,\mathbf{1}_{\rm second}.
```
In the first flag row use $`\theta=0.03`$ for $`z\ge0.59,\ b\ge0.90`$. In the second use $`\theta=0.01175`$ for $`b\ge0.710`$. In both regions $`g_0\ge0`$ by substitution at the lower endpoints and monotonicity. Use zero elsewhere and throughout the odd case. For nonzero $`\theta`$, applying $`X_e^2\ge2\theta X_e-\theta^2`$ to original red edges and using $`p\le z`$ gives an extra saving in the upper bound below. The part charged against $`z\nu'`$ is $`0.68\theta`$ in the second row, at most $`\mu`$, and zero in the first.

To summarize, use $`w=2.417`$ for even degrees and $`2.416`$ for odd degrees. In a flag row with parameters $`l,u_0,a_0,B,K,T_0,\epsilon,\mu,c,\gamma,\xi`$ and $`L=B+Kz`$ we have
```math
\begin{aligned}
 z\xi\mathbb E(wP'-R')\le{}&
 z(\epsilon-\gamma(u_0-z)+(w-2.415)\cdot0.133\xi)
 -(u_0-z)\left(\frac{B^2(z-a_0)^2}{2a_0^2u_0}+zT_0(z-l)\right)
\\ &+c\left((2z+8\tau)/n^2+2\tau^2\right)+L^2H/2-\mu N
\\ &-2\theta(z-\tau-0.5)g_0+z\theta^2+0.68\theta N\,\mathbf{1}_{\rm second}<0 .
\end{aligned}
```
Interpret all terms with zero $`\theta`$ as zero. The verifier establishes strict negativity. For fixed $`z`$ the coefficient of $`H`$ is positive after expanding $`N`$, and the added product with coefficient $`-2\theta`$ is convex in $`b`$ on each linear piece of $`\tau`$ since its factors have opposite monotonicities. Thus one tests $`b=0`$, the upper endpoint, the breakpoint of $`\tau`$ when present and both versions at any cutoff for $`\theta`$. After splitting the $`z`$ intervals at all switches, each expression has degree at most three. The checker uses Bernstein coefficients. For odd degrees with $`p<1.125`$ use $`z\le1.1321`$ from $`\tau\le0.054u+0.00027`$. In the remaining odd case use $`z\ge1.125`$.

The first three flag rows force $`z>1.14`$, whence $`p>1.133`$. The remaining rows give $`\mathbb E(R'-wP')>0`$.

## 5. Local extension

Proceed as in Odd §3 after recovering parts of total mass greater than $`w`$. The following entries are upper bounds, except that $`v_*`$ is the lower bound $`w-2`$ on part masses. We use $`\ell\le1/n`$.

| Case | $`v_*`$ | $`\delta`$ | Blue incidence | $`m_0`$ | $`E_U`$ | $`h`$ | $`m`$ |
|---|---|---|---|---|---|---|---|
| Even | 0.417 | 0.166 | $`0.317+2.5\ell`$ | 0.00044 | 0.0839 | 0.089 | 0.00652 |
| Odd | 0.416 | 0.168 | $`0.318+2.5\ell`$ | 0.00038 | 0.0848 | 0.090 | 0.00655 |

Use the same split at $`\delta_l=0.16`$ for the two large opposite parts. With the notation of Odd §3 take $`(c,E_*)=(0.1406,0.0839)`$ or $`(0.146,0.073)`$ in the even case. The odd pair of tests is unchanged. Use the corresponding split at $`\delta_i=0.16`$ in the fourth color cost. Keep $`0.414`$ in both factors of the other product test, the same quota, and the same bounds on individual missing masses, saturated sets and cuts. The bounds of Transfers §7 through $`L<0.143`$ follow under these substitutions.

For even degrees, CW (5.6) forces $`T+r+I+0.5m<L`$ and hence $`L>0`$. The lower bound $`S_0\ge L F(L)`$ now uses
```math
 F(L)=1.417-(0.0022+0.092\cdot0.089+L)/0.417 .
```
Since $`LF(L)>0.0839`$ on $`[0.071,0.143]`$, we have $`L<0.071`$. But $`0.821 F(0.071)>1`$, implying $`T\ge0.821S_0>L`$.

For odd degrees keep the proof of Odd §3 with $`0.0019`$ in place of $`0.0018`$ in the Hall bound $`F(L,h)`$. The same endpoint tests yield $`L<0.0042`$, $`L\le0.725S_0`$ and the bounds in CW (5.8). The verifier includes the tests in Transfers §7 for the remainder of the odd case at $`\ell\le1/1050`$. Thus the two parity contradictions still apply.

## Numerical checks and scope

The accompanying Python verifier uses rational and integer arithmetic for the walk comparisons and scalar bounds. On 25 December 2026 the largest sampling Bernstein coefficients were below $`-0.00001744`$ for even degrees and below $`-0.00010179`$ and $`-0.000002419`$ for the two odd-degree cases in table order. Floating-point conversion is for display only. These checks do not verify the combinatorial arguments or the source preprints' certificates. This approach leaves degrees 5 through 899 and odd degrees from 901 through 1049 unresolved in general.

OpenAI Codex derived the modifications and prepared this note for Cinna Davis. If citing it, please credit the source papers separately and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
