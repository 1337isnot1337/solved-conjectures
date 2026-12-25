# Counting blue conflicts in the strong edge coloring argument

**Research supplement, 25 December 2026.** OpenAI Codex and Cinna Davis. This is a candidate proof without a priority claim or formal verification.

* https://www.erdosproblems.com/149
* https://github.com/1337isnot1337/solved-conjectures/issues/339
* https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture

**Candidate theorem.** A finite simple graph of maximum degree $`d`$ has a strong edge coloring with at most $`d^2+\lfloor d/2\rfloor^2`$ colors whenever $`d`$ is even and at least 1000, or odd and at least 1171.

We use the notation and proof of *A shared neighborhood in the strong edge coloring argument*, referred to below as Transfers. We give the changes to its numbered sections.

https://github.com/1337isnot1337/solved-conjectures/blob/3508394fb329a1843f95e5dcb8373efec55bc49e/research/erdos-nesetril/TRANSFERS.md

CW again means Jiawei Cheng and Runze Wang, *The Erdős-Nešetřil conjecture for graphs of large maximum degree*, https://arxiv.org/html/2612.29989v1. We retain the induced pentagon estimate from Youwen Xu, https://arxiv.org/html/2610.40691v1, Theorem 1.1. The new ingredient is a lower bound on the probability $`\nu`$ in CW Lemma 3.1. It works on every red set, including each possible outcome of auxiliary sampling.

## 1. Blue conflicts

Let $`S'\subseteq F`$ be red and let every other edge in the full regular host be blue. Write $`z=|S'|/D>0`$, $`Q'=q(S')/D`$. Then
```math
4z\nu'\ \ge\ z(1.25-z)+(Q'-0.8z)/1.6-0.35z/d. \tag{1}
```

Indeed, take vertex mass $`1/d`$ and let $`r(v),b(v)`$ be the red and blue degrees in this mass. Let $`C`$ count pairs of a red and a blue edge that conflict, divided by $`D^2`$. Each pair has an endpoint of each edge joined by a host edge, even if the two edges share a vertex. Hence
```math
C\le\int r(v)\int_{N(v)} b(w)\,dw\,dv
 \le 2\int r(v)b(v)\,dv
 \le 4z\nu'.
```
For the middle inequality split according to the color of $`vw`$. On red edges bound $`r(v)`$ by one and integrate first over $`v`$, and on blue edges bound $`b(w)`$ by one and integrate first over $`w`$. The final inequality counts oriented walks whose first edge is red and whose second edge is blue.

For a red edge put $`x_e=|N_X[e]|/D`$. Minimality gives $`1.25-0.5/d\le x_e\le2`$. By convexity and the endpoints,
```math
q_e=1/(2.5-x_e)\le0.8+1.6(x_e-1.25)+0.56/d .
```
As each closed neighborhood contains at most $`zD`$ red edges, $`C\ge D^{-1}\sum_{e\in S'}(x_e-z)`$. Substitution proves (1).

## 2. Transfer bounds

Use the following parameters in Transfers §1. The coefficient of $`L_8`$ in (A) remains $`-0.07`$.

| Parity | $`n`$ | $`a`$ | $`\alpha`$ | $`\lambda(u)`$ |
|---|---|---|---|---|
| even | 1000 | 2.4 | 0.0156 | $`3.44+7.64u`$ |
| odd | 1170 | 3.4 | 0.0134 | $`4.22+9.20u`$ |

**Walk comparison in Transfers §3.** Keep the same update, $`A,K,\beta`$ and grid. At $`d=1000`$, each step coincides with one cell of width $`0.001`$. In particular a step meeting the interior of cell $`i`$ starts at or after the left endpoint of cell $`i-1`$, the only width comparison needed in either induction of CW §2.2. Endpoints alone have zero length in the integrals. The inequality $`0.05d-2>d/37`$ holds. For the logarithmic comparison we need the rate inside the parentheses of CW §2.2 to be at most six. Before stopping in the nonempty case the following bound holds at each step start through time $`0.53`$,
```math
s\le s_*(v)=0.065\exp(5.3\min(v,0.4)+6(v-0.4)_+).
```
Indeed, $`A+K+1.594s_*`$ is convex on each of the two intervals, and is below $`5.3`$ on the first and six on the second by the endpoint checks. Induct using $`1+x\le e^x`$ on each step, since the exponent's slope can only increase. For $`v\ge0.53`$ use monotonicity of $`A+K`$ and $`s\le1.2`$. Consequently $`\log(1+x)\ge0.997x`$ for all the required increments $`0\le x\le6/d`$.

**One-step bound.** Write $`r_0=0.8`$ for even degrees and $`r_0=0.799`$ for odd degrees. We have $`q_e\ge r_0`$ by minimality. Use $`2r_0`$ in place of $`1.598`$ on the right of (B), and $`3r_0`$ in its small-set improvement. Keep $`0.799`$ as the lower endpoint in the chord bound. Take
```math
\beta'=\beta+a-3.399,\qquad
w_e\le1.013q_e,\qquad w_e\le q_e+\beta' q_e^2/d.
```
The endpoint tests for these and the chord estimate are in the verifier. In the bound for $`D^{-1}\sum_S w_e\rho_e`$ increase $`1.35u`$ to $`1.351u`$, retaining $`0.12L_8`$. In particular $`1.013\cdot4/3<1.351`$.

Use the chord argument for $`u\le0.79`$. The chosen parameters give
```math
\lambda(u)-0.794\beta'-(1.598\beta'-1.25)u
 \ge 4.2-0.794\beta +0.016+(10.42-1.598\beta)u
 \ge A+1.351Ku.
```
The second inequality uses $`0.001\cdot3.68\cdot0.79+0.008\cdot1.3<0.016`$ to cover both changes. For $`u>0.79`$, the direct bound is $`2.026(0.46+1.54/65)<0.991`$. Now $`-A(A+1.594s)\le(2r_0-1.594)sd`$ by $`A\ge-2.57`$ and the respective degree cutoffs. The bound for the coefficient of $`L_8`$ remains $`0.08`$. For the small-set case use $`m\ge65`$, $`w_e\le2.026`$ and $`w(\mathcal B)\le4.052D`$.

**Signed transfer and conditioning.** In Transfers §4 use $`65`$ in place of $`71.5`$, so $`g(c)\ge0.969`$ for $`c\ge2`$. The same grouped charges follow from
```math
0.12\cdot0.799\cdot0.969\cdot0.999>0.09,\qquad
2.026\cdot1.01<3\cdot0.799\cdot0.969\cdot0.999.
```
Use $`r_0`$ as the lower bound for $`w_h`$ in the forward count and in removing the free members of $`S`$. Thus the final divisor before treating errors is $`D+3r_0m`$, as required by the changed (B).

In Transfers §§2 and 5 take $`a_{\rm prob}=e^{-0.883d}`$. The logarithm of the accumulated ratio of weights to $`q`$ is at most
```math
1.013\{0.8\cdot2.902(3.4+1.452)+1.2\cdot6.303\cdot0.572\}<16 .
```
This gives total error at most $`8000d^9 e^{-0.883d+16}4^{0.57d}<0.015`$. The factorial moment argument now uses
```math
\frac{4(0.065d+0.015)}{1-2a/d}\le0.2618d,\qquad t-1\ge1.198d.
```
The Chernoff exponent coefficient is at least $`1.198\log(1.198/0.2618)-1.198+0.2618>0.884`$. As $`4(2D)^4e^{-0.883d}<1`$ and $`2e^{-0.001d}<1`$, this proves the exchange assertion.

## 3. Sampling in Transfers §6

**Large initial mass.** When $`p\ge1.2495`$ trim as in Transfers. We use two bounds on the trimmed set,
```math
 Z\le 2\nu/d+(50+8.01/p)/D,\qquad
 Z\le1/d+8.01/(pD).
```
For the first use the claim after CW Lemma 3.1, splitting at $`0.11d`$. The inequalities needed are $`0.1245-1.249/k\ge k/d`$ on $`[26,0.11d]`$ and $`(2+4t)/(t(1-t))\le25`$ on $`[0.11,0.5]`$, checked at the endpoints by concavity after clearing denominators. The bounds $`2d(2d+2)\le4.005D`$ and $`s_e\le0.751`$ still hold. For the second use just the first half of the claim's proof. For a uniformly chosen red edge, its class size $`k`$ satisfies $`\mathbb E(k-d/2)_+\le4.005/p`$, and $`Z=2\mathbb E(k-1)/D`$.

A red edge sees at least $`pD-(k-1)`$ red edges in its closed neighborhood, so Jensen gives $`Q\ge p/(2.5-p+Z/2)>1-0.0013`$. Write
```math
5.1Z-0.008\nu=4(Z-2\nu/1000)+1.1Z<0.00135
```
using both bounds. Thus the last row gives
```math
0.43(2.421P-R)\le-0.0036+0.00135+
 0.625\cdot0.0013+0.43\cdot0.006\cdot0.133<0.
```

**Remaining case.** Set $`\tau=\min(0.027b,0.021)`$. Keep the formula for $`H`$ and the trimming rule. The verifier checks the same preliminary bounds $`p>0.46`$, $`H<0.017`$ and $`z>0.49`$. Since $`0\le\psi\le2`$, we have $`\mathbb E Q'\ge1-H-2z/n`$. By (1),
```math
z\,\mathbb E\nu'\ge N:=
 \frac14\left(z(1.25-z)+\frac{1-H-0.8z-2z/n}{1.6}-0.35z/n\right).
```
In the final upper bound of Transfers §6 for $`z\xi\mathbb E(2.421P'-R')`$, **subtract $`\mu N`$** using each row's coefficient $`\mu`$ from CW Lemma 3.1. The correction to the upper bound has a positive coefficient on $`H`$, preserving convexity in $`b`$ on the same pieces. Here $`b\le\min(2.021-z,2.552-2z)`$. After splitting at the breakpoints the expressions in $`z`$ still have degree at most three. The verifier checks negativity and the cancellation of the class excess. The conclusion $`p>1.133`$ is unchanged because $`\tau\le0.054u+0.00027`$ still holds.

## 4. Local extension and scope

In Transfers §7 replace the upper bounds $`0.000345`$ on $`m_0`$ and $`0.0797`$ on $`E_U`$ throughout by $`0.00038`$ and $`0.0798`$. Use $`0.0019`$ for $`5m_0`$ in the lower bound $`F(L)`$. Use $`0.421-2\ell\ge0.419`$ with a weak inequality. The product comparisons remain strict. The other parameters including $`h<0.085`$, $`m<0.0061`$, $`L<0.0042`$ are unchanged. Use $`\ell\le1/1000`$ through the even case and $`\ell\le1/1170`$ thereafter. The verifier checks the same endpoint and polynomial inequalities under these substitutions. The even Hall contradiction and both odd parity cases follow as in Transfers.

The accompanying Python verifier uses rational arithmetic for the new scalar checks. On 25 December 2026 the largest Bernstein coefficients were below $`-0.0001635`$ for even degrees and $`-0.0000544`$ for odd degrees. Floating-point values are used only for display. The verifier does not check the combinatorial arguments, the fixed-grid calculation in CW or the source papers' certificates. This supplement leaves degrees 5 through 999 and odd degrees 1001 through 1169 unresolved.

OpenAI Codex derived these modifications and prepared this draft for Cinna Davis. If citing it, please credit the source papers separately and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
