# Retaining the internal squares for odd degrees

**Research supplement, 25 December 2026.** OpenAI Codex and Cinna Davis. This is a candidate proof without a priority claim or formal verification.

* https://www.erdosproblems.com/149
* https://github.com/1337isnot1337/solved-conjectures/issues/339

**Candidate theorem.** Every finite simple graph of maximum degree at most an odd integer $`d\ge1101`$ admits a strong edge coloring with at most $`d^2+\lfloor d/2\rfloor^2`$ colors.

We modify the unrestricted proof in the notes Transfers and Incidence using the quantitative estimate in Cover. We retain their notation.

* https://github.com/1337isnot1337/solved-conjectures/blob/3508394fb329a1843f95e5dcb8373efec55bc49e/research/erdos-nesetril/TRANSFERS.md
* https://github.com/1337isnot1337/solved-conjectures/blob/9714657f3a70b2437da65c381880e0a1f283acdb/research/erdos-nesetril/INCIDENCE.md
* https://github.com/1337isnot1337/solved-conjectures/blob/d7af6a675176e14c7f7482631deeb3b9dc01e19f/research/erdos-nesetril/COVER.md

We rely on Jiawei Cheng and Runze Wang (CW), *The Erdős-Nešetřil conjecture for graphs of large maximum degree*, https://arxiv.org/html/2612.29989v1, including the fixed-grid comparison and Lemma 3.1, and on Youwen Xu, *Sharp bounds, stability, and arithmetic fluctuations for induced pentagons*, https://arxiv.org/html/2610.40691v1, Theorem 1.1.

## 1. The revised exchange assertion

Take $`n=1100`$, $`a=3.4`$ and $`\alpha=0.0142`$. Keep the alternatives in Transfers §1, changing the functions in (A) as follows for $`u=1.25-p`$.

| Red mass | $`\psi(q)`$ | $`\lambda(u)`$ |
|---|---|---|
| $`p<1.14`$ | $`1.998(q-1.03)_+^2`$ | $`4.203+9.175u`$ |
| $`1.14\le p<1.2495`$ | $`3.4(q-0.98)_+^2`$ | $`4.203+8.10u`$ |

The choice depends on the original mass, before sampling. At $`p\ge1.2495`$ use the large-mass argument of Incidence with its original $`Q`$ bound.

For the walk and its growth comparison use Transfers §3, leaving $`A,K,\beta`$ unchanged. In the bound for $`w_e`$ take $`\beta'=\beta+0.003`$. The endpoint checks give $`w_e\le q_e+\beta' q_e^2/d`$ and $`w_e\le1.014 q_e`$. The latter ratio improves to $`1.0125`$ when $`K>0`$ because then $`a+v+1/d<\beta<6.53`$. Thus in the term multiplied by $`K`$ we may retain $`1.35u+0.12L_8`$ as the upper bound for $`D^{-1}\sum_S w_e\rho_e`$.

The chord argument applies to both rows since $`\beta'>3.4`$. With $`r=0.799`$ and $`b_0=\psi(2)/(2-r)`$, the lower bound on $`rb_0`$ is $`1.25`$ in the first row and $`2.35`$ in the second. Writing $`c_0`$ for the respective bound, we obtain
```math
D^{-1}\sum_S(\beta' q_e^2-\psi(q_e))
 \le0.794\beta'+(1.598\beta'-c_0)u+1.5L_8 .
```
Indeed use $`Q\le1-4.203/n+0.07L_8`$ and test the endpoints $`v=0,3.8`$. Both rows give
```math
\lambda(u)-0.794\beta'-(1.598\beta'-c_0)u
 \ge 4.2-0.794\beta+(10.42-1.598\beta)u.
```
As in Transfers, apply this for $`u\le0.782`$. For larger $`u`$ the direct bound $`2.028(0.468+1.532/71.5)<1-6/1100`$ suffices. The small-set and signed estimates of Transfers §§3–4 use $`w_e\le2.028`$ and $`w(\mathcal B)\le4.056D`$. The conditioning proof in §5 is unchanged because $`w_e/q_e\le1.012`$ for $`v\le2.9`$. This proves the revised exchange assertion.

## 2. Internal squares and sampling

Suppose $`p<1.2495`$ and (A) holds. Use Incidence §3 with its auxiliary trimming, $`\tau=\min(0.027b,0.021)`$, and the same expression for $`H`$ with the revised $`\lambda`$. For each outcome of the sampling let
```math
 Q^\dagger=Q'+\frac{1}{dD}\sum_{e\in S}\psi(q_e).
```
Only the original red edges carry the additional term. The expectation argument in Transfers §6 gives
```math
 1-\mathbb E Q^\dagger\le H-0.06L_8 .
```
The preliminary bounds $`p>0.46`$ and $`z>0.49`$ in the first row of the parameter table follow from the original estimates. They are immediate in the second row.

We may use $`Q^\dagger`$ in CW (3.1). In the first case this follows from the star estimate there. In the second case $`z\ge p\ge1.14`$, so use the fourth and fifth flag rows for this estimate. For any original red edge $`e=uv`$, the host edges internal to $`N_G(u)\cup N_G(v)`$ have mass at least $`0.005`$ by the last example in Cover, applied to the original set $`S`$. This host-edge count does not change under sampling. The weights $`w_j`$ in the identity preceding CW (3.1) are at most $`1.16`$. Since $`L=0.55+0.56z`$, we have $`1.16<0.98L`$, and hence
```math
 \sum_j m_j(w_j-Lq_e)^2
 \ge0.005L^2(q_e-0.98)_+^2
 \ge L^2\psi(q_e)/d.
```
This retains the squares on the whole internal edge set. At the shared endpoint $`z=1.14`$ the third flag row also has $`L=0.599+0.545z>1.16/0.98`$, so the same inequality applies there.

To use the blue conflict estimate (1) of Incidence, take $`C=2`$ in the first case and $`C=3`$ in the second. Convexity gives $`\psi(q)\le b_0(q-r)\le C(q-r)`$. Therefore
```math
 Q^\dagger\le (1+C/n)Q'-rCz/n,\qquad
 \mathbb E Q'\ge Q_0:=\frac{1-H+rCz/n}{1+C/n}.
```
In the first inequality we can include all sampled edges in the chord estimate since $`q_e\ge r`$. This improves the coarse subtraction of $`2z/n`$ used in Incidence.

In the final upper bound of Transfers §6 for $`z\xi\mathbb E(2.421P'-R')`$, make the following two changes.

* Target $`2.416`$ in place of $`2.421`$, replacing $`0.006\cdot0.133\xi`$ by $`0.001\cdot0.133\xi`$.
* Subtract
```math
 \frac{\mu}{4}\left(z(1.25-z)+(Q_0-0.8z)/1.6-0.35z/n\right)
```
by the blue conflict estimate.

The revised expression has a positive coefficient on $`H`$. The same piecewise convexity in $`b`$ and cubic bounds in $`z`$ apply. For $`p<1.14`$ it suffices to check $`z\le1.161`$ since $`\tau\le0.021`$. For $`p\ge1.14`$ check $`z\ge1.14`$. The verifier checks all nondegenerate row intervals. In the second case $`p\ge1.14`$ already, so only rows four and five are needed to force the positive cycle surplus. In the first case the first three rows exclude $`z\le1.14`$ as before. We obtain $`p>1.133`$ and $`\mathbb E(R'-2.416P')>0`$.

## 3. Local extension at the new mass threshold

We give the changes to Transfers §7 and the corresponding CW estimates. The recovered parts satisfy $`|U|>2.416`$, $`\delta<0.168`$ and $`v_i\ge0.416+\delta_{i-2}+\delta_{i+2}`$. Use $`\ell\le1/1100`$. The blue incidence bound is now $`0.318+2.5\ell`$, so
```math
 m_0<0.00036,\qquad E_U<0.0848,\qquad
 h<0.090,\qquad m<0.00655 .
```
These follow successively from the estimates in Transfers, substituting $`0.416`$ for the lower bound on the part masses. The bounds $`0.0929,0.1368`$ for individual missing masses and the saturated-set bound $`0.046`$ still hold. Keep the two cut coefficients $`0.568,0.784`$ and the original quota of CW Lemma 5.2.

For the two large opposite parts use the split in CW according to $`\delta_l\le0.16`$ or $`\delta_l>0.16`$. In the latter case
```math
 E_U\le\delta/2-\delta^2/2+2\delta(\delta-0.16)+2m_0<0.074 .
```
Accordingly, check
```math
 X(0.416-X)>4m_0+0.092h+\ell^2+(c+0.81X)(E_*-0.784h)
```
with $`(c,E_*)=(0.1406,0.0848)`$ and $`(0.148,0.074)`$. The verifier checks both endpoints in $`X`$ and $`h`$. In the other product bound replace both occurrences of $`0.419`$ by $`0.414`$. For the fourth color cost in Transfers use $`1+0.16+2\ell+0.0848`$ or $`1+0.168+2\ell+0.074`$ according to the analogous split on $`\delta_i`$. The other color costs and $`L<0.143`$ follow with the new constants.

For the Hall estimate use
```math
 F(L,h)=1.416-(0.0018+0.092h+L+\ell/2)/0.416 .
```
As in CW §5.5, $`S_0\ge LF(L,h)`$. We have $`F(0.143,0.090)>1`$ and $`LF(L,0.090)>0.0848`$ for $`0.074\le L\le0.143`$, so $`L<0.074`$ and $`h\le(0.0848-L)/0.784`$. For $`0.0042\le L\le0.074`$,
```math
0.821 L F(L,(0.0848-L)/0.784)>L+\ell/2 .
```
Both interval tests use concavity and endpoints. Since $`T\ge0.821S_0`$, CW (5.6) excludes this interval. Substitution yields $`L<0.0042`$, $`L\le0.725S_0`$ and the other bounds in CW (5.8). The rest of CW §§5–6 works with $`h<0.090`$ and $`\ell\le1/1100`$ by the same scalar tests as in Transfers, included in the verifier. This gives the contradiction in both odd deficit cases.

## Scope of verification

The Python verifier uses exact rational arithmetic. On 25 December 2026 the maximum Bernstein coefficients were below $`-0.00000990`$ for the first range of original masses and $`-0.00000281`$ for the second. Floating-point conversion is used only to print the bounds. The verifier does not check the combinatorial arguments, the original walk grid or the source papers' certificates. In combination with Incidence, this argument still leaves degrees 5 through 999 and odd degrees from 1001 through 1099 unresolved in general.

OpenAI Codex derived these modifications and prepared this supplement for Cinna Davis. If citing it, please credit the source papers and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
