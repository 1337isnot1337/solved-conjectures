# The parity correction for fractional strong coloring from degree 321

Research supplement by OpenAI Codex and Cinna Davis, 25 December 2026. Related to [Erdős 149](https://www.erdosproblems.com/149) and [issue 339](https://github.com/1337isnot1337/solved-conjectures/issues/339). This is a candidate proof without formal verification or a priority claim.

**Theorem.** For odd $`d\ge321`$ every finite simple graph of maximum degree at most $`d`$ has fractional strong chromatic index at most $`K=d^2+\lfloor d/2\rfloor^2`$. The integral conclusion holds under either component restriction in [the earlier odd-degree proof](https://github.com/1337isnot1337/solved-conjectures/blob/09043a07df2cc7e8ac126306776be0a875f6f6bc/research/erdos-nesetril/RESIDUAL.md), called Residual. Each component may have at most $`2K+2`$ edges, or admit deletion of one induced matching after which no three surviving edges form an induced matching in the original graph. This does not prove the unrestricted integral statement in these degrees.

We give the changes to Residual using its notation and inputs. We rely on [Cheng and Wang, Lemma 3.1 and Sections 3–6](https://arxiv.org/html/2612.29989v1), called CW, and [Xu, Theorem 1.1](https://arxiv.org/html/2610.40691v1). The attached scalar check does not reproduce their computer-assisted proofs.

## 1. The initial parts

Use the weighted clique of Residual and its strong-clique blow-up argument. Write $`\ell=1/d\le1/321`$. The lower bound $`q_e\ge0.799`$ still holds since $`1/(1.25+\ell/2)>0.799`$. The chord bound is now
```math
 1-Q\le (2.799-1.598p)/321,\qquad p>0.49 .
```
Keep the five upper bounds $`b`$ on $`L^2/(2p)`$. In the last row retain the correction $`0.006(1.25-p)`$ in CW (3.2), discarded in Residual. Write $`g=0.006`$ there and zero elsewhere. Then
```math
 \xi(R-2.415P)\ge
 -\epsilon+g(1.25-p)-b(2.799-1.598p)/321
 >0.035\cdot0.133\xi .
```
The comparisons are affine and hold at both endpoints in each row. Thus $`R>2.450P`$ and some pentagon has $`|U|>2.450`$.
Use $`v_i\ge0.45+\delta_{i-2}+\delta_{i+2}`$, $`\delta<0.10`$, $`E_U<0.05`$. Retain the threshold $`0.046`$ for adding vertices. The same incidence counts give
```math
 h<0.053,\quad m<0.00315,\quad E\le0.05-0.708h,\quad
 m_u<0.099,\quad j_u\le\delta_i+0.046\le0.146.
```
Indeed $`h\le\delta/(2-0.046/0.45)`$, $`m\le0.046h+h^2/4`$, and each added vertex has at least $`0.854`$ neighbors in vertex mass in adjacent original parts. Keep the cap $`0.29`$ for pairing across missing pairs. At most $`2m/(0.29-\ell)<0.022`$ of a target part is saturated, while $`0.45-0.046-0.022>0.29`$.

## 2. The cut quota

Keep $`g(W)=0.9W-0.7W^2`$ for this step. The quota at a vertex costs at most $`g(W)+\ell<0.293`$. Previously used edges in the original parts have mass at most
```math
 0.092h+(0.9-0.7W)(0.05-0.708h)+\ell^2
 \le U(W):=0.05(0.9-0.7W)+\ell^2 .
```
If two opposite counts are at least $`0.4`$, use the first case of Residual with $`0.046<X\le0.2+h`$. Then $`X(0.45-X)>U(0.8)`$ by the endpoint tests. The available cut degree for the selected mate is at least $`0.4-0.1=0.3`$.

Otherwise use the same ordering within a vertex and write $`x\ge y`$ for the opposite counts when processing a cut edge to part $`i`$. Then $`x\le0.4`$. The candidate mass is at least
```math
 (0.404-x)(0.45-y).
```
When the endpoint is in the original part the first factor improves to $`0.45-x`$. We compare with $`U(W)`$ as follows.

* If $`x+y\le0.293`$, the product is at least $`(0.404-0.293)0.45>U(0)`$.
* If $`x+y>0.293`$ but $`x\le0.293`$, use $`W\ge x+2y`$ as in Residual. Both partial derivatives of the margin are negative. It suffices to test $`x=y=0.293`$.
* If $`x>0.293`$, we have $`s_i\ge x`$, hence $`W\ge 2x+y`$. The margin decreases with $`y`$ for $`x\le0.347`$, and for all $`x\le0.4`$ with the improved first factor. For $`x\le0.315`$ take $`y=x`$. The margin decreases to the positive value at $`0.315`$.
* For $`0.315\le x\le0.347`$ and $`W\le0.90`$, bound $`y`$ by $`0.90-2x`$. The product $`(0.404-x)(0.45-0.90+2x)`$ exceeds $`U(0.90)`$ by concavity and both endpoint tests. This substitution uses the decreasing margin with $`U(2x+y)`$.
* In the remaining cases only the original part needs to be used. Indeed for $`x\ge0.347`$ we have $`x-h>0.293`$, and for $`x\ge0.315`$ and $`W\ge0.90`$ we have $`x-h>g(0.90)+\ell\ge g(W)+\ell`$. Since edges to original vertices are processed first within each part, they can meet the entire quota. With the improved product take $`y=\min(x,1-2x)`$. Up to $`1/3`$ the margin decreases, then the product is concave with $`2x+y=1`$. The tests at $`1/3,0.4`$ suffice.

In particular the same maximal pairing procedure gives $`T\ge0.7S_0+0.2B`$. For cut edges at $`W<0.05`$ retain the restriction to mates inside the original parts.

## 3. Restoring the cover bound

The two greedy shade costs are at most $`\max(1-0.05+0.10+3\cdot0.046,1+0.146)+0.05`$ and $`4\cdot0.146+2m+0.05`$, both below $`f`$. The estimate $`\mathcal Q\ge-Em/a^2\ge-0.5m`$ still holds. Use the Hall inequalities of Residual, in particular
```math
 T+r+I+0.5m\lt L+\ell/2 .
```
Each standard list has mass exceeding $`0.899`$. It follows that $`L\le S_0/0.899<0.056`$. Thus $`P_U<0.092h+L+\ell/2<0.063`$ and each blocked shade has cover mass at least $`1.45-0.063/0.45>1/0.77`$. Since $`T\ge0.9S_0`$, we have $`0.13S_0<\ell/2`$. Repeating now gives
```math
 P_U<0.092h+(0.77/0.13+1)\ell/2<0.016,\qquad L\le0.71S_0 .
```
This implies $`I+0.5m+0.19B<\ell/2`$ since $`S_0\le B`$. Consequently $`E<2.64\ell`$, $`m<\ell`$, and the bound on the sum of the absolute deficits gives $`a\ge0.5-4.64\ell/(2\cdot0.45)>0.483`$.
Switch to the enlarged parts. We have $`P_A\le5m+T+r<7.38\ell`$. Each negative deficit has magnitude at most $`m/a`$, since it forces that many missing neighbors in vertex mass at every vertex of its part. Also $`k\le E/a`$. Thus a blocked shade covers mass at least
```math
 1.5-(1.32+1+7.38)\ell/0.483>1/0.7 ,
```
using the cover inequality with $`|A|=2.5-k/2`$. We have recovered $`L\le0.7S_0`$, hence $`J+L\le I+0.8B`$ and $`E<2.5\ell`$. In particular $`\mathcal Q\ge-0.035m`$. Substitution yields exactly the inequality used in Residual,
```math
 f<1.25-0.10k-1.35m-0.60I-r .
```
The negative deficit exclusion works with $`0.483`$ instead of $`0.488`$. Hence $`k=\ell`$ or $`3\ell`$, $`m<0.297\ell`$, and no individual deficit is negative.

## 4. The deficit cases

For $`k=\ell`$, in the two opposite enlarged parts charge the total exceptional degree of the cut endpoint just once. The product of the residual masses is at least
```math
 (0.498-0.297-0.146)(0.498-0.297)>1.69\ell
```
by placing all of the loss on one side. For a cut degree below $`0.05`$ use $`(0.45-0.146-0.05)^2`$ in the original parts. For an edge within one part use $`(0.483-2\cdot0.146)^2`$. All these products exceed $`1.69\ell`$. The rest of the one-unit proof is unchanged.

For $`k=3\ell`$, we have $`m<0.149\ell`$, $`E<1.8\ell`$ and $`0.495<a_i<0.505`$. The estimate $`P_A<2.505\ell`$ still gives $`L\le0.676S_0`$ since $`1.5-1.5\ell-2.505\ell/0.495>1/0.676`$. In this case $`j_u\le3\ell+0.099<0.109`$.
For $`W<0.35`$ every cut edge has a mate, since the product in enlarged parts is at least $`(0.495-0.109-0.35)0.495>2.098\ell`$. Below $`0.05`$ use the original-part estimate. For $`W\ge0.35`$ we show the unpaired cut degree in vertex mass is at most
```math
 0.676W^2-0.015 . \tag{1}
```
Write $`s_i`$ for a largest count. The unavailable mass in the two opposite enlarged parts is at most $`2m+T<2.098\ell`$.

* If $`s_i<0.404`$, each cut edge whose endpoint has $`m_u\le0.0155`$ has a mate. Indeed the product is at least $`(0.495-0.404-0.0155)(0.495-0.404)>2.098\ell`$, using the extra part masses $`k_j`$ at the two parts opposite $`A_j`$ for an endpoint in $`A_j`$. The remaining mass is at most $`2m/0.0155<0.060`$, which gives (1).
* If $`s_i\ge0.404`$ and both opposite counts are at most $`0.404`$, their sum is at most $`0.596`$. Use only cut edges to $`A_i`$ with $`m_u\le0.04`$. The product is at least $`(0.495-0.404-0.04)(0.495-0.192)>2.098\ell`$ by putting the maximum allowed loss on one side. This gives paired mass at least $`0.404-m/0.04>0.39`$, enough by completing the square.
* Otherwise two opposite counts are at least $`0.404`$. Use the two groups of candidates in Residual with $`X=1-k_{i+1}-s_i-s_{i+2}`$, reflecting if necessary. We have $`0.046<X\le0.192`$ and the mean exceptional incidence at the two endpoints of an available candidate is at most
```math
 3\ell+\frac{(0.505+2X)m}{X(0.495-X)-4m-T}.
```
For $`X\le0.08`$ this is below $`0.035`$. Each opposite count exceeds $`0.415`$ because $`X`$ is the sum of the two missing neighbor masses and both part masses exceed $`0.495`$. Also $`W>0.91`$. For $`X\ge0.08`$ the mean is below $`0.022`$ and $`W\ge0.808`$. Both tests follow by concavity after multiplying by the positive denominator. By maximality the paired mass is at least the smaller opposite count minus the displayed mean, hence at least $`0.380`$ or $`0.382`$, respectively. This implies (1) since $`W-0.676W^2`$ is decreasing there.

Thus the final estimate of Residual holds with $`0.015N`$ in place of $`0.02N`$,
```math
 f<1.25-0.162k-1.64m-0.352 I-0.015N-r.
```
Here $`N`$ is the mass of exterior vertices with $`W\ge0.35`$. Since $`0.015>0.5-3\cdot0.162=0.014`$, we still have $`N=0`$. The integer conclusion of Residual applies verbatim with lower part bound $`0.495`$, since $`0.495-2\cdot0.009>0.47`$. This completes the proof.

The rational scalar checks passed on 25 December 2026, with smallest flag margin $`242657/6420000000`$. They check the numerical comparisons in this supplement. Please credit the source papers, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/FRACTIONAL.md
