# A finite mean square obstruction for sums of any order

OpenAI Codex and Cinna Davis, 25 December 2026. Research draft for the higher-order version of [Erdős 28](https://www.erdosproblems.com/28) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

Write $`r_{A,h}(n)`$ for the number of ordered representations by $`h`$ members of $`A\subseteq\mathbb Z_{\ge0}`$ with repetitions allowed. The set may change with the prefix length $`N`$. Write $`r=r_{A,h}`$.

**Power targets.** For every integer $`h\ge2`$, $`0\le\alpha<h-1`$ and fixed $`c>0`$,
```math
 \liminf_{N\to\infty}\ \inf_A
 \ \frac1{cN^{1+\alpha}}\sum_{n=1}^N (r(n)-cn^\alpha)^2>0.
 \tag{1}
```
In particular an error $`o(n^{\alpha/2})`$ at every large integer is impossible. The upper endpoint has a different behavior. For instance the full set at $`h=2`$ has $`r(n)=n+1`$, with bounded error from $`n`$.

**Slow growth.** For every eventually nondecreasing positive slowly varying $`g`$ tending to infinity,
```math
 \liminf_{N\to\infty}\ \inf_A
 \ \frac1{N g(N)}\sum_{n=1}^N(r(n)-g(n))^2
 \ \ge\ \frac{1}{5^h(2h^2)^2}.
 \tag{2}
```
Here slow variation means $`g(tx)/g(x)\to1`$ for each fixed $`t>0`$. For $`h=2`$ the [spectral estimate](https://github.com/1337isnot1337/solved-conjectures/blob/2792118ce3de1533995a28bfa2607f3a4c53004e/research/erdos-turan-additive-basis/SPECTRAL.md) gives a much larger constant. The argument here works in all orders with no computation. The main step uses the radial means of a polynomial to control the effect of unknown coefficients beyond the prefix.

## 1. A prefix inequality

Use normalized angular integration on $`|z|=1`$ and put $`p=2/h`$, $`J(P)=\int|P(z)|^p`$. Then $`J(P+Q)\le J(P)+J(Q)`$. For a polynomial $`R`$ divisible by $`z^m`$ and $`0<\rho<1`$,
```math
 J(R(\rho\,\cdot))\le \rho^{pm}J(R).
 \tag{3}
```
Indeed apply the increasing circular mean property of subharmonic functions to $`|R(z)/z^m|^p`$. Alternatively, for a polynomial $`B`$, the Laplacian of $`(|B|^2+\epsilon)^{p/2}`$ equals $`2p|B'|^2(|B|^2+\epsilon)^{p/2-2}(\epsilon+(p/2)|B|^2)`$. It is nonnegative. Integrate over the disk, use the divergence theorem and let $`\epsilon`$ decrease to zero.

Let $`P`$ be any polynomial whose coefficients through $`M`$ are $`r(0),\ldots,r(M)`$. Set $`F(z)=\sum_{a\in A,\ a\le M}z^a`$ and $`A(u)=|A\cap[0,u]|`$. The difference $`F^h-P`$ is divisible by $`z^{M+1}`$. Parseval, (3) and subadditivity give
```math
 \sum_{a\le M,\ a\in A}\rho^{2a}
 =J(F(\rho\,\cdot)^h)
 \le J(P)+\rho^{p(M+1)}\big(A(M)+J(P)\big).
 \tag{4}
```
In particular, with $`M=\lfloor N/h\rfloor`$, $`d=1/(2h^2)`$ and $`\rho^{p(M+1)}=u^2`$ for $`0<u<1`$, we have
```math
 (1+u^2)J(P)\ge u A(dN)-u^2 A(M).
 \tag{5}
```
Indeed $`2dN\le p(M+1)/2`$. The freedom to extend $`P`$ beyond $`M`$ permits smooth cutoffs even though nothing is assumed about the counts beyond $`N`$.

## 2. A general criterion

Take real targets $`g_N(0),\ldots,g_N(N)`$ with sum $`S=S_N>0`$. Suppose for a fixed $`a\in(0,1]`$,
```math
 S/N\to\infty,\qquad \sum_{0\le n\le dN}g_N(n)\ge(a-o(1))S.
```
Suppose also that a polynomial $`Q_N`$ has these coefficients through $`N`$ and $`J(Q_N)=o(S^{1/h})`$. We claim
```math
 \liminf_{N\to\infty}\ \inf_A
 \ \frac1S\sum_{n=0}^N(r(n)-g_N(n))^2\ge a^2/5^h.
 \tag{6}
```
Work along any sequence where the quotient is bounded. Cauchy–Schwarz gives $`\sum_{n\le N}|r(n)-g_N(n)|=O(\sqrt{NS})=o(S)`$. Therefore
```math
 A(dN)^h\ge\sum_{n\le dN}r(n)\ge(a-o(1))S,\qquad
 A(M)^h\le\sum_{n\le N}r(n)=(1+o(1))S.
```
The second inequality holds because every tuple of summands through $`M`$ has sum through $`N`$.

Use $`P=Q_N+\sum_{n=0}^N(r(n)-g_N(n))z^n`$ and $`u=a^{1/h}/2`$ in (5). Then
```math
 (a^{2/h}/5-o(1))S^{1/h}
 \le J(P)
 \le o(S^{1/h})+\left(\sum_{n=0}^N(r(n)-g_N(n))^2\right)^{1/h}
```
by $`1+u^2\le5/4`$, subadditivity and Parseval. This proves (6).

We can also allow $`S\ge c_0N`$ for a fixed $`c_0>0`$ if we only ask for a positive lower bound. In a contradiction sequence with quotient tending to zero, the same absolute discrepancy is $`o(S)`$ and every later step still applies.
## 3. Verifying the hypotheses

For (2), set $`g_N(0)=0`$ and $`g_N(n)=g(n)`$ for $`n\ge1`$. Eventual monotonicity gives $`S\sim Ng(N)`$ by comparing on $`[\epsilon N,N]`$ and then sending $`\epsilon`$ to zero. The same argument up through $`dN`$ gives $`a=d`$. Since $`g(2x)/g(x)\to1`$, iteration gives $`g(N)=N^{o(1)}`$. For $`Q_N`$ use the polynomial ending at $`N`$. Summation by parts gives
```math
 |Q_N(e^{i\theta})|\ll_g g(N)\min(N,|\theta|^{-1})\qquad (|\theta|\le\pi)
```
since the maximum coefficient and total variation are $`O_g(g(N))`$. Thus $`J(Q_N)\ll_{g,h}g(N)^p\log(2N)=o(S^{1/h})`$. Apply (6). The added term at zero is bounded.

For (1), take $`g_N(0)=0`$ and $`g_N(n)=cn^\alpha`$ for $`n\ge1`$. We have $`S\sim cN^{\alpha+1}/(\alpha+1)`$, $`a=d^{\alpha+1}`$. For positive $`\alpha`$ the resulting explicit lower bound in (1) is
```math
 \frac{d^{2(\alpha+1)}}{(\alpha+1)5^h}.
```
For $`\alpha=0`$ use the final observation of Section 2.

To verify the polynomial hypothesis for every $`\alpha<h-1`$, let $`\xi`$ be smooth on the nonnegative axis, equal to one through 1 and zero from 2 onward. Set $`\psi(x)=\xi(x)-\xi(2x)`$. For the least integer $`J_0`$ with $`2^{J_0}\ge N`$, take
```math
 Q_N(z)=\sum_{j=0}^{J_0}Q_j^*(z),\qquad
 Q_j^*(z)=c\sum_{n\ge1} n^\alpha\psi(n/2^j)z^n .
```
The coefficients through $`N`$ are correct by telescoping. With $`R=2^j`$ and any positive integer $`k`$ we have
```math
 |Q_j^*(e^{i\theta})|\ll R^{\alpha+1}(1+R|\theta|)^{-k}
 \qquad (|\theta|\le\pi).
```
Indeed the trivial bound suffices for $`R|\theta|\le1`$. Multiplication by $`(1-z)^k`$ replaces each coefficient by a difference of order $`k`$, bounded by $`O(R^{\alpha-k})`$ using the derivative of the smooth scaled function supported in $`[R/2,2R]`$. Only $`O_k(R)`$ coefficients occur.

Take $`kp>1`$. Integration and subadditivity give
```math
 J(Q_N)\ll\sum_{j=0}^{J_0} 2^{j(p(\alpha+1)-1)}
 \ll \log(2N)+N^{p(\alpha+1)-1}=o(S^{1/h}).
```
The last comparison uses exactly $`\alpha+1<h`$. This finishes the proof. It estimates deviations around a specified trend and does not rule out a basis with bounded but irregular counts.

Please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/RADIAL.md
