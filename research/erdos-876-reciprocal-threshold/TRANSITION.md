# When a shifted first term improves the reciprocal sum

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

We evaluate the [uniform approximation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/UNIFORM.md). Write $`R_d(N)`$ for the supremum of the reciprocal sum of an admissible set $`Y`$ of integers at least $`N\ge d`$. Here no member is a sum of distinct smaller members plus an integer in $`[0,d-1]`$. Put
```math
 \ell=\log d,\qquad K=d/\ell,\qquad W(Y)=\sum_{y\in Y}d/y.
```
We let $`d\to\infty`$. All logarithms are natural.

## 1. The minimum near a multiple of the block length

Suppose $`N/d\to a`$ is finite, $`m=\lceil a\rceil`$ and
```math
 z=\max(0,(N-md)/K).
```
Thus $`z=0`$ eventually unless $`a`$ is an integer. Write $`H_j=\sum_{i=1}^j 1/i`$ and $`H_0=0`$. Define
```math
 \Phi_m(z)=
 \begin{cases}
 -2, &0\le z\le m,
 \\ 2\log(z/m)-2z/m, &m\lt z\le m(m+1),
 \\ 2\log(m+1)-2-2z/(m+1), &z\gt m(m+1).
 \end{cases}
```

**Theorem.** We have
```math
 dR_d(N)=2\log K+\gamma-\log2-H_{m-1}
       +\max\{-2-1/m,\Phi_m(z)\}+o(1).
 \tag{1}
```
Here $`\gamma`$ is Euler's constant. Moreover, if $`m=1`$ and $`z`$ tends to a point of
```math
 (2,1+2\log2),
 \tag{2}
```
then all ordinary arithmetic progressions, whatever their first term or step, lose at least a positive constant in $`W`$ compared with (1).

*Proof.* It suffices to prove (1) along subsequences where $`z`$ tends to a limit $`z_0\in[0,\infty]`$, with $`\Phi_m(\infty)=-\infty`$. One lower bound comes from starting at index $`m+1`$ in (1) of the uniform approximation with $`k=\lfloor K\rfloor`$. It gives the term $`-2-1/m`$ by (5) there. For $`z_0`$ finite and any $`p\gt0`$ put
```math
 c(p)=p-\max(0,z_0-mp).
```
If $`c(p)\gt0`$, use starting index $`m`$ and $`k=1+\lceil pK\rceil`$. The first-term shift $`e`$ satisfies $`e/K\to\max(0,z_0-mp)`$, so $`h/K\to c(p)`$ in that construction. This gives $`2\log c(p)-2p`$ in place of $`-2-1/m`$. Its maximum is $`\Phi_m(z_0)`$. Indeed for $`p\ge z_0/m`$ we maximize $`2\log p-2p`$, and below that point $`c(p)=(m+1)p-z_0`$, with critical point $`p=1+z_0/(m+1)`$. The maximizing $`p`$ in the three ranges defining $`\Phi_m`$ is respectively $`1`$, $`z_0/m`$ and $`1+z_0/(m+1)`$.

For the upper bound take finite admissible sets within $`o(1)`$ of the scaled supremum. By Sections 2 and 4 of the uniform approximation, pass to a subsequence with $`y_1/d`$ tending to an integer $`M\ge m`$. Here $`y_1`$ is the first member of $`Y`$. Write
```math
 z_M=\max(0,(N-Md)/K),\qquad
 c_M=\max(0,p-\max(0,z_M-Mp)).
```
Equations (7) and (10) there give, with parameters $`0\le p\le P\le D`$,
```math
 \begin{aligned}
 W(Y)
 &\le 2\log K+\gamma-\log2-H_{M-1}
   +2\log(c_M+\varepsilon)-p-P
 \\ &\qquad{}+5D\alpha+8/C+o(1).
 \end{aligned}
 \tag{3}
```
Here $`D`$ is fixed. We may let $`\alpha,\varepsilon\to0`$ and $`C\to\infty`$ sufficiently slowly. Explicitly, first use any fixed allowed parameters. For successive choices approaching the indicated limits, choose increasing thresholds in $`d`$ beyond which the errors are at most the reciprocal of the choice number, and use each choice until the next threshold. For near extremizers $`c_M`$ stays bounded away from zero by (3) and the first lower bound. Pass further so $`p`$ tends to a positive limit $`p_*`$. If $`M\ge m+1`$, then $`c_M\le p`$ and $`2\log p_*-2p_*\le-2`$, giving the first bound in the maximum of (1). If $`M=m`$, boundedness of $`p`$ and positivity of $`c_M`$ require $`z_0\lt\infty`$. Now $`c_M\to c(p_*)`$, which gives the second bound. This proves (1).

To prove the claim about ordinary progressions, suppose one could find such progressions within $`o(1)`$ of the scaled optimum along a subsequence as in (2). Truncation suffices. We must have $`M=1`$ since $`2\log 2-2-z_0\gt-3`$. Let $`Q`$ be the step and $`n`$ the number of terms. From $`W(Y)\le H_n`$ we have $`n\gg K^2`$. The terms after the first $`\lceil K\rceil`$ have weight at most $`\log K+O(1)`$ by the [bounded-error theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md) at minimum $`\lceil K\rceil d`$. The first $`\lceil K\rceil`$ have weight at most $`1+(d/Q)(\log K+O(1))`$. Thus $`Q=d+O(K)`$ since $`Q\ge d`$.

Put $`r=y_1-Q=o(d)`$. If $`r\le0`$, then $`y_3=y_2+y_1-r`$ is forbidden. For $`r\gt0`$ put $`s=1+\lfloor(Q-d)/r\rfloor`$. The sum of the first $`s+1`$ terms falls short of the term of index $`\binom{s+2}2+1`$ by $`Q-sr\in[0,d-1]`$ if that term exists, since $`r\lt d`$. Therefore $`n\le\binom{s+2}2`$, so $`s\gg K`$ and $`r=O(1)`$.

Every early gap equals $`Q`$, and $`dY(x)\le dx/Q`$ since $`y_i=iQ+r`$. Thus the two parameters in (3) satisfy $`P\ge(Q-d)/K`$ and $`p=(Q-d)/K`$. From $`y_1\ge N`$ we have $`p_*\ge z_0`$. This gives at most $`2\log z_0-2z_0`$ in (3) after the common terms. But for $`z_0\gt2`$ this is strictly less than $`2\log 2-2-z_0`$, since the difference in favor of the latter has derivative $`1-2/z_0\gt0`$ and is zero at 2. This is a contradiction.

## 2. An unbounded ratio of the minimum to the block length

If $`M=N/d\to\infty`$, write
```math
 A=1+\frac{\log(1+K/M)}{\ell},\qquad
 b=\frac{M}{K},\qquad
 p_*=\frac1A-b+\sqrt{b^2+\frac1{A^2}}.
```
Then
```math
 dR_d(N)=\log K+\log p_*+
          \log\left(1+\frac{p_*}{2b}\right)-A p_*+o(1).
 \tag{4}
```
For example, $`N\log d/d^2\to\infty`$ gives $`\log K-1+o(1)`$.

*Proof.* As in (3), use the upper bound (10) of the uniform approximation, this time with $`c=p`$ and the second estimate following (4) there. For near extremizers $`p`$ is bounded above and away from zero by Section 5 there. Taking the auxiliary errors to zero gives
```math
 W(Y)\le\log K+\log p+\log(1+p/(2b))-A p+o(1).
```
The function of $`p\gt0`$ on the right is strictly concave with derivative $`1/p+1/(p+2b)-A`$. Its maximum is at $`p_*`$, between $`1/A`$ and $`2/A`$. For the matching progression take $`k=1+\lceil p_* K\rceil`$ and $`m=\lceil(N-1)/(d-1+k)\rceil`$. Then $`e=0`$ and $`m/M\to1`$, so (5) there gives (4).
