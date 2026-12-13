# A finite proof of the local cyclic comparison

This appendix gives a second route to the two uses of [Ackelsberg and Richter, Theorems 8.7 and 9.1](https://arxiv.org/abs/2604.12864v1) in the [stability proof](PROOF.md). It follows their idea of choosing a highly divisible approximate period before passing to a cyclic sum. Only the comparison for two sets on a common scale is needed here. The argument below obtains it by a finite energy decrement and [Green's arithmetic removal lemma](https://iti.mff.cuni.cz/series/2008/385.pdf#page=1).

## Comparison

Let $`f_1,f_2:\mathbb Z\to\{0,1\}`$ be indicators of sets $`S_1,S_2`$. Write $`W_Q=\{0,\ldots,Q-1\}`$. Let $`N`$ tend to infinity along any sequence and prescribe a lower scale $`K_N\ge1`$ with $`K_N=o(N)`$. There is a common length $`H`$ with $`K_N=o(H)`$ and $`H=o(N)`$ such that for all but $`o(N)`$ starts $`n\in[N]`$ the following holds.

There is a $`Q=Q_n`$ with $`H\le Q=(1+o(1))H`$, divisible by all integers up to a bound tending to infinity. For either $`S=S_j`$ and **any** $`P\subseteq[H]`$, there exist $`X\subseteq(S-n)\cap W_Q`$ and $`Y\subseteq P`$ obtained by at most $`o(H)`$ deletions each, with
```math
 \big|(X+Y\bmod Q)\setminus ((S+P-n)\cap W_Q)\big|=o(H).
```
As in the main proof, use representatives in $`W_Q`$. If $`P=B\cap[H]`$ for a fixed set $`B`$ meeting every residue class, one can retain witnesses of every class modulo all integers up to a bound tending to infinity. All error bounds before this optional last step are uniform in the input sets.

## 1. A shift with small Fourier error

Write $`e(t)=\exp(2\pi\mathrm i t)`$. It suffices for now to fix $`0\lt \eta\lt 1/4`$ and an integer $`D\ge1`$. We will obtain, off at most $`\eta N`$ starts, a multiple $`Q`$ of $`D`$ in $`[H,(1+\eta)H]`$ such that for both functions
```math
 \sup_{\xi\in\mathbb T}
 \left|\sum_{t=-H}^{-1}
 (f_j(n+t+Q)-f_j(n+t))e(-\xi t)\right|
 \le \eta H.
 \qquad (1)
```

### Choosing among separated lengths

For a fixed dimension bound $`m`$, tolerance $`0\lt \gamma\lt 1/2`$ and any list $`\omega=(\omega_1,\ldots,\omega_m)`$ of phases, consider the requirement
```math
 Q\in D\mathbb Z\cap[H,(1+\eta)H],\qquad
 \|Q\omega_j\|_{\mathbb T}\lt \gamma\quad(1\le j\le m).
```
There are constants $`J_0,R_0`$ depending only on $`m,\eta,\gamma,D`$ such that among any sufficiently large candidate lengths increasing by a factor at least $`R_0`$ each time, at most $`J_0`$ candidates fail, uniformly in $`\omega`$.

To prove it, on the torus of dimension $`m`$ take the product of the tents $`\max(1-\|t\|_{\mathbb T}/\gamma,0)`$. Each tent is a normalized convolution of the indicator of the centered interval of length $`\gamma`$ with itself. Thus the Fourier coefficients of the product are nonnegative, sum to one and have constant term $`c=\gamma^m`$. Truncate to finitely many vectors $`k`$ with remaining total mass below $`c/4`$. Average the product at $`Q\omega`$ over the allowed multiples of $`D`$.

For a retained nonzero vector put $`\rho=\|D k\cdot\omega\|_{\mathbb T}`$. If $`H\rho\le1/10`$, the corresponding exponentials all have nonnegative real part since $`Q/D\le2H`$. If $`H\rho\ge M`$, the geometric sum bound gives absolute average at most $`D/(\eta M)`$ for sufficiently large $`H`$. Choose $`M`$ so this is below $`c/4`$. Unless a retained vector falls in the intermediate range, the average is positive. Each vector can be intermediate for at most one candidate if $`R_0>10M`$. This proves the assertion with $`J_0`$ the number of retained nonzero vectors.

### Two partitions

Fix $`0\lt \tau\lt \eta^2/1000`$, and let $`p>2/\tau^4`$ be an integer. Use the preceding assertion with $`m=2p`$ and $`\gamma`$ so small that $`2\pi p\gamma\lt \eta/8`$. Pad unused frequencies with zeros. Choose an integer $`J>100(J_0+1)/\eta`$. We will use nested partitions into blocks of lengths $`T_0,T_1,\ldots,T_p`$ with a sufficiently large fixed integer ratio $`R=T_{j-1}/T_j`$.

For any adjacent coarse and fine lengths $`T,t=T/R`$ we require $`J`$ candidate integers $`H`$, separated as above, with
```math
 100(1+p)t/\eta \le H\le \eta T/100.
```
A sufficiently large $`R`$ permits this, by taking integer multiples of $`t`$. Choose $`T_0`$ a multiple of $`R^p`$ asymptotic to $`\sqrt{NK_N}`$ and extend $`[N]`$ on the right to a union of whole $`T_0`$ blocks. Its length $`N'`$ is $`(1+o(1))N`$. All candidate lengths tend to infinity and lie between fixed positive multiples of $`\sqrt{NK_N}`$ at these fixed parameters.

We start with zero approximations to both functions and total mean squared residual at most two on $`[N']`$. At each step, the approximation on each coarse block is a sum of at most $`p`$ exponentials with coefficients of absolute value at most one. Declare a fine block $`V`$ bad if for either residual $`r_j`$
```math
 \sup_{\xi\in\mathbb T}
 \left|\frac{1}{t}\sum_{x\in V}r_j(x)e(-\xi x)\right|>\tau .
```
If the bad blocks occupy more than a $`\tau^2`$ fraction, on each bad block add to one offending approximation $`\tau e(\xi x)`$ times the unit phase of the displayed correlation at a witnessing frequency. This decreases the local mean squared residual by more than $`\tau^2`$. Restrict the other approximations unchanged and proceed with the finer partition. The total mean squared residual decreases by more than $`\tau^4`$ each time, so we stop at an adjacent pair with bad fraction at most $`\tau^2`$. At that pair write $`f_j=P_j+r_j`$. All residuals are bounded by $`1+p`$ and their combined squared mean is at most two.

### Choosing one length for both functions

For each coarse block use the frequencies of both $`P_j`$ as the list in the separated-length assertion. By averaging, one candidate $`H`$ fails on blocks of total length at most $`J_0N'/J`$. On every other block choose a corresponding $`Q`$. Discard those failed blocks and starts where $`[n-H,n+2H)`$ crosses a coarse boundary. The latter discard costs at most $`3HN'/T`$.

Let $`g=(|r_1|+|r_2|)1_{\mathrm{bad}}`$, extended by zero. By Cauchy–Schwarz its sum is at most $`2\tau N'`$. Discard also starts with
```math
 \sum_{x=n-H}^{n+2H-1}g(x)>\eta H/8 .
```
There are at most $`48\tau N'/\eta`$ such starts by summing first over $`x`$. The combined losses are below $`\eta N`$ for large $`N`$.

For a remaining start the change of either approximation under the shift is pointwise at most $`2\pi p\gamma`$. On each of the two intervals of length $`H`$ used in (1), each residual has Fourier sums bounded by
```math
 \tau H+\eta H/8+2(1+p)t.
```
Indeed we sum the estimates on good whole fine blocks, the absolute values on bad ones, and the trivial bound on the two ends. Both intervals are inside the same coarse block. Adding these two bounds and $`2\pi p\gamma H`$ proves (1).

## 2. Passing to the cyclic group

Let $`\eta`$ tend to zero and take $`D`$ to be the least common multiple of increasingly long initial segments, sufficiently slowly that the conclusions above hold and $`K_N=o(H)`$, $`H=o(N)`$. This is possible because at each fixed stage all candidate lengths are comparable to $`\sqrt{NK_N}`$ with stage-dependent constants.

Fix one good start, function $`f=1_S`$, and $`P\subseteq[H]`$. Write $`g(t)=f(n+t+Q)-f(n+t)`$ for $`-H\le t\lt 0`$ and set $`g=0`$ elsewhere. For $`z\in W_Q`$ the difference between the cyclic representation count from $`(S-n)\cap W_Q`$ and $`P`$, and the actual count $`\sum_{b\in P}f(n+z-b)`$, is exactly
```math
 (g*1_P)(z).
```
Only $`b>z`$ wraps around, and it wraps once. This includes the possible endpoint $`b=Q=H`$. The convolution is ordinary convolution on the integers. By (1), Plancherel and Cauchy–Schwarz,
```math
 \sum_{z\in W_Q}|(g*1_P)(z)|
 \le \sqrt Q\,\|\widehat g\|_\infty\sqrt{|P|}
 \le \sqrt{QH}\,\eta H=o(Q^2).
```

Let $`Z=W_Q\setminus(S+P-n)`$. The actual count is zero on $`Z`$, so there are only $`o(Q^2)`$ cyclic triples $`x+b=z`$ in the two sets and $`Z`$. Apply the [arithmetic removal lemma for three sets](https://iti.mff.cuni.cz/series/2008/385.pdf#page=1) in $`\mathbb Z/Q\mathbb Z`$ with third set $`-Z`$. Deleting $`o(Q)`$ points of each set kills all such triples. The points deleted from $`Z`$ account for the $`o(H)`$ allowed output errors.

Finally, if $`P=B\cap[H]`$, restore the elements of $`B`$ up to $`\lfloor H^{1/3}\rfloor`$ to $`Y`$. Restoring $`b`$ can add at most $`b`$ erroneous outputs since only wrapped sums can be erroneous. The total cost is $`O(H^{2/3})`$. Every fixed finite system of residue witnesses eventually lies in this prefix. This proves the comparison.

For the application in Section 2 of the [main proof](PROOF.md), set $`K_N=1+E_s`$ with $`E_s`$ the largest prefix discrepancy there. This gives all needed interval estimates and both cyclic comparisons, including the one in Section 4 in which the auxiliary set is chosen after the first window.
