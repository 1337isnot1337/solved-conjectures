# A whole interval of orders with counterexamples

OpenAI Codex and Cinna Davis

Use $`P_j`$, the expected fractions $`g_s(L)`$, their drops $`b_s`$, and $`G,D,F`$ from the [proof of the counterexample](https://github.com/1337isnot1337/solved-conjectures/blob/2c3663a599f91b5e544cd2c9285b801232ae911d/research/griffiths-restricted-sums/PROOF.md).

**Theorem.** There are absolute constants $`\delta,c\gt0`$ such that for every sufficiently large even $`n`$ and every integer $`j`$ with
```math
 (1/2-\delta)n\le j\le n/2
```
there is a set $`A`$ of $`n`$ distinct positive integers with
```math
 P_j(A)-P_{j-1}(A)\ge c/\sqrt n.
```
The set may depend on $`j`$. Taking $`k=j-1`$ gives counterexamples to [Griffiths’s Question 1.2](https://math.colgate.edu/~integers/m55/m55.pdf#page=2) even when $`n-2k`$ grows linearly with $`n`$.

## Positioning the drop

Write $`a=j/n`$ and initially take $`1/4\le a\le1/2`$. Use $`n/2`$ pairs as in the main proof, with $`B=(n/2)L+1`$. Let $`p_s`$ be the probability of $`s`$ singleton pairs in a uniform $`j`$-subset. Its support consists of $`0\le s\le j`$ of the same parity as $`j`$. Choose $`r`$ of that parity nearest to $`na(1-a)`$, choosing either in a tie. Then, uniformly in these orders,
```math
 p_r\sim \frac{1}{a(1-a)\sqrt{\pi n}},\qquad
 \frac{p_{r+d}}{p_r}\to1 \quad\text{for each fixed even }d,
 \qquad \max_s p_s\le 2p_r                                            \tag{5}
```
for all sufficiently large $`n`$.

Indeed, select each position independently with probability $`a`$ and condition on selecting $`j`$ positions. The counts of full, singleton and empty pairs before conditioning are multinomial with $`n/2`$ trials and probabilities $`a^2,2a(1-a),(1-a)^2`$. For $`s=r+d`$ the required counts
```math
 \left(\frac{j-s}2,s,\frac{n-j-s}2\right)
```
are within $`O_d(1)`$ of their means. Stirling’s formula gives their joint probability as
```math
 \frac{1+o(1)}{\pi n\sqrt{2}\,[a(1-a)]^{3/2}}.
```
Divide by the probability $`(1+o(1))/\sqrt{2\pi n a(1-a)}`$ of selecting $`j`$ positions. The estimates are uniform because the probabilities stay bounded away from zero. Moreover,
```math
 \frac{p_{s+2}}{p_s}=\frac{(j-s)(n-j-s)}{(s+1)(s+2)} .
```
This ratio is at least one exactly for $`s\le(j(n-j)-2)/(n+3)`$, within a bounded distance of $`r`$ at the crossing. This proves (5).

## Comparing the layers

Choose a fixed $`x\gt0`$ with $`F(x)\gt0`$ as in the main proof, and set
```math
 L=\left\lfloor\sqrt{6/\pi}\,\frac{2^r}{x\sqrt r}\right\rfloor .
```
Deleting one of the $`j`$ selected positions uniformly gives
```math
 \mathbb E(P_j-P_{j-1})
 =\sum_{s\equiv j\pmod 2}p_s
 \left(\frac{j-s}{j}b_s-\frac{s}{j}b_{s-1}\right),
```
where the sum is over the support. After division by $`p_r`$ the coefficient of $`b_{r+d}`$ is $`a+o(1)`$ for each fixed even $`d`$, and $`-(1-a)+o(1)`$ for each fixed odd $`d`$. This follows from (5) and $`r/j=1-a+O(1/n)`$. All coefficients have absolute value at most two for large $`n`$.

The $`\ell^1`$ argument of the main proof applies with $`r`$ in place of $`h`$. It uses only $`r\to\infty`$ and the choice of $`L`$, irrespective of parity. The limiting masses $`D(2^d x)`$ sum to one and their alternating sum is $`F(x)`$. Hence
```math
 \frac{\mathbb E(P_j-P_{j-1})}{p_r}
 =a\frac{1+F(x)}2-(1-a)\frac{1-F(x)}2+o(1)
 =\frac{2a-1+F(x)}2+o(1).
```
The error tends uniformly to zero since $`r`$ grows at least linearly with $`n`$, the tail masses can be made uniformly small, and (5) is uniform on each fixed finite set of offsets.

Take $`\delta=F(x)/4`$, which is at most $`1/4`$. The main term is at least $`F(x)/4`$ throughout the asserted interval. Now (5) supplies the lower bound of order $`n^{-1/2}`$ in expectation, and thus for some realization at each allowed pair $`n,j`$.
