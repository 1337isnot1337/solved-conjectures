# A descent for the two Markoff norm equations

**Related work.** [Hu Tan and Ying Zhang](https://doi.org/10.5281/zenodo.23376954) had already obtained the exponent $`12/41`$ on 14 October 2026. The project’s 14 December test increases the constant. The other two tests concern the companion numbers $`3M\pm2`$. The [comparison of constants](power-audit.md#earlier-exponent-and-comparison-of-constants) concerns the December power bounds. The later quotient descent below uses a different exponent.

**Research draft, 27 December 2026.** The conjecture is open. This is a partial result by OpenAI Codex for Cinna Davis’s project, under review in https://github.com/1337isnot1337/solved-conjectures/issues/400 .

Frobenius asked whether a positive integer $`M`$ can be the largest entry of two different sorted positive integer triples satisfying
```math
a^2+b^2+M^2=3abM.
```
Call such a repetition a *collision*. See Zhang’s statement of the unicity conjecture on page 2 of https://arxiv.org/pdf/math/0612620#page=2 and ProofAtlas rank 425 at https://www.proofatlas.ai/open-problems/#problem-uniqueness-conjecture-for-markov-numbers .

## Results

**Theorem.** In a collision, the odd part of $`M`$ splits as the product of two coprime factors. For the split given by the two norm equations, **each** factor $`Z`$ satisfies
```math
 (3M)^{70} \lt 2^{49} Z^{239}.
```
Also, **every prime power** $`P`$ dividing $`M`$ satisfies
```math
 P \lt M^{1/\sqrt 2}.
```
In particular a prime power at least this large certifies uniqueness. The second assertion uses more than the exponent $`70/239`$ in the first.

The previous bounds are $`256 Z^{41}\gt (3M)^{12}`$ and, as a consequence, $`P\lt M^{29/41}`$ for odd prime powers. See https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/power-bounds.md . We keep its split. The new step is a family of exact divisions in which all three variables can change. A height inequality forces a division with zero numerator. The primes in its remaining coordinate can then be tracked back through the divisions.

## Input

Put $`Q=3M`$. We use the two norm equations of the previous proof at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/power-bounds.md#the-two-norm-equations . They follow from the collision invariants in https://hexagonmath.org/2611.00437v1 . For either factor $`Z`$ we have coprime positive integers $`X,Y`$ with
```math
 X^2+Y^2+QXY=Z^4,\qquad Z\mid M .
```
In particular all three variables are pairwise coprime. The descent of Markoff triples gives $`M\ge5`$, $`3\nmid M`$, $`4\nmid M`$ and every odd prime dividing $`M`$ is one modulo four. The same prime restriction holds for $`Q-2`$, since $`M^2+(a-b)^2=(Q-2)ab`$ and $`M`$ is coprime to $`Q-2`$ at odd primes. Modulo three, exactly one of $`X,Y`$ vanishes. Choose the names so that $`3\mid Y`$.

Lowercase $`p,q,r`$ below are indices of exponents. They need not be primes.

## Three invertible divisions

Start with $`p=q=r=1`$. Keep the divisibilities
```math
 X\mid Z^{4q}-Y^{2r},\qquad
 Y\mid Z^{4p}-X^{2r},\qquad
 Z\mid X^{2q}+Y^{2p}.
```
They hold initially by the norm equation. A step replaces one variable and its opposite index by the following rule, keeping the other four entries unchanged.
```math
\begin{array}{c|c|c}
\text{step}&\text{new variable}&\text{new index}\\ \hline
X & \lvert Z^{4q}-Y^{2r}\rvert/X & p'=2qr-p
 \\ Y & \lvert Z^{4p}-X^{2r}\rvert/Y & q'=2pr-q
 \\ Z & (X^{2q}+Y^{2p})/Z & r'=4pq-r
\end{array}
```
Stop before performing a division with zero numerator. For a nonzero step the table is involutive. We will only use sequences starting with $`Z`$ and never immediately repeating a step. Positivity of all indices on these sequences follows below.

Pairwise coprimality persists because each numerator is a unit modulo either of the unchanged variables. To check the divisibilities for an $`X`$ step, reduce $`(X')^{2r}`$ modulo $`Y`$ and $`(X')^{2q}`$ modulo $`Z`$. The results are
```math
 Z^{8qr}X^{-2r}\equiv Z^{4p'}\pmod Y,\qquad
 Y^{4qr}X^{-2q}\equiv -Y^{2p'}\pmod Z .
```
Here and below inverses occur only for units. Interchanging $`X,Y`$ and $`p,q`$ covers a $`Y`$ step. For a $`Z`$ step we get
```math
 (Z')^{4q}\equiv Y^{8pq} Z^{-4q}\equiv Y^{2r'}\pmod X
```
and the corresponding congruence modulo $`Y`$. The divisibility for the variable just changed follows from the table itself.

### A conserved divisor

At any stage let
```math
 B=(Z^{4p}-X^{2r})/Y,\qquad t=\gcd(Y,B).
```
At the start $`B=Y+QX`$, so $`t=\gcd(Y,Q)`$ is divisible by three. A $`Y`$ step swaps $`Y,B`$ up to a common sign. For the other steps the identities for $`B'`$ are
```math
\begin{aligned}
 X^{2r}B'&=-Z^{4p'}B+
 \frac{Z^{8qr}-(Z^{4q}-Y^{2r})^{2r}}{Y}
 &&\text{at } X,
 \\  Z^{4p}B'&=-X^{2r'}B+
 \frac{(X^{2q}+Y^{2p})^{4p}-X^{8pq}}{Y}
 &&\text{at } Z.
\end{aligned}
```
Both fractions are multiples of $`Y`$. This proves invariance of $`t`$. Hence $`Y\ge3`$ throughout. The only possible stop is a zero numerator at $`Y`$, and coprimality then forces
```math
 (X,Y,Z)=(1,t,1).
```
Conversely, the original triple is recovered from this one by undoing the preceding steps and their index changes. In the reverse direction $`X^2\equiv Z\equiv1\pmod{t^2}`$ persists by the table, since $`t\mid Y`$. In particular a stop requires $`t^2\mid Z-1`$ for the original factor.

## A height comparison

Set $`\lambda=1+\sqrt2`$ and use heights
```math
 h_X=\log X,\qquad h_Y=\log Y,\qquad h_Z=\sqrt2\log Z.
```
Attach coefficients $`2r,2\sqrt2 q,2\sqrt2 p`$ to the edges $`XY,XZ,YZ`$, respectively. At the variable $`i`$ to be changed, let $`j,k`$ denote the others. The edge coefficients at $`ij,ik`$ have the form
```math
 L(a)=\lambda^a+\lambda^{-a},\qquad L(b)=\lambda^b+\lambda^{-b},
```
where $`a,b`$ are positive integers, and the opposite coefficient is $`L(a-b)`$. Initially $`i=Z`$ and $`a=b=1`$. The index rules replace the opposite coefficient by
```math
 L(a)L(b)-L(a-b)=L(a+b).
```
Thus for either possible next variable the same description holds. In particular all indices stay positive. Every edge at $`Z`$ has odd index in $`L`$, and $`XY`$ has even index, by the same update. After the first step $`r\ge3`$ since the $`XY`$ index is then positive and even.

For any nonzero step choose the next variable $`j`$ with $`L(a)h_j\ge L(b)h_k`$, interchanging the names if necessary. Then
```math
 h_i'=L(a)h_j-h_i+\delta,\qquad
 \delta\le
 \begin{cases}
 \sqrt2\log2 & i=Z,
 \\  0 & i=X\text{ or }Y.
 \end{cases}
```
This is the bound of a sum by twice its larger term, or a difference by its larger term. Define
```math
 D=h_i-\lambda^a h_j-\lambda^b h_k,\qquad
 D^*=h_i-\lambda^{-a} h_j-\lambda^{-b} h_k .
```
We have $`D^*\ge D`$. At the next variable $`j`$ the two expressions are exactly
```math
 D'=\lambda^a(D-\delta),\qquad
 (D^*)'=\lambda^{-a}(D^*-\delta).
```
Call $`a`$ the length of this step and $`s`$ the sum of all lengths so far. The sum is zero at the start. The current variable is $`Z`$ exactly when $`s`$ is even, by the edge parities. All quantities with subscript zero refer to the start.

Put $`C=(\lambda/\sqrt2)\log2`$. If $`D_0>C`$, continuing this rule must reach a stop. Indeed $`D>C`$ holds whenever $`i=Z`$, and $`D>C/\lambda`$ otherwise. This follows by induction from $`\lambda(C-\sqrt2\log2)=C/\lambda`$ and the recurrence. The current variable has strictly greater height than either other variable. The successive current heights decrease by at least a factor $`\lambda`$ and are bounded below by $`C/\lambda`$, so the process is finite.

If the stop has total length $`N`$, iteration of the recurrence gives
```math
 D_0=\lambda^{-N}\log t+\sum_{s\lt N}\lambda^{-s}\delta_s
 \ \le\ \lambda^{-N}\log t+C .
```
Here $`s`$ runs over the sums just before actual steps. The positive contributions occur only at even sums, and $`\sqrt2\log2/(1-\lambda^{-2})=C`$. The final variable is $`Y`$, so $`N`$ is odd.

## The first possible stop

We show that every stop has $`N\ge5`$. This argument only needs the step order and the conserved divisor. In the following words the final $`Y`$ indicates the attempted division by which we detect the stop.

Length one gives $`ZY`$. At length three the only possibilities are $`ZXY`$ and $`ZYZY`$. In fact the first move has length one, and the two available lengths then are one back to $`Z`$ and two to the other variable. Returning through $`X`$ to $`Z`$ would leave length three on the edge to $`Y`$, whereas returning through $`Y`$ leaves length one on that edge.

In the first two words reversing the steps gives the original values
```math
 Y=t,\qquad X=1\ \text{or}\ t^6-1,\qquad Z=X^2+t^2 .
```
Thus $`Z\equiv1\pmod{t^2}`$ and $`Q=Z(Z^3-1)/(Xt)`$. Since $`3\mid t`$ and $`3\nmid X`$, the factorization $`Z^3-1=(Z-1)(Z^2+Z+1)`$ gives $`9\mid Q`$, impossible.

For $`ZYZY`$ the reverse equations are
```math
 u=1+t^2,\qquad X=1,\qquad
 Y=(u^4-1)/t=t(u+1)(u^2+1),\qquad
 Z=(1+Y^2)/u,\qquad Q=Z(Z^3-u)/Y .
```
If $`t`$ is odd, then $`t=3T`$ with $`T`$ an odd divisor of $`M`$. Hence $`t\equiv3\pmod4`$ and $`Y\equiv1\pmod4`$. The factorization
```math
 Q-2=\frac{Z^2-Y-1}{t(u+1)}
       \frac{Z^2+Y+1}{u^2+1}
```
has positive integer factors. Indeed $`Zu\equiv1\pmod Y`$ and $`t(u+1)\mid u^2-1`$. Positivity follows from $`Z^4=(Y+1)^2+(Q-2)Y`$. The second factor is three modulo four, which is impossible for a divisor of $`Q-2`$.

If $`t`$ is even then $`Q/t`$ is an odd divisor of $`M`$, hence one modulo four. But $`u,Z`$ are one modulo four and $`4\mid Y/t`$. Substituting $`Zu=1+Y^2`$ and $`u^4=1+tY`$ gives
```math
 u^3 Q/t= Z\left((3Y+3Y^3+Y^5)/t-1\right)
             \equiv -1\pmod4 .
```
This excludes the last word.

## Uniform bound for each factor

Here only the first five units of length are needed. At a stage with $`s\lt5`$ put $`k=5-s`$ and form
```math
 H_s=\frac{\lambda^{-k}D^*-\lambda^kD}{2\sqrt2}.
```
Use the same definition on the first step reaching or crossing five. At the start, direct expansion gives
```math
 H_0=70\log(XY)-41\log Z .
```
A step of length $`a`$ gives
```math
 H_{s+a}=H_s+\frac{\lambda^k-\lambda^{-k}}{2\sqrt2}\delta_s .
```
Thus $`H`$ can increase before reaching five only at sums $`0,2,4`$, by at most $`41\log2,7\log2,\log2`$ respectively. These numbers use $`(\lambda^k-\lambda^{-k})/2=41,7,1`$ at $`k=5,3,1`$.

Suppose $`H_0\lt-49\log2`$. At every sum below five, $`H_s`$ is negative even after adding the bound for the possible increase at this step. Since
```math
 H_s\ge-\frac{\lambda^k-\lambda^{-k}}{2\sqrt2}D
```
we have $`D>\delta_s`$ and $`D'>0`$. The preceding section ensures there is no earlier stop. On reaching or crossing five we have $`k\le0`$ and $`D^*\ge D>0`$, giving $`H_s\ge0`$ despite the total increase being at most $`49\log2`$. This is a contradiction. So $`Z^{41}\le 2^{49}(XY)^{70}`$. Substitution of $`QXY\lt Z^4`$ proves $`Q^{70}\lt2^{49}Z^{239}`$.

## The residue of the quotient at a stop

The finite comparison alone would give an exponent $`169/239`$ for a prime power. To get $`1/\sqrt2`$ we need the size of $`t`$ to the extent that it shares a prime with a large power in $`M`$.

At a stop of length $`N`$ there is a positive odd integer $`d\le5^N`$ such that
```math
 Q/t\equiv \pm d\pmod{t^2}.
```
To see this, reverse the steps, starting at $`(1,t,1)`$. At every stage $`X^2\equiv Z\equiv1\pmod{t^2}`$. The stronger $`X\equiv\pm1\pmod{t^2}`$ also holds, by the formula for $`X'`$ and the initial reverse value $`X=1`$. Track $`(Y/t,B/t)`$ modulo $`t^2`$, up to a common sign, starting at $`(1,0)`$. Its transitions are
```math
\begin{array}{c|c}
Y & (a,b)\mapsto(b,a)
 \\ X & (a,b)\mapsto(a,-b)
 \\ Z,\ p>1 & (a,b)\mapsto(a,-b)
 \\ Z,\ p=1 & (a,b)\mapsto(a,4a-b).
\end{array}
```
The two identities for $`B'`$ prove these rules after division by $`t`$. In the $`X`$ rule $`r\ge3`$ since this step occurs after the first forward $`Z`$ step. Its correction term before division by $`t`$ is divisible by $`Y^{2r-1}`$. At $`Z`$ the analogous power is $`Y^{2p-1}`$. For $`p=1`$ the first term is $`4X^{6q}Y`$ and the others are multiples of $`Y^3`$.

Perform these linear operations over the integers. The two entries have opposite parity throughout, and their sum of absolute values grows by a factor at most five per step. There are at most $`N`$ steps. At the original triple $`B-Y=QX`$, so the absolute difference of the two final integers gives the claimed $`d`$.

## Prime powers

The power of two in $`M`$ is at most two. Let $`P`$ be the full power of an odd prime $`\ell`$ in $`M`$ and suppose $`P\ge M^{1/\sqrt2}`$. Choose the factor $`Z`$ of the split coprime to $`P`$ and write
```math
 M=P Z R,\qquad R\ge1,\qquad
 Z\le M^{1-1/\sqrt2}/R .
```
Since $`QXY\lt Z^4`$,
```math
 D_0=\sqrt2\log Z-\lambda\log(XY)
 >\lambda\log\left(\frac{Q}{Z^{2+\sqrt2}}\right)
 \ge\lambda\log3>C .
```
There is therefore a stop, and the bound for $`D_0`$ gives
```math
 Q \lt 2^{1/\sqrt2} Z^{2+\sqrt2} t^{\lambda^{-N-1}} .
```
Write $`t=3\ell^e T`$ with $`\ell\nmid T`$. Since $`t\mid Q`$ and $`t^2\mid Z-1`$, we have $`T\mid R`$ and
```math
 \ell^{3e}\le t^3\lt Z^{3/2}
 \le M^{(3/2)(1-1/\sqrt2)}\lt P .
```
Thus $`\ell^{2e}\mid Q/t`$. The residue calculation gives $`\ell^{2e}\mid d`$, and hence $`t\le3\cdot5^{N/2}R`$.

Substituting and dividing by $`M`$ now gives
```math
 3 \lt 2^{1/\sqrt2}
 (3\cdot5^{N/2})^{\lambda^{-N-1}}
 R^{\lambda^{-N-1}-(2+\sqrt2)} .
```
The last factor is at most one. For $`N\ge5`$, we have $`3\cdot5^{N/2}\lt 2^{3N}`$ and $`\lambda^{N+1}>2^{N+1}\ge12N`$. So the right hand side is less than $`2^{1/\sqrt2+1/4}\lt2`$. This contradiction proves the prime-power assertion.
