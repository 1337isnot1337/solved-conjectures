# How sparse binary words bound the mean number of weak transmission channels

At each odd prime $`p`$ and multiplier $`x\in\mathbb F_p^\times`$, take the fair binary difference walk $`v\mapsto xv+B-B'`$. Delete state zero and use the unitary completion with all loss ports and the physical zero state external. At the real attenuation $`a=128/129`$, let $`N_B(x)`$ count the eigenvalues of the $`(p+1)`$-dimensional matrix $`S_x(a)^*S_x(a)`$ at most $`p^{-2B}`$, including multiplicities. Write $`Q=\ln p`$, $`r=1/a`$ and $`g=\ln r`$. For every sufficiently large prime,
```math
              \frac1{p-1}\sum_{x\ne0}N_1(x)\le p^{1/200}.                \tag{1}
```
This improves the exponent $`\log_2(129/128)`$ in the mean count at full depth. The estimate includes multipliers of every order. [Mean count for fair test words](the-power-law-for-weak-transmission-before-the-first-bounded-coefficient-relation.md#the-mean-count-at-the-original-cutoff) · [Physical scattering matrix](counting-weak-transmission-channels-at-one-fixed-abel-attenuation.md#the-passive-scattering-matrix-and-the-exterior-resolvent)

Uniformly in real $`B\ge1`$, put $`B_0=\min(B,\exp(\sqrt Q/5))`$ and $`L=1+\ln(B_0)/8`$. Then
```math
          \frac1{p-1}\sum_{x\ne0}N_B(x)
                \ll QB_0\exp(0.00495\,Q/L).                             \tag{2}
```
In particular the mean is at most $`p^{o(1)}`$ for every $`B\to\infty`$, and is $`O(Q\exp(0.4\sqrt Q))`$ when $`B\ge\exp(\sqrt Q/5)`$. The conjectural fixed-power bound at each high-order multiplier remains open. A bound of the form $`p^{-c}`$ for the mean over high-order multipliers at a fixed depth would itself imply Lehmer's conjecture: failure would give a sequence with one slow multiplier contributing $`p^{1-o(1)}`$ channels before division by the number of multipliers. [Weak channels at every slow multiplier](counting-weak-transmission-channels-at-one-fixed-abel-attenuation.md#many-channels-on-every-slow-sequence)

## Testing the original walk with sparse words

Write $`w(t)=\cos^2(\pi t)`$ for $`t\in\mathbb R/\mathbb Z`$ and $`F_m(h)=\prod_{i=0}^{m-1}w(hx^i/p)`$. Let
```math
            G_x=\{h\in\mathbb F_p:F_m(h)>a^m/2\}.
```
In Fourier coordinates the closed transition $`D`$ is a weighted permutation. The norms of the $`m`$-step paths are precisely $`F_m(h)`$ after relabeling their starting frequencies by a common nonzero scalar. Delete the outgoing edge of every start in $`G_x`$ in these labels to obtain $`D'`$. Then $`\|(rD')^m\|\le1/2`$, so $`\|(I-rD')^{-1}\|\le2mr^m`$. The full zero extension of the physical puncture $`K`$ differs from $`D'`$ by rank at most $`2+|G_x|`$. Its inverse $`(I-r(K\oplus0))^{-1}`$ exists since $`4K`$ is integral and $`4/r`$ is a rational noninteger. The inverse difference has the same rank bound. The exterior singular values are those of $`[I+(r^2-1)(I-rK)^{-1}]/r`$ and two ones, and the passive singular values are their reciprocals. Hence whenever $`[1+(r^2-1)2mr^m]/r\lt p^B`$,
```math
                         N_B(x)\le2+|G_x|.                               \tag{3}
```
[Finite edge deletion bound](how-the-depth-of-a-scattering-channel-controls-the-exceptional-multiplier-count.md#a-finite-fourier-estimate-for-the-number-of-channels)

Choose $`0<d\le1/800`$ and give binary words of length $`m`$ independent digits of mean $`d`$. For phases $`\theta=(\theta_i)`$, write $`F(\theta)=\prod_iw(\theta_i)`$ and let $`\Phi(\theta)`$ be the expected character $`\exp(2\pi i\sum U_i\theta_i)`$. Weighted arithmetic-geometric mean gives
```math
 |\Phi(\theta)|^2
   =\prod_i[1-4d(1-d)\sin^2(\pi\theta_i)]
   \ \ge\ F(\theta)^{4d(1-d)}.
```
Retain the words with at least $`4dm/5`$ ones and leave their probabilities unchanged. Write $`\nu`$ for the resulting subprobability measure and $`\Psi`$ for its characteristic function. The binomial lower-tail bound gives $`|\Psi-\Phi|\le e^{-dm/50}`$. Since $`2g<0.016`$, whenever $`dm\to\infty`$ uniformly, every phase vector with $`F(\theta)>a^m/2`$ satisfies
```math
       |\Psi(\theta)|\ge\tfrac12(a^m/2)^{2d(1-d)}.
```
The largest retained word mass is at most $`e^{-m I_d}`$, where $`I_d=-\ln(1-d)+(4d/5)\ln((1-d)/d)`$.

For each $`x`$ write $`\nu_x`$ for the image under evaluation at $`x`$ and $`\Psi_x(h)=\Psi((hx^i/p)_{i<m})`$. Character orthogonality gives $`p^{-1}\sum_h|\Psi_x(h)|^2=\sum_y\nu_x(y)^2`$. Equal word pairs contribute at most $`e^{-mI_d}`$. Distinct binary words differ by a nonzero polynomial modulo $`p`$ of degree at most $`m-1`$, hence can meet at no more than $`m-1`$ choices of $`x`$. Therefore
```math
 \frac1{p-1}\sum_{x\ne0}|G_x|
       \le 4(2/a^m)^{4d(1-d)}
                  p\left(e^{-mI_d}+\frac{m-1}{p-1}\right).              \tag{4}
```
Discarding the lower binomial tail controls the probability of each retained word, while costing uniformly little amplitude on the frequencies being counted.

For (2) use $`m=\lceil127B_0Q\rceil`$ and $`d=1/(800B_0 L)`$. Then $`dm\gg Q/L\gg\sqrt Q`$. Since $`- \ln(1-d)\ge d`$ and $`(1-d)/d\ge799B_0L`$,
```math
      m I_d\ge\frac{127Q}{800L}
       [1+(4/5)\ln799+(4/5)\ln B_0]>Q .
```
Also $`127g<0.989`$, so $`2mr^m=o(p^{B_0})`$ uniformly. Finally $`4d(1-d)g m\le 0.00495 Q/L+O(1)`$, since $`4\cdot127g/800<0.00495`$. Apply (3)–(4) at $`B_0`$ and use $`N_B\le N_{B_0}`$. At $`B=1`$ the factor $`O(Q)`$ is absorbed by the strict inequality $`0.00495<1/200`$.

## Removing the stationary frequency from the test

Let $`\mathcal X`$ be any nonempty set of multipliers. For a fixed choice of the preceding truncated measure at width $`m`$, set $`M=\sum_u\nu(u)`$ and
```math
 \mathcal E_\nu(\mathcal X)
   =\frac1{|\mathcal X|}\sum_{x\in\mathcal X}
                    \left[p\sum_y\nu_x(y)^2-M^2\right]
   =\sum_{u,v}\nu(u)\nu(v)
       \left[\frac{p\,|\{x\in\mathcal X:(u-v)(x)=0\}|}{|\mathcal X|}-1\right].
                                                                         \tag{5}
```
Here a word stands for its digit polynomial. This nonnegative quantity equals the mean of $`\sum_{h\ne0}|\Psi_x(h)|^2`$ exactly, even for a prescribed set of multipliers.

Suppose $`m\le(1/2-\epsilon)BQ/g`$ for fixed $`0<\epsilon<1/2`$. When $`G_x\setminus\{0\}`$ is empty, the unaltered nonconstant Fourier block has $`\|(rD_0)^m\|\le1/2`$. Thus the full resolvent $`R_D=(I-rD)^{-1}`$ has norm at most $`\max(2mr^m,1/(r-1))`$. Its physical diagonal entry at zero is at least $`1-1/p-1/[p(r-1)]>1/2`$ for large $`p`$: the stationary block contributes $`-1/[p(r-1)]`$, and the resolvent series of the complementary block has nonnegative diagonal coefficients $`p^{-1}\sum_{h\ne0}F_j(h)`$. Taking the Schur complement gives $`\|(I-rK)^{-1}\|\le\|R_D\|+2\|R_D\|^2=o(p^B)`$, uniformly as $`p\to\infty`$. Hence $`N_B(x)=0`$. When a nonzero bad start exists, (3) gives $`N_B(x)\le4|G_x\setminus\{0\}|`$. For $`dm\to\infty`$, this yields the centered sufficient bound
```math
 \frac1{|\mathcal X|}\sum_{x\in\mathcal X}N_B(x)
       \le16(2/a^m)^{4d(1-d)}\mathcal E_\nu(\mathcal X).               \tag{6}
```
In particular (6) specifies the amount of cancellation in a weighted root count that would give a decaying mean at full depth. Formula (4) uses the degree bound alone. [Grounded resolvent and its positive cofactor](counting-weak-transmission-channels-at-one-fixed-abel-attenuation.md#the-least-transmitted-amplitude-after-a-growing-prefix-test)

## A limitation of binary comparison measures

Let $`\mu`$ be any binary word law on $`m`$ sites with each atom at most $`C/p`$, for fixed $`C`$. Suppose $`m\le BQ/g`$. There are phases with $`F(\theta)=a^m`$ on which
```math
       |\widehat\mu(\theta)|^2
        \ll_C \exp\left[-\frac{c g Q}{\ln(2+B/g)}\right] .              \tag{7}
```
The same bound holds for any convex mixture of these squared transforms at a single common choice of phases.

Choose $`t\in(0,1/2)`$ so $`w(t)=a`$ and give each $`\theta_i`$ the value $`t`$ or $`-t`$ independently with equal probabilities. For independent $`U,V`$ of law $`\mu`$, averaging over the signs gives exactly $`\mathbb E(2a-1)^{d_H(U,V)}`$, with $`d_H`$ the Hamming distance. Put $`k=\lfloor c_0 Q/\ln(2+m/Q)\rfloor`$ with $`c_0`$ small. The atom cap gives $`2^m\ge p/C`$, so $`m\gg Q`$. Each Hamming ball of radius $`k`$ contains at most $`e^{Q/2}`$ words by the binomial bound $`(\mathrm e m/k)^k`$ when $`k\ge1`$. Thus $`\Pr(d_H(U,V)\le k)\le C e^{-Q/2}`$. The remaining contribution is at most $`(2a-1)^{k+1}`$, which gives (7) since $`-\ln(2a-1)\ge g`$. The expectation bound holds for every law, hence for every convex mixture, so some choice of signs gives the bound. Scaling also permits subprobability measures of mass bounded below and atom cap $`C/p`$.

At fixed depth this rules out a subpower lower bound for the squared comparison characteristic uniformly over all tapes with $`F(\theta)>a^m/2`$. The obstruction is a configuration of phases on a torus. Deciding whether geometric powers at actual prime multipliers avoid it requires additional arithmetic information.
