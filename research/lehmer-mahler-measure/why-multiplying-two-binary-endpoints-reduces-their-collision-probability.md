# Why multiplying two binary endpoints reduces their collision probability

Let $`p`$ be a prime, let $`a_1,\ldots,a_n,t\in\mathbb F_p`$, and let $`X=t+\sum_{i=1}^n B_i a_i`$ for independent fair bits $`B_i`$. Write $`\mu`$ for its law, and let $`X_1,X_2,X_3,X_4`$ be independent copies. Define
```math
 u=\sum_x\mu(x)^2,\qquad e=\Pr(X_1X_2=X_3X_4\ne0),\qquad
 E=-\ln u,\qquad Q=\ln p .
```
At every prime and for every list,
```math
 -\ln e\ \ge\ E+W-O\bigl(\ln(2+W)\bigr),\qquad
 W=\min\left\{\frac{E}{35},\frac{Q-E}{13}\right\}.                    \tag{1}
```
All implied constants are absolute, and $`-\ln 0=+\infty`$. In particular, if $`u^{-1}\le p^{1-\epsilon}`$ for $`0\lt\epsilon\lt1`$, then $`e\ll u^{1+\epsilon/70}`$. The estimate measures collisions with the probabilities of the individual binary words, including multiplicities when several words have the same endpoint.

For the conditional law of the product given two nonzero factors the collision probability is $`e/(1-\mu(0))^4`$, provided $`\mu(0)\lt1`$. Since $`\mu(0)\le\sqrt u`$, conditioning changes the product collision entropy by $`o(1)`$ as $`E\to\infty`$. In the unconditional product law the additional collision term is exactly $`(2\mu(0)-\mu(0)^2)^2`$.

## A set of positive endpoint mass contains an additive overlap

For a set $`B\subset\mathbb F_p`$ write $`P=\mu(B)`$ and $`M_B=\max_{z\ne0}|B\cap(B+z)|`$. Then
```math
            P^2\ge 2u\quad\Longrightarrow\quad
            M_B\ge\frac{P^6}{16u}.                                     \tag{2}
```
For a probability law $`\sigma`$ write $`u_\sigma=\sum_x\sigma(x)^2`$. Adding a fair bit changes $`\sigma`$ to the average of two translates. The two squared terms in this average supply $`u_\sigma/2`$, and the cross term is nonnegative. Convexity also shows that the new collision probability is at most $`u_\sigma`$. Starting from an empty prefix of collision probability one, stop at the first prefix whose law $`\sigma`$ has $`u_\sigma\le P^2/2`$. Such a prefix exists by the hypothesis. Then $`P^2/4\le u_\sigma\le P^2/2`$. The translated remaining sum has law $`\nu`$, with $`u_\sigma u_\nu\le u`$ by requiring independent collisions in both parts of the word.

Draw $`V\sim\nu`$ and independent $`U,U'\sim\sigma`$. Jensen's inequality conditioned on $`V`$ gives $`\Pr(V+U,V+U'\in B)\ge P^2`$. The event $`U=U'`$ costs at most $`u_\sigma`$. For any fixed distinct values of $`U,U'`$ the allowable values of $`V`$ form a set of size at most $`M_B`$, with $`\nu`$-mass at most $`\sqrt{u_\nu M_B}`$ by Cauchy–Schwarz. Hence $`P^2/2\le\sqrt{u_\nu M_B}`$, which proves (2).

## Extracting one multiplicative energy level

Assume $`e>0`$. Work on the multiplicative group $`\mathbb F_p^\times`$ with $`\lambda(x)=\mu(x)`$ on that group, and write $`*`$ for multiplicative convolution with counting measure. Thus $`\|\lambda*\lambda\|_2=\sqrt e`$. Young's inequality gives $`e\le u`$. Set $`D=256u/e`$. Retain weights in the range $`[u/D,u\sqrt D]`$. The lighter weights have squared $`\ell^2`$ norm at most $`u/D`$, and the heavier weights have $`\ell^1`$ norm at most $`\sqrt{1/D}`$ since $`\sum_x\mu(x)^2=u`$. If $`\lambda_0`$ denotes the retained measure, Young's inequality applied to $`(\lambda-\lambda_0)*(\lambda+\lambda_0)`$ yields
```math
 \|\lambda*\lambda-\lambda_0*\lambda_0\|_2
       \le4\sqrt{u/D}\le\tfrac14\sqrt e .
```
Partition the retained weights into at most $`J=O(1+\ln D)`$ disjoint dyadic levels; on each level $`H`$ all weights lie in $`[a,2a]`$ for some $`a>0`$. Use the multiplicative Fourier transform with the uniform probability measure on its dual group. By Parseval $`\|\widehat{\lambda_0}\|_4=\|\lambda_0*\lambda_0\|_2^{1/2}`$. The triangle inequality in $`L^4`$ gives a level $`H`$ of product collision mass $`\|\lambda_H*\lambda_H\|_2^2\gg e/J^4`$, where $`\lambda_H=\lambda\,1_H`$. Put $`m=|H|`$, $`P_H=am\le1`$ and $`U_H=a^2m\le u`$. Its unweighted multiplicative energy $`\mathcal E(H)=|\{(x,y,z,w)\in H^4:xy=zw\}|`$ satisfies
```math
   e/J^4\ll a^4\mathcal E(H)\le a^4m^3=P_H^2U_H .
```
For $`K=C D(1+\ln D)^4`$ with an absolute constant $`C`$ large enough, the energy parameter $`K_0=m^3/\mathcal E(H)`$ therefore satisfies $`1\le K_0\le K P_H^2 U_H/u\le K`$. Also $`m=P_H^2/U_H\ll K/u`$.

The Balog–Szemerédi–Gowers theorem in the abelian group $`\mathbb F_p^\times`$ gives $`B\subset H`$ with $`|B|\gg m/\sqrt{K_0}`$ and $`|B/B|\ll K_0^4|B|`$. Taking the parameter $`1/4`$ in Reiher and Schoen's formulation makes both constants absolute. The dependence on $`P_H^2 U_H`$ gives
```math
  \mu(B)\ge a|B|\gg\frac{P_H}{\sqrt{K_0}}\gg K^{-1/2},\qquad
  |B|\ll K/u,\qquad |B/B|\ll K^4|B| .                                  \tag{3}
```
[Reiher and Schoen, Theorem 1.2](https://arxiv.org/pdf/2308.10245#page=2)

## An incidence bound at every set size

Put $`b=|B|`$ and $`\Pi=B/B`$. For a nonzero $`z`$ use the $`b^2`$ distinct lines $`cX-c'Y=z`$ with $`c,c'\in B`$. Every pair $`v,v'\in B`$ with $`v-v'=z`$ contributes the point $`(v/c,v'/c')\in\Pi^2`$ on each such line. For a fixed line these points are distinct. The Cartesian incidence estimate gives
```math
 |B\cap(B+z)|\ll
     \frac{|\Pi|^2}{p}+\frac{|\Pi|^{5/4}}{b^{1/2}}
                            +1+\frac{|\Pi|^2}{b^2}.                       \tag{4}
```
Indeed the main incidence term is $`|\Pi|^2 b^2/p`$ and its error is $`O(|\Pi|^{5/4}b^{3/2}+b^2+|\Pi|^2)`$. This form holds for arbitrary grid and line-set sizes in an odd prime field. The prime $`2`$ is absorbed in the absolute constant in (1). [Shkredov, Theorem 3, equation (6)](https://arxiv.org/pdf/2008.00764#page=4)

If $`\mu(B)^2\lt2u`$, (3) already gives $`1\ll Ku`$. Otherwise combine (2)–(4), using $`M_B\gg1/(uK^3)`$, to obtain
```math
          1\ll \frac{K^{13}}{pu}+K^{35/4}u^{1/4}+K^{11}u .               \tag{5}
```
The same inequality holds in the first case since $`K\ge1`$. At least one term in (5) is bounded below by an absolute positive constant. As $`u\le1`$ this gives $`K\gg\min((pu)^{1/13},u^{-1/35})=e^W`$. With $`K=C D(1+\ln D)^4`$ this implies $`\ln D\ge W-O(\ln(2+W))`$: if $`\ln D\le W`$, substitute that upper bound in the logarithm of the factor $`(1+\ln D)^4`$. Now $`\ln D=\ln256-E-\ln e`$, proving (1). Absorbing the logarithmic error into half of $`W`$ gives the stated bound when $`E\le(1-\epsilon)Q`$.

At the original binary width $`n=\lceil\log_2p\rceil`$, take $`a_i=x^{i-1}`$. Every mark with $`E\to\infty`$ and $`E=o(\ln p)`$ gains at least $`(1/35-o(1))E`$ in collision entropy after multiplying two independent nonzero endpoints. This gain is compatible with sublinear one-word entropy: the products belong to a different law. For reductions of small-measure units, an existing stronger estimate gives product entropy $`(2-o(1))nH`$ when the degree $`d`$ and logarithmic Mahler measure $`H`$ obey $`H\to0`$ and $`d\ln(2n)=o(nH)`$. [Product law at reductions of algebraic units](how-products-of-binary-endpoints-fill-the-multiplicative-prime-cycle.md)

## The product collision at zero

Let $`b`$ be the largest size of a sublist with distinct binary subset sums. At every endpoint $`v`$,
```math
                 \mu(v)^2\le u(2/3)^b.                                   \tag{6}
```
Choose a dissociated set of positions $`I`$ of size $`b`$. Take two words giving the same endpoint $`v`$ and let $`J\subseteq I`$ be the positions where their bits agree. At each position of $`J`$ change their two common bits together or leave them unchanged. The resulting $`2^{|J|}`$ ordered pairs are still collisions. To see that different starting pairs have disjoint images, fix both words outside $`I`$, the matching positions in $`I`$, and the ordered unequal bits in $`I`$. Within this class at most one pair gives endpoint $`v`$, because the common bits in $`J`$ have distinct subset sums.

Condition two independent words on both having endpoint $`v`$, assuming $`\mu(v)>0`$. For any $`S\subseteq I`$ their bits on $`S`$ are independent samples from the same conditional law on at most $`2^{|S|}`$ strings. The probability that these strings agree is at least $`2^{-|S|}`$ by Cauchy–Schwarz. Summing over subsets gives $`\mathbb E[2^{|J|}]\ge(3/2)^b`$. All ordered pairs of words had equal probability before conditioning, so the disjoint-class count gives $`u\ge\mu(v)^2\mathbb E[2^{|J|}]`$. This proves (6).

In particular, writing $`e_{\mathrm{all}}=\Pr(X_1X_2=X_3X_4)`$ and using the zero term from the opening,
```math
 -\ln e_{\mathrm{all}}\ge E+\min\{W,b\ln(3/2)\}-O\bigl(\ln(2+W)\bigr).       \tag{7}
```
One can also keep the two errors separate: $`e_{\mathrm{all}}/u\ll (2+W)^4e^{-W}+4(2/3)^b`$ by (5)–(6). For any list of $`n`$ sites, Sauer's lemma for distinct binary subset sums gives $`e^E\le|\mathop{\mathrm{supp}}\mu|\le\sum_{j=0}^{b}\binom nj\le(\mathrm e n/b)^b`$ when $`b\ge1`$. Thus $`b\gg E/\ln(2+n/E)`$ for $`E>0`$, by monotonicity of $`b\ln(\mathrm e n/b)`$. At $`n=\lceil\log_2p\rceil`$ with $`E=o(Q)`$, the bound with the two errors kept separate gives a gain of order at least $`E/\ln(2+n/E)`$ up to an absolute additive constant, including the product zero. [Binary rank and the number of distinct subset sums](how-binary-dissociation-controls-the-size-of-every-wider-digit-box.md)
