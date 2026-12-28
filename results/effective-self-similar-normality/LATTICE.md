# Fourier cancellation near a lattice of logarithms

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3491)

This is the near-rational case of the proposed discrepancy argument. The steps for other parameters and the almost sure conclusion are separate.

Let $`B\ge2`$ be an integer which is not a perfect power. Write $`e(u)=\exp(2\pi i u)`$ and $`\|u\|=\mathop{\mathrm{dist}}(u,\mathbb Z)`$. Consider an invariant probability
```math
 \mu=\sum_{i=1}^r w_i (F_i)_*\mu,\qquad F_i(x)=s_i x+t_i,\quad
 w_i>0,\quad\sum_i w_i=1,\quad 0\lt |s_i|\lt 1 .
```
Assume the maps have no common fixed point. Set $`a_i=-\log_B |s_i|`$ and $`\widehat\mu(\xi)=\int e(\xi x)\,d\mu(x)`$. All constants below may depend on the fixed system and $`B`$.

The following estimate concerns a family of approximations. It is important that the constants can be controlled as the denominator varies. Our argument quantifies the two-map comparison and the lattice visits in the method of [Varjú and Yu, Theorem 1.5](https://arxiv.org/pdf/2004.09358#page=3). The argument for the radical uses its exact integer power.

**Lemma.** Let $`H`$ be sufficiently large. Assume there are integers $`1\le q\le\log H`$ and $`p_1,\ldots,p_r`$ such that
```math
 \max_i |a_i-p_i/q|\le B^{-4H}.
```
Suppose at least one $`p_i/q`$ is not an integer. Then uniformly for $`B^H\le|\xi|\le B^{2H}`$,
```math
 |\widehat\mu(\xi)|\le C\exp\{-c\exp(-Cq)\log H\}.
 \tag{1}
```

This suffices for a power of a logarithm when $`q`$ is bounded, and gives faster decay than any power of $`1/\log H`$ when $`q\le c_0\log\log H`$ with $`c_0`$ sufficiently small.

## 1. Freezing the maps

Replace $`s_i`$ by $`s_i'=\mathop{\mathrm{sgn}}(s_i)B^{-p_i/q}`$, leaving all translations and probabilities unchanged. Denote the maps, measure and Fourier modulus by $`F_i',\nu,U=|\widehat\nu|`$. Both families contract by at most some fixed $`\rho\lt1`$ and preserve a common bounded interval. Their coded limits for the same sequence differ by at most
```math
 C B^{-4H}\sum_{j\ge0}\rho^j .
```
Indeed the error at the next step is at most $`C B^{-4H}`$ and its effect contracts by the Lipschitz constants of the preceding maps. The Fourier transforms differ by $`O(B^{-2H})`$ in the required range.

Fix two maps with different fixed points. The words formed from them in the two possible orders have identical slopes and distinct translations, since for slopes $`s_i,s_j`$ the translation difference equals $` (1-s_j)t_i-(1-s_i)t_j`$. The corresponding difference $`D`$ for the frozen maps therefore satisfies $`c\le |D|\le C`$. In the two-letter equation for $`\widehat\nu(\eta)`$ combine these two words, then apply the triangle inequality. Writing $`\ell_i=p_i/g`$ for $`g=\gcd(p_1,\ldots,p_r)`$ and $`\theta=B^{g/q}`$, we obtain
```math
 U(\eta)\le
 \sum_{i,j} c_{ij}(\eta)\,U(\eta\theta^{-(\ell_i+\ell_j)}),\qquad
 c_{ij}\ge0,\qquad
 \sum_{i,j}c_{ij}\le 1-c\,\|D\eta\|^2.
 \tag{2}
```
Here the chosen pair has lost $`2w_iw_j(1-|\cos(\pi D\eta)|)`$ in total weight. We used that $`U`$ is even. At levels where (2) is not used we have the one-letter bound
```math
 U(\eta)\le \sum_i w_i U(\eta\theta^{-\ell_i}).
 \tag{3}
```

## 2. A level at which the two phases differ

Write $`g/q=a/m`$ in lowest terms. Then $`m\ge2`$, $`m\le q`$ and $`1\le a\le Cq`$. The radical $`\theta=B^{a/m}`$ is irrational, since the prime exponents of $`B`$ have greatest common divisor one. We have $`\theta^m=B^a`$ and $`1\lt\theta\le B^C`$.

Let $`V=|D\xi|`$. We use the heights
```math
 h_j=\log_B V-j a/m,\qquad j\ge0 .
```
Whenever $`q^3\ll R`$ and $`(10q)R\le H/2`$ there is a level $`j`$ with
```math
 R\le h_j\le 10qR,\qquad
 \|V\theta^{-j}\|\ge (3B^a)^{-1}.
 \tag{4}
```
The first condition means $`R\ge C_0 q^3`$ with a sufficiently large fixed $`C_0`$.

To see this take the first height at or above $`R`$ in increasing order, say $`h_{j_0}\in[R,R+a/m)`$, and let $`Y=B^{h_{j_0}}`$. The heights extend beyond the whole range since $`\log_B V\ge H-O(1)`$. If (4) fails, the two progressions
```math
 Y B^{a t},\qquad \theta Y B^{a t},\qquad
 0\le t\le L=\lceil 4qR/a\rceil
```
stay within $`1/(3B^a)`$ of integers. Indeed all these heights lie between $`R`$ and $`10qR`$. The nearest integers in each progression multiply by $`B^a`$ at every step, as the possible discrepancy is strictly less than one. Thus for the first two nearest integers $`u,v`$,
```math
 |Y-u|+|\theta Y-v|\le 2 B^{-aL}.
```
But $`v^m-B^a u^m`$ is a nonzero integer by irrationality and $`u>0`$. Its modulus is at most
```math
 |v-\theta u|\,m\max(|v|,\theta |u|)^{m-1}
 \le C B^{-4qR}\,m(CB^R)^{m-1}\lt 1.
```
This proves (4).

## 3. Paying for a visit

Put $`M=\max_i\ell_i`$. Then $`M\le Cq/g`$ and $`\min_i\ell_i\ge c M`$, since the original logarithms are fixed and positive. Every integer between $`2M^2`$ and $`2M^2+M`$ is a sum of at most $`C M`$ of the $`\ell_i`$, with repetitions allowed. Indeed the residues reachable by addition modulo $`M`$ form the whole group, by the greatest common divisor condition. A shortest path to any residue uses at most $`M-1`$ steps, adding to less than $`M^2`$. Fill the remaining distance with copies of $`M`$. This argument includes $`M=1`$.

Choose a level $`j`$ as in (4), with $`j\ge 2M^2+M`$. Suppose we start expanding (3) from any level $`j'\le j-2M^2-M`$, a level $`u`$ standing for the frequency $`\xi\theta^{-u}`$. Stop each branch the first time its remaining distance to $`j`$ is at most $`2M^2+M`$. This distance is between $`2M^2`$ and $`2M^2+M`$. From each such point the route just constructed has probability at least $`\exp(-CM)`$. Continue (3) to the first level at or above $`j`$. Thus a total weight of at least $`\exp(-CM)`$ hits $`j`$ exactly.

At a hit use (2) once and at an overshoot simply keep the term. All remaining levels lie between $`j+1`$ and $`j+2M`$ and the sum of their coefficients is at most
```math
 1-c\exp(-CM)B^{-2a}\le 1-c\exp(-Cq).
 \tag{5}
```
This estimate only uses nonnegative majorants. It needs no independence between different hits.

## 4. Repeating the estimate

Apply (4) at the heights $`R=C_0 q^3(20q)^v`$, for integers $`v\ge0`$ satisfying $`10qR\le H/2`$. For all sufficiently large $`H`$ there are at least $`c(\log H)/\log(20q)`$ such choices, since $`q\le\log H`$. The selected levels in increasing index order have first index and consecutive gaps at least $`2M^2+3M`$. Indeed consecutive height bands are separated by at least $`C_0q^3`$, the height step is bounded above by a fixed constant, and the starting height exceeds the largest band by at least $`H/2-O(1)`$. Enlarge $`C_0`$ if needed.

Starting at zero, apply (5) successively on every surviving branch. With $`U\le1`$ at the end this gives
```math
 U(\xi)\le\exp\left(-c\,e^{-Cq}\frac{\log H}{\log(20q)}\right).
```
Absorb the denominator by changing $`C`$, and add the freezing error from Section 1. This proves (1).
