# Uniform distribution in a Pisot Cantor set

OpenAI Codex and Cinna Davis. Research on [Mendès France’s question](https://github.com/1337isnot1337/solved-conjectures/issues/3153).

**Candidate counterexample.** For every sufficiently small positive rational $`1-r_0`$ and sufficiently large integer $`H`$, put $`t_0=\sqrt2/H`$. For every sufficiently large prime $`p`$ take nearest integers $`a`$ to $`p/r_0`$ and $`b`$ to $`a t_0`$. Let $`\alpha`$ be the real root of
```math
 X^3-aX^2+bX-p .
```
Then $`\alpha>2`$ is Pisot. There is a sequence $`\varepsilon_i\in\{0,1\}`$ such that for
```math
 \xi=(\alpha-1)\sum_{i\ge1}\varepsilon_i\alpha^{-i}
```
the powers $`(\xi\alpha^n)_{n\ge1}`$ are uniformly distributed modulo one.

This would disprove [Bugeaud, Problem 10.61, p. 222](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240), attributed there to [Mendès France](https://doi.org/10.1007/BF02786669). The [quadratic manuscripts](https://github.com/ltlittlekk/goldbach-book-10-61-evidence/blob/2e2f71b229980e3a561afce926bfb8ff20dd172d/manuscripts/README.md) released after this draft match the [earlier digest announcement](https://github.com/ltlittlekk/goldbach-book-10-61-evidence/blob/01baf67f97d6fab96a307727235969e17954a547/EVIDENCE-v1.json). Our cubic argument was developed independently. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/mendes-france-pisot-cantor/SOURCES.md) records the chronology. We make no priority claim.

## The construction and its inputs

The [stationary law note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/mendes-france-pisot-cantor/STATE.md) proves a version of [Stephan’s reduction, Theorem A(i)](https://www.researchgate.net/doi/10.13140/RG.2.2.13923.52001). It suffices to find a stationary law on the two-sided letters $`d_i=\pm1/2`$ such that the following observable is uniform modulo one.
```math
 G_n=wZ_n+\sum_{i\ge1}s_i d_{n+i},\qquad
 Z_{n+1}=BZ_n+\mathbf e\,d_{n+1},\qquad
 s_i=(\alpha-1)\alpha^{-i}-\mathbf 1_{\{i=1\}} .
```
Here $`Z_n`$ is the unique bounded state sequence. The matrix $`B`$, column $`\mathbf e`$ and row $`w`$ are defined in (1) of that note. The eigenvalues of $`B`$ are the two nonreal conjugates of $`\alpha`$.

Fix $`(t_0,r_0)`$ as in the [arithmetic note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/mendes-france-pisot-cantor/ANGLES.md), close enough to $`(0,1)`$ for all the strict neighborhood conditions there and in the stationary law note. By (2) of the arithmetic note the actual parameters belong, for all sufficiently large $`p`$, to a fixed compact subset of this neighborhood with $`r<1`$. In particular $`p<\alpha\ll p`$. All constants in the proof may depend on the fixed limiting pair. They are uniform as $`p`$ grows.

For a stationary law $`\mu`$ write
```math
 m_\ell(\mu)=\int e(\ell G_0)\,d\mu,\qquad
 e(x)=\exp(2\pi i x),\qquad
 \|v\|_*=\sum_{\ell\ge1}\ell^{30}|v_\ell|.
```
Only positive integral frequencies are used. The reference chain makes $`wZ_0`$ uniform modulo one. The fixed compact range above lets us apply (8) of the stationary law note with derivative order 40, giving
```math
 \|m(\mu_0)\|_*\ll p^{-1}.
 \tag{1}
```

For each integer $`k\ge1`$ and complex number $`|z|\le1`$ use the stationary measure $`\mu_{k,z}`$ of the [four-path construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/mendes-france-pisot-cantor/CYCLES.md). Let $`E_k`$ denote the sequence with one at $`k`$ and zeros elsewhere. We prove
```math
 m(\mu_{k,z})-m(\mu_0)=\gamma_k z E_k+R_{k,z},
 \qquad \|R_{k,z}\|_*\le \tfrac12 k^{30}|\gamma_k|
 \tag{2}
```
for all sufficiently large $`p`$, simultaneously for every $`k,z`$. The complex scalar $`\gamma_k`$ is the one in (9) of the four-path construction, so by its (8)
```math
 |\gamma_k|\gg
 \begin{cases}
 k^{-2}&\text{if } k\le p^{1/8},
 \\  k^{-27}&\text{if } k\gt p^{1/8}.
 \end{cases}
 \tag{3}
```
The uniformity in $`k`$ will allow a countable convex combination.

## 1. Truncation to one change of path probabilities

Use $`j,M,D,N`$ of (1) in the four-path construction, and set $`L=(pk)^2`$. We first estimate the left side of (2) only through frequency $`L`$. The two full moment tails beyond $`L`$ have total weighted norm at most
```math
 C k^{250}\sum_{\ell\gt L}\ell^{-170}
 \ll k^{250}(pk)^{-338}=p^{-338}k^{-88},
 \tag{4}
```
by (10) there with derivative order 200. The proposed main term is supported below the cutoff.

Calculate the moments by averaging over the fixed phases $`-M\le n\lt D`$ of the period-$`N`$ process before the random choice of phase. Use $`G_n^{[D]}`$ for $`n\lt j`$ and $`G_n^{[N]}`$ for $`n\ge j`$, where the bracketed index is the last letter included. Each truncation includes at least $`M`$ future letters. The change in either moment is at most $`C\ell\alpha^{-M}`$, so the total weighted cost through frequency $`L`$ is at most
```math
 C\alpha^{-M}L^{32}\le C(pk)^{-136}.
 \tag{5}
```
Indeed $`M=\lceil200(1+\log_p k)\rceil`$.

For $`j\le n\lt D`$ the truncated expectation agrees exactly with the reference by the joint-law cancellation at time $`j`$. For $`n=1`$ its difference divided by $`N`$ is exactly the signal $`\gamma_k z E_k`$ by (7) of the four-path construction. What remains is the average of the differences for $`-M\le n\le0`$ and $`2\le n\lt j`$. Each such difference is linear in the signed change of the word probabilities. In fact the state distribution at time $`-M`$ is the reference one, from then to zero the ordinary transitions are used, and only the first special word starting at zero is needed. This step avoids any linearization of the infinite stationary law.

## 2. Small target frequency

Suppose $`k\le p^{1/8}`$, so $`j=2`$. Only $`-M\le n\le0`$ remain. In both laws the marginal density at $`n`$ is $`h`$. We may therefore subtract $`e(\ell w Z_n)`$ from the truncated observable before comparing. Given a fixed word after $`n`$, the difference has the form
```math
 e(\ell w Z_n)\,(e(\ell V)-1),\qquad |V|\le1/\alpha .
```
The constant $`V`$ depends only on those letters. Integrating against $`h`$ and the conditional probabilities for the words through $`D`$ gives a bound $`C\ell/p`$. Alternatively integrate by parts 40 times along $`w`$. The order-$`m`$ derivative sums for those probabilities are $`O_m(k^m)`$ by Section 4 of the four-path construction, valid for starts in the ordinary segment or at the beginning of the special word. These bounds and the smooth compact support of $`h`$ give for the difference of expectations the estimate
```math
 C\frac{\ell}{p}\min\big(1,(k/\ell)^{40}\big).
```
This applies also to the average with denominator $`N`$. Summing with weights $`\ell^{30}`$, splitting at $`k`$ and extending to infinity, costs $`O(k^{32}/p)`$. Relative to $`k^{30}|\gamma_k|`$ this is $`O(k^4/p)=O(p^{-1/2})`$ by (3).

## 3. Large target frequency

Now $`k\gt p^{1/8}`$. For $`2\le n\lt j`$ the four corrections to the truncated expectation are integrals over the starting point $`x=y+bH_0`$ from the four-path construction. After multiplication by the initial density, each contains $`f_z(y)`$ from (5) there and the linear part of $`G_n^{[D]}`$ in $`y`$ is $`wB^n y`$. Expanding the real part in $`f_z`$ gives two linear phases with rows
```math
 \ell wB^n\ \pm\ k wB.
 \tag{6}
```
The remaining amplitudes are constant factors of bounded modulus times $`\chi(y)`$. They have uniformly bounded integrals of absolute derivatives of every fixed order.

For $`-M\le n\le0`$ put $`m=-n`$. Integrate first over the state $`y=Z_n`$ of density $`h`$ and sum over the length-$`m`$ ordinary prefix $`u`$ leading to time zero. Its probability is $`P_u(y)`$ and the state at zero has form $`x=B^m y+c_u`$. For $`m=0`$ these are the empty word and $`x=y`$. Multiply by the signed changes in (5) of the four-path construction. The linear part of $`G_n^{[D]}`$ in $`y`$ is now $`w y`$ for each fixed prefix and special word. The two phases therefore have rows
```math
 \ell w\ \pm\ k wB^{m+1}.
 \tag{7}
```
Up to constant factors of bounded modulus the remaining amplitudes are
```math
 h(y)P_u(y)\,\frac{\chi(x-bH_0)}{h(x)} .
```
As in (5) of the four-path construction the quotient is extended by zero outside its support. All its derivatives in $`x`$ are uniformly bounded since the support stays in a fixed region of strict positivity. The linear part $`B^m`$ of the substitution has bounded norm. Thus for each fixed order the integrals of absolute derivatives of the amplitudes, **summed over all prefixes**, are uniformly bounded by the product rule and (7) of the stationary law note. This includes derivatives falling on the prefix probabilities.

In (6) and (7) the two powers of $`B`$ are different. Their indices are bounded by $`300(1+\log_p k)`$. By (8) of the arithmetic note each phase row has length at least a fixed positive constant times $`k^{-1/4}\max(k,\ell)`$. Integrate 100 times by parts in the direction of the phase row. For each of the remaining times the absolute difference is bounded by
```math
 C k^{25}\max(k,\ell)^{-100}.
```
This survives the average with denominator $`N`$. Summation with weights $`\ell^{30}`$ costs
```math
 C k^{25}\left(k^{-100}\sum_{\ell\le k}\ell^{30}
                    +\sum_{\ell\gt k}\ell^{-70}\right)
 \ll k^{-44}.
```
By (3) this is $`o(k^{30}|\gamma_k|)`$ uniformly in the large range as $`p\to\infty`$. The two common errors (4) and (5) also tend to zero uniformly, while $`k^{30}|\gamma_k|`$ is bounded below in both ranges. This proves (2).

## 4. Exact cancellation by a convex combination

Write $`v_0=-m(\mu_0)`$. Given a residual $`v_i`$ of finite weighted norm, for each $`k`$ with nonzero coordinate take
```math
 \lambda_{i,k}=|v_{i,k}|/|\gamma_k|,
 \qquad
 z_{i,k}=v_{i,k}/(\lambda_{i,k}\gamma_k).
```
Omit zero coordinates. Then $`|z_{i,k}|=1`$ and $`\sum_k\lambda_{i,k}\le C\|v_i\|_*`$ by (3). Set
```math
 v_{i+1}
 =v_i-\sum_k\lambda_{i,k}\big(m(\mu_{k,z_{i,k}})-m(\mu_0)\big).
```
The sum converges absolutely in the weighted norm by (2). The signal terms sum to $`v_i`$ and the error terms have total norm at most $`\|v_i\|_*/2`$. Therefore $`\|v_{i+1}\|_*\le\|v_i\|_*/2`$. By (1) and the geometric series, $`W=\sum_{i,k}\lambda_{i,k}\le 2C\|v_0\|_*<1`$ once $`p`$ is large enough.

The law
```math
 (1-W)\mu_0+\sum_{i,k}\lambda_{i,k}\mu_{k,z_{i,k}}
```
is a stationary probability measure. Its positive Fourier moments for $`G_0`$ all vanish by telescoping. The negative moments are their complex conjugates. Uniqueness of Fourier coefficients of probability measures on the circle gives uniform distribution of $`G_0`$ modulo one under this law. Finally Section 1 of the stationary law note supplies a single binary expansion with the required distribution along all powers, as claimed.
