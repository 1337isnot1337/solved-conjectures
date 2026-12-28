# Review of Erdős and Reddy's Problem 2 on reciprocal approximation

OpenAI Codex and Cinna Davis · 26 December 2026

## The two 1976 statements

P. Erdős and A. R. Reddy posed Problem 2 in both of the following papers.

* *Problems and results in rational approximation*, Periodica Mathematica Hungarica **7** (1976), 27–35, <https://doi.org/10.1007/BF02019991>. See the notation on p. 27, <https://users.renyi.hu/~p_erdos/1976-37.pdf#page=1>, and the question on p. 33, <https://users.renyi.hu/~p_erdos/1976-37.pdf#page=7>.
* *Rational Approximation*, Advances in Mathematics **21** (1976), 78–109, <https://doi.org/10.1016/0001-8708(76)90117-1>. See (2.1)–(2.2) on p. 79, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=2>, the definition of perfectly regular growth and (2.5) on p. 80, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=3>, and the question on p. 104, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=27>.

For each entire $`f(z)=\sum_{k\ge0}a_kz^k`$ with $`a_k>0`$ for every $`k\ge0`$, order $`0\lt\rho\lt\infty`$ and $`0\lt\omega=\tau\lt\infty`$, the authors ask for some $`\delta>1`$ such that

```math
\lim_{n\to\infty}\lambda_{0,n}(1/f)^{1/n}=\delta^{-1}.
```

In the first paper the unbarred symbol uses all ordinary polynomials of degree at most $`n`$. A bar denotes the separate problem for integer-valued polynomials. The norm covers the entire nonnegative ray. A pole there gives infinite essential supremum, even at the endpoint. For a continuous error, the supremum and essential supremum agree. The upper bound uses real denominators, and the lower bound also holds for complex ones.

Both types use the same divisor $`r^\rho`$ in (2.2). The triangle inequality and equality at $`z=r`$ give $`M_f(r)=f(r)`$ under the coefficient hypothesis. Thus equal positive finite types mean exactly $`r^{-\rho}\log f(r)\to\tau`$. The proof retains this hypothesis and permits vanishing coefficients beyond the positive constant term. The solution note on p. 33 of the first paper belongs to Problem 4. The second paper explicitly identifies it on p. 108, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=31>.

## Earlier bounds and the exponential case

Erdős and Reddy record separate root bounds in Theorems 18 and 19 on p. 87, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=10>. They credit G. Meinardus and R. S. Varga (1970), <https://doi.org/10.1016/0021-9045(70)90054-7>, and A. R. Reddy (1974), <https://doi.org/10.1016/0021-9045(74)90040-9>. Theorems 20 and 21 on p. 88, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=11>, give the earlier estimates of W. J. Cody, G. Meinardus and R. S. Varga for the exponential and A. Schönhage's exact limit $`1/3`$ (1973), <https://doi.org/10.1016/0021-9045(73)90042-7>. In the present formula $`I(v)=1-\sqrt{1-v}`$ when $`\rho=1`$. Thus $`u=3/4`$, $`A=\log3`$ and the authors' $`\delta`$ is $`3`$.

P. A. Shulimanov's 1985 and 1992 results cover $`0\lt\omega\le\tau\lt\infty`$. The indexed summaries give a positive lower bound for the lower root limit, <https://zbmath.org/0681.41010>, and an upper estimate, <https://zbmath.org/0812.41014>. In the latter, setting the numerator degree to zero and $`\omega=\tau`$, taking roots and letting the auxiliary parameter tend to zero gives an upper limit at most $`2^{-1/\rho}`$. At order one this gives $`1/2`$, leaving room above Schönhage's $`1/3`$. The 2001 lower estimate of J. Gilewicz and P. A. Shulimanov, <https://doi.org/10.1016/S0377-0427(00)00658-0>, imposes nonnegative approximant coefficients according to <https://zbmath.org/0996.41013>. A lower bound on that restricted infimum need not hold after admitting all denominators.

Geometric convergence in this literature can mean that the upper root limit is below one. See V. V. Andrievskii, (4.62)–(4.63), <https://arxiv.org/pdf/math/0601680#page=36>. Even with a positive lower root limit, this leaves equality of the two limits to prove. For example, the nonincreasing sequence $`\exp(-2^{\lfloor\log_2 n\rfloor})`$ has root limits $`e^{-1}`$ along $`n=2^j`$ and $`e^{-1/2}`$ along $`n=2^{j+1}-1`$. This example tests the inference alone.

S. M. Shah gave bounds involving upper and lower limits in *Approximation of meromorphic functions by rational functions* (1978), <https://doi.org/10.1016/0021-9045(78)90003-5>. The abstract of his *Chebyshev approximation constants related to entire functions of perfectly regular growth* (1979), <https://doi.org/10.1016/0021-9045(79)90028-5>, describes geometric convergence for a class of functions, <https://api.openaire.eu/search/publications?doi=10.1016/0021-9045(79)90028-5&format=json>. It gives no explicit assertion of a full root limit. The body was unavailable for this review, so the abstract leaves open whether the paper contains a sharper result.

### The counterexample to Problem 1

Problem 1 on p. 32, <https://users.renyi.hu/~p_erdos/1976-37.pdf#page=6>, asks whether an upper root limit below one forces a positive lower root limit at positive finite order. It omits the equal-type assumption. M. N. Sheremeta disproved that implication in *A conjecture of Erdős and Reddy and the rational approximation of Mittag-Leffler type functions*, Analysis Mathematica **6** (1980), 51–56, <https://doi.org/10.1007/BF02297788>. His archived abstract gives an upper root limit below one and a lower root limit of zero, <https://web.archive.org/web/20180614130517/https://link.springer.com/article/10.1007%2FBF02297788>. Jaime Nistal with OpenAI Codex gave an order-one example in 2026, <https://conjectures.nist.al/results/erdos-reddy-1976-problem1/>. The earlier positive lower bounds under comparable positive finite types already exclude such examples from Problem 2.

## Checks on the proof

The section numbers below refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-reciprocal-approximation/PROOF.md>.

**Scaling and normalization (§2).** Scaling by $`(n/\tau)^{1/\rho}`$ preserves the full polynomial class and the ray. It absorbs the type into the change of variable. The arcsine mixture has mass one because $`2b^\rho=B`$. The same factor cancels the beta integral's normalization in the calculation of $`A`$. The point $`s=b/u`$ maximizes $`U-q`$, while $`U-2q`$ is constant on the support. Confusing the two functions would lose the factor of two from the reciprocal error.

**Products at the extreme nodes (§3).** Weak convergence alone gives no lower bound for a product at a node. Removing the node at the center of the interval leaves exactly $`m-1`$ other nodes when the interval contains $`m`$ nodes. The extreme nodes enclose $`(m-1)/N`$ of the mass. This holds even for the first and last nodes. It gives the uniform bound needed to integrate the singularity against $`dv/v`$.

**Positivity and the tail (§4).** The contour bound becomes a relative error tending uniformly to zero because $`q(X)=A-\varepsilon`$. Dividing by $`F_nP_n`$ is safe only after establishing positivity. On the remaining ray it is the Newton coefficients, together with the signs of the Newton factors there, that make $`P_n`$ nondecreasing. The two positive reciprocals lie in the same interval of length $`2/F_n(X)`$. A compact-interval estimate alone would leave open the possibility of a distant zero of the denominator.

**Gaps in the Taylor series (§5).** For example, $`e^{z^m}`$ with integer $`m\ge2`$ satisfies the theorem but only has terms in degrees divisible by $`m`$. One cannot prescribe the index closest to $`\kappa n`$. Concentration gives a sufficiently large atom somewhere in a shrinking relative window. The second index must then equal $`k-d`$ exactly. The variance estimate for the geometric sum gives an atom that may differ from this index by more than $`n^{2/3}`$. The adjacent coefficient ratios handle the full $`o(n)`$ displacement because $`\kappa>1`$.

**Passing to the infimum (§§5–6).** The divided difference has order $`d=n+1`$ on $`N=n+2`$ nodes. In particular $`s^{-d}H=s/W_N(s)`$. Its lower exponent is $`q(s)-U(s)=-L-A`$. Each weight $`F_n(y_j)^2/|W_N'(y_j)|`$ has exponent $`-L+o(1)`$, uniformly. The resulting reciprocal error has lower exponent $`-A`$. When the error already exceeds $`1/(2F_n(b))`$, the exponent $`-q(b)>-A`$ suffices. Neither case assumes an optimal denominator exists.

## Two readings of Problem 10

Problem 10 compares functions of perfectly regular growth $`(\rho,\tau)`$ and $`(\rho+\varepsilon,\tau)`$ with $`\varepsilon>0`$. It asks whether $`\lambda_{0,n}(1/f)\le\lambda_{0,n}(1/g)`$ for all sufficiently large $`n`$. See p. 34, <https://users.renyi.hu/~p_erdos/1976-37.pdf#page=8>, and p. 106, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=29>. Neither sentence repeats a coefficient condition. The two papers introduce the notation in different settings.

**With nonnegative Taylor coefficients and positive constant terms**, as in (2.5) of the Advances paper, the comparison follows from Problem 2's rate. For the larger order the ratio of its beta density to the first density is $`Ct^\varepsilon`$. It crosses one exactly once from below since both densities integrate to one. The second distribution function is strictly smaller throughout $`(0,1)`$, by integrating the density difference from the left before the crossing and from the right after it. Hence the second median is larger. The rate is strictly increasing in the median. A number strictly between the two limiting roots separates the errors after raising to the $`n`$th power for all sufficiently large $`n`$.

**With only maximum-modulus growth and nonvanishing on the ray**, as allowed by the general notation in the Periodica paper, such a comparison can fail. A precedent for the effect of oscillation is M. S. Henry and J. A. Roulier's example $`1+x+e^x\sin^2 x`$, <https://doi.org/10.1016/0021-9045(77)90007-7>. See also (4.66) in <https://arxiv.org/pdf/math/0601680#page=37>.

For a direct check take

```math
f(z)=2+z+\tfrac12\sin z,\qquad g(z)=e^{z^2+z}.
```

Both are positive and strictly increasing on the ray. The bounds $`r+\tfrac12\sinh r\le |f(ir)|\le M_f(r)\le 2+r+\tfrac12 e^r`$ give growth $`(1,1)`$. Since $`M_g(r)=e^{r^2+r}`$, the second function has growth $`(2,1)`$. The coefficient of $`z^3`$ in $`f`$ is negative.

For $`n\ge1`$, put $`x_j=\pi(j+1/2)`$ for $`0\le j\le n+1`$ and $`T=3+x_{n+1}`$. If a reciprocal polynomial attained uniform error $`E\lt1/(4T^2)`$ for $`1/f`$, then $`E\lt1/(2f(x_j))`$ at every node. The argument of §6 would give

```math
|P(x_j)-f(x_j)|\le 2E f(x_j)^2\lt1/2.
```

Thus $`\mathop{\mathrm{Re}}P(x)-2-x`$ would alternate strictly in sign at $`n+2`$ points, forcing at least $`n+1`$ distinct real zeros in degree at most $`n`$. This gives a lower bound $`1/(4T^2)`$ for the first error, whereas the theorem gives exponential decay for the second. The unrestricted inequality is eventually reversed. This distinction concerns the scope of the coefficient hypothesis. We make no separate priority claim for Problem 10.

## Extent of the review

OpenAI Codex checked the source statements and the two parts of the argument in separate internal reviews. Those reviews covered the growth convention, the measure, the interpolation estimates and the divided-difference lower bound. They apply to the mathematical argument underlying this exposition. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

The literature search on 26 December 2026 covered both 1976 papers, references and citing records, alternative spellings of the authors' names, reciprocal polynomial and rational Chebyshev approximation, perfectly regular growth, root limits and geometric convergence. It included zbMATH, OpenCitations, Semantic Scholar, arXiv, DataCite, public proof catalogues, selected formal libraries, and the repository's two branches and issue history. It located no earlier full solution of Problem 2. Citation indexes and accessible full texts were incomplete. In particular, Shah's 1979 paper and Sheremeta's papers at <https://doi.org/10.1007/BF01089024> and <https://doi.org/10.1007/BF02297788> were unavailable in full. The search does not establish priority.
