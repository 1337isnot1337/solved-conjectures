# The effective stride carrying the conditional collision rate

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ and logarithmic Mahler measure $`H`$. Write $`U_{r,n}(\gamma)`$ for the probability that a word on the first $`n`$ powers of a unit $`\gamma`$ returns to zero with independent signed digits of law $`p_r(k)=4^{-r}\binom{2r}{r+k}`$. Put $`E_{r,n}=-\ln U_{r,n}`$ and $`b(r)=-\ln p_r(0)`$. At $`r=1`$ this return is the collision of one fair binary word.

For each fixed source let $`T_s`$ be the limiting sum of the actual conditional parity losses from dyadic effective strides $`r\ge s`$, normalized per original bit, where $`s`$ is a power of two. Along any sequence with $`H\to0`$ and $`sH/\ln(1/H)\to x\in(0,\infty)`$,

```math
 \frac{T_s}{H}\longrightarrow \min\!\left(1,\frac{1}{2x}\right).
                                                                    \tag{1}
```

The limit defining $`T_s`$ first takes the physical width $`M=2dR`$ to infinity through the dyadic splits for that fixed source. The total limiting conditional rate is $`H+O(H^3)`$ as $`H\to0`$. At the least dyadic $`s\ge\ln(1/H)/(2H)`$, the single degree-preserving split of effective stride $`s`$ carries at least $`(1/4-o(1))H`$ per original bit. The finite-width condition in (6) also gives this fraction directly. These conclusions describe a hypothetical near-one family, in every signature and with arbitrary degree drops. The existence of a uniform positive Mahler gap remains open.

## A dimension-independent bound for stacked digits

Let $`H'`$ be the logarithmic Mahler measure of $`\gamma`$. Put $`\tau^2=(r+1/2)/2`$, $`a=e^{-H'}`$ and $`\delta=\sqrt{1-a^2}`$. For $`0\le k\le r`$, the negative logarithm of $`p_r(k)/p_r(0)`$ is $`\sum_{i=1}^k2\tanh^{-1}((i-1/2)/(r+1/2))\ge k^2/(r+1/2)`$. Symmetry and the zero probabilities outside the support give $`p_r(k)\le p_r(0)e^{-k^2/(2\tau^2)}`$ for all integers $`k`$. Stirling's formula gives $`b(r)=\tfrac12\ln r+O(1)`$ and $`p_r(0)\sqrt{2\pi}\,\tau=1+O(1/r)`$ with absolute constants, including $`r=1`$. [Binomial ratios on original sites](how-prediction-lengths-add-fair-binary-entropy-on-the-original-power-sites.md#original-bits-binomial-ratios-and-prediction-lengths).

For $`H'\gt0`$ the strictly contracting roots of the minimal polynomial give a real normalized companion matrix $`A`$ with $`AA^{\mathsf T}=I-\delta^2 vv^{\mathsf T}`$, $`\|v\|=1`$ and $`|\det A|=a`$. Indeed, take a cyclic vector for multiplication by the variable in the algebra of the contracting factor. Its stable controllability Gramian is positive definite. Conjugating by the inverse square root of the Gramian gives the rank-one displacement, and taking determinants gives $`\delta`$. The minimal polynomial annihilates $`A`$. [The normalized contracting companion and the Gaussian comparison](biased-binary-differences-and-the-largest-polynomial-residue-class.md#the-biased-difference-and-the-gaussian-comparison).

Start with a standard Gaussian and apply $`Y\mapsto AY+\delta(k/\tau)v`$, independently drawing $`k`$ from $`p_r`$ at each step. At output coordinate $`x`$ along $`v`$, the one-step density divided by the standard Gaussian density is at most $`[p_r(0)/a]\sum_{k\in\mathbb Z}\exp[-(k-\delta\tau x)^2/(2a^2\tau^2)]`$. The perpendicular Gaussian coordinates cancel and completing the square gives this exponent. The shifted Gaussian sum attains its maximum at zero shift by Poisson summation because its Fourier coefficients are positive. Thus the density ratio is at most $`D=p_r(0)a^{-1}\sum_{k\in\mathbb Z}\exp[-k^2/(2a^2\tau^2)]`$. Positivity bounds the $`n`$-step density by $`D^n`$ times the standard Gaussian density.

Given a prescribed digit string, the covariance is $`A^n(A^n)^{\mathsf T}`$, so at its translated center the conditional density is $`a^{-n}`$ times the maximum standard Gaussian density. All words with the same native endpoint have the same center, using reversal of the independent digits to put the chronological sum in increasing powers of $`A`$. Evaluating the density bound at that center shows that the probability of every native endpoint is at most $`(aD)^n`$. Since $`\sum_{k\in\mathbb Z}\exp[-k^2/(2\sigma^2)]\le1+\sqrt{2\pi}\,\sigma`$, for $`H'\gt0`$ this proves

```math
 \frac{E_{r,n}(\gamma)}{n}
 \ge b(r)-\ln\sum_{k\in\mathbb Z}\exp\!\left(-\frac{e^{2H'}k^2}{r+1/2}\right)
 \ge\min\!\left(H',\frac{\ln r}{2}\right)-C.                         \tag{2}
```

The last bound, with absolute $`C`$, also holds at $`H'=0`$ by nonnegativity. The all-zero digit string always gives $`E_{r,n}\le nb(r)`$.

Requiring two disjoint signed blocks to return separately gives $`E_{r,n+m}\le E_{r,n}+E_{r,m}`$. Hence $`\kappa_r(\gamma)=\lim_n E_{r,n}(\gamma)/n`$ exists. For each fixed $`\gamma,r`$ we also have $`\kappa_r(\gamma)\le H'`$. Indeed, $`U_{r,n}`$ is a collision probability of two independent stacks of $`r`$ fair words, so it is at least the reciprocal of the support size of one stack. In the Minkowski embedding of $`\mathbb Z[\gamma]`$, a stack endpoint has modulus at most $`rn\max(1,|z|)^{n-1}`$ at each conjugate $`z`$. A fixed power-basis fundamental cell has bounded size in each coordinate. Adding this cell to each support point gives disjoint interiors inside enlarged coordinate boxes of real volume $`\exp[nH'+O_{\gamma,r}(\ln(2n))]`$. This proves the upper rate. Together the bounds give

```math
 \kappa_r(\gamma)=\min\!\left(H',\frac{\ln r}{2}\right)+O(1)           \tag{3}
```

with absolute error. At small $`H'`$ the seven-site fair comparison gives $`\kappa_1(\gamma)\ge H'-113(H')^3/2940+O((H')^4)`$, with absolute error. Also $`\kappa_r\ge\kappa_1`$ because the Fourier factor of one signed fair digit lies in $`[0,1]`$ and stacking raises it to the $`r`$th power. These estimates retain the small-$`H'`$ scale for which the constant error in (3) is insufficient. [The seven-site fair comparison](biased-binary-differences-and-the-largest-polynomial-residue-class.md).

## Exact tails per original bit

Write $`\beta_j=\alpha^{2^j}`$, $`e_j=d/\deg\beta_j`$ and $`r_j=2^j/e_j`$. At a degree-preserving split, the physical half-width is $`w_j=M/(2e_jr_j)`$. Let $`a_j^\circ`$ be the affinity of the two normalized squared signed-word laws after conditioning on the common parity lattice, and $`p_j`$ its membership probability before conditioning. At $`r=r_j`$ and $`w=w_j`$ the exact split gives
$`E_{r,2w}(\beta_j)-E_{2r,w}(\beta_j^2)=-\ln p_j-\ln a_j^\circ`$.
The first cost is in $`[0,\ln|Q_j|]`$ for the finite common-lattice quotient. For a fixed source and split $`e_j\ln|Q_j|/M\to0`$ as the width grows. Thus the normalized second cost approaches $`\lambda_r=\kappa_r(\beta_j)/r-\kappa_{2r}(\beta_j^2)/(2r)`$. [Exact split of the original word](dyadic-collision-losses-add-above-the-terminal-prediction-bound.md#the-exact-split-and-an-estimate-for-the-common-endpoint). [The loss after conditioning on the common lattice](how-much-entropy-the-complete-parity-rings-can-supply.md#the-loss-after-conditioning-on-the-common-lattice).

At a degree drop the two field lanes are independent and $`E_{r,2w}(\beta_j)=2E_{r,w}(\beta_j^2)`$. Therefore $`\kappa_r`$ is unchanged and the effective stride stays $`r`$. Between successive doublings we may pass over all such steps. The fixed source has finitely many drops, so there is one degree-preserving step at every dyadic $`r`$. Denote its $`\beta_j`$ by $`\gamma_r`$. Its logarithmic measure is $`rH`$ because each powered conjugate occurs $`e_j`$ times.

Even at finite width each normalized conditional term is at most $`b(r)/r`$. The parent admits its all-zero word of probability $`p_r(0)^{2w}`$, the child return probability is at most one, and both losses are nonnegative. This bound is summable over dyadic $`r`$. Set the missing terms to zero at each finite $`R`$ and apply dominated convergence. Telescoping the fixed-source limits, with $`\kappa_r(\gamma_r)/r\le b(r)/r\to0`$, gives

```math
 T_s=\sum_{r\ge s,\ r\ \mathrm{dyadic}}\lambda_r
     =\frac{\kappa_s(\gamma_s)}{s}.                                    \tag{4}
```

In particular (4) is the limit of the actual finite-width conditional sums. Its total is $`T_1=\kappa_1(\alpha)=H+O(H^3)`$ near zero. For sufficiently small $`sH`$, the loss at strides below $`s`$ satisfies $`T_1-T_s\le Cs^2H^3`$ by the seven-site estimate. Thus each fixed bounded collection of effective strides can carry only a vanishing fraction of the conditional rate in a near-one family.

When $`sH/\ln(1/H)\to x\gt0`$, we have $`\ln s/\ln(1/H)\to1`$ and $`1/(sH)\to0`$. Applying (3) to (4) proves (1). Now let $`s`$ be the least dyadic at least $`\ln(1/H)/(2H)`$. The parameter $`x_H=sH/\ln(1/H)`$ ranges in $`[1/2,1)`$. Along every convergent subsequence it approaches some $`x\in[1/2,1]`$. Subtracting (1) at $`2s`$ from (1) at $`s`$ shows that $`\lambda_s/H\to1/(4x)`$ along that subsequence. This proves the $`1/4-o(1)`$ lower bound at the specified stride.

## A finite physical width for that split

Take the same $`s`$ and any dyadic $`R\gt s`$. The parent bound (2) and the all-zero upper bound at the child give

```math
 \frac{e_j(-\ln a_j^\circ)}{M}
 \ge \frac{\min(sH,(\ln s)/2)-C-b(2s)/2}{s}
             -\frac{e_j\ln|Q_j|}{M}.                                 \tag{5}
```

Write $`D_j=\deg\beta_j=d/e_j`$. The square has the same degree and the order-index formula gives
$`2\ln|Q_j|=\ln|\mathrm{disc}(P_{j+1})|-\ln|\mathrm{disc}(P_j)|`$
for the two minimal polynomials. The polynomial after squaring has logarithmic measure $`2sH`$, and the absolute discriminant before squaring is at least one. Mahler's discriminant inequality is $`|\mathrm{disc}(F)|\le D_j^{D_j}\exp[2(D_j-1)H(F)]`$ for monic $`F`$ of degree $`D_j`$, by applying Hadamard's bound to the rows of the Vandermonde matrix on its conjugates. Consequently $`e_j\ln|Q_j|/M\le[\ln(2d)+4sH]/(4R)`$. The first term on the right of (5), divided by $`H`$, is $`1/(4x_H)+o(1)`$ uniformly for $`x_H\in[1/2,1)`$, by $`b(2s)=(\ln(2s))/2+O(1)`$. At every such physical width this proves

```math
 \frac{e_j(-\ln a_j^\circ)}{M}
 \ge (1/4-o(1))H-\frac{\ln(2d)+4sH}{4R}\qquad(H\to0).                \tag{6}
```

The leading fraction therefore holds if $`RH/[\ln(2d)+\ln(1/H)]\to\infty`$. Formula (6) retains the membership cost when the tested width is closer to the selected stride.
