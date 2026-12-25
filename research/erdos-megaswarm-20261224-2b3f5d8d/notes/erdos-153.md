# Notes on Erdős #153 (Sidon sumset mean-square gaps)

## Exact Statement
Let $A$ be a finite Sidon set and $`A+A=\{s_1<\cdots<s_t\}`$. Is it true that
```math
\frac{1}{t}\sum_{1\le i\lt t}(s_{i+1}-s_i)^2 \to \infty
```
as $|A|\to\infty$? (https://www.erdosproblems.com/153, Erdős–Sárközy–Sós 1994, Problem 2, p. 345.)

## Findings & Barrier Analysis
1. By Cauchy–Schwarz on the gap function $g(x) = s_{i+1}-s_i$ for $x\in [s_i,s_{i+1})$, $`\sum_{i=1}^{t-1} d_i^2 = \int_0^{2D} g(x)\,dx \ge \sum_j |I_j|^2 / (|(A+A)\cap I_j| + 1)`$, which yields the continuum profile bound $`Q \ge 4 \int_0^{2\kappa} dx / (f*f)(x)`$ (matching `research/erdos-153-sidon-gaps/PROFILES.md`).
2. A bounded-$`Q`$ family requires infinite limiting endpoint density at BOTH ends of $[0,\kappa]$, specifically $\sum_k (\epsilon_k/\mu([0,\epsilon_k]))^2 < \infty$ (e.g., cusp profile $f(x)\propto [x(\kappa-x)]^{-1/4}$ or logarithmic cusp $\mu([0,\epsilon])\asymp \epsilon (\log(1/\epsilon))^\beta$ with $\beta>1/2$).
3. **Obstruction to disproof**:
   - Known algebraic Sidon constructions (Singer, Bose–Chowla, Ruzsa, Erdős–Turán) are asymptotically uniform, forcing $Q(A)\gg \log n$ via the linear density decay at both ends.
   - Multi-scale stacking $A = \bigcup_r B_r$ with $B_r \subset [0, N\cdot 2^{-r}]$ separated via $p$-adic congruences $5^{r+1}\mathbb{Z}+5^r$ eliminates 3+1 and 2+2 sum collisions, but still faces difference collisions $x-z = w-y$ ($x,z\in B_r$, $w,y\in S_{>r}$), where $|S_{>r}|^2 \gg |B_r|$ for small $r$ (preventing naive deletion), while Krückeberg-style translation leaves a macro-gap of length $\Theta(N)$ whose square is $\Theta(N^2)\gg t$.
   - Projecting a non-rectangular subset of a 2D Sidon set loses a power of $N$ in cardinality relative to $\sqrt{\mathrm{diam}}$ because Freiman-2-injectivity fixes the stride $w_1 \ge 2\mathrm{diam}_y$.
4. **Obstruction to proof**:
   - The `research/erdos-153-sidon-gaps/` campaign already documented 20+ notes showing that autocorrelation ($`f*\check f\le 1`$), 4-point correlations (`CORRELATION-BARRIER.md`), and even genuine sumsets with $r_{A+A}(s)\le O(\log N/\log\log N)$ (`GENUINE-SUMSET-RELAXATION.md`) do not rule out bounded-$`Q`$ cusp profiles.
   - Resolving #153 requires either a genuinely new non-uniform algebraic Sidon construction or a discrete non-concentration theorem strictly exploiting $r_{A+A}\le 1$.

Released claim to pivot to a fresher high-yield target.
