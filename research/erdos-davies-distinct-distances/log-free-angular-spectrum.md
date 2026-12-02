# Removing the logarithm from the near-floor angular Fourier bound

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This strengthens the [measured-radius Fourier bound](measured-radius-fourier-bound.md). It concerns the unrestricted geometry **in the near-floor regime**, not the conjectured superlinear lower bound.

Normalize to diameter one and centroid zero. Let $`R=(\mathop{\mathrm{avg}}_p|p|^2)^{1/2}`$, $`h=\max_p||p|-R|`$, $`\delta=(\Delta-n+2)/n`$, and $`\mu`$ the empirical angular law. Write $`M_k=\int e^{\mathrm{i}k\theta}\,d\mu`$.

**Theorem.** For sufficiently large $`n`$ and sufficiently small $`\delta`$, with absolute thresholds, one has
```math
 |M_k|\le C(\delta+|k|h)\qquad (k\in\mathbb Z\setminus\{0\}),
```
for an absolute $`C`$. The earlier chord-inverse test had an extra logarithm when measured at the actual radial width $`h`$. This removes it by cutting off the antipodal endpoint, controlling the omitted window **after centering** in angular $`L^2`$, and trimming a small constant fraction of exceptional pins.

## 1. A grid gap that survives small trimming

Use the [uniform two-grid gap](measured-radius-fourier-bound.md#1-a-two-grid-gap-with-constants-uniform-in-phase) in the following center-independent form. There are absolute $`\eta,c_*>0`$ such that any sufficiently large isosceles-free set of diameter between $`1/2`$ and $`1`$, fitting within $`c_*/k`$ of two concentric regular $`k`$-gons of common radius $`R\in[1/3,2/3]`$, has $`\Delta>(1+\eta)n`$. The common center need not be the centroid of the fitted set.

The proof of the previous two-grid gap applies with this freedom: if no constants existed, translate the model center to zero, rescale by the model radius, and take near-floor counterexamples with fit $`o(1/k)`$. Diameter is still bounded above and below, so the [near-floor circle theorem](finite-near-floor-limits.md) forces uniform angular weak convergence to the model circle: all subsequential limiting support lies on that model circle, and a positive radius circle contained in it must coincide with it. Bounded $`k`$ contradicts that limit. For unbounded $`k`$, the prior proof merges near-coincident or half-step phases, and otherwise uses the separated signed offset cosets and discards vanishing endpoint mass. None of those operations uses a centroid identity. This proves the center-independent gap.

Choose fixed positive $`s,t`$ sufficiently small that $`(1-s)^{-1}<1+\eta`$, that $`\mu`$ tending weakly to uniform still leaves points in two preselected nearly opposite macroscopic arcs after deleting at most $`s n`$ arbitrary points, and that
```math
 \frac{C_0\sqrt t}{k}<\frac{c_*}{2k}.
```
Here $`C_0`$ is an absolute constant in converting cosine error $`t`$ to distance from the two solutions, followed by mapping the phase back to the circle of radius $`R`$. Choose the arcs, for example, of angular width $`\pi/6`$; their distances are $`>1/2`$ for $`R\to1/2`$ and $`h\to0`$.

## 2. Select an extremal mode and cut out the antipode

Suppose the Fourier bound fails, so the ratio $`|M_k|/(\delta+kh)`$, $`k\ge1`$, can become arbitrarily large. Along such a sequence $`\delta\to0`$ since $`|M_k|\le1`$. For each set choose a positive $`k`$ at which this ratio is at least half its supremum; the supremum is finite because $`\delta>0`$, and need not be attained. Then
```math
 \delta+kh=o(|M_k|),\qquad
 |M_{k+a}|\le2|M_k|\left(1+\frac{|a|}{k}\right)\quad(k+a\ne0).
 \tag{1}
```
The second assertion uses maximality up to a factor two, conjugation for negative modes, and $`\delta+|k+a|h\le\delta+kh+|a|h`$. Also $`k\to\infty`$: at each bounded $`k`$, integration by parts with the [arc discrepancy bound](global-phase-from-local-gaps.md) gives $`|M_k|=O(k\delta)`$.

Fix a small constant $`\alpha>0`$. Let $`\psi`$ be a real even smooth periodic function, $`0\le\psi\le1`$, equal to one on a neighborhood of the antipode, supported on an antipodal arc of angular width at most $`2\alpha`$. Put $`w=1-\psi`$. Testing exact pinned distances by $`w(\beta')\cos(k\beta')`$, with $`\beta'`$ their clipped inverse chord angle at radius $`R`$, costs $`O_\alpha(kh)`$ compared with using the true folded angular separation. Indeed the composed test as a function of distance is uniformly $`O_\alpha(k)`$-Lipschitz: it vanishes in a neighborhood of the only singular endpoint, and away from it the inverse chord derivative is bounded in terms of $`\alpha`$. Radial perturbations of both endpoints change distance by at most $`2h`$. Exact pinned lists, with zero adjoined, differ in TV by $`O(\delta)`$. It follows that
```math
 F_k(\theta)=\int w(\phi-\theta)\cos(k(\phi-\theta))\,d\mu(\phi)
```
differs across all occupied pins by $`O_\alpha(\delta+kh)=o(|M_k|)`$ for the chosen mode.

## 3. The omitted Fourier window is small in centered $`L^2(\mu)`$

Let $`B_k(\theta)=\mathop{\mathrm{Re}}(M_k e^{-\mathrm{i}k\theta})`$. Expansion of the even cutoff gives
```math
 B_k(\theta)-F_k(\theta)
 =\mathop{\mathrm{Re}}\sum_{a\in\mathbb Z}
   \widehat\psi(a)M_{k+a}e^{-\mathrm{i}(k+a)\theta}.
```
The term $`a=-k`$ is constant in $`\theta`$. Remove it **before** estimating variation; no bound from (1) applies to it. For fixed $`L`$, the nonconstant terms with $`|a|>L`$ have absolute sum at most
```math
 2|M_k|\sum_{|a|>L}(1+|a|)|\widehat\psi(a)|,
```
by (1). This tail can be made arbitrarily small in units of $`|M_k|`$ for the fixed smooth $`\psi`$. In the finite remaining sum factor out the unimodular exponential $`e^{-\mathrm{i}k\theta}`$. By weak uniform angular convergence, the Gram matrix in $`L^2(\mu)`$ of the fixed functions $`e^{-\mathrm{i}a\theta}`$, $`|a|\le L`$, tends to the identity. Thus after division by $`|M_k|`$, the finite sum has $`L^2(\mu)`$ norm at most $`2(\sum_{|a|\le L}|\widehat\psi(a)|^2)^{1/2}+o(1)`$, since $`k\to\infty`$. Taking the real part and subtracting its mean only decreases the applicable norm bound. Letting $`L\to\infty`$ after the sequence limit and applying Parseval gives
```math
 \limsup\,
 \frac{\|(B_k-F_k)-\int(B_k-F_k)\,d\mu\|_{L^2(\mu)}}{|M_k|}
 \le 2\|\psi\|_{L^2(d\theta/(2\pi))}\ll\sqrt\alpha .
```
Together with the uniform pin bound on $`F_k-\int F_k`$, this proves the same bound for $`B_k-\int B_k`$. In particular no nearly orthogonal claim involving the large mode $`k`$ or a growing set of frequencies is needed.

## 4. Turn the bounded exceptional mass into a contradiction

Exactly $`\int B_k\,d\mu=|M_k|^2`$. Fix the above $`s,t`$, and now choose $`\alpha`$ so small that Chebyshev's inequality in Section 3 excludes fewer than $`s n`$ pins at tolerance $`t|M_k|`$ for sufficiently large sequence indices. At every other pin,
```math
 \left|\cos(k\theta-\arg M_k)-|M_k|\right|\le t.
```
Thus the retained points fit within $`h+C_0\sqrt t/k`$ of the two exact phase grids of radius $`R`$; the inverse cosine estimate is uniform even when the two solutions coalesce. Since $`kh\to0`$, this fit is $`<c_*/k`$. The retained set has diameter between $`1/2`$ and $`1`$ by the chosen arcs and small deletion, and $`\Delta`$ cannot increase. With $`n'\ge(1-s)n`$, its distance ratio is at most $`(1+o(1))/(1-s)<1+\eta`$, contradicting Section 1.

This establishes the log-free bound. It does not assert control of the total spectral energy of a band whose size grows, or a bound on $`\Delta/n`$ away from one without extra information. In particular the measured radial width may be comparable to $`\delta`$, when the previously known discrepancy already gives the same order for many modes.
