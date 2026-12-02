# Atomless line limits: square-integrable densities must be uniform

**Erdős #217, issue #1188. Partial obstruction.** The [line-limit rank inequality](weak-limit-base-support.md) forces uniformity for **every compactly supported square-integrable density**, not just log-concave ones. This uses the tail starting just above zero, not the outer endpoints of the support. It also rules out a singular line law if its difference distribution has any nonzero absolutely continuous part.

## The small-shift rigidity argument

Suppose the atomless line limit has density $`f\in L^2(\mathbb R)`$, normalized so that $`\int f=1`$, with support of diameter $`W`$. Write
```math
 C(d)=\int\min(f(x),f(x+d))\,dx,\qquad
 V(d)=1-C(d)=\tfrac12\|f(\cdot+d)-f\|_1 .
```
Let $`A=\int f^2`$. The signed difference density is the autocorrelation $`\int f(x)f(x+d)\,dx`$, which is continuous at zero with value $`A`$ by $`L^2`$ translation continuity. In particular $`\Pr(|X-Y|<s)=2As+o(s)`$.

Apply the rank inequality to $`[s,W]`$. Choose a maximizer $`d_s\in[s,W]`$ of $`C`$, which exists by upper semicontinuity. Then
```math
 C(d_s)^2\ge 1-2As+o(s),\qquad V(d_s)\le As+o(s).
```
The shifts $`d_s`$ must tend to zero. Indeed any nonzero subsequential limit would have overlap one by upper semicontinuity, making a probability measure invariant under a nonzero translation, which is impossible (in particular for compact support). Since $`d_s\ge s`$,
```math
 \limsup_{s\downarrow0}\frac{\|f(\cdot+d_s)-f\|_1}{d_s}\le 2A.
```
For every smooth, compactly supported test function $`\phi`$ of sup norm at most one, integrate its backwards difference quotient against $`f`$. By change of variables the result is bounded in absolute value by this displayed quotient; as $`s\downarrow0`$ it converges to $`\int f\phi'`$. Therefore $`f`$ has distributional total variation $`\mathop{\mathrm{Var}}(f)\le2A`$. Equivalently the derivative is a finite signed measure of total variation at most $`2A`$ by the representation theorem for bounded functionals on $`C_0(\mathbb R)`$.

Now set $`M=\mathop{\mathrm{ess\,sup}} f`$, finite since $`f`$ is of bounded variation. A nonnegative BV density vanishing outside a bounded interval must rise from zero to its essential supremum and return to zero, so $`\mathop{\mathrm{Var}}(f)\ge2M`$. Also $`A\le M\int f=M`$. Combining gives
```math
 2M\le\mathop{\mathrm{Var}}(f)\le 2A\le 2M .
```
Equality $`A=M`$ says $`f`$ only takes the values $`0`$ and $`M`$ almost everywhere. Equality in variation says the positive set is an interval modulo null sets. For instance, two Lebesgue points of value $`M`$ separated by a Lebesgue point of value zero, along with exterior zero points, would give variation at least $`4M`$. The absence of such points means the interval between the essential endpoints is filled almost everywhere. Thus $`f`$ is uniform on an interval. Uniform laws attain the line rank inequality, so this does not exclude a uniform limit.

## Singular laws with a diffuse difference spectrum

Here “absolutely continuous” refers to Lebesgue measure on the real line. For a singular atomless line law $`\mu`$, fix a Lebesgue-null Borel set $`N`$ that carries $`\mu`$. By Fubini $`\mu(N+d)=0`$ for Lebesgue-almost every $`d`$. Hence $`C(d)=0`$ for Lebesgue-almost every $`d`$, since a common submeasure must be supported on the translate $`N+d`$ as well as be dominated by $`\mu`$. The overlap rank inequality implies that the absolute difference law assigns zero mass to $`\{d:C(d)=0\}`$: every compact subset has zero mass by that inequality, and the set is Borel by upper semicontinuity, so use inner regularity. The difference law is therefore singular as well. In particular a singular law with a nonzero absolutely continuous difference component cannot arise as an atomless compact line limit of these configurations.

The argument does not address all singular law differences, absolutely continuous densities outside $`L^2`$, mixed laws with atoms, non-line supports, or the unrestricted [Erdős #217](https://www.erdosproblems.com/217).
