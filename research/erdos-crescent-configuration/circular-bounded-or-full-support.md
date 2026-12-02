# Circle limits: bounded density or full-support singularity

**Erdős #217, issue #1188. Partial obstruction.** An atomless circle-supported weak limit of normalized planar general-position crescents has either a bounded angular density, or is purely singular with full support on the circle. Every singular survivor satisfies $`M(s)=o(s\log(1/s))`$ for its maximal mass in an arc of length $`s`$. In particular the zero-floor classification in [circular period rigidity](circular-period-rigidity.md) applies to every absolutely continuous candidate, without an $`L^2`$ assumption.

## Unbounded density cannot coexist with any absolutely continuous mass

As in [circular full dimension](circular-full-dimension.md), quotient by the exact rotation periods and normalize its circumference to one. Denote the resulting atomless law by $`\nu`$. The cap is $`C(t)=1-\mathop{\mathrm{TV}}(\nu,T_t\nu)`$, the maximal $`s`$-arc mass is $`M(s)`$, and $`Q(s)=\Pr(\mathop{\mathrm{dist}}(X,Y)<s)`$ for independent $`X,Y`$ of law $`\nu`$. The finite quotient preserves the overlap inequality and preserves absolute continuity, essential boundedness and singularity under the invariant uniform lift. Uniform measure on the whole circle may be handled separately.

Suppose no bounded angular density exists. The preceding checkpoint proves $`M(s)/s\to\infty`$ and shows that the forward $`s`$-arc mass based at $`X`$, divided by $`M(s)`$, tends to one in $`L^1(d\nu(X))`$. At Lebesgue-almost every $`x`$, the mass of that arc is $`O_x(s)`$ by Lebesgue differentiation of the finite measure $`\nu`$ (the singular part has derivative zero). This holds for $`\nu_{\rm ac}`$-almost every $`x`$ as well. On that component the same normalized arc mass tends to zero pointwise. Bounded convergence on the component contradicts the $`L^1(d\nu)`$ assertion unless $`\nu_{\rm ac}`$ has mass zero. Thus the unbounded branch is purely singular.

## A two-sided concentration recurrence

Let $`m(s)`$ denote the least mass of an arc of length $`s`$, distinct from the maximal mass $`M(s)`$. Both functions are nondecreasing. The interval endpoint identity in the previous checkpoint gives the sharper bound $`1-C(t)\ge M(t)-m(t)`$. Let $`t_s\in[s,1/2]`$ maximize $`C`$, and put $`c(s)=C(t_s)`$. The previous checkpoint gives $`t_s\to0`$, $`c(s)\to1`$ and $`Q(s)\le 2M(s)`$. In fact $`t_s<2s`$ for all sufficiently small $`s`$. Otherwise, along a sequence with $`t_s\ge2s`$, we would have
```math
 2M(s)\ \ge\ Q(s)\ \ge\ (1+c(s))[M(t_s)-m(t_s)]
 \ \ge\ (2-o(1)) M(2s),
```
using $`m(t_s)\le t_s=o(M(t_s))`$. This is incompatible with $`M(2s)/M(s)\to2`$.

Moreover, $`Q(s)\ge1-c(s)^2`$ implies $`1-c(s)\le 2M(s)`$. By $`t_s\ge s`$, $`t_s<2s`$, and the sharpened overlap bound,
```math
 Q(s)\ \ge\ (1+c(s))[M(s)-m(2s)]
 \ \ge\ 2M(s)-2m(2s)-2M(s)^2 .
```
Since $`Q(s)\le M(2s)`$, the maximal mass per unit length $`A(s)=M(s)/s`$ therefore satisfies
```math
              0\le A(s)-A(2s)
                    \le \frac{2m(2s)}s+\frac{2M(s)^2}s .       \tag{1}
```
The lower bound is subadditivity. The last summand on the right is summable along posterior dyadic scales toward zero, because the previous checkpoint supplies $`M(s)=O(s^{3/4})`$.

## Gaps and the logarithmic bound

If the support has a gap, $`m(2s)=0`$ for all sufficiently small $`s`$. Summing (1) from a fixed small scale through its successive halvings then bounds $`A(s)`$ at all dyadic scales. Monotonicity of $`M`$ extends the bound to the intermediate scales, contrary to $`A(s)\to\infty`$. Hence a singular survivor has full support on the quotient circle, and so on the original circle by uniform lifting.

For a singular law, fix any Lebesgue differentiation point at which the density is zero. The centered arc of length $`s`$ there has mass $`o(s)`$, so $`m(s)=o(s)`$. The sum of the first term of (1) over $`k`$ halvings is $`o(k)`$ by Cesàro averaging; the sum of the second term stays bounded. We get $`A(s)=o(\log(1/s))`$, first on the dyadic scales and then on intermediate scales by monotonicity of $`M`$. It follows in particular that the law assigns zero mass to any set of finite Hausdorff measure for the gauge $`s\log(1/s)`$, by summing the arc estimates over covers with maximum diameter tending to zero.

Thus among atomless angular laws the singular branch is forced to be full support and cannot concentrate faster than this near-linear gauge. Together with [the difference-law obstruction](circular-singular-dichotomy.md), it must also have singular signed differences. These restrictions do not yet exclude all singular full-support laws or the surviving bounded densities. The argument does not produce a planar crescent or resolve the general conjecture.
