# Mean oscillation of dyadic Salem trace discrepancies

Let $`\lambda`$ be a Salem number and $`q=2^s\ge4`$. Write $`Q_m`$ for the monic polynomial with roots $`z^m+z^{-m}`$, one for each inverse pair of conjugates of $`\lambda`$. Let $`D(x)`$ count the roots through $`x`$ of $`Q_{q/2}`$ minus those of $`Q_q`$. For a locally integrable real function $`f`$ put $`f_I=|I|^{-1}\int_I f`$ and use the global real-line seminorm
```math
                [f]_*=\sup_I |I|^{-1}\int_I |f-f_I|,
```
over bounded intervals. Then
```math
       [D]_*\le q/5000
       \quad\Longrightarrow\quad
       q\log\lambda>\frac{\exp(-160\pi)}{50000}.
```
In particular, a sequence of Salem numbers tending to one eventually has $`[D]_*>q/5000`$ at each fixed dyadic $`q`$. The criterion uses mean oscillation over intervals and permits large values on small sets. A simple jump of $`D`$ already gives $`[D]_*\ge1/2`$ on an interval centered on the jump, so these constants first give a potentially applicable sufficient test at $`q=4096`$.

## From the trace ratio to the Hilbert transform

Put $`b=\lambda^q+\lambda^{-q}=2\cosh(q\log\lambda)`$. If $`b>3`$ the claimed lower bound follows directly, so assume $`b\le3`$. Then $`D`$ is supported in $`I=[-3,3]`$. For $`W=Q_q/Q_{q/2}`$ and $`\log W`$ tending to zero at infinity, integration by parts gives
```math
 \log W(z)=-\int_{\mathbb R}\frac{D(y)}{z-y}\,dy,\qquad
 \log|W(x)|=-\pi\,\mathcal H D(x),\qquad
 \mathcal Hf(x)=\frac1\pi\,\mathop{\mathrm{p.v.}}\int_{\mathbb R}\frac{f(y)}{x-y}\,dy.
```
The boundary identity holds away from the finite jump set. The signed density constructed from the upper half-plane boundary value of $`\sqrt{z^2-4}\,W(z)^{2/q}`$ vanishes off $`I`$. Its total variation $`K`$ therefore satisfies
```math
 K\le \frac{\sqrt5}{2\pi}\int_I \exp\!\left(\frac{2\pi}{q}|\mathcal H D(x)|\right)\,dx,
 \qquad
 K>\frac{\log(1/(q\log\lambda))-\log(50000)}{16\pi}.
```
The first inequality uses $`|x^2-4|^{1/2}\le\sqrt5`$ on $`I`$. The second uses the integral moments and positive exterior jump of this signed measure. [Dyadic variation bound](a-uniform-spectral-gap-for-positive-integral-moment-measures.md#a-necessary-variation-bound-for-every-salem-number).

## Bounds for the real-line transform

Write $`M=[f]_*`$. On any interval $`J`$, recursively stop at the maximal dyadic subintervals where the average of $`|f-f_J|`$ exceeds $`2M`$, using each stopped interval's own mean upon restarting. The stopped children have combined length at most $`|J|/2`$. The immediate dyadic parent of each stopped child has average at most $`2M`$, so the child's mean differs from the reference mean by at most $`4M`$. Almost every point exits after finitely many generations by the length bound. A point exiting after $`r`$ stops satisfies $`|f-f_J|\le(4r+2)M`$ by Lebesgue differentiation, and this set has relative measure at most $`2^{-r}`$. Consequently
```math
 \frac1{|J|}\int_J |f-f_J|^2\le136 M^2,\qquad
 \frac1{|J|}\int_J
       \exp\!\left(\frac{\log2}{8M}|f-f_J|\right)
       \le\frac{2^{1/4}}{1-2^{-1/2}}<\frac92 .
```
Here $`\sum_{r\ge0}2^{-r}(4r+2)^2=136`$. When $`M=0`$ the function is constant almost everywhere. These are explicit forms of the John–Nirenberg estimates. [John and Nirenberg](https://doi.org/10.1002/cpa.3160140317).

For compactly supported bounded $`f`$ one has $`[\mathcal Hf]_*<60M`$ when $`M>0`$. To see this, on an arbitrary interval $`J`$ of length $`\ell`$ and center $`c`$, subtract the constant $`f_{2J}`$, where $`2J`$ has twice the length and the same center. The Hilbert transform is an isometry on $`L^2(\mathbb R)`$, so the mean absolute value on $`J`$ of the transform of $`(f-f_{2J})\mathbf1_{2J}`$ is at most $`\sqrt{272}M`$. [Hilbert transform isometry](https://www.maths.ox.ac.uk/system/files/media/CZO3.pdf).

For the part outside $`2J`$, subtract its transform's value at $`c`$, using symmetric limits at infinity. This subtracts a constant on $`J`$ and leaves an absolutely convergent integral. For $`x\in J`$ and $`y\in 2^{k+1}J\setminus2^kJ`$, $`k\ge1`$, the difference of kernels before division by $`\pi`$ is at most $`\ell/|y-c|^2\le 2^{2-2k}/\ell`$. Doubling an interval changes the mean of $`f`$ by at most $`2M`$. Hence the average of $`|f-f_{2J}|`$ on $`2^{k+1}J`$ is at most $`(1+2k)M`$. Summing the annular integrals gives a bound $`8M\sum_{k\ge1}2^{-k}(1+2k)/\pi=40M/\pi`$. Mean oscillation is at most twice the mean deviation from any fixed constant, and $`2(\sqrt{272}+40/\pi)<60`$.

## Anchoring the mean and bounding the variation

Take $`M=[D]_*`$ and $`J=[-6,6]`$. Since $`D`$ vanishes on half of $`J`$, $`|D_J|\le2M`$. The quadratic estimate above gives $`\int_J D^2\le12(136+4)M^2`$. The compact support of $`D`$ and the $`L^2`$ isometry now bound the actual mean of its principal-value transform:
```math
                  |(\mathcal H D)_I|
                   \le\|\mathcal H D\|_2/\sqrt6
                   =\|D\|_2/\sqrt6\le\sqrt{280}M<17M .
```
For $`M\le q/5000`$ one has $`(2\pi/q)[\mathcal H D]_*\le120\pi/5000<(\log2)/8`$. Applying the exponential estimate to $`\mathcal H D`$ on $`I`$ and restoring its mean gives
```math
             K\le\frac{\sqrt5}{2\pi}\,6\cdot\frac92
                          \exp(34\pi/5000)<10 .
```
The dyadic variation lower bound now proves the assertion. A degree-independent proof that a bounded dyadic index satisfies this mean oscillation condition for all sufficiently small Salem candidates remains open.
