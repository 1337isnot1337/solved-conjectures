# Short power traces dominated in convex order in every totally real trace signature

Let $`\alpha`$ be a reciprocal unit of degree $`2n`$ with $`0<H=\log M(\alpha)\le V`$, where $`V`$ is fixed. Assume that distinct conjugates have nontorsion quotients and that $`F=\mathbb Q(\alpha+\alpha^{-1})`$ is totally real. Put $`L=\log(3n)`$ and $`B=H/\log\max_\sigma|\sigma\alpha|`$. Thus $`B`$ measures how many times the largest expanding logarithm fits into the total, and is at most the number of expanding inverse pairs. Write $`C_j(z+z^{-1})=z^j+z^{-j}`$.

There is a native power $`x=C_j(\alpha+\alpha^{-1})`$ such that any totally real algebraic integer $`y`$ dominated by $`x`$ in convex order, other than a conjugate of $`x`$, satisfies
```math
 [F\mathbb Q(y):F]^{3/2} B \gg_V \frac{\sqrt n}{L^{46}}.
```
Domination uses the normalized distributions of conjugates and includes equality of their means. If $`\alpha`$ is primitive on its relative norm-one unit line, a second choice of power gives the stronger conclusion
```math
 [F\mathbb Q(y):F]\gg_V n^{1/3}/L^{28}
```
with no dependence on $`B`$. In either small-degree range below, a dominated value other than a conjugate has normalized logarithmic ideal denominator $`\gg 1/(dH L^{26})`$ for $`d=[F\mathbb Q(y):F]`$. Consequently the same statements hold for mixed outputs of positive unital normalized-trace-preserving maps on the generating order. In the native field, no other integral point lies in the convex hull of permutations of the conjugate vector when the corresponding small-degree condition holds. [Definitions and the Salem output-field argument](one-salem-trace-power-forces-a-large-output-degree-or-denominator.md).

## Selecting a power even when the input is itself a power

Take the primitive generator $`\eta`$ of the saturated multiplicative line of $`\alpha`$ in the relative norm-one units of $`E=\mathbb Q(\alpha)`$ over $`F`$. At least one quadratic place splits over the reals because $`H>0`$, so torsion is $`\{\pm1\}`$. Write $`\alpha=\pm\eta^r`$ with $`r\ge1`$. Degree preservation under powers gives $`\mathbb Q(\eta)=E`$ and the trace of $`\eta`$ generates $`F`$. For each of the $`R`$ exterior inverse pairs of $`\eta`$, let $`u_i`$ be its positive log radius. Put
```math
 h_*=\sum_i u_i=H/r,\qquad u=\max_i u_i,\qquad B=h_*/u.
```
The real conjugate estimate gives $`R\ll_V\sqrt{nL}`$, since the exterior roots are all real. Voutier gives $`h_*\gg L^{-3}`$. There are compact places for all sufficiently large $`n`$. [Number of real conjugates](the-real-field-generated-by-salem-numbers.md#real-conjugates-and-the-degree-of-a-second-real-conjugate). [Voutier's bound](https://arxiv.org/abs/1211.3110).

Let $`A_l`$ be the sum of the $`l`$th powers of the $`2n`$ primitive conjugates after reflecting each conjugate outside the circle into the disk by $`z\mapsto 1/\bar z`$. Write $`s_l=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(\eta^l+\eta^{-l})`$ and $`S(k)=2\sum_i\sinh(k u_i)`$. Then $`|s_l-A_l|\le S(l)`$ and $`s_k=A_k+S(k)`$ when $`k`$ is even. For $`1\le N\le n`$, the reflected logarithmic-energy inequality on the **primitive** roots gives
```math
 \sum_{l\le N}|A_l|^2\ll_V n N L .
```
Here and below this sum begins at one. Smooth at $`1-1/(2n)`$, whose powers up to $`n`$ are bounded below, and multiply the bound for the weighted sum $`\sum |A_l|^2/l`$ by $`N`$. The cost in this application comes from the original height $`h_*`$, independent of the length of the window. [Smoothed discriminant energy](two-moments-of-a-positive-mixture-in-every-reciprocal-signature.md#reflected-roots-and-the-trace-upper-bound).

Set $`T=C_V\sqrt{rn}L^2/u`$, $`W=\lceil (4V+4)/u\rceil`$, and let $`k_0`$ be the first primitive index with $`S(k_0)\ge T`$. We have $`W\ge4r`$, $`W\asymp_V1/u`$, $`k_0/W\ll_V L`$, and $`k_0+W\lt n`$ for sufficiently large degree. Indeed $`S(k)\ge2\sinh(ku)`$, $`u=h_*/B\gg 1/(L^3\sqrt{nL})`$, and all the quantities defining $`T`$ are polynomially bounded in $`n`$. On the other hand, convexity gives $`S(k)\le2B\sinh(ku)`$. Since $`T/B\gg_V\sqrt n L^2`$, we have $`k_0u\gg L`$ and $`k_0-W>0`$. The ratio of $`S`$ at two consecutive indices near $`k_0`$ is bounded by $`\exp(O(u+1/k_0))`$ (use $`v\coth(kv)\le v+1/k`$ in the logarithmic derivative of each summand). Consequently $`S(k)\asymp_V T`$ throughout $`[k_0-W,k_0+W]`$.

Terms with $`u_i\le u/4`$ contribute at most $`8B\sinh(ku/4)\ll_V B T^{1/4}=o(T)`$ throughout that interval, using convexity and $`e^{ku}\ll_V T`$. For the last little-oh use $`B\le n`$ and $`T\gg_V B\sqrt n`$. Every remaining summand gains a proportion at least $`1-e^{-u/4}\gg_V u`$ in one step measured against its value at the later step. Thus $`S(k)-S(k-1)\gg_V uT`$ in the interval.

Average over multiples $`k`$ of $`2r`$ in $`[k_0,k_0+W]`$. There are $`\gg W/r`$ such indices. The energy estimate and $`\sum_{m\ge0}(1+m)^{-2}\lt\infty`$ give
```math
 \mathrm{mean}_k\,\sum_{m=0}^{k-1}\frac{|A_{k-m}|^2}{(1+m)^2}
 \ll_V rnL^2 .
```
Indeed a fixed positive index is charged at most the full sum of these weights before division by the number of candidates. Outside a fraction $`O_V(L^{-2})`$ of candidates, all the errors are less than a sufficiently small fixed multiple of $`uT(1+m)`$, by Markov's inequality. For $`1\le m\le W`$ the gain $`S(k)-S(k-m)`$ beats both errors. For $`m>W`$ the gain is $`\gg_V T`$ already, whereas each error is at most $`O_V(\sqrt{n(k_0+W)L})=o(T)`$ by the same energy estimate. Thus a good candidate satisfies
```math
 0\lt s_k,\qquad |s_l|\lt s_k\quad(1\le l\lt k),\qquad s_k\ll_V T .
```
This is a record against all earlier primitive powers. Its index is a multiple of $`2r`$, so the input is an actual even power in the prescribed native order.

## From the record to an output field

At that index $`k`$ the total excess above 2 of the real trace vector, divided by $`n`$, is $`\rho=n^{-1}\sum_i(2\cosh(k u_i)-2)`$. It differs from $`S(k)/n`$ by at most $`2R/n=o(T/n)`$. In particular
```math
 \rho\asymp_V T/n\ll_V B L^{13/2}/\sqrt n .
```
Here $`\sqrt r/u=B\sqrt r/h_*\ll_V B L^{9/2}`$. Under $`d^{3/2}B\le \sqrt n/L^{46}`$ this excess tends to zero.

The angular discrepancy of the compact sites at any positive power $`l\le k_0+W`$ is
```math
 D_l\ll_V L\sqrt{B/n}+R L/n .
```
Apply the reflected energy bound to the polynomial of $`\eta^l`$, of unchanged degree and logarithmic measure $`l h_*\ll_V B L`$. The phase replacement costs at most $`2R/n`$ in each Fourier moment. Cauchy–Schwarz and Erdős–Turán give the display; omitting the noncompact pairs costs at most $`R/n`$ in the interval masses. In this range $`D_l=o(\rho^{1/3})`$, as follows from $`\rho\gg_V B L^2/\sqrt n`$, $`B\le R\ll_V\sqrt{nL}`$. The one-spike tangent majorant at $`2+\rho^{2/3}`$ works unchanged with multiple expanding sites: their contribution before multiplication by the slope is $`\rho+O(\rho^{2/3}R/n)`$, and the compact portion is $`O(\rho+\rho^{2/3}D_k)`$. Thus every dominated output has mean inverse-pair log radius $`O_V(\rho^{2/3})`$. [Convex majorant and interval estimate](one-salem-trace-power-forces-a-large-output-degree-or-denominator.md#the-sharp-cost-of-spreading-one-expanding-conjugate).

For an output $`y`$ let $`\beta+\beta^{-1}=y`$. As in the Salem proof, torsion would give $`[\mathbb Q(y):\mathbb Q]\ll dH^2 L^{26}`$ by the proper-subfield bound and abelian descent. Its nonzero normalized trace $`s_k/n\ll_V\rho`$ is too small, since $`dH^2L^{26}\rho=o(1)`$. If $`\beta`$ depends multiplicatively on $`\eta`$, the real lifts above a noncompact conjugate of $`\eta`$ differ only by sign. A sign pair would force a zero rational trace. Therefore $`\beta\in E`$, and a compact place forces its relative norm to be one. By saturation on this line $`\beta=\pm\eta^{\pm l}`$ for some $`l\ge1`$. The maximum absolute coordinate of the native input is unique: two real exterior roots of equal absolute value would agree up to sign, contradicting the torsion-quotient hypothesis, which passes to the primitive generator. If equality at this maximum occurs for a dominated value, it is a conjugate of the native input (the negative extreme is outside the even input interval). Otherwise $`l<k`$, contradicting the strict record. For the independent pair $`(\alpha,\beta)`$ of joint degree at most $`4nd`$, Pontreau forces $`h(\beta)\gg1/(dH L^{26})`$. The archimedean contribution satisfies $`dH L^{26}\rho^{2/3}\ll_V d B^{2/3} n^{-1/3}L^{26+13/3}=o(1)`$ under the cutoff. Subtraction in the exact denominator-height identity proves both the stated ideal and degree bounds. [External-field descent and the normalized denominator identity](one-salem-trace-power-forces-a-large-output-degree-or-denominator.md#applying-the-bound-at-a-strict-trace-record).

## A primitive generator

Suppose $`r=1`$. Choose the generator to be the native unit itself in this case. Use instead $`T_0=C_V\sqrt n L^2`$, with $`W`$ as above and the first $`k_0`$ for which $`S(k_0)\ge T_0`$. We still have $`k_0+W\ll_V L/u`$ and $`k_0u\to\infty`$, since $`T_0/B\gg_V L^{3/2}`$. The same logarithmic derivative bound gives $`S(k)\asymp_V T_0`$ on $`[k_0,k_0+W]`$. Averaging the squared reflected error over just the even candidates there gives $`\mathrm{mean}|A_k|^2\ll_V nL^2`$. Some even power therefore has ordinary trace in the interval $`0<|s_k|\le C'_V\sqrt n L^2`$, for a sufficiently large fixed constant.

Take the **first** positive index $`j`$ satisfying that last double inequality, allowing either parity. Every earlier ordinary trace is either zero or has larger absolute value than the chosen ceiling. Thus none can equal $`\pm s_j`$. The total radial variation from reflection is at most $`S(j)\le S(k)\ll_V\sqrt n L^2`$. The input may have a negative exterior value when $`j`$ is odd. Use the sum of the two positive tangent majorants, one at each endpoint $`\pm2`$, with window width $`\rho_0^{2/3}`$, where $`\rho_0=C''_V L^2/\sqrt n`$ bounds the combined normalized excess. The discrepancy bound above gives $`D_j=o(\rho_0^{1/3})`$, even at the maximum allowed $`B\ll_V\sqrt{nL}`$. Both compact endpoint contributions and the exterior contributions give mean inverse-pair log radius $`O_V(\rho_0^{2/3})`$ for every dominated output. The strict support conclusion for a nonconjugate output still applies: the unique largest absolute coordinate has its sign at one end of the native interval, and the opposite sign of that absolute size lies outside it.

If $`d\le n^{1/3}/L^{28}`$, then $`dH L^{26}\rho_0^{2/3}=o(1)`$ and $`dH^2L^{26}|s_j|/n=o(1)`$. The same nonzero trace excludes torsion and the same dependence argument would give a smaller power matching $`\pm s_j`$. The choice of $`j`$ excludes this. Pontreau and the height identity give the claimed lower bound on the normalized denominator of any other dominated output and exclude its integrality. This primitive choice of power is independent of the target and its degree. It is available on the full maximal order even if the original generating unit was not primitive.

Neither degree bound asserts a second native integral point. To use this convex region to prove a Mahler gap one would need to force such a point, or an integral dominated value of sufficiently small relative degree, on every proposed counterexample.

With the native embedding fixed in an algebraic closure, even a distinct conjugate of the selected trace has $`d\gg_V n/L^{26}`$. The two trace fields then belong to distinct inverse pairs of $`\alpha`$, whose lifts are independent and have joint degree at most $`4nd`$. This is the same two-height bound used above. Thus the native algebraic number is the unique integral dominated value in either small relative-degree range.
