# The singular-value count as the probe approaches one

Let $`D e_l=w(l)e_{xl}`$ in the Fourier basis of $`\mathbb F_p`$, where $`w(l)=\cos^2(\pi l/p)`$. This is the difference of two fair binary affine walks with the same multiplier $`x`$. Write $`N_r(s)`$ for the number of singular values at most $`s`$ of $`rI-D`$ on the nonconstant frequencies. Write $`U_m`$ for the forward shift on a path with $`m`$ sites and a zero outgoing edge at its end. Put $`s_m(r)=s_{\min}(rI-U_m)`$.

Let $`x`$ have order $`q>\sqrt p`$ and be the reduction of a nontorsion algebraic unit of degree $`d`$ and logarithmic Mahler measure $`0<H\le H_0`$, where $`H_0`$ is fixed. Put $`Q=\ln p`$. Allow the unit, its reduction and the real probe $`0<r\le1`$ to vary with the prime. If $`d\ln(2Q)=o(Q)`$ and $`r\to1`$, then for **every** sequence of such primes and each fixed $`b>0`$,
```math
 m=\lfloor bQ/H\rfloor,\qquad
 \frac{\ln(1+N_r(s_m(r)))}{Q}\ \longrightarrow\ (1-b)_+ .                 \tag{1}
```
At $`r=1`$ the threshold is $`2\sin(\pi/(4m+2))\sim\pi/(2m)`$. At a fixed unit, for example, $`N_1(c/Q)`$ has logarithmic exponent $`(1-\pi H/(2c))_+`$ for each fixed $`c>0`$, using $`\ln(1+N)`$ when the count can vanish. For the unrestricted prime-field problem, a uniform power saving at *any single prescribed* $`c/Q`$ is equivalent to Lehmer's conjecture.

## Two finite path estimates

All operator norms below are Euclidean. On a multiplicative frequency orbit put $`F_j(l)=\prod_{i<j}w(x^i l)`$. For a positive integer $`T`$ and $`0<\eta<1`$, delete the outgoing edge of every nonzero start with $`F_T(l)>\eta`$. This changes the shift by rank at most the number of deletions. The remaining weighted shift $`A`$ is a contraction with $`\|A^T\|\le\eta`$. For $`\Delta=(I-A^*A)^{1/2}`$ put
```math
 Vv=(\Delta v,\Delta Av,\ldots,\Delta A^{T-1}v).
```
The squared norm telescopes to $`\|v\|^2-\|A^Tv\|^2`$. The difference between $`VAv`$ and the backward path shift of $`Vv`$ has only the final coordinate $`\Delta A^T v`$, of norm at most $`\eta\|v\|`$. Since the backward shift on these vector-valued coordinates has the same least singular value at the probe as the scalar forward shift, one obtains
```math
 \|(rI-A)v\|\ge
     \big[s_T(r)\sqrt{1-\eta^2}-\eta\big]\|v\|.                           \tag{2}
```
Whenever the bracket is greater than a threshold $`s`$, the original count $`N_r(s)`$ is no greater than the number of deletions. Indeed, a larger low singular subspace would meet the kernel of the change to the shift nontrivially.

The inverse path matrix has entries $`r^{-1-i+j}`$ for $`i\ge j`$ and zero otherwise, with indices from zero. Thus $`s_T(r)\ge r^T/T`$. At $`r=1`$ the eigenvalue equation for $`(I-U_T)^*(I-U_T)`$ is the second difference with left value $`v_{-1}=0`$ and right value $`v_T=v_{T-1}`$. The first sine wave has angle $`\pi/(2T+1)`$, giving the exact threshold above. For $`T/m\to a`$ with $`0<a<1`$, $`m\to\infty`$ and $`r\to1`$, the ratio $`s_m(r)/s_T(r)`$ stays bounded strictly below one. To check this put $`g=-\ln r`$. If $`gm\to\infty`$, compare the first $`T`$ input sites and the last $`T`$ output sites in the positive inverse kernel. They dominate $`r^{-(m-T)}(rI-U_T)^{-1}`$ entrywise. If $`gm\to u<\infty`$, embed the inverse matrix divided by $`m`$ as a step kernel on the unit square. Its kernel converges in squared integral to $`e^{u(v-z)}\mathbf{1}_{v\ge z}`$, so its norm converges to the corresponding integral operator norm. The length-$`T`$ limit has parameter $`au`$, and its kernel is bounded above by the length-$`m`$ limit. This bounds the limsup of the ratio by $`a`$ in this case. Subsequences give the stated separation.

## Counting deletions before the saturation time

For each fixed $`0<h<1`$ put $`T=\lfloor hQ/H\rfloor`$ and $`\eta=s_T(r)/T^2`$. Then
```math
          \#\{l:F_T(l)>\eta\}\ \le\ \exp[(1-h+o(1))Q].                    \tag{3}
```
Here are the parameter details of the finite Gaussian estimate used for this bound. Take $`t=HL`$ where $`L\to\infty`$ sufficiently slowly that $`L(g+\ln T/T)\to0`$ and $`L\le\ln(2Q)`$. Take an integer $`k=\max(1,\lceil1/(2H)\rceil)`$, so $`1/2\le kH\le1/2+H_0`$. For $`\sigma^2=tk/2`$ and $`Z(v)=\sum_{a\in\mathbb Z}e^{-a^2/(2v^2)}`$ the reflected Gaussian moment bound has rate
```math
 \gamma=k^{-1}\ln\frac{Z(\sigma)}{Z(\sigma e^{-kH})}
           =(1-o(1))H .
```
The last equality follows by Poisson summation since $`\sigma^2\asymp_{H_0}L`$. In the native torus the estimate gives $`\mathbb E F_T^t\le e^{-\gamma T}`$: bound each cosine square by $`e^{-\pi^2\|\cdot\|^2}`$, group the power classes over the field of an appropriate power, and apply Hölder with exponent $`k`$. For the finite-field mean, truncate the Gaussian digits at $`\lceil Q^2\rceil`$ by moving the tails to zero. The relative error per digit is $`O(e^{-Q})`$ since $`\sigma^2=O_{H_0}(\ln(2Q))`$. Every Fourier test in a group then transfers from the integral unit to its residue because a nonzero native difference has absolute integral norm at most $`(T\lceil Q^2\rceil)^d e^{TH}<p`$. Indeed $`TH\le hQ`$, while $`d\ln(2Q)=o(Q)`$ and Dobrowolski's bound gives $`1/H\ll(\ln(2Q))^3`$. This proves $`p^{-1}\sum_l F_T(l)^t\le (1+o(1))e^{-\gamma T}`$. Finally, $`\ln(1/\eta)\le gT+3\ln T`$, so Markov's inequality costs $`o(HT)`$ in the exponent. This gives (3). [Gaussian power-class calculation and the finite digit transfer](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#gaussian-tests-that-transfer-at-each-prime)

Choose $`0<h<\min(b,1)`$. By path separation, the bracket in (2) at this choice of $`T,\eta`$ is eventually greater than $`s_m(r)`$. Equations (2) and (3), followed by $`h\uparrow\min(b,1)`$, give the required upper exponent.

## Packing trial vectors and the unit probe

For $`0<b<h<1`$ take $`T=\lfloor hQ/H\rfloor`$. At least $`p(c/(Td))^d e^{-TH}=\exp[(1-h+o(1))Q]`$ starts, up to the integer rounding of this lower bound, have every one of their first $`T`$ phases within $`1/T`$ of an integer. This follows by applying the trace-dual lattice box estimate to the given reduction. On such a block $`1-O(1/T)\le F_i(l)\le1`$ for $`0\le i\le T`$. [Trace boxes at every reduction](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#the-starts-with-uniformly-small-phases)

Take a unit minimizing vector $`z`$ for $`rI-U_T`$ and use the entries $`F_i(l)z_i`$ on this block. In rows $`0`$ through $`T-1`$ the residual is the corresponding path residual multiplied by $`F_i(l)`$. From the last site continue the vector forwards by the homogeneous recurrence $`r f_{i+1}=w(x^i l)f_i`$ for another $`J`$ sites, then cut it off. At large primes one may choose $`J=p^{o(1)}`$ with $`J\ge 10T`$, $`T+J+2<q`$ and $`F_J(y)\le(3/4)^J`$ for every nonzero start $`y`$. This uses the short multiplicative progression bound, then rounds up to a multiple of its uniform contraction length. Thus the one remaining terminal residual is at most $`((3/4)/r)^J=o(s_T(r))`$, by $`s_T(r)\ge r^T/T`$ and $`r\to1`$. The full vector has norm at least $`1-O(1/T)`$. Select disjoint expanded intervals of sites including the output edges, losing at most a factor $`2(T+J+2)+1=p^{o(1)}`$. On their span the norm ratio is at most $`(1+o(1))s_T(r)<s_m(r)`$. Letting $`h\downarrow b`$ gives the lower exponent in (1). For $`b\ge1`$ the lower exponent zero follows from adding one to the count. [Uniform contraction on multiplicative orbits](how-completed-excursions-count-small-singular-values-of-the-affine-walk.md#the-count-at-logarithmic-height)

For the equivalence fix $`c>0`$ and use $`r=1`$. Under Lehmer the ordinary binary sums at $`n=\lceil\log_2p\rceil`$ have at least $`p^\delta`$ different values uniformly at high order. By Sauer's inequality there are at least $`c_\delta Q`$ sites with distinct binary sums. At $`T=\lfloor aQ\rfloor`$ for any fixed $`a>0`$ there are still $`\gg_{a,\delta}Q`$ such sites, by dividing the first $`n`$ sites into a bounded number of intervals and rescaling a largest piece. Choose $`a`$ so small that $`s_T(1)>4c/Q`$ eventually. Take $`\eta=s_T(1)/T^2`$, which is larger than $`(3/4)^T/2`$ for all large primes. The Riesz product count using the dissociated sites bounds the deletions by $`p^{1-\epsilon}`$ for some $`\epsilon>0`$. Inequality (2) gives that bound on $`N_1(c/Q)`$. Conversely, if Lehmer fails, fix a nontorsion unit with $`H`$ arbitrarily small. Its high-order reductions occur on a positive upper-density set of primes, and (1) gives exponent $`1-\pi H/(2c)`$ when $`\pi H<2c`$. This contradicts every proposed fixed saving by choosing $`H`$ small enough. The same equivalence holds if the saving is required on a density-one prime set. The uniform bound at this unit probe remains open. [Original-width growth and the Riesz estimate](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md) · [High-order reductions of each fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## Any probe angle and the punctured graph

Equation (1) is uniform in the argument of the probe. If $`z=re^{i\theta}`$, diagonal conjugation by successive unit phases gives the same path threshold $`s_m(r)`$. In (2) use the same defect embedding with $`zI-A`$. The deleted edges and their number are independent of $`\theta`$. In the lower bound choose the minimizing vector for $`zI-U_T`$ and continue the homogeneous recurrence with $`z`$. Its norm and the bound on the terminal residual are unchanged. In particular at $`r=1`$ an arbitrary choice of angle at each prime gives the same limiting count.

These conclusions include the principal submatrix obtained by deleting the physical state zero. More generally, delete any fixed number $`h`$ of physical states and extend the resulting matrix by zero on those states. Its difference from $`D`$ has rank at most $`2h`$ by deleting the associated rows, then the columns. Hence the two full singular-value counts at each threshold differ by at most $`2h`$. Restoring the constant Fourier mode in the original operator costs at most one in the count, and for large primes $`s_m(r)<r`$, so the $`h`$ zeroed coordinates give no values below the threshold of the punctured operator. A bounded difference of counts preserves the limit in (1) and the fixed-power criterion.
