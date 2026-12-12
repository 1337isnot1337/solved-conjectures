# The prime-circle Laplacian for uniform positive plastic expansions of one

Let $`q`$ be the reciprocal of the plastic number and $`Q(T)=1-T^2-T^3`$ its vanishing polynomial. Choose uniformly from all width-$`n`$ ordinary binary words $`F`$ with $`F(q)=1`$. Write $`Z_n`$ for their number, $`\mu`$ for the law of $`F(y)`$ at $`y\in\mathbb F_p^\times`$, and $`m(\xi)=\mathbb E\exp(2\pi i\xi F(y)/p)`$ for its Fourier coefficient. The law of the difference of two independent readings has Fourier coefficient $`|m(\xi)|^2`$. Use $`\|z/p\|`$ for the circular distance of $`z/p`$ to the nearest integer. Put
```math
  v_j=\|\xi Q(y)y^j/p\|^2,\qquad
  H(\xi)= Z_n^{-1} v_0+\sum_{j=1}^{n-4}v_j .
```

At every sufficiently large width, every prime, every nonzero multiplier and every frequency, there are absolute constants $`c,C>0`$ such that
```math
      |m(\xi)|\le \exp(-cH(\xi)),\qquad
      c\min(1,H(\xi))\le 1-|m(\xi)|^2\le C\min(1,H(\xi)).
      \tag{1}
```
The factor on the first site records the individual probability of the constant word one. Other sites have constant weight, including those within bounded distance of the two ends.

Thus the relevant additive graph on the prime circle has symmetric steps $`\pm Q(y)y^j`$ for $`0\le j\le n-4`$. Give the first pair weight $`1/Z_n`$ and the others weight one. Its unnormalized Laplacian $`L`$ has eigenvalues $`\sum_j w_j(1-\cos(2\pi\xi Q(y)y^j/p))`$, comparable to $`H(\xi)`$ by absolute constants. If $`P`$ is convolution by the difference of two independent accepting paths, the positive operators $`I-P`$ and $`\min(I,L)`$ are comparable in quadratic form on **every** Fourier mode. Here $`\min(I,L)`$ caps each Laplacian eigenvalue at one. The path law comes from the finite labeled graph accepting the positive representations of one; (1) identifies an explicit additive graph for its almost-invariant characters. [Fixed graph and its exact transition table](how-many-prime-readings-of-positive-representations-of-one-detect-lehmer.md#the-fixed-graph-of-positive-binary-representations)

## Cancellation from a five-step replacement

Use the 12-state strongly connected primitive core of the 13-state table in the linked note. It starts in state $`A`$, of residual one. The core has Perron eigenvalue $`\rho>1`$; the only exit to the absorbing zero state is the one-bit edge from $`A`$. Every accepted path therefore consists of a core bridge $`A\to A`$ of some length $`\ell\le n-1`$, its exit, and zeros. Since the core matrix is primitive, $`Z_n\asymp\rho^n`$. The probability of $`\ell=n-1`$ is bounded below by a positive constant for large $`n`$, and $`\Pr(\ell=n-1-d)\ll\rho^{-d}`$.

For $`g=10`$ any core state admits a $`g`$-step path to $`A`$, and $`A`$ has a $`g`$-step path to every core state, as checked by powering the table. Two five-step core loops at $`A`$ have occupied sites $`\{1\}`$ and $`\{3,4\}`$. Indeed $`q+q^5=q^3+q^4+q^5=1`$. Their polynomial difference is $`TQ(T)`$. For any pair of boundary states, the $`b=2g+5`$-step paths between them therefore include two options differing by $`T^{g+1}Q(T)`$, with identical connecting paths at the ends. Each option has conditional probability at least $`2^{-b}`$ under the uniform bridge. In a block starting at site $`s`$ the magnitude of the conditional characteristic function is at most $`\exp(-c_1 v_{s+g+1})`$. Indeed the two equal-weight phases differ by angle $`2\pi\xi Q(y)y^{s+g+1}/p`$, and $`1-|\cos(\pi x)|\gg\|x\|^2`$.

Within a uniform core bridge, conditioning on the boundary states of disjoint blocks makes their interiors independent and uniform. For a bridge of length $`\ell`$ partition the admissible block starts $`0\le s\le\ell-b`$ by their residue modulo $`b`$ and take the class with maximum sum of $`v_{s+g+1}`$. Each class consists of disjoint blocks. The conditional characteristic function of the entire bridge, also after removing the state conditioning, has magnitude at most $`\exp(-c_2 E_\ell)`$, where $`E_\ell=\sum_{g+1\le j\le\ell-g-4}v_j`$, with empty sum zero.

For $`E=E_{n-1}`$, omitting the final $`d`$ positions loses at most $`d/4`$. Shrink $`c_2`$ if needed so $`e^{c_2/4}<\rho`$. Averaging over the exit time gives $`|m(\xi)|\le C_0\exp(-c_2 E)`$ by the geometric tail. The bridge with $`\ell=n-1`$ also gives $`1-|m(\xi)|\gg 1-\exp(-c_2 E)`$ by its positive probability. Together these inequalities give $`|m(\xi)|\le\exp(-c_3 E)`$ with unit prefactor, treating bounded and large $`E`$ separately.

## The finitely many boundary sites

For each $`1\le j\le10`$ there is a core prefix of length $`j`$ reaching a state at which two four-bit strings $`1a00`$ and $`0a11`$, $`a\in\{0,1\}`$, end at the same core state. By the table one may use $`B`$ at $`j=1`$, $`C`$ at $`j=2`$, $`G`$ at $`j=3`$, and $`C`$ for $`4\le j\le10`$. The middle bit $`a`$ is respectively $`0,0,1`$ at $`B,C,G`$. The two options differ by $`T^j Q(T)`$. Their identical continuations from a core state to the accepting state pair a positive fraction of all full words, by Perron growth and the fixed prefix length. This gives $`1-|m(\xi)|\gg v_j`$ at each of these first sites.

For the boundedly many $`j\le n-4`$ omitted near the right end, the core has $`\gg\rho^j`$ prefixes taking $`A`$ to $`A`$. Append either $`1000`$ or $`0011`$ and pad by zeros. Both continuations are accepted, and the phase difference is again governed by $`v_j`$. Since $`n-j`$ is bounded, these pairs give $`1-|m(\xi)|\gg v_j`$. Finally at site zero the same two words padded by zeros each have weight exactly $`1/Z_n`$, giving $`1-|m(\xi)|\gg v_0/Z_n`$. Taking a geometric mean of the finitely many exponential bounds and the interior one proves the magnitude upper bound in (1), and hence the lower estimate on $`1-|m|^2`$.

## Quadratic upper bound on the loss of a Fourier mode

For an accepted word write $`D=(F-1)/Q`$. It is an integral polynomial of degree at most $`n-4`$ by the minimal polynomial of $`q`$. Its constant coefficient is $`D_0=F_0-1`$, which is $`-1`$ except for the constant word. Thus $`\mathop{\mathrm{Var}}D_0\le1/Z_n`$.

The covariance matrices of the digit vectors of uniform accepted words are bounded as operators on $`\ell^2`$, uniformly in $`n`$. To verify this, let $`M=M_0+M_1`$ be the full 13-state adjacency matrix with digit matrices $`M_b`$. Its Perron eigenvalue $`\rho`$ is simple and strictly dominates all other eigenvalue moduli, since the extra absorbing component has eigenvalue one. Hence $`\rho^{-l}M^l=vw^\top+O(\gamma^l)`$ for some $`0<\gamma<1`$ and a fixed rank-one projection $`vw^\top`$. For two bits at sites $`i<j`$, insert this expansion for the intervening $`l=j-i-1`$ steps in the four counts obtained by specifying or leaving free either bit. In the rank-one terms the two-site count times the unrestricted count equals the product of the one-site counts. Each count changes by $`O(\rho^n\gamma^l)`$, uniformly in the site positions, and $`Z_n\gg\rho^n`$. This proves $`|\mathop{\mathrm{Cov}}(F_i,F_j)|\ll\gamma^{j-i-1}`$. Summing the rows gives the operator bound.

The roots of $`Q`$ avoid the unit circle. The Laurent coefficients of $`1/Q`$ on an annulus containing that circle are therefore absolutely summable, with exponential decay at both ends. Convolution with these coefficients recovers $`D`$ from $`F-1`$. Consequently for all deterministic real coefficients $`a_j`$ one has $`\mathop{\mathrm{Var}}(\sum_{j\ge1}a_j D_j)\le C\sum_{j\ge1}a_j^2`$ by the digit covariance bound and the $`\ell^2`$ convolution estimate. Choose $`a_j`$ as the signed centered fractional parts of $`\xi Q(y)y^j/p`$. By integrality of the $`D_j`$, the Fourier phase of $`F(y)`$ is, up to a fixed scalar phase, $`2\pi\sum_j a_jD_j`$ modulo $`2\pi`$. The separate variance estimate at $`j=0`$ and the preceding bound imply that this real lift divided by $`2\pi`$ has variance $`O(H(\xi))`$. For an independent copy, $`1-\cos z\le z^2/2`$ now gives the upper bound on $`1-|m|^2`$ in (1).

## Required count of low eigenvalues

At $`n=\lfloor\log_2p\rfloor`$ use the forward graph if $`Q(y)\ne0`$, and the reversed evaluation at $`y^{-1}`$ otherwise. The exceptional switch cannot occur in both orientations at order above six, by the two reciprocal cubic equations. The ordinary support, and the size of a largest dissociated power sublist, are invariant under reversing the powers and multiplying them all by a common nonzero scalar. A dissociated list has no nonzero signed relation.

Lehmer's conjecture is equivalent to the existence of constants $`a,b>0`$ such that the **proportion** of Fourier modes with $`H(\xi)\le an`$ is at most $`e^{-bn}`$ uniformly for all the required high-order multipliers on a density-one set of primes. In one direction the ordinary exponential support gives at least $`\delta n`$ dissociated sites for a fixed $`\delta>0`$, by the standard shattering estimate for lexicographically first binary representatives. Discard the boundedly many boundary sites and scale by the nonzero $`Q(y)`$. For the remaining dissociated generators $`u_i`$, expansion of the product gives
```math
                \mathbb E_\xi\prod_i(1+s\cos(2\pi\xi u_i/p))=1
                \qquad(0\lt s<1).
```
For $`s\le1/2`$, $`\ln(1+s x)\ge s x-2s^2`$ on $`[-1,1]`$. If $`H(\xi)\le an`$, then $`\sum_i\cos(2\pi\xi u_i/p)\ge\#\{i\}-2\pi^2 an`$. Taking first $`a`$ and then $`s`$ sufficiently small in terms of $`\delta`$ gives the exponentially small proportion. Conversely (1) and Parseval bound the collision probability by $`e^{-bn}+e^{-2can}`$. Its reciprocal lower bounds the size of the ordinary support. [Finite-field equivalence at the stated order and width](https://github.com/1337isnot1337/solved-conjectures/pull/1319)

At every prime the same product argument already gives a proportion at most $`e^{-c d}`$ below energy $`c d`$, where $`d`$ is the maximum number of dissociated interior sites. The missing step is an extensive low-eigenvalue tail bound at **every** eligible multiplier on density-one primes. The comparison (1) measures exactly how its individual modes act on the uniform accepting-path law.

## Spectrum of the digit covariance as the dimension grows

Write $`D=(F-1)/Q`$ and form the vector of its $`n-3`$ coefficients. The argument for (1) applies to an arbitrary character $`\exp(2\pi i\sum_j t_jD_j)`$ of this integer vector: a switch at site $`j`$ changes just $`D_j`$ by one, and the upper variance bound already treats arbitrary real coefficients. For sufficiently small real $`s`$ substitute $`t_j=s a_j`$ and let $`s\to0`$. The expansion $`1-|\mathbb E e^{2\pi i sX}|^2=4\pi^2s^2\mathop{\mathrm{Var}}(X)+o(s^2)`$ gives the quadratic-form comparison
```math
 c\,\mathop{\mathrm{diag}}(Z_n^{-1},1,\ldots,1)
    \preceq\mathop{\mathrm{Cov}}(D)
    \preceq C\,\mathop{\mathrm{diag}}(Z_n^{-1},1,\ldots,1).
```
For the $`n`$ original binary digits this has the following exact dimension consequence. Their covariance has **three zero eigenvalues, one positive eigenvalue of order $`\rho^{-n}`$, and $`n-4`$ eigenvalues in an absolute compact subinterval of $`(0,\infty)`$**. Indeed the coefficient map $`L:D\mapsto QD`$ is ordinary finite polynomial multiplication. By Parseval its singular values lie between the minimum and maximum of $`|Q|`$ on the unit circle, with positive minimum. The nonzero eigenvalues of $`L\mathop{\mathrm{Cov}}(D)L^\top`$ are those of $`\mathop{\mathrm{Cov}}(D)^{1/2} L^\top L\mathop{\mathrm{Cov}}(D)^{1/2}`$. The min-max principle now yields the claim. The kernel is the three-dimensional space of solutions to $`a_j-a_{j+2}-a_{j+3}=0`$, the real evaluation at the real root of $`Q`$ and the real and imaginary parts of evaluation at either nonreal root. The rare term in the quotient is the indicator of the single accepting input $`F=1`$, up to an additive constant.

There is an explicit limiting eigenvalue distribution for the remaining band. Use the primitive 12-state core adjacency $`N=N_0+N_1`$, with $`N_b`$ the matrix of edges labeled $`b`$. Normalize its left and right Perron vectors $`l,r`$ by $`l^\top r=1`$ and set $`T=N/\rho`$, $`P=rl^\top`$, $`m=l^\top N_1r/\rho`$. The stationary core digit process has covariances
```math
 c_0=m(1-m),\qquad
 c_j=\rho^{-2}l^\top N_1(T^{j-1}-P)N_1r\quad(j\ge1).
```
They decay exponentially and their even extension defines the real analytic spectral density
```math
 S(\theta)=c_0+2\sum_{j\ge1}c_j\cos(j\theta)
          =c_0+\frac{2}{\rho^2}\Re\!\left[
              e^{i\theta}l^\top N_1(I-e^{i\theta}(T-P))^{-1}
                                  (I-P)N_1r\right].
```
If $`C_n`$ is the full accepting-path digit covariance, its difference from the Toeplitz matrix $`(c_{|i-j|})_{0\le i,j<n}`$ has trace norm bounded independently of $`n`$. In fact replacing the transfer powers before site $`i`$ and after site $`j`$ by their Perron projections gives a difference $`O(\gamma^i+\gamma^{n-j-1})`$ between the two covariances for $`i\le j`$. In the full 13-state matrix the stationary Perron law is supported on the core; its right Perron vector has zero entry at the absorbing state. The inserted Perron projections therefore give exactly the displayed core covariances. The intervening-power estimate also bounds each covariance by $`O(\gamma^{j-i})`$ after a fixed adjustment of the constant. Taking the geometric mean of the bounds gives $`O(\gamma^{j/2}+\gamma^{(n-i-1)/2})`$ for their difference. The sum of these bounds over $`i\le j`$ is finite uniformly in $`n`$, which bounds the trace norm.

Consequently for every continuous test function $`f`$ on a fixed compact interval containing the spectra,
```math
        \frac1n\mathop{\mathrm{tr}} f(C_n)
                 \longrightarrow\frac1{2\pi}\int_0^{2\pi}f(S(\theta))\,d\theta.
```
For polynomial tests the bounded trace-norm error contributes $`O_f(1/n)`$. Truncating the exponentially decreasing Toeplitz diagonals and expanding powers gives the Fourier constant term $`\int S^j/(2\pi)`$ in the limit, since only a bounded number of rows per fixed truncation meet a boundary. Uniform approximation proves the continuous assertion. In particular $`S(\theta)`$ is bounded away from zero: the preceding finite eigenvalue band puts asymptotically zero mass below its absolute lower endpoint, and continuity of $`S`$ would give positive mass if it went below that endpoint.

The exceptional positive eigenvalue has an exact leading constant. Number the eigenvalues of the digit covariance in increasing order and put $`\beta=1/q`$. Then
```math
                 Z_n\lambda_4(C_n)=\beta^2+O(\beta^{-n}).
```
To see this, work on $`V_n=\mathop{\mathrm{range}} L`$ and put $`a_n=\|\mathop{\mathrm{proj}}_{V_n}e_0\|`$. Condition the digit law on omitting the word $`F=1`$, an atom of original probability $`w=1/Z_n`$. All remaining words have first digit zero. Write $`C'_n`$ for their covariance and $`u`$ for the difference between the exceptional word and their mean. Then $`u\in V_n`$, $`u_0=1`$, $`\|u\|^2\le n`$ and
```math
              C_n=(1-w)C'_n+w(1-w)uu^\top.
```
The unit vector $`h_n=\mathop{\mathrm{proj}}_{V_n}e_0/a_n`$ is a null direction of $`C'_n`$ on $`V_n`$, and $`\langle u,h_n\rangle=1/a_n`$. The positive eigenvalue band and the perturbation bound $`nw`$ imply by the min-max principle that $`(1-w)C'_n`$ has an absolute gap on $`V_n\cap h_n^\perp`$ for large $`n`$. The diagonal entry of $`C_n`$ along $`h_n`$ is $`w(1-w)/a_n^2`$, and its off-diagonal block there has squared norm at most $`w^2 n/a_n^2`$. Thus for $`a_n`$ bounded below, the variational upper bound along $`h_n`$ and the Schur complement on its gapped orthogonal complement give $`\lambda_4(C_n)=w a_n^{-2}(1+O(nw))`$.

Finally $`a_n^2=q^2+O(\beta^{-n})`$. The orthogonal complement of $`V_n`$ is spanned by the real vector $`(q^j)_{0\le j<n}`$ and the real and imaginary parts of $`(z^{j-n+1})_{0\le j<n}`$, where $`z`$ is a nonreal root of $`Q`$ of modulus $`\sqrt\beta`$. The last two coordinates of the complex vector are $`z^{-1}`$ and $`1`$, so its two real vectors have a uniformly positive Gram lower bound. Their pairings with the first vector and with $`e_0`$ are $`O(|z|^{-n})`$, since $`q|z|<1`$. Orthogonalizing them after the first vector thus changes the squared length of the projection of $`e_0`$ onto the kernel by $`O(|z|^{-2n})`$. The contribution of the first vector alone is $`(1-q^2)/(1-q^{2n})`$. This yields the claimed expansion of $`a_n^2`$ and the eigenvalue formula because $`n/Z_n=O(\beta^{-n})`$ by $`\rho>\beta`$.
