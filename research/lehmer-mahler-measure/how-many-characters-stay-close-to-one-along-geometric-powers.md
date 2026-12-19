# How many characters stay close to one along geometric powers?

Let $`K=\mathbb Q(\alpha)`$, where $`\alpha`$ is a nontorsion algebraic unit of degree $`d`$ and logarithmic Mahler measure $`H`$. Reduce $`\mathbb Z[\alpha]`$ to $`\mathbb F_p`$ and write $`x`$ for the image of $`\alpha`$. At width $`n`$, use the list $`v=(1,x,\ldots,x^{n-1})`$. There is also a trace version. If the minimal polynomial is reciprocal of degree $`d=2D`$, reduce $`\mathbb Z[\alpha+\alpha^{-1}]`$ to $`\mathbb F_p`$ and use the images of the first $`n`$ elements $`\alpha^j+\alpha^{-j}`$ for $`j=1,\ldots,n`$. This includes reductions where the image of $`\alpha`$ lies in $`\mathbb F_{p^2}\setminus\mathbb F_p`$. Put $`b=d`$ for ordinary powers and $`b=D`$ for traces.

For $`h\in\mathbb F_p`$, set $`E_n(h)=\sum_{v_j\in v}\|hv_j/p\|^2`$, summing once per site. Here $`\|\cdot\|`$ is distance to the nearest integer, with any integer lift of the residue in the numerator. Let $`L_p`$ be bounded below by a positive constant, with $`L_p=o(\log p)`$. Along every sequence with $`Q=\log p\to\infty`$, $`H\to0`$ and $`d\log Q=o(Q)`$,
```math
 \sup_{n\ge0,\ 0\le\tau\le1}
 \left|\frac1Q\log\#\{h:E_n(h)\le L_p p^{-2\tau/b}\}
 -\left(1-\frac{nH}{Q}-\frac{\tau\min(n,b)}b\right)_+\right|\longrightarrow0.       \tag{1}
```
For example, at $`n\sim tQ/H`$ with fixed $`t>0`$, every cutoff $`L_p/n`$ for the mean squared phase with $`1\le L_p=o(Q)`$ leaves $`p^{(1-t)_++o(1)}`$ characters. This includes $`H`$ times any arbitrarily slowly vanishing factor. At the same absolute accuracy in the range of both formulas, the trace list uses half as many independent coordinates once $`n\ge d`$. The statement is conditional on these limits being realized by a sequence of units. It requires no exclusion of primes. The same time scale governs the ordinary and trace entropy profiles. [Entropy at every width](triangular-binary-products-at-individual-salem-prime-reductions.md#the-fair-binary-entropy-at-every-width)

## A lower bound from a power basis

For ordinary powers with $`n\ge d`$, form the $`d`$-by-$`n`$ integer matrix $`V`$ whose columns express the powers in the basis $`1,\alpha,\ldots,\alpha^{d-1}`$. Each $`d`$-column minor is the corresponding determinant of conjugate values divided by the power-basis Vandermonde determinant. Its denominator has magnitude at least one by the integral nonzero discriminant. Each numerator term has magnitude at most $`e^{nH}`$, so Cauchy–Binet gives
```math
 \sqrt{\det(VV^{\mathsf T})}\le \binom nd^{1/2}d!e^{nH}.                            \tag{2}
```
Let $`u`$ be an integer vector of the reduced basis values. The lattice $`\mathbb Z^d+\mathbb Zu/p`$ has determinant $`1/p`$. For $`\eta=\min(\sqrt{L_p},1/8)p^{-\tau/b}`$, the ellipsoid $`\mathcal E=\{z:\|V^{\mathsf T}z\|_2\le\eta\}`$ contains at least $`p2^{-d}\mathrm{vol}(\mathcal E)`$ lattice points. Indeed a translate of $`\mathcal E/2`$ contains at least that many by averaging, and subtracting any one point puts them all in $`\mathcal E`$. Distinct points represent distinct $`h`$ because an integral difference would give an integer vector of norm at most $`2\eta<1`$ under the injective map $`V^{\mathsf T}`$. Their images satisfy $`E_n(h)\le\eta^2`$. The ball volume in dimension $`d`$ is at least $`(2/\sqrt d)^d`$, by the inscribed cube. Together with (2) this gives
```math
 \log\#\{h:E_n(h)\le\eta^2\}\ \ge\ Q-nH+d\log\eta-O(d\log(2+n+d)).
                                                                    \tag{3}
```
For $`n<d`$ apply the same lattice averaging directly to the $`n`$ reduced sites with the identity matrix. This yields $`Q+n\log\eta-O(n\log(2+n))`$. If the reduced vector is zero, all $`p`$ characters qualify. Width zero has exactly $`p`$ characters.

For traces put $`y=\alpha+\alpha^{-1}`$ and $`C_j=\alpha^j+\alpha^{-j}`$. The list $`1,C_1,\ldots,C_{D-1}`$ is an integral basis of the order $`\mathbb Z[y]`$ because $`C_j`$ is monic of degree $`j`$ in $`y`$ for $`j\ge1`$. The first $`2D`$ positive powers of $`\alpha`$ form a rational basis of $`K`$, and field trace to $`\mathbb Q(y)`$ maps them onto a spanning list. Thus for $`n\ge2D`$ the trace matrix in the displayed basis has rank $`D`$. For each embedding of $`\mathbb Q(y)`$ choose the extension with $`R=|\sigma\alpha|\ge1`$. Across the $`D`$ embeddings the product of these radii is $`e^H`$, since the two extensions have reciprocal radii. Each conjugate of $`C_j`$ is bounded by $`2R^j`$. The preceding minor bound applies with $`D`$ in place of $`d`$ and a further factor $`2^D`$ in (2). For $`n<D`$ use the identity-matrix estimate. For $`D\le n<2D`$ use (3) at $`2D`$ and nesting. Throughout this short range changing $`nH`$ by $`2DH`$ costs $`o(Q)`$.

## Independent digit costs bound the number from above

Let $`M=\lfloor p^{\tau/b}\rfloor\ge1`$. Use independent digits $`Z_j=A_j+M\epsilon_j`$, with low digits on $`\{0,\ldots,M-1\}`$ of masses proportional to $`\rho^s`$ for $`\rho=e^{-1/M}`$. The high digits are independent Bernoulli variables of bias $`q=(1-1/\sqrt3)/2`$, independent of all low digits. Write $`r=\min(n,d)`$ for powers and $`r=\min(n,D-1)`$ for traces.

Use two independent copies of the digit walk. Condition on their low digit differences outside the first $`r`$ sites. Any prescribed difference of native sums forces each of the first $`r`$ low digit differences to one residue class modulo $`M`$, since the corresponding columns are part of an integral basis of the order. Each $`A_j`$ has mass at most $`C/M`$ modulo $`M`$ for an absolute $`C`$, so the same holds for $`A_j-A'_j`$. Independence costs at most $`(C/M)^r`$. After fixing all low differences the high differences must attain a single native target. The finite biased-difference estimate bounds the probability of each ordinary target by $`e^{-nJ(H)}`$, with $`J(H)=H-O(H^3)`$ for small $`H`$. Conditioning has left the high differences independent with their original laws. The resulting native collision probabilities are at most
```math
 (C/M)^r e^{-nJ(H)}\quad\text{for powers},\qquad
 (C/M)^r(4n+1)^D e^{-nJ(H)}\quad\text{for traces}.                        \tag{4}
```
For the trace bound the ordinary values in one fiber are signed words in the positive powers. Differences of these values are anti-invariant under $`\alpha\mapsto\alpha^{-1}`$ and have coefficients in $`[-2,2]`$. At each embedding use the expansion in powers of modulus at most one, taking inverse powers by anti-invariance if needed. In normalized Euclidean norm the diameter is at most $`2n`$ and the separation is at least one by the nonzero integer norm. Packing radius-$`1/2`$ balls in the $`D`$-dimensional affine subspace gives at most $`(4n+1)^D`$ values. [Biased binary difference estimate](biased-binary-differences-and-the-largest-polynomial-residue-class.md#the-biased-difference-and-the-gaussian-comparison) · [Trace fibers](triangular-binary-products-at-individual-salem-prime-reductions.md#the-fair-binary-entropy-at-every-width)

For $`n\ge1`$ both collision bounds in (4) hold after reduction whenever
```math
                        nH+b\log(4Mn)\lt Q.                                \tag{5}
```
Indeed, the norm of a nonzero native difference is at most $`(4Mn)^b e^{nH}`$ by the same conjugate estimates as above. If the difference vanished upon reduction the norm would be divisible by $`p`$, because multiplication by that difference on the order modulo $`p`$ has zero image in the marked one-dimensional quotient.

Write $`e(u)=\exp(2\pi i u)`$. The low digit satisfies the global lower bound
```math
 |\mathbb E e(u A)|^2=
 \frac{(1-\rho)^2}{|1-\rho e(u)|^2}
 \frac{|1-\rho^M e(Mu)|^2}{(1-\rho^M)^2}
 \ge\frac{1}{1+4\rho\sin^2(\pi u)/(1-\rho)^2}
 \ge e^{-C M^2\|u\|^2}.
```
The high digit satisfies $`|\mathbb E e(Mu\epsilon)|^2=1-4q(1-q)\sin^2(\pi Mu)\ge e^{-C M^2\|u\|^2}`$, since $`4q(1-q)=2/3`$ and $`\|Mu\|\le M\|u\|`$. Independence now gives a lower bound $`e^{-C M^2 E_n(h)}`$ for the squared Fourier transform of the entire modular law. On the character set $`B`$ in (1) this is at least $`e^{-C L_p}`$. Parseval identifies the sum over all characters with $`p`$ times the modular collision probability. From (4) and (5) we obtain
```math
 \log |B|\le Q-r\log M-nJ(H)+O\big(d\log(2+n)+L_p\big).                  \tag{6}
```

## The cutoff and two character tests

Dobrowolski gives $`L=\log(4+4Q/H)=O(\log Q)`$ and $`dL=o(Q)`$, and Northcott gives $`d\to\infty`$. For $`n\le Q/H`$, the errors in (3) and (6) are $`o(Q)`$ uniformly, since $`d\log d=o(Q)`$, $`\log M\le Q/b`$, $`r|\log M-\tau Q/b|\le b\log2`$ and $`n|H-J(H)|=O(QH^2)`$. The one missing trace basis column costs at most $`Q/D=o(Q)`$. Above $`Q/H`$ the right-hand profile in (1) is zero, so the lower bound follows from the trivial character. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

Fix $`0<\varepsilon<1`$. For $`0\le\tau\le1-\varepsilon`$ apply (6) up to
```math
            N_\tau=\left\lfloor\frac{(1-\tau)Q-2bL}{H}\right\rfloor .
```
For large $`p`$ this exceeds $`2d`$ uniformly in the indicated range. Inequality (5) is strict at every width up to $`N_\tau`$, and at $`N_\tau`$ the predicted logarithmic count is $`o(Q)`$. Nesting gives the upper bound at every later width. For $`1-\varepsilon<\tau\le1`$, use the larger set at $`1-\varepsilon`$ for the upper estimate. The profile changes by at most $`\varepsilon`$ even when $`n<d`$. The lattice estimates still supply the lower estimate at the actual $`\tau`$. Sending $`\varepsilon`$ to zero proves (1).

Write $`\mu_n`$ for the fair binary sum law. Replacing the test in (1) by $`1-|\widehat\mu_n(h)|^2\le p^{-2\tau/b}/100`$ gives the same profile. Indeed $`1-|\widehat\mu_n(h)|^2\le\pi^2 E_n(h)`$ while $`|\widehat\mu_n(h)|^2\le e^{-4E_n(h)}`$. The new test lies between the tests in (1) at two fixed positive choices of $`L_p`$. At $`\tau=0`$, every Fourier threshold $`|\widehat\mu_n(h)|^2\ge e^{-u_p}`$ with $`u_p=o(Q)`$ bounded below by a positive constant gives the same count. A sufficiently small fixed energy radius implies the threshold. Conversely the threshold gives $`E_n(h)\le u_p/4`$.

For ordinary powers one can also require the test in (1) on every length-$`n`$ subwindow of $`0,\ldots,n+g-1`$, whenever $`n\ge1`$, $`g\ge0`$ and $`(1+g/n)L_p=o(Q)`$. The answer is (1) at width $`n+g`$. One length-$`(n+g)`$ test implies every subwindow test with the same radius. Conversely at most $`\lceil(n+g)/n\rceil`$ such windows cover all sites, so their tests imply the full-width test with squared-radius factor at most $`(2+g/n)L_p=o(Q)`$. Equivalently, this counts the initial characters whose multiplicative translates by $`1,x,\ldots,x^g`$ all pass the same test.

## When every nonprincipal character leaves the set

There is also a simultaneous estimate over the primes in a dyad. Fix a measure cap $`H_*>0`$, put $`Q_X=\log X`$, and allow all units of degree $`d\le D_X`$ and measure $`0<H\le H_*`$. Let $`0<\eta\le1/2`$ vary with $`X`$, with $`(D_X+1)\log Q_X=o(\eta Q_X)`$. Outside $`O_{H_*}(X^{1-c\eta})`$ rational primes of $`X<p\le2X`$, at *every* indicated reduction and *every* width,
```math
 nH\ge(1+\eta)\log p
 \quad\Longrightarrow\quad
 \min_{h\ne0}\frac{E_n(h)}n\ge c_{H_*}\frac{\eta}{\log(2/\eta)}.            \tag{7}
```
The constant on the right is independent of $`d`$ and $`H`$. Before this time, at **every** prime, if $`nH\le(1-\eta)\log p`$ then at least $`p^{\eta/3}`$ characters satisfy $`E_n(h)\le p^{-\eta/b}`$. Indeed apply (3) and its short-width alternatives with radius $`p^{-\eta/(2b)}/8`$. Their errors are $`o(\eta Q_X)`$, including in the trace transition between $`D`$ and $`2D`$. Here $`D=d/2`$, while $`D_X`$ is the degree cap.

At the same primes the following bound holds simultaneously for $`0\le\tau\le1`$.
```math
 nH\ge(1-\tau+\eta)\log p
 \quad\Longrightarrow\quad
 \min_{h\ne0} E_n(h)\ge\frac{c_{H_*}\eta Q_X}{H\log(2/\eta)}\,p^{-2\tau/b}.       \tag{8}
```
Thus the set in (1) contains exactly its principal character past this threshold if $`L_p=o(\eta Q_X/(H\log(2/\eta)))`$.

The proof uses the rectangular large sieve in a number field $`F`$ of degree $`f`$ and absolute discriminant $`\Delta`$. For a probability law $`\nu`$ on its integers in a conjugate-coordinate box of product of half-widths $`V`$, each at least one, the sum of $`|\widehat\nu_{\mathfrak p}(h)|^2`$ over all degree-one prime ideals in the dyad and all nontrivial residue characters is at most $`C^f(V+\Delta X^2)\sum_z\nu(z)^2`$. The halves at a complex place are equal. For our fields $`\log\Delta=O_{H_*}(d\log(2d))`$ by Mahler's discriminant bound. Each polynomial and trace polynomial also has discriminant of this size, so all the residue roots here extend to degree-one primes of the relevant maximal order for large $`X`$. The number of possible minimal polynomials is $`\exp(O_{H_*}(D_X))`$ by Dubickas–Konyagin. These losses are $`\exp(o(\eta Q_X))`$. [Rectangular sieve, root indices and polynomial count](simultaneous-pointwise-mixing-at-prime-reductions-of-small-measure-units.md#a-rectangular-large-sieve-with-the-discriminant-visible)

## A spectral gap beyond the Mahler time

Choose a dyadic $`r`$ with $`1/4\le rH\le1/2`$ when $`H<1/4`$, and use $`r=1`$ otherwise. Choose a power of two $`k`$ with $`k/e=r`$, where $`e=[K:\mathbb Q(\alpha^k)]`$. As $`k`$ doubles its degree index either stays the same or doubles, and the index never exceeds $`d`$. The ratio $`k/e`$ therefore attains every dyadic value. Set $`\beta=\alpha^k`$ and $`s=rH=\log M(\beta)`$, by the absolute-height formula. Take a power of two $`M\le X^{\tau/b}<2M`$ and the first positive multiple $`N`$ of $`k`$ with $`NH+b\log M\ge(1+\eta/2)Q_X`$. Rounding costs at most $`kH=es=O_{H_*}(d)`$. Since $`NH\ge\eta Q_X/2`$ while $`rdH+b\log2=o(\eta Q_X)`$, we have $`rd\le N\le n`$ under (8) for large $`X`$.

Partition the $`N`$ positions into $`r`$ strips by taking residues $`ue,\ldots,ue+e-1`$ modulo $`k`$ for $`0\le u<r`$. Use independent Bernoulli digits of bias $`q=1/3`$ on each strip. The ordinary strip sum, after removing a common power, is $`\sum_{j<e}\alpha^j S_j`$, where the $`S_j`$ are independent length-$`N/k`$ sums on powers of $`\beta`$. The displayed powers of $`\alpha`$ are independent over $`\mathbb Q(\beta)`$. For traces translate each strip by one position and apply field trace.

For any positive integer $`m`$, write $`\nu^{*m}`$ for the sum of $`m`$ independent copies of one strip law. Its native ordinary collision probability is at most
```math
      \exp\!\left[-(N/k)e\big(s-C_{H_*}e^{-c_{H_*}m}\big)\right].
                                                                            \tag{9}
```
Here is the biased version of the scalar comparison. Set $`v=8q(1-q)m/\pi^2`$. The squared Fourier factor on one site of the repeated walk is
```math
 (1-4q(1-q)\sin^2(\pi u))^m
 \le e^{-2\pi^2v\|u\|^2}
 \le\mathbb E\,e(uZ),\qquad
 \Pr(Z=j)\ \propto\ e^{-j^2/(2v)} .
```
The last inequality follows by Poisson summation, pairing symmetric terms with $`\cosh\ge1`$. Integration over the torus dual to the native power order bounds each channel's collision probability by the zero atom for independent $`Z`$ digits on the powers of $`\beta`$. For length $`l`$ this atom is at most $`[e^{-s}\Theta(ve^{-2s})/\Theta(v)]^l`$, where $`\Theta(v)=\sum_{j\in\mathbb Z}e^{-2\pi^2vj^2}`$. This is the discrete Gaussian comparison obtained by completing the square in the contracting companion. Since $`s\in[1/4,\max(1/2,H_*)]`$, its theta ratio is at most $`\exp(C_{H_*}e^{-c_{H_*}m})`$. Multiplying the $`e`$ channel bounds proves (9). [Discrete Gaussian comparison and strip construction](total-variation-cutoff-at-degree-one-primes-of-a-fixed-algebraic-unit.md#high-fourier-moments-and-disjoint-complete-binary-sums)

Every strip contains a rational basis of $`K`$ within its first $`d/e`$ periods, namely $`\alpha^{ue+j}\beta^i`$ with $`0\le j<e`$ and $`0\le i<d/e`$. For traces multiply this basis by $`\alpha`$ before tracing. The resulting trace values span $`\mathbb Q(\alpha+\alpha^{-1})`$, so choose $`D`$ independent columns there. In either case the chosen exponents are at most $`rd`$. The square minor in the integral power basis has absolute determinant at most $`2^b b!e^{rdH}=\exp(O_{H_*}(d\log(2d)))`$ by (2). Modulo $`M`$, a prescribed target has at most this many tuples of residues on the $`b`$ columns by the integer Smith normal form.

Choose $`m=\lceil C_{H_*}\log(2/\eta)\rceil`$ so the loss in (9) is at most $`\eta s/32`$. In each strip multiply the repeated sum by $`M`$, then add independent truncated geometric low digits from (4) on the chosen $`b`$ sites. Call this test law $`\lambda`$. For the difference of two independent copies, reduction modulo $`M`$ costs at most $`(C/M)^b`$ times the determinant. After conditioning on all low differences, the probability of the prescribed high difference is bounded by the collision probability of the repeated strip law, since Cauchy–Schwarz bounds every translated self-correlation by its value at zero. For traces projection of that law costs at most $`(2mN+1)^D`$ in collision probability by Cauchy–Schwarz and the anti-invariant fiber bound, as the repeated digits lie between zero and $`m`$. By (9) and $`NH+b\log M=(1+\eta/2)Q_X+O_{H_*}(d)`$ the native collision probability of $`\lambda`$ is at most $`X^{-1-\eta/3}`$ for all sufficiently large $`X`$. Indeed the relative loss in its $`NH`$ term costs at most $`\eta Q_X/16`$, and the determinant and trace factors cost $`\exp(o(\eta Q_X))`$ by $`\log(2mN)=O_{H_*}(\log Q_X)`$ from Dobrowolski.

The supporting box of $`\lambda`$ has $`V\le(4mMN)^b e^{NH}=X^{1+\eta/2+o(\eta)}`$. There are $`O(\log X)`$ choices of $`M`$ for each source and $`r=O(1+1/H)`$ strips for each choice. Summing the large sieve over all these laws costs at most $`X^{1-\eta/3+o(\eta)}`$ in total nontrivial Fourier energy. By Markov, outside $`O_{H_*}(X^{1-c\eta})`$ primes every such squared Fourier coefficient is at most $`X^{-c\eta}`$. At every remaining mark, for each strip and $`h\ne0`$,
```math
       X^{-c\eta}\ge |\widehat\lambda(h)|^2
       \ge \exp\!\left(-C m M^2\sum_{j\ \mathrm{in\ the\ strip}}
                                    \|hv_j/p\|^2\right).
```
The lower bound uses the geometric factor from (6) and the zero-free Bernoulli transform at $`q=1/3`$. Adding over $`r`$ disjoint strips gives $`E_N(h)\ge cr\eta Q_X/(mM^2)`$, proving (8) by $`rH\ge1/4`$, $`M\le p^{\tau/b}`$ and nesting.

For (7) set $`\tau=0`$ and use the corresponding width $`N`$ with $`NH\asymp Q_X`$. The ordinary estimate applies to every translate of a length-$`N`$ window by replacing $`h`$ with $`hx^a`$. For traces write $`C_j=x^j+x^{-j}`$ in the residue field, including when $`x`$ lies in its quadratic extension. The identity $`C_{a+j}+C_{a-j}=C_a C_j`$ gives a lower bound $`E_N(hC_a)/2`$ for the energy in $`[a-N,a+N]`$ when $`C_a\ne0`$. Two consecutive centers cannot both have $`C_a=0`$ in odd characteristic, since that would force $`x^2=1`$ and $`C_a=\pm2`$. Every interval of length $`2N+2`$ contains such a centered window. Disjoint intervals of this length prove (7) for all later widths up to an absolute constant. For $`N\le n<2N+2`$ use the initial $`N`$ sites. The normalized Laplacian of the Cayley multigraph with the stated $`n`$ increments and their negatives has eigenvalues $`2n^{-1}\sum_j\sin^2(\pi h v_j/p)`$. Thus (7) bounds its spectral gap from below by $`c_{H_*}\eta/\log(2/\eta)`$, with equal weight for each site even when two increments coincide.
