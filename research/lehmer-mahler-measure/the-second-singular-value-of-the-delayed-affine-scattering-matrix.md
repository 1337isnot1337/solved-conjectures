# The second singular value of the delayed affine scattering matrix

Let $`B`$ be the forward binary walk on columns indexed by $`\mathbb F_p`$. A step sends $`v`$ to $`xv`$ or $`xv+1`$ with probability one half each. Open any nonempty set of $`b`$ physical vertices and denote by $`K`$ the compression of $`B`$ to its complement. Take all external ports in a unitary completion with block rows $`(K,C)`$ and $`(L,A)`$. Its measured scattering matrix has the expansion
```math
 S(z)=A+\sum_{t\ge0} S_{t+1}z^{t+1},\qquad S_{t+1}=LK^t C .
```
At delay $`m`$ use the block Hankel matrix $`\mathcal H_m=(S_{m+i+j+1})_{i,j\ge0}`$ on square-summable sequences of external inputs. Write $`s_k`$ for decreasing singular values. A loss tolerance $`\epsilon>0`$ permits transmission through time $`m`$ if $`s_2(\mathcal H_m)^2\ge e^{-\epsilon}`$. This uses two independent scattering inputs with outputs of nearly full norm throughout their span. The subscript two removes the effect of the stationary direction of the original closed chain.

Put $`h_*=\inf_\alpha \ln M(\alpha)`$ over nontorsion algebraic units. For one deleted vertex, any $`\epsilon_p\to0`$ with $`\ln(1/\epsilon_p)=o(\ln p)`$, and arbitrary choices of the vertex at each prime and multiplier,
```math
 \limsup_{p\to\infty}\ \max_{\mathrm{ord}_p(x)>\sqrt p}
   \frac{\max\{m:s_2(\mathcal H_m)^2\ge e^{-\epsilon_p}\}}{\ln p}
       =\frac{1}{h_*}.                                                   \tag{1}
```
The right side is infinite when $`h_*=0`$. The same formula holds for arbitrary openings of at most $`b_p`$ vertices provided $`b_p^{2/3}\epsilon_p\to0`$. In particular any prescribed $`b_p=p^{o(1)}`$ admits such a tolerance. For a fixed unit one obtains the more precise time in (6). An upper bound on (1) independent of the unit would prove Lehmer's conjecture. Its finiteness remains open.

## Recovering the internal singular values from physical scattering

The closed chain is irreducible. Over an order cycle one can choose the identity map or translation by one, since a word with exactly its last bit set translates by one. From each site a path enters the opening, so the finite substochastic matrix $`K`$ has spectral radius strictly below one. Unitarity gives $`L^*L=I-K^*K`$ and $`CC^*=I-KK^*`$. The map $`\mathcal O f=(LK^i f)_{i\ge0}`$ is an isometry by telescoping norms. The map $`\mathcal C(a_j)=\sum_{j\ge0}K^j C a_j`$ is a coisometry by the adjoint identity. Consequently
```math
 \mathcal H_m=\mathcal O K^m\mathcal C,\qquad
                      s_k(\mathcal H_m)=s_k(K^m).                        \tag{2}
```
In particular, passage to the infinite matrix introduces no spectral limit in the internal dimension. Its squared Hilbert–Schmidt norm is also a weighted sum of nonnegative scattering intensities. [Positive scattering tail for the binary walk](the-binary-collision-count-as-a-positive-tail-of-physical-scattering.md)

For an integral using only complex scattering frequencies, remove the first $`m+1`$ Taylor coefficients (degrees zero through $`m`$) from $`S`$ and divide by $`z^m`$. The resulting function is $`G_m(z)=zLK^m(I-zK)^{-1}C`$. For $`0<r<1`$ its Dirichlet integral is
```math
 \frac1\pi\int_{|z|\lt r}\|G'_m(z)\|_{\mathrm{HS}}^2\,dA(z)
 =\sum_{j\ge1} j r^{2j}\|S_{m+j}\|_{\mathrm{HS}}^2
 \ \uparrow\ \|K^m\|_{\mathrm{HS}}^2 \qquad(r\uparrow1).                 \tag{2a}
```
Orthogonality of the powers on each circle gives the equality. At the boundary, each coefficient $`S_{m+j}`$ occurs $`j`$ times in the block Hankel matrix, giving the limit by (2). All terms have the same sign. At a single opening its boundary limit divided by $`p`$ differs from the binary collision probability by relative error at most $`2m/p`$ for $`2m<p`$.

## Comparing transmission before and after opening the graph

Let $`q=\mathrm{ord}_p(x)`$. For $`1\le m\le q`$ and $`1\le k\le p-b`$,
```math
 \begin{aligned}
 s_k(K^m)&\ge s_k(B^m)-\frac{kb(m+1)}p,
 \\ 1-s_k(B^m)^2&\le C(1+b^{2/3}+bm/p)\big(1-s_k(K^m)^2\big) .
 \end{aligned}                                                          \tag{3}
```
Here and below $`C`$ is absolute. For the first estimate extend the compression by zero and pair it against singular subspaces of the closed walk. The Fourier transform makes $`B^m`$ a weighted permutation. Its leading $`k`$ right Fourier vectors map into a space of $`k`$ Fourier vectors. Every unit vector in either space has entries of modulus at most $`\sqrt{k/p}`$. The entrywise nonnegative matrix $`B^m-K^m`$ has total entry sum at most $`b(m+1)`$. In fact each bit word defines a bijection at each time from the starting points onto the field, so at most $`b(m+1)`$ starts meet the opening. Test on a unit input $`f`$ from the right subspace and the unit output $`B^m f/\|B^m f\|`$. The difference of the two matrix elements is at most $`kb(m+1)/p`$, and the singular value variational principle gives (3). Zero singular values require no lower bound.

For the second estimate let $`E`$ be projection to the opening and $`P=I-E`$. Given a unit vector $`f`$ supported on the complement, set $`\sigma=\|K^m f\|`$, $`\delta=1-\sigma^2`$ and $`g=K^m f/\sigma`$ when $`\sigma>0`$. The first-contact input and reversed last-contact output vectors
```math
 a_j=EBK^{j-1}f,\qquad c_j=EB^*(K^*)^{j-1}g,\qquad 1\le j\le m
```
satisfy $`\sum_j\|a_j\|^2\le\delta`$ and $`\sum_j\|c_j\|^2\le\delta`$. The first inequality telescopes the killed norm loss. The second uses $`\|(K^*)^m g\|\ge|\langle g,K^m f\rangle|=\sigma`$. Splitting paths from internal input to internal output at their first and last contacts gives
```math
 \langle g,(B^m-K^m)f\rangle
 =\sum_{j+k+t=m,\ j,k\ge1,\ t\ge0}
                   \langle c_k,EB^tE a_j\rangle .
```
For each $`t`$ Cauchy–Schwarz in the two contact indices bounds this sum by $`\delta\|EB^tE\|`$. It follows that $`\|B^m f\|\ge\sigma-\delta\sum_{t<m}\|EB^tE\|`$.

Uniformly for $`1\le t\le q`$, every entry of $`B^t`$ is at most $`C(t^{-3/2}+1/p)`$. Here is a proof for the ordinary binary digits. The absolute Fourier coefficients are $`\prod_{i<t}|\cos(\pi hx^i/p)|\le\exp(-c U(h))`$, where $`U(h)=\sum_{i<t}\|hx^i/p\|_{\mathbb R/\mathbb Z}^2`$. On $`A_{at}=\{h:U(h)\le at\}`$ the character sum of the distinct powers has real part at least $`t/2`$ for small absolute $`a`$. Orthogonality gives $`|A_{at}|\le4p/t`$. For $`0<v\le at`$ the $`l`$-fold sumset of $`A_v`$ lies in $`A_{at}`$ for $`l=\lfloor\sqrt{at/v}\rfloor`$. Cauchy–Davenport therefore gives $`|A_v|\le1+C p\sqrt v/t^{3/2}`$ for $`t>4`$. Integrating against $`c e^{-cv}`$ and using the trivial bound on the tail proves the entry estimate. Both the row and column sums on the opening now give $`\|EB^tE\|\le\min(1,Cb(t^{-3/2}+1/p))`$. Summing first through $`b^{2/3}`$ and then beyond gives
```math
 \sum_{0\le t\lt m}\|EB^tE\|\le C(1+b^{2/3}+bm/p).
```
Thus $`1-\|B^m f\|^2\le C(1+b^{2/3}+bm/p)(1-\|K^m f\|^2)`$, trivially also at $`\sigma=0`$. Apply this on the leading $`k`$ right singular subspace of $`K^m`$ to finish (3).

## The lifetime of the second scattering input

The closed squared singular values are the products $`F_m(h)=\prod_{i<m}\cos^2(\pi h x^i/p)`$, with $`F_m(0)=1`$. In particular $`s_2(B^m)^2=\max_{h\ne0}F_m(h)`$. At every fixed $`m=\lfloor D\ln p\rfloor`$, $`D>0`$, the hypotheses on $`b_p,\epsilon_p`$ imply $`b_p=p^{o(1)}`$ and $`b_p(m+1)/p=o(\epsilon_p)`$. Equation (3) gives, for all sufficiently large primes,
```math
 \begin{aligned}
 \max_{h\ne0}F_m(h)\ge e^{-\epsilon_p/2}
 &\ \Longrightarrow\ s_2(\mathcal H_m)^2\ge e^{-\epsilon_p},
 \\ s_2(\mathcal H_m)^2\ge e^{-\epsilon_p}
 &\ \Longrightarrow\ \max_{h\ne0} F_m(h)\ge
                   e^{-C(1+b_p^{2/3})\epsilon_p}.
 \end{aligned}                                                          \tag{4}
```
Both closed tolerances tend to zero and have logarithm of their inverse $`o(\ln p)`$. The closed extremal duration theorem gives (1) by applying (4) at each fixed $`D`$ and using monotonicity in $`m`$. Its upper estimate extracts an integral recurrence from one nonzero Fourier orbit at small total loss. Its lower estimate counts surviving nonzero frequencies at prime reductions of each fixed unit. [Closed extremal duration, equation (5)](the-duration-of-nearly-lossless-transmission-in-the-affine-walk.md#the-extremal-duration-over-all-high-order-multipliers)

There is also a second-order count at each fixed nontorsion unit $`\alpha`$ of degree $`d`$, with $`H=\ln M(\alpha)>0`$ and $`s`$ conjugates on the unit circle. Take reductions of order greater than $`\sqrt p`$, use a bounded number of holes and suppose $`\epsilon_p\to0`$, $`\ln(1/\epsilon_p)=o(\ln p)`$. Put
```math
 V_m=p\,\epsilon_p^{d/2}e^{-(m-1)H}m^{-s/2}.                          \tag{5}
```
With $`m\asymp_\alpha\ln p`$ at the final transmission time, (4) holds uniformly in this range with the same two constant multiples of the tolerance. The closed native lattice count guarantees a nonzero channel above threshold if $`V_m`$ exceeds a sufficiently large constant, and none if it is below a sufficiently small positive constant. First applying these tests at $`m\sim(\ln p)/(2H)`$ and $`m\sim2(\ln p)/H`$ brackets the final time. The two thresholds in (4) change $`\ln V_m`$ by a bounded amount. Solving $`\ln V_m=O(1)`$ then gives the last physical delay $`T`$:
```math
 HT=\ln p+\frac d2\ln\epsilon_p-\frac s2\ln\ln p+O_{\alpha,b}(1).       \tag{6}
```
This identifies the effect of conjugates on the unit circle in the actual punctured scattering experiment. The singular values in (2) measure transmission between time intervals. Counting the complex poles of the scattering matrix is a different observable. Dyatlov and Jin prove annular pole-count bounds for open quantum baker maps with specified Cantor trapped sets. The comparison (3) uses the return probability to the physical opening for this affine map. [Native frequency count, equations (1)–(2)](the-duration-of-nearly-lossless-transmission-in-the-affine-walk.md) · [Dyatlov and Jin, *Resonances for open quantum maps and a fractal uncertainty principle*](https://arxiv.org/abs/1608.02238)
