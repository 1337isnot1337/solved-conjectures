# How completed excursions count small singular values of the affine walk

Fix $`r=3/4`$. In the Fourier basis the difference walk $`D`$ on the prime field sends $`e_l`$ to $`w(l)e_{xl}`$ with $`w(l)=\cos^2(\pi l/p)`$. Write $`N(s)`$ for the number of singular values at most $`s`$ of $`rI-D`$ on the nonzero Fourier frequencies, with multiplicity. On each multiplicative orbit add the increments $`\ln(w(l)/r)`$ in order. A peak counts at height $`h`$ only after the cumulative sum has both risen by $`h`$ and fallen back by $`h`$. The resulting count brackets $`N(e^{-h})`$. It also separates actual prime-field walks with identical eigenvalues.

## Alternating first passages on a cycle

Kotowski and Virág bound small eigenvalue counts for a finite weighted hopping path by crossings of its sums of logarithmic weight ratios. We use homogeneous solutions and min–max on each periodic affine orbit. The block drift in (2) controls the error independently of the orbit length. [Kotowski and Virág, Proposition 1.2](https://arxiv.org/pdf/1602.06626#page=3)

Consider a positive weighted shift $`D e_i=w_i e_{i+1}`$ on a cycle of length $`q`$, where $`0<w_i\le1`$. Allow any fixed $`0<r<1`$ here. Lift the weights periodically to the integers, put $`W_0=0`$ and set $`W_{i+1}-W_i=\ln(w_i/r)`$. Assume there are $`1\le T\le q`$ and $`\gamma>0`$ such that every length-$`T`$ increment of $`W`$ is at most $`-\gamma T`$. This implies strictly negative drift per period.

For $`h>0`$ start the scan at the first minimum of $`W`$ on $`[0,q)`$. This is also a minimum over its entire past, since each earlier period is higher. Starting in the descending phase, track the running minimum until the first site at least $`h`$ above it. Then track the running maximum until the first site at least $`h`$ below it. Record the first site attaining that maximum. Start tracking a fresh minimum from this downcrossing and repeat. The site one period after the start is again a minimum over its past, so every upcrossing in that period has completed its downcrossing. Repeat the list of recorded maxima periodically. Let $`k_h`$ be their number per period. Starting at another past minimum gives the same cyclic count: at any such minimum every preceding upcrossing has already completed and the scan resets its running minimum there. Ties at extrema may be settled by the same first-occurrence convention.

Between two successive maxima choose the minimum attained between the intervening downcrossing and the next upcrossing. Each recorded maximum is at least $`h`$ above its two adjacent minima, including the periodic translate in the one-maximum case. From a maximum to the following minimum **no forward rise** reaches $`h`$. Before the downcrossing all values lie above the maximum minus $`h`$; thereafter an $`h`$-rise would have triggered the next upcrossing before the minimum. A rise passing the downcrossing can start there at a value no greater than its original start. From a minimum to the following maximum **no forward drop** reaches $`h`$, by the same argument at the upcrossing. If there is no maximum, no interval of the repeated sequence rises by $`h`$: an interval crossing a past minimum can be shortened to start at that minimum.

For this one cycle write $`N_C`$ for its singular-value count. With $`C_{r,\gamma}`$ depending only on the indicated parameters, one has
```math
 N_C\!\left(\frac{e^{-h}}{2C_{r,\gamma}(1+T+h)}\right)
       \ \le\ k_h\ \le\ N_C(2r e^{-h}).                                  \tag{1}
```

For the right side take the vector equal to $`e^{W_i-W_\sigma}`$ on the half-open interval from the minimum preceding $`\sigma`$ to the minimum following it, and zero elsewhere. Its norm is at least one. The recurrence $`r f_i=w_{i-1} f_{i-1}`$ cancels the residual in the interior. Only the two minima can contribute to $`(rI-D)f`$, with each endpoint term at most $`r e^{-h}`$ in absolute value. If both endpoints represent the same cyclic site, the residual there is their difference. On the span of all these disjointly supported vectors the norm ratio is at most $`2r e^{-h}`$, since each minimum receives only its two neighboring endpoint terms. Min–max gives the bound.

For the left side impose the $`k_h`$ linear conditions $`f_\sigma=0`$ and put $`g=(rI-D)f`$. Solve the recurrence forward from the left maximum on the descending segment, and backward from the right maximum on the ascending segment. Each kernel entry has modulus $`r^{-1}e^{W_i-W_j}\le r^{-1}e^h`$ by the two no-crossing statements, where $`j`$ is the site of the forcing term. Put $`b=\ln(1/r)`$. Dividing any interval into $`T`$-blocks and a remainder gives
```math
           W_{i+s}-W_i\le-\gamma s+(\gamma+b)T .                         \tag{2}
```
Thus forward entries at distance $`s\ge 2(\gamma+b)T/\gamma`$ decay at least as fast as $`r^{-1}e^{-\gamma s/2}`$. A whole ascending segment has length at most $`((\gamma+b)T+h)/\gamma+1`$, since (2) otherwise supplies a forbidden drop. The absolute row and column sums of the resulting kernel are at most $`C_{r,\gamma}(1+T+h)e^h`$: on a descending segment sum the bounded entries followed by the geometric tail, and on an ascending segment use its length. Each endpoint meets at most two segments. If $`k_h=0`$, solve forward around the cycle from the infinite past. All kernel terms obey the same rise bound and (2) sums their tails, also when several terms land in the same cyclic column. The row and column bounds give the asserted operator norm on the constrained space. Min–max, with the factor two providing strict separation, proves (1).

## The count at logarithmic height

Write $`Q=\ln p`$ and assume $`q=\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. In (1) sum $`k_h`$ over the nonzero orbits and call the total $`K(h)`$. At every fixed $`0<\xi<1/2`$ the short multiplicative progression estimate gives $`T=\lceil p^\xi\rceil`$ with every length-$`T`$ increment at most $`-\gamma T`$, where $`\gamma`$ may be any fixed number below $`\ln(4r)`$ for all sufficiently large $`p`$. The estimate is uniform in the mark. Taking $`\xi`$ to zero diagonally allows $`T=p^{o(1)}`$ uniformly. [Fourier products on short multiplicative progressions](the-bulk-circle-and-forest-coefficients-of-the-punctured-affine-graph.md#fourier-products-in-a-power-length-interval)

For the positive trace $`V=\mathrm{Tr}(I+p^2(rI-D)^*(rI-D))^{-1}`$, uniformly over these marks,
```math
 \ln V=\ln\!\left(p^{-1}+
         \sup_{0\lt h\le Q} K(h)e^{-2(Q-h)}\right)+o(Q).                    \tag{3}
```
Indeed a family at height $`h\le Q`$ contributes $`\gg K(h)e^{-2(Q-h)}`$ by (1), and $`V\gg p^{-1}`$ since all singular values are at most $`1+r`$. For the reverse bound put $`a=\ln(2C_{r,\gamma}(1+T+2Q))+1=o(Q)`$. Singular values at least $`e^{-a}`$ cost $`O(p^{-1}e^{2a})`$ in total. Group the remaining singular values in bins $`e^{-j-1}<s\le e^{-j}`$ for integers $`a<j<Q+a`$, counting also a partially overlapping end bin. At the relevant lower height $`h=j-a>0`$, (1) bounds each bin's population by $`K(h)`$. Its contribution is at most $`e^{2a+2}K(h)e^{-2(Q-h)}`$. The whole tail $`s\le e^{-Q-a}`$ has population at most $`K(Q)`$. Rounding either endpoint by one only changes absolute constants; the bin intersecting $`a`$ can be put in the initial estimate. Factors $`O(Q)e^{2a}`$ contribute $`o(Q)`$ to the logarithm. The stationary mode contributes $`O(p^{-2})`$.

In particular a uniform fixed-power saving in $`V`$ is equivalent to a fixed $`\epsilon>0`$ with $`K((1-\epsilon)Q)\le p^{1-\epsilon}`$ at all sufficiently large eligible primes. If this count bound holds, the left side of (1) leaves at most that many directions below $`p^{-1+\epsilon-o(1)}`$. Conversely $`V\le p^{1-\delta}`$ bounds $`K((1-\epsilon)Q)\ll p^{1-\delta+2\epsilon}`$ by the trial vectors, and $`\epsilon=\delta/4`$ suffices after increasing the starting prime. The uniform saving remains open. [The original-width binary growth criterion](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md)

## Short powers equal to doubling

Suppose $`x^k=\pm2\bmod p`$ for a positive integer $`k`$. No lower bound on its order is needed. Put $`a=\log_2(4/3)`$ and $`A_l=\prod_{s<k}|\sin(\pi l x^s/p)|^{-1}`$ for $`l\ne0`$. For all $`j\ge0`$ the sine duplication identity, multiplied along the $`k`$ residue classes of the time index, gives
```math
 r^{-j}\prod_{i\lt j}w(lx^i)
       \le\min\{r^{-j},(4r)^{-j} A_l^2\}.
```
The two geometric bounds cross at $`j=\log_2 A_l`$. Summing them gives $`\|(rI-D)^{-1}e_l\|\le C A_l^a`$ by the convergent inverse series on each nonconstant orbit. The stationary inverse is the scalar $`(r-1)^{-1}`$. By concavity of $`t/(p^2+t)`$ on the squared inverse singular values, Schur–Horn now gives
```math
       V\le O(p^{-2})+\sum_{l\ne0}\min(1,Cp^{-2}A_l^{2a}).              \tag{4}
```
For $`k\ge3`$ take $`s=(1-\epsilon)/k`$ and bound each clipped term in (4) by $`(Cp^{-2}A_l^{2a})^{s/(2a)}`$. Hölder bounds the mean of $`A_l^s`$ over nonzero residues by the mean of $`|\sin(\pi l/p)|^{-ks}`$, which is $`O(1/\epsilon)`$ uniformly for $`0<\epsilon<1`$. Choose $`\epsilon=ka/Q`$ when $`Q\ge2ka`$ and use $`V\le p`$ otherwise. This gives the absolute bound
```math
       V/p\ \ll\ (1+Q/k)\exp[-Q/(ka)] .                                  \tag{5}
```
The same estimates apply to a short inverse power, since the transpose of the weighted shift is permutation-conjugate to the shift for $`x^{-1}`$. [Sine telescoping along stride classes](the-bulk-circle-and-forest-coefficients-of-the-punctured-affine-graph.md#a-logarithmic-bound-when-a-short-power-is-doubling)

## Exact decay at square, cubic and fourth roots of doubling

For each $`1\le k\le4`$, uniformly over all prime reductions $`x^k=\pm2`$, there is a positive rational constant $`C_k`$ such that
```math
 pV\longrightarrow C_k
  =r^{-2}\sum_{j\ge0}r^{-2j}\prod_{s=0}^{k-1}
       \left(\frac{2}{3\cdot 2^{m_s}}+\frac{1}{3\cdot 8^{m_s}}\right),
 \qquad m_s=\#\{0\le i\lt j:i\equiv s\bmod k\}.                         \tag{6}
```
In particular $`C_1=80/7`$ and $`C_2=4048/455`$. For each residue of $`j`$ modulo $`k`$ the summand is a finite combination of geometric sequences, giving rationality.

Write $`F_j(l)=\prod_{i<j}w(x^il)`$ and $`d_l=\max_{s<k}\|lx^s/p\|_{\mathbb R/\mathbb Z}`$. At $`j=kt+v`$, $`0\le v<k`$, take the stride class attaining this maximum. It has at least $`t`$ digits, so the duplication identity on this class alone gives
```math
 r^{-j} F_j(l)\le C_k' 2^{akt}\min(1,2^{-2t}d_l^{-2}).                  \tag{7}
```
This also holds for negative doubling because cosine squares and sine moduli are even. Since $`ak<2`$, summing the two geometric sequences on either side of $`t=\log_2(1/d_l)`$ bounds the whole inverse column norm by $`O_k(d_l^{-ak})`$.

The frequency vectors belong to the lattice $`\Gamma=\mathbb Z^k+p^{-1}(1,x,\ldots,x^{k-1})\mathbb Z`$ of covolume $`1/p`$. It is preserved by the integer map $`U(y_0,\ldots,y_{k-1})=(y_1,\ldots,y_{k-1},\pm2y_0)`$ in the sense $`U\Gamma\subseteq\Gamma`$. For any nonzero $`y\in\Gamma`$ the $`k`$ vectors $`y,Uy,\ldots,U^{k-1}y`$ are independent over the rationals because $`T^k\mp2`$ is Eisenstein at two and annihilates $`U`$. Their determinant has absolute value at least $`1/p`$. Each vector has sup norm at most $`2\|y\|_\infty`$, so Hadamard gives $`\|y\|_\infty\ge p^{-1/k}/(2\sqrt k)`$. Packing cubes about the centered representatives gives
```math
 \#\{l\ne0:d_l\le u\}\ll_k p u^k
```
for all $`u>0`$: once the set is nonempty the usual additive one in each packing factor is absorbed by the minimum separation. Thus the mean of $`d_l^{-2ak}`$ on $`0<d_l\le u`$ is $`O_k(u^{k(1-2a)})`$, which tends to zero since $`2a<1`$. Away from $`d_l=0`$, (7) gives a summable geometric tail in $`t`$, uniformly in the prime.

The order $`q`$ tends to infinity since $`x^q=1`$ implies $`p\mid(\pm2)^q-1`$. On each nonzero orbit the inverse is $`\sum_{j<q}r^{-j-1}D^j`$ divided by $`1-(4r)^{-q}`$. Indeed multiplication by $`x^k=\pm2`$ permutes the orbit, and the sine duplication identity, with absolute values, gives $`F_q(l)=4^{-q}`$. The terms in each finite column have disjoint supports. For every fixed $`j`$, the $`k`$ initial phases become Haar equidistributed on the $`k`$-torus as $`p\to\infty`$. For a fixed nonzero Fourier index the evaluation polynomial has degree less than $`k`$, so its resultant with $`T^k\mp2`$ is a nonzero integer; outside its prime factors the finite harmonic average vanishes. At Haar measure the $`k`$ stride classes are independent. For a class of length $`m`$ its squared Fourier weight has mean $`2/(3M)+1/(3M^3)`$, $`M=2^m`$. This counts the ordered quadruples in $`[0,M)`$ having equal pair sums, divided by $`M^4`$. The stationary mode contributes $`O(1/p)`$ to the mean squared inverse singular value. The uniform tail estimates above therefore prove that this mean tends to the right side of (6). The squared operator norm is at most the squared Hilbert–Schmidt norm $`O_k(p)`$, so the factor $`1/(1+s^{-2}/p^2)`$ tends to one uniformly in the singular values $`s`$ of $`rI-D`$. This proves (6).

For a comparison at identical ordinary spectra, let $`\tau`$ be Lehmer's explicit Salem number, $`H=\ln\tau`$ and $`g=\ln(4/3)`$. On a positive proportion of primes in every sufficiently large dyad, reductions $`x`$ of $`\tau`$ and $`y=x^k`$ for a fixed prime $`k`$ have the same order above $`\sqrt p`$ and the same full difference-walk spectrum, while the width-$`n=\lceil\log_2p\rceil`$ collision probability at $`y`$ is $`u_n(y)\ll(\ln p)^2/p`$. At $`y`$ the finite geometric-sum argument of the Abel criterion gives $`V_y\le 2p u_n(y)r^{-n}+O(p^{-1}r^{-2n})\le p^{g/\ln2+o(1)}`$ by Markov's inequality on $`F_n`$. At $`x`$ put $`j=\lceil Q/g\rceil`$. The fixed-source trace box at radius $`c/\sqrt j`$ gives at least $`p e^{-jH}j^{-O(1)}`$ starts with $`F_j(l)\ge1/2`$. Take $`T=p^{o(1)}`$ from the uniform Fourier bound above, increasing it so $`j<T`$. Of these starts at least a fraction $`1/(2T+1)`$ give disjoint frequency intervals through $`T`$. On each interval the vector $`\sum_{i<T}r^{-i-1}D^i e_l`$ has norm $`\gg p`$ and residual norm at most two. Hence $`V_x\ge p^{1-H/g-o(1)}`$. The lower exponent $`1-H/g>0.435`$ exceeds the upper exponent $`g/\ln2<0.416`$. Infinitely many other primes have $`\langle x\rangle=\langle2\rangle`$ with $`q/Q^2\to\infty`$ for the same Salem unit; the same proof uses $`T=q`$ if the order is below the chosen cutoff, since every orbit then has product exactly $`4^{-q}`$. On those primes the genuinely isospectral doubling walk obeys (6). [Isospectral reductions and their orders](isospectral-binary-affine-walks-with-different-logarithmic-growth.md) · [Trace-box count at a fixed reduction](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#the-starts-with-uniformly-small-phases)
