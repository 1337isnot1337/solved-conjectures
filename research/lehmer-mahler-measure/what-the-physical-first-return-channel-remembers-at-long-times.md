# What the physical first-return channel remembers at long times

Let $`D`$ be the transition matrix on $`\mathbb F_p`$ for $`v\mapsto xv+B-B'`$ with independent fair bits. Use columns for inputs and delete the physical state zero to obtain $`K`$. Assume $`q=\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. Let $`f_j`$ be the probability of a first positive return to zero at time $`j`$, starting there. Let $`g`$ be the shortest width of a nonzero signed relation among the consecutive powers, with coefficients in $`\{-1,0,1\}`$. Put $`n=\lceil\log_2 p\rceil`$ and $`\rho=1-1/(2p)`$.

The whole return-time law has the following approximation in the sum of absolute differences.

```math
 f^\circ_1=\frac12+\frac1{2p},\qquad
 f^\circ_j=\frac{1-1/p}{4p}\rho^{j-2}\quad(j\ge2),\qquad
 4^{-g}\ll\sum_{j\ge1}|f_j-f^\circ_j|\ll\Delta,\qquad
 \Delta=(1+g)^4 2^{-g}.                                      \tag{1}
```

Thus (1) controls every set of return times, even one chosen separately at each prime. It applies with vanishing error to every hypothetical slow sequence with $`-\ln D^n(0,0)=o(\ln p)`$, and also to doubling at primes where its order exceeds $`\sqrt p`$. Doubling reaches all $`p`$ endpoints at width $`n`$. The additive errors allow different exponents for vanishing probabilities at the original width.

## A comparison of renewal laws

Put $`u_j=D^j(0,0)`$, $`v_j=u_j-1/p`$, $`U(z)=\sum_{j\ge0}u_jz^j`$ and $`F(z)=\sum_{j\ge1}f_jz^j=1-1/U(z)`$ for $`|z|<1`$. The last identity is the first-return decomposition. Before $`g`$ the binary endpoint map is injective, so $`u_j=2^{-j}`$. Also $`g\le n`$ by pigeonholing. The return estimate for the rooted forest coefficients gives $`\sum_{j\ge0}|v_j-(1-1/p)2^{-j}|\ll\Delta`$ uniformly. It uses monotonicity to bound the initial tail, dissociation at logarithmic width and contraction beyond the mixing time. Since $`2^{g-1}\le p`$, changing the reference geometric sequence gives

```math
                   \sum_{j\ge0}|v_j-2^{-j}|\ll\Delta.                  \tag{2}
```

[Return estimate in the last paragraph of the forest calculation](the-bulk-circle-and-forest-coefficients-of-the-punctured-affine-graph.md#the-probability-of-a-specified-root-at-every-forest-size)

Introduce $`A=(1-z/2)U-1`$, $`A^\circ=z/[2p(1-z)]`$ and $`W=(1+A^\circ)^{-1}=(1-z)/(1-\rho z)`$. The coefficient of $`A-A^\circ`$ at $`j\ge1`$ is $`v_j-v_{j-1}/2`$, and its constant coefficient is zero. Hence $`\|A-A^\circ\|_1\ll\Delta`$, where this norm sums absolute Taylor coefficients. One has $`\|W\|_1=2`$. The model generating function $`F^\circ=1-(1-z/2)W`$ has the coefficients in (1). The exact identity

```math
     F-F^\circ=(1-z/2)\frac{W^2(A-A^\circ)}{1+W(A-A^\circ)}
```

proves (1) by the norm-convergent geometric series when $`\Delta`$ is small. For larger $`\Delta`$ the two laws have distance at most two. The model has total mass one and mean $`p`$ by its geometric tail. The actual mean also equals $`p`$ by the uniform stationary law and the return-time formula for a finite irreducible chain. The affine steps generate all translations, giving irreducibility.

For the lower bound, $`f_1=1/2`$ while $`f^\circ_1=1/2+1/(2p)`$. At the first nontrivial relation the renewal identity gives $`f_g=u_g-2^{-g}`$: all earlier returns come from identical digits throughout, and the only earlier positive first return is at time one. There is at least one ordered pair of distinct colliding words and its reverse, so $`f_g\ge2\cdot4^{-g}`$. Since $`f^\circ_g\le1/(4p)`$, the discrepancies at one and at $`g`$ give the claimed lower bound. In particular the distance in (1) has a fixed power saving in $`p`$ exactly on sequences with $`g\gg\ln p`$.

For example, let $`x^k=2`$ or $`x^k=-2`$ with $`k\ln(2k)=o(\ln p)`$. A difference of two binary words of length $`j`$ can be written at the radical as a polynomial of degree below $`k`$ by grouping sites modulo $`k`$. A nonidentical pair gives a nonzero polynomial because each lane separately has distinct binary sums at $`\pm2`$. At every conjugate of the radical its absolute value is at most $`Ck2^{j/k}`$, by summing the geometric progression on each lane. The radical polynomial is Eisenstein, so a modular collision forces $`p\le(Ck)^k2^j`$ by the integral norm. Thus $`g\ge\log_2p-k\log_2(Ck)`$ and the distance in (1) is $`p^{-1+o(1)}`$ at every high-order reduction in this range, using its time-one lower bound.

Slow marks necessarily have $`g\to\infty`$. Otherwise infinitely many reduce a fixed signed polynomial and, on a subsequence, a fixed monic irreducible unit factor $`P`$ after trimming. A cyclotomic factor contradicts increasing order. A nontorsion unit has a conjugate of modulus larger than one, so a fixed stride gives dissociated powers by a geometric series. Through width $`c_P\ln p`$ all binary relations lift, since a nonvanishing signed polynomial there has nonzero resultant bounded by $`(c_P\ln p)^{\deg P}M(P)^{c_P\ln p}<p`$ for small enough fixed $`c_P`$. Conditioning on all other bits bounds the original collision by $`p^{-c'_P}`$, a contradiction. At doubling, $`g=n`$ since shorter integer binary words are distinct residues. Doubling has order above $`\sqrt p`$ along an infinite sequence of primes. [High-order primes near powers of two](the-centered-gaussian-and-the-fair-binary-collision-near-a-power-of-two.md)

## The elastic phase and the delay at the physical input

Suppose $`g\to\infty`$. Equality of the means makes $`\sum j|f_j-f^\circ_j|`$ twice its contribution from indices where $`f_j<f^\circ_j`$. Cut that contribution at $`4p\ln(2/\Delta)`$. The earlier terms cost $`O(p\Delta\ln(2/\Delta))`$ by (1), and the later terms cost at most the weighted geometric model tail, of the same order. Thus the laws sampled in proportion to their elapsed times also have vanishing total variation. In particular this controls $`p^{-1}\partial_\theta(F-F^\circ)(e^{i\theta})`$ uniformly. Write $`b=p/(p+1)`$. On the circle,

```math
                F^\circ(z)=\frac{1+1/p}{2}\,z\frac{1-bz}{1-\rho z}.
```

Its modulus is bounded below by an absolute constant since $`1-b\asymp1-\rho`$ and $`b,\rho\ge1/2`$. Thus $`F`$ is nonvanishing there for large $`p`$. For the Poisson kernel $`P_b(\theta)=(1-b^2)/|1-be^{i\theta}|^2`$, the phase derivative of $`F^\circ`$ is exactly $`1+(P_\rho-P_b)/2`$. The weighted estimate transfers its leading term to the actual return amplitude. Uniformly over $`-\pi\le\theta\le\pi`$, with $`t=p\theta`$,

```math
       \frac1p\partial_\theta\arg F(e^{i\theta})
          =\frac{2}{1+4t^2}-\frac{1}{1+t^2}+o(1).                     \tag{3}
```

For the model this follows first on bounded $`t`$ by Taylor expansion. The scaled Poisson kernels are $`O((1+t^2)^{-1})`$ throughout the remaining range by the cosine inequality.

There is a unitary experiment that measures both the elastic entry and the total incoming delay. Complete the contraction $`D`$ to the unitary with block rows $`(D,(I-DD^*)^{1/2})`$ and $`((I-D^*D)^{1/2},-D^*)`$. Treat the nonzero physical sites as internal. The exterior consists of the physical input zero and all the added channels. In this ordering write the unitary with block rows $`(K,C)`$ and $`(B,A)`$. Set $`L(z)=(I-zK)^{-1}C`$, $`S(z)=A+zBL(z)`$. Since $`K`$ has spectral radius less than one, these are analytic through the unit circle, and first-return decomposition gives $`S_{00}(z)=F(z)/z`$. The unitary sends $`(zL(z),I)`$ to $`(L(z),S(z))`$ as block columns. Taking inner products at two arguments $`w,z`$ gives $`I-S(w)^*S(z)=(1-\bar w z)L(w)^*L(z)`$. Differentiation in $`z`$ at $`w=z=e^{i\theta}`$ yields the Wigner–Smith time-delay matrix $`-iS^*\partial_\theta S=L^*L`$. [Julia dilation and its transfer matrix](the-duration-of-nearly-lossless-transmission-in-the-affine-walk.md#reading-a-channel-at-a-single-real-phase)

Denote its physical incoming diagonal by $`\mathcal Q_{00}`$. Put $`G_p=\sum_{j\ge0}v_j`$. At every high-order mark, uniformly in $`|\theta|\le\pi`$ as $`p\to\infty`$,

```math
          \frac{\mathcal Q_{00}(e^{i\theta})}{p}
                    =\frac{1}{1+G_p^2(p\theta)^2}+o(1).                \tag{4}
```

Indeed let $`D_0`$ be $`D`$ restricted to the orthogonal complement of the constants, and put $`V(z)=\sum v_jz^j`$. The uniform high-order mixing estimate gives $`T=(\ln p)^{O(1)}`$ with $`\|D_0^T\|\le1/2`$, hence $`\|(I-zD_0)^{-1}\|\le2T`$ on the circle. One also has $`|V'|\ll\sqrt T`$ there. At $`z\ne1`$, block inversion in the physical coordinates identifies $`((I-zD)^{-1}e_0)/U(z)`$ with the vector whose coordinates are one at zero and $`zL(z)e_0`$ on the internal sites. Consequently

```math
 \mathcal Q_{00}(z)+1
 =\frac{\|(I-zD)^{-1}e_0\|^2}{|U(z)|^2}
 =\frac{1}{p|1-z|^2|U(z)|^2}+O(T^2).                                 \tag{5}
```

Here $`|U(z)|\ge1/2`$ follows from renewal and $`|F(z)|\le1`$. At $`z=1`$, double stochasticity gives $`L(1)e_0=\mathbf1`$ on all $`p-1`$ internal sites, hence $`\mathcal Q_{00}(1)=p-1`$ exactly. For bounded $`t=p\theta`$, the first term of (5) divided by $`p`$ equals $`|1+p(1-z)V(z)|^{-2}`$ and differs from $`(1+G_p^2 t^2)^{-1}`$ by $`o(1)`$ by the derivative bound. For $`|t|>A`$ it is $`O(A^{-2})`$ by $`|U|\ge1/2`$, and the proposed profile has the same bound since $`G_p\ge1-1/p`$. Sending $`A`$ to infinity proves (4). By (2), $`G_p\to2`$ whenever $`g\to\infty`$. Thus the whole normalized incoming delay curve agrees between slow marks and fast doubling, including its peak at phase zero. [Mixing and resolvent derivative bounds](the-delayed-scattering-intensity-in-an-angular-window.md)

## What one delay measurement detects

At the single angle $`\theta=1/p`$ there are absolute constants $`c,C,B>0`$ such that, with $`e_p=C(\ln p)^B/p`$,

```math
 c\,4^{-g}-e_p
 \ \le\ \frac15-\frac{\mathcal Q_{00}(e^{i/p})}{p}
 \ \le\ C(1+g)^4 2^{-g}+e_p.                                         \tag{6}
```

Indeed $`u_j\ge2^{-j}`$ from coincident words and $`v_j\ge0`$ from the nonnegative Fourier products. Thus $`v_j-2^{-j}\ge-\min(1/p,2^{-j})`$. At $`j=g`$ the extra colliding pair and its reverse improve this lower bound to $`2\cdot4^{-g}-1/p`$. Summing, using (2) for the upper estimate, gives $`2\cdot4^{-g}-O(n/p)\le G_p-2\ll\Delta`$. At $`z=e^{i/p}`$ one has $`p(1-z)=-i+O(1/p)`$ and $`V(z)=G_p+O(\sqrt T/p)`$. In (5) this yields $`\mathcal Q_{00}(z)/p=(1+G_p^2)^{-1}+O(T^2/p)`$. The quantity $`G_p`$ belongs to a fixed compact interval in $`(0,\infty)`$ by (2), the boundedness of $`\Delta`$ and $`G_p\ge1-1/p`$. On that interval $`y\mapsto(1+y^2)^{-1}`$ has negative derivative bounded away from zero. Its value at two is $`1/5`$, proving (6).

Consequently the normalized delay at this angle approximates $`1/5`$ with error $`O(p^{-\eta})`$ for some fixed $`\eta>0`$ along a sequence if and only if $`g\gg\ln p`$ there. On sequences with $`g=o(\ln p)`$ the deficit is positive for all sufficiently large primes. This test measures the length of the first signed relation even though (3) and (4) yield the same leading profiles for very different collision exponents.
