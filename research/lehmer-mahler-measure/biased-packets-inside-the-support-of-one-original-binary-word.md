# Biased packets inside the support of one original binary word

Let $`p`$ be prime, $`m=\lceil\log_2p\rceil`$ and $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. Let $`Y=|S_m(x)|`$ count the modular endpoints of one binary word. Write $`u`$ for its fair collision probability, $`E=-\ln u`$ and $`h=E/m`$. Use the full monic unit plateau polynomial $`D`$ for the comparison started at width $`2m`$. Write $`d=\deg D`$, $`A`$ for its $`d`$-by-$`m`$ original power-basis remainder matrix, $`G=AA^{\mathsf T}`$ and $`V=G^{-1/2}A`$, with columns $`v_i`$. Set $`T=\sum_{I\subseteq[0,m),\,|I|=d}|\det V_I|`$. [Construction of the full polynomial and its relation lattice, (8)–(9)](scattering-through-a-free-dilation-between-two-binary-words.md#an-upper-bound-from-the-original-word).

For all sufficiently large $`p`$ and sufficiently small $`h`$, with absolute thresholds and constants,
```math
 \ln Y\ge E+\ln T-\frac d2\ln(E/d)-Cd,                               \tag{1}
```
```math
 \ln Y\ge E+\frac d2\ln\frac{d}{hE}-C'd.                             \tag{2}
```
The sets counted in these bounds come from single binary words of exactly the given width. Along a slow sequence where $`hE/d\to0`$, the extra log cardinality above $`E`$, divided by $`d`$, tends to infinity. For large $`E/d`$ compared with $`1/h`$, (2) can be weaker than the elementary $`\ln Y\ge E`$. A uniform positive growth rate remains open. The argument uses a mixture of laws on the original cube. The [box estimate for specified determinant-basis labels](which-binary-differences-carry-the-native-covariance-determinant.md#higher-stack-returns-and-the-side-length-of-a-determinant-basis) counts sums of repeated word differences.

## Lower collision cost at every chosen mean

Give the bits independent probabilities $`(1+b_i)/2`$, with $`|b_i|\le\delta<1`$. Write $`u_b`$ for their modular collision probability. Pointwise on field characters the squared Fourier transform is the product of $`\cos^2\theta_i+b_i^2\sin^2\theta_i`$, where $`\theta_i=\pi t x^i/p`$. Replacing $`b_i^2`$ by $`s=\delta^2`$ can only increase this product. Its character average at common $`s`$ is the probability that two $`s`$-correlated fair words have equal endpoints. At each site their bits agree with probability $`(1+s)/2`$, and each sign of disagreement has probability $`(1-s)/4`$.

For $`f_y`$ the indicator of the fair Boolean fiber of $`y`$ and $`T_s`$ the Boolean noise operator, the last probability is $`\sum_y\|T_{\sqrt{s}}f_y\|_2^2`$. Bonami–Beckner hypercontractivity bounds it by $`\sum_y\|f_y\|_{1+s}^2=\sum_y\mu(y)^{2/(1+s)}`$, with $`\mu`$ the fair endpoint law. Hölder interpolation between exponents $`1`$ and $`2`$ gives at most $`(\sum_y\mu(y)^2)^{(1-s)/(1+s)}`$. In particular
```math
                  -\ln u_b\ge \frac{1-s}{1+s}E\ge E-2sE.              \tag{3}
```
This applies the noise estimate separately at each desired mean. [Erasure estimate (6)](what-random-thinning-retains-at-one-slow-prime-multiplier.md#a-finite-lower-bound-from-the-masked-collision-kernel).

Work with the centered native vector $`V(B-\mathbf1/2)`$ of such a binary word. It has covariance at most $`I_d/4`$, by $`VV^{\mathsf T}=I_d`$. Thus at least $`3/4`$ of its mass is within Euclidean distance $`\sqrt d`$ of its mean $`c`$. The means fill the entire dilate $`\delta Z`$ of the zonotope $`Z=\sum_i[-v_i/2,v_i/2]`$. Each $`c`$ admits a product law realizing it. Let $`S(c)`$ be the set of actual modular endpoints of words in the indicated ball in the centered native coordinates. Cauchy–Schwarz and (3) give $`|S(c)|\ge(9/16)\exp(E-2sE)`$.

## Packing centers without identifying modular residues

Let $`L_m=\{a\in\mathbb{Z}^m:\sum_i a_ix^i=0\bmod p\}`$ and $`\Gamma=VL_m`$. Under the plateau's padded orthogonal projection $`\Pi`$, shift and pad the original word by the isometric site injection $`J`$. The map $`\Pi J`$ has exactly the rational kernel of $`A`$. Further, $`\Pi J L_m`$ lies in the full projected modular lattice because the shift multiplies evaluation by a unit at $`x`$. Thus $`\Pi J=UV`$ with $`U=\Pi J V^{\mathsf T}`$ a contraction and injective on $`\mathbb{R}^d`$, since its rank is $`d`$. The lattice $`U\Gamma`$ is a sublattice of the padded modular lattice, and contractions can only decrease volumes. Therefore every rank-$`j`$ sublattice of $`\Gamma`$ has determinant at least $`e^{wj}`$, where $`w\ge a_0/h`$ for an absolute $`a_0>0`$. Indeed the full width-$`2m`$ filtration has $`w=(\ln2)(\ln p)/(8E_{2m})`$, where $`E_{2m}\le2E`$ is the fair collision cost at width $`2m`$. Discreteness follows either from this injection or from the integral coordinates $`G^{-1/2}A L_m`$. The plateau supplies $`d\ll E/\ln(2+1/h)`$, so shrink the absolute threshold on $`h`$ to have $`d/E\le1/8`$. [Padding and rank-sensitive transfer, (3)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial).

Take $`s=\delta^2=d/E`$. Every center has norm at most $`\delta\sqrt m/2`$, since $`V`$ is a contraction. Two centers separated by more than $`2\sqrt d`$ in the quotient metric modulo $`\Gamma`$ give disjoint $`S(c)`$. A shared residue would give two coefficient words differing by an element of $`L_m`$, hence a projected difference in $`\Gamma`$. A maximal such separated family of centers covers $`\delta Z`$ by the radius-$`2\sqrt d`$ balls around their $`\Gamma`$-translates. For each center only $`\gamma`$ with $`\|\gamma\|\le\delta\sqrt m+2\sqrt d\le3\sqrt{d/h}`$ are needed. The weakly stable lattice Gaussian estimate bounds their number, for $`s_0^2=9\pi/h`$, by
```math
 e^d\sum_{\gamma\in\Gamma}e^{-\pi\|\gamma\|^2/s_0^2}
 \le e^d[1-\exp\{-e^{2w}/(2\mathrm e s_0^2)\}]^{-d}
 \le (2\mathrm e)^d.
```
The last inequality holds for all sufficiently small $`h`$. The volume of a Euclidean ball of radius $`2\sqrt d`$ is at most $`(2\sqrt{2\pi\mathrm e})^d`$. The zonotope volume formula gives $`\mathop{\mathrm{vol}}_d(\delta Z)=\delta^d T`$. Decomposing a zonotope into full-dimensional basis parallelotopes yields their absolute determinants. Equivalently, use the usual projection recursion for adding one segment. The packing therefore has at least $`\delta^d T/(4\mathrm e\sqrt{2\pi\mathrm e})^d`$ centers. Multiply by the per-center bound for $`S(c)`$ to prove (1), absorbing the factor $`9/16`$ in the absolute constant. A fractional lower bound on the packing count causes no problem. [Projected lattice Gaussian estimate](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#bounding-each-projected-atom-relative-to-the-zero-atom).

## Keeping the interior minors of the geometric word

For $`j\ge d`$ write $`G_j=\sum_{i<j}a_i a_i^{\mathsf T}`$ in the fixed power basis. The shift matrix $`M`$ of $`D`$ is integral unimodular and $`a_i=M^i a_0`$. Set $`1+s_j=\det G_{j+1}/\det G_j`$. The determinant lemma applied after removing the first column gives $`s_j=a_0^{\mathsf T}(MG_jM^{\mathsf T})^{-1}a_0`$. Hence $`s_j`$ decreases. Put $`f(t)=-\ln[(1+e^{-t/2})/2]`$. The native fair collision entropy $`E_D(j)`$ has $`E_D(j+1)-E_D(j)\ge f(s_j)`$. The shifted $`j`$-site signed atom at $`a_0`$ is at most $`e^{-s_j/2}`$ times its zero atom by the tilted atom bound, and adjoining the first independent signed bit averages those two atoms. The full-mask transfer (3) of the added-block estimate gives $`E_D(m)\le E+C d\epsilon(h)\le 2E`$ at sufficiently small $`h`$, with $`\epsilon(h)=o(1)`$. For $`m/2\le j<m`$, summing the increments from $`d`$ through $`j`$ gives $`(j-d+1)f(s_j)\le E_D(m)`$. Since $`d\le m/4`$ and $`f(t)\ge c\min(t,1)`$ for $`t\ge0`$, one has $`s_j\le Ch`$ at each such $`j`$ for sufficiently small $`h`$. [Native atom and Gram determinant calculation, (4)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#one-bit-after-an-arbitrary-prefix).

Take $`\ell=\lfloor d/h\rfloor`$, so $`\ell\le m/8`$ and $`\ell+1\ge d`$. For an interior site $`\ell\le i<m-\ell`$, compare its full leverage
```math
 \|v_i\|^2=\sup_{g\ne0}\frac{|g(a_i)|^2}{\sum_{j\lt m}|g(a_j)|^2}
```
with that on an $`(\ell+1)`$-site window containing $`i`$. The shorter denominator gives an upper bound. By invertibility of $`M`$ the possible evaluation rows on any such window are the same translated row space. The site can occupy each relative position $`0,\ldots,\ell`$. The shorter-window leverages sum to $`d`$, so every full interior leverage is at most $`d/(\ell+1)\le h`$.

Write $`V_{\mathrm{int}}`$ for these central columns. Their unwhitened Gram matrix is $`M^\ell G_{m-2\ell}(M^\ell)^{\mathsf T}`$. Consequently
```math
 \det(V_{\mathrm{int}}V_{\mathrm{int}}^{\mathsf T})
 =\frac{\det G_{m-2\ell}}{\det G_m}
 \ge\exp(-Ch\ell)\ge\exp(-Cd),
```
by the late determinant ratios. Each interior $`d`$-minor of $`V`$ has absolute value at most $`h^{d/2}`$ by Hadamard. Since their squares sum to $`\det(V_{\mathrm{int}}V_{\mathrm{int}}^{\mathsf T})`$ by Cauchy–Binet, $`T\ge h^{-d/2}\exp(-Cd)`$. Substitution in (1) proves (2).
