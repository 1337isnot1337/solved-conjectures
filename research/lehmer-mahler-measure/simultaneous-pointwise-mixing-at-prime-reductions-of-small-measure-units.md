# Simultaneous pointwise mixing at prime reductions of small-measure units

Let $`H=\log M(\alpha)>0`$ for an algebraic unit of degree $`d`$. At a root $`x\in\mathbb F_p`$ of its minimal polynomial, let $`\mu_n`$ be the law of $`\sum_{i=0}^{n-1}\epsilon_i x^i`$ for independent fair bits, each uniform on $`\{0,1\}`$. For a reciprocal unit the same conclusions hold for the scalar law of $`\sum_{i=1}^n\epsilon_i(x^i+x^{-i})`$ whenever $`x+x^{-1}\in\mathbb F_p`$ is a reduction of $`\alpha+\alpha^{-1}`$. This includes nonsplit norm-one reductions. Write $`u_p`$ for uniform measure on $`\mathbb F_p`$.

On the dyad $`X<p\le2X`$, allow **all** units with $`d\le D=D(X)`$ and $`0<H\le H_0(X)`$, where $`H_0\to0`$ and $`(D+1)\log\log X=o(\log X)`$. Take any $`\eta\to0`$ satisfying

```math
 H_0^3+\frac{(D+1)\log\log X}{\log X}=o(\eta),
 \qquad c_0=\frac{113}{735}.
```

Outside $`O(X^{1-c\eta})`$ rational primes for an absolute $`c>0`$, the following holds simultaneously for every such unit and every indicated reduction.

```math
 \begin{aligned}
 nH\ge (1+c_0 H^2+\eta)\log p
 &\quad\Longrightarrow\quad
 p\lVert\mu_n-u_p\rVert_\infty\le X^{-c\eta},
 \\ nH\le(1-\eta)\log p
 &\quad\Longrightarrow\quad
 |\mathop{\mathrm{supp}}\mu_n|/p\le X^{-c\eta}.
 \end{aligned} \tag{1}
```

The second assertion holds at every prime in the dyad. Thus every residue has a representative above the first threshold. The estimates also give uniform total variation limits one and zero below and above the respective thresholds. For a common prescribed width across a band $`h_X\le H\le H_0`$, it suffices to use $`\lceil(1+c_0H_0^2+\eta)\log(2X)/h_X\rceil`$. The assertions quantify over the roots present and require no existence assumption about units of arbitrarily small positive measure. The [fixed-source cutoff](total-variation-cutoff-at-degree-one-primes-of-a-fixed-algebraic-unit.md) uses a similar sieve. We keep the degree and discriminant costs throughout.

## A rectangular large sieve with the discriminant visible

Let $`F`$ be a number field of degree $`k`$, with maximal order $`\mathcal O`$ and absolute discriminant $`\Delta`$. Use real coordinates at a real place and real and imaginary parts at a complex place. Suppose a finitely supported measure $`\nu`$ on $`\mathcal O`$ is supported in a translate of a box of coordinate radii $`R_i\ge1`$, with equal radii in each complex pair. Set $`V=\prod_iR_i`$. At every degree-one prime ideal $`\mathfrak p`$ write $`\widehat\nu_{\mathfrak p}(a)`$ for the Fourier transform after reduction, with the probability normalization. For an absolute $`C`$,

```math
 \sum_{X\lt p\le 2X}\ \sum_{N\mathfrak p=p}
 \sum_{a\in\mathbb F_p^\times}|\widehat\nu_{\mathfrak p}(a)|^2
 \le C^k (V+\Delta X^2)\sum_{v\in\mathcal O}|\nu(v)|^2. \tag{2}
```

Indeed, the nontrivial additive characters indexed here give distinct classes modulo the trace dual $`\mathfrak D^{-1}`$, where $`\mathfrak D`$ is the different. Their annihilator ideals under multiplication are exactly their respective $`\mathfrak p`$. A difference of representatives lies in $`(\mathfrak p\mathfrak q\mathfrak D)^{-1}`$, even when the ideals coincide. Thus every representative $`\gamma`$ of a difference between distinct characters satisfies $`|N\gamma|\ge 1/(4\Delta X^2)`$. The same bound holds for nonzero shifts of the zero class. This is separation in the trace pairing.

For completeness, weight the lattice by a product of $`\mathop{\mathrm{sinc}}^2(\pi u v_i/(2R_i))`$ translated to the box center, where $`\mathop{\mathrm{sinc}}(t)=\sin(t)/t`$. Choose $`u^k=\min(1,V/(8^k\Delta X^2))`$. The weight is at least $`(2/\pi)^{2k}`$ on the box. Its Fourier transform has support in $`|\xi_i|\le u/(2R_i)`$ and supremum at most $`2^kVu^{-k}`$. In the Euclidean form of the trace pairing the complex coordinates of $`\xi`$ are twice the real and negative imaginary parts of $`\gamma`$. Hence this support has $`|N\gamma|<1/(4\Delta X^2)`$ throughout. Poisson summation on $`\mathcal O`$ kills every off-diagonal term of the weighted dual large-sieve quadratic form. Each diagonal term is at most $`2^kVu^{-k}/\mathop{\mathrm{covol}}(\mathcal O)`$, and the covolume is $`2^{-r_2}\sqrt\Delta`$. Duality gives (2).

## Two independent parts at every source

Take the last $`e=2^s`$ in the initial tower of degree-halving squarings, starting with $`e=1`$, and put $`\beta=\alpha^e`$. Then $`[\mathbb Q(\alpha):\mathbb Q(\beta)]=e\le d`$, $`\mathbb Q(\beta)=\mathbb Q(\beta^2)`$, and $`\log M(\beta^2)=2H`$ by the absolute-height formula. At $`N=2em`$ use the disjoint sets of exponents $`U=\{2ei+r:0\le i<m,\ 0\le r<e\}`$ and $`e+U`$. The first partial sum in characteristic zero is

```math
 \sum_{r=0}^{e-1}\alpha^r\sum_{i=0}^{m-1}\epsilon_{ir}(\beta^2)^i .
```

The powers of $`\alpha`$ shown outside the inner sums are independent over $`\mathbb Q(\beta)`$. The collision probability is therefore the product of the $`e`$ inner collision probabilities. The other partial sum has the same probability. The finite seven-site bound at measure $`2H`$ bounds each partial law $`\nu`$ by

```math
 \sum_v \nu(v)^2\le
 \exp\bigl(-N[H-c_0H^3-O(H^4)]\bigr). \tag{3}
```

The implied constant is independent of the source, its signature and the strip width. [Finite binary collision bound](biased-binary-differences-and-the-largest-polynomial-residue-class.md#fair-binary-differences-and-the-full-cube).

For the scalar trace use $`1+U`$ and $`1+e+U`$ and apply $`z\mapsto z+\iota z`$ to each partial sum in $`K=\mathbb Q(\alpha)`$, where $`\iota\alpha=\alpha^{-1}`$. Any difference $`v`$ in one fiber has $`v=-\iota v`$. In each pair of embeddings the extension with $`|\sigma\alpha|\le1`$ bounds $`|\sigma v|\le N`$, giving the same bound at the other extension. There are at most $`(CN)^d`$ such differences. Indeed, two algebraic integers in the same coordinate cell of side $`1/2`$ have difference of absolute norm strictly less than one. Cauchy–Schwarz on fibers shows that projection costs at most this factor in (3).

## Common exceptional primes and both time bounds

For an ordinary sum through $`N`$ the product of the embedding radii is at most $`(2N)^d e^{NH}`$. For traces use $`E=\mathbb Q(\alpha+\alpha^{-1})`$, with radii $`2N\max(|\sigma\alpha|,|\sigma\alpha|^{-1})^N`$ over the embeddings of $`E`$, choosing either extension. The product is at most $`(2N)^{d/2}e^{NH}`$. Mahler's discriminant bound gives $`|\mathop{\mathrm{disc}}P|\le d^d e^{2(d-1)H}`$ for the minimal polynomial $`P`$. The field discriminants satisfy $`\Delta_E^2\le\Delta_K\le|\mathop{\mathrm{disc}}P|`$. Moreover if $`P(T)=T^{d/2}Q(T+T^{-1})`$, pairing roots in the discriminant gives $`|\mathop{\mathrm{disc}}P|=|Q(2)Q(-2)|\,|\mathop{\mathrm{disc}}Q|^2`$. Thus all the dyadic primes eventually exceed both polynomial discriminants and every indicated residue root comes from a degree-one prime of the corresponding maximal order.

For each polynomial choose $`N`$ by rounding $`(1+c_0H^2+\eta/2)\log(2X)/H`$ up to a multiple of $`2e`$. Dobrowolski's bound gives $`1/H\ll(\log(3d))^3`$, so $`\log(2N)=O(\log\log X)`$ uniformly. The rounding costs at most $`2dH=o(\eta\log X)`$ in $`NH`$. Consequently $`N`$ fits below every upper-threshold width in (1) and $`NH=(1+o(1))\log X`$. Combining (2) and (3), for either partial law, even after projection to the trace field, gives

```math
 \sum_{X\lt p\le2X}\sum_{N\mathfrak p=p}\sum_{a\ne0}
      |\widehat\nu_{\mathfrak p}(a)|^2\le X^{1-\eta/3}
```

for all sufficiently large $`X`$. Indeed the box term is at most $`X^{1+o(1)}`$, the discriminant term is at most $`X^{2+o(\eta)}`$, and (3) including its trace cost gives $`X^{-1-\eta/2+o(\eta)}`$. The number of source polynomials is $`\exp(O(D))`$ by applying the fixed cap $`M\le2`$ in Dubickas–Konyagin and summing over the degrees. Their formula (5) on p. 328 gives this bound also when the allowed measures shrink. [Dubickas and Konyagin, *On the number of polynomials of bounded measure*](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4).

Markov's inequality after summing over that list removes $`O(X^{1-\eta/6})`$ rational primes and leaves both partial Fourier energies at each marked root at most $`X^{-\eta/12}`$. For independent partial sums Fourier inversion and Cauchy–Schwarz bound the relative pointwise error by the geometric mean of those energies. Further independent digits preserve this bound. For the lower-threshold assertion cover the full ordinary or trace box by cells of side $`1/2`$. Each cell has at most one algebraic integer as above, so even the native support has size $`\le(C(1+n))^d e^{nH}`$. This proves (1).

## Disjoint logarithmic-size sets that each represent every residue

Suppose $`1<\lambda<2`$ is Salem, $`H=\log\lambda`$ and $`H\le H_0\to0`$. In this section only $`(D+1)\log\log X=o(\eta\log X)`$ is required of the slack $`\eta\to0`$. Let $`N_p=\lfloor(1+\eta)\log p/H\rfloor`$. Except at $`O(X^{1-c\eta})`$ primes in the dyad, the following results apply simultaneously to all these sources, their marked reductions, and every integer $`2\le r\le\lfloor(\log2)/H\rfloor`$. Partition the positions by their exponent modulo $`r`$. **Any two classes together represent every residue by binary subset sums.** Each class alone represents all but $`O(p X^{-c\eta})`$ residues. The conclusions hold for ordinary powers and for the scalar traces indexed by positive radii, with $`N_p`$ denoting the number of positions or radii respectively.

Put $`\beta=\lambda^r\le2`$. Choose the same length $`m`$ for each class by taking $`N=rm`$ to be the first multiple of $`r`$ at or above $`(1+\eta/2)\log(2X)/H`$. Since $`rH\le\log2`$, every $`N_p`$ in the dyad contains this length. In each class choose one word for every integer target $`0\le v<\lfloor\beta^m\rfloor`$. Starting with $`v`$, subtract the largest power of $`\beta`$ that fits and repeat while the remainder is at least one. All exponents are below $`m`$ and strictly decrease. The final sum belongs to $`(v-1,v]`$, so different integer targets give different native values. This greedy construction also bounds the number of selected powers. With
```math
 s(\beta)=\left\lfloor 1+\frac{\log(1/(\beta-1))}{\log\beta}\right\rfloor ,
```
their exponents have gaps at least $`s(\beta)`$. Indeed, immediately after selecting $`\beta^i`$ the remainder is strictly smaller than $`(\beta-1)\beta^i\le\beta^{i-s(\beta)+1}`$. Each chosen word has weight at most $`1+m/s(\beta)`$. [Parry, greedy expansions](https://doi.org/10.1007/BF02020954)

Sample the integer targets uniformly. Each class has native collision probability $`1/\lfloor\beta^m\rfloor\le 2e^{-NH}`$, since its ordinary values are these distinct sums multiplied by the same power of $`\lambda`$. For the trace version choose the positive starting exponent $`a\in[1,r]`$ of the class. Divide the real trace value by $`\lambda^a`$. Its positive-power part belongs to $`(v-1,v]`$ and its reflected part lies between zero and $`\lambda^{-2a}/(1-\beta^{-1})`$. Equal trace values can therefore involve at most $`2+(1-\beta^{-1})^{-1}`$ integer targets. Projection costs at most this factor in collision probability, uniformly in $`m`$. The embedding volumes of the individual laws are bounded by the corresponding volumes for the entire $`N`$-position word. Applying (2) therefore costs at most $`X^{1-\eta/2+o(\eta)}`$ per class in the sum of the squared nontrivial Fourier coefficients. Summing over classes and strides costs at most $`O((1+1/H)^2)`$ per source, whose logarithm is $`O(\log\log X)`$ by the degree bound for Mahler measure. Sum over source polynomials and apply Markov's inequality as above. At each surviving prime every class has nontrivial Fourier energy at most $`X^{-c\eta}`$. By Parseval this bounds its missing fraction. By Fourier inversion and Cauchy–Schwarz, the sum of any two distinct classes has point probabilities $`(1+O(X^{-c\eta}))/p`$. The sampled words use disjoint positions, so all these outputs are genuine binary sums.

For a fixed Salem source $`1<\lambda\le\sqrt 2`$, the same proof with $`r=2`$ yields a more explicit width at almost all marked primes, including the degree-ten Lehmer source. For each fixed $`A>1`$, round $`(\log(2X)+A\log\log X)/H`$ up to an even integer. Each lane has native collision probability $`O_\lambda(X^{-1}(\log X)^{-A})`$, also for scalar traces by the preceding bound. Its embedding volume is $`X^{1+o(1)}`$. Formula (2) gives total nontrivial Fourier energy $`O_\lambda(X/(\log X)^A)`$ across the dyad; in particular, except at that many primes, both energies are below one half, which proves full coverage. The upper bound for the first full width is consequently $`(\log p+A\log\log p)/H+O_\lambda(1)`$ (with the bounded term also allowed to depend on $`A`$).

Taking $`r=\lfloor(\log2)/H\rfloor`$ gives $`(1+o(1))(\log2)/(2H)`$ pairwise disjoint sets of positions whose subset sums each equal the whole group. Each set uses at most $`(2+o(1))\log_2p`$ positions, inside one common window of $`N_p`$ positions. Any list whose binary sums cover the prime cycle needs at least $`\lceil\log_2p\rceil`$ positions. The construction thus attains at least half the counting upper bound for the number of disjoint covers, to first order, even when $`\eta\to0`$.

There is a second choice of stride if the number of nonzero digits in a representation matters. Let $`r\to\infty`$ so slowly that $`\log r=o(\log(1/H))`$, for example $`r=\lceil\log(1/H)\rceil`$. Then $`\beta-1\sim rH`$ and $`s(\beta)\sim\log(1/H)/(rH)`$. In each of $`\lfloor r/2\rfloor`$ disjoint pairs, **every residue** has a representation with at most $`(2+o(1))\log p/\log(1/H)`$ nonzero digits. Within each single class, all but $`o(p)`$ residues have a representation with at most $`(1+o(1))\log p/\log(1/H)`$ nonzero digits. These weights count the positive radii in the trace observable; mirroring uses two ordinary bits per selected radius.

The last constant is sharp for almost all residues even if all $`N_p`$ positions are allowed. For $`w=(1-\delta)\log p/\log(1/H)`$ the log of the number of binary inputs of weight at most $`\lfloor w\rfloor`$ is at most $`w\log(eN_p/w)`$. Here $`\log(eN_p/w)=\log(1/H)+\log\log(1/H)+O(1)`$ for $`\delta\to0`$. Taking $`\delta=3\log\log(1/H)/\log(1/H)`$ gives $`o(p)`$ possible outputs under the stated limits. This counts words and works for either observable. The full window still costs about $`(\log p)/H`$ consecutive sites; thinning it controls how many of those sites a representation actually uses.
