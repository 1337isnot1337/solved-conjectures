# A positive additive gap from sparse integer carries at fixed reductions

Let $`P`$ be the monic irreducible polynomial of a nontorsion algebraic unit $`\alpha`$, of degree $`d`$ and logarithmic Mahler measure $`H=\sum_{P(z)=0}\log^+|z|`$. Fix $`C>0`$ and use $`n=\lceil C\ln p\rceil`$. At each nonzero root $`y`$ of $`P`$ modulo a prime $`p`$, put equal weight on the $`2n`$ additive jumps $`\pm y^i`$, $`0\le i<n`$. The normalized Laplacian gap is the minimum over $`h\ne0`$ of the mean of $`1-\cos(2\pi h y^i/p)`$.

If $`CH\ge2`$, then for each $`\varepsilon>0`$ there is $`\eta=\eta(P,C,\varepsilon)>0`$ such that **every reduction has gap at least $`8\eta`$**, outside $`O_{P,C,\varepsilon}(X^\varepsilon)`$ primes in $`X<p\le2X`$. If $`1<CH<2`$, the same proof gives a positive gap outside $`O_{P,C}(X^{1-c})`$ primes for some $`c>0`$. A single nonzero character with sufficiently small mean squared angle would violate the conclusion.

## Counting the integer carries

One can use any nonzero integer polynomial $`F=PR`$. Only roots with $`R(y)\ne0\bmod p`$ are considered. The choice $`F=P`$ always works. Write $`W=\|F\|_1`$ and $`t_i=[hy^i]_p/p`$ using centered representatives. If $`n^{-1}\sum_i t_i^2\le\eta`$, the integer carries $`c_i=\sum_j F_jt_{i+j}`$ on complete windows satisfy $`\sum_i c_i^2\le W^2\eta n`$ by the triangle inequality for shifted vectors in Euclidean norm. Their magnitudes are at most $`W/2`$. For $`\rho=W^2\eta\le1/2`$ at most $`\rho n`$ carries are nonzero, so at a given width there are at most $`\exp(n f_W(\rho))`$ strings by the binary entropy bound for a Hamming ball, with

```math
 f_W(\rho)=-\rho\ln\rho-(1-\rho)\ln(1-\rho)+\rho\ln(2W+1).
```

Put $`m=\deg F`$ and assume $`n\ge m`$. Let $`O=\mathbb Z[\alpha]`$. To each triple associate, for $`0\le i\le n-m`$, a point of $`\mathbb Q(\alpha)`$,

```math
 U_i=\sum_{j=0}^{m-1} L_j(\alpha)t_{i+j},\qquad
 \sum_j L_j(Z)T^j=V_F(T,Z)=\frac{F(T)-F(Z)}{T-Z}.
```

The endpoint identity $`U_{i+1}-\alpha U_i=c_i`$ follows by comparing coefficients, since $`F(\alpha)=0`$. Hence differences of points from two triples in one carry class satisfy $`U_i-U_i'=\alpha^i(U_0-U'_0)`$. For every embedding $`\sigma`$, the coefficients $`L_j(\sigma\alpha)`$ have magnitude at most $`W`$: divide $`F(T)`$ by $`T-\sigma\alpha`$ starting at the leading end for $`|\sigma\alpha|\le1`$ and at the constant end for $`|\sigma\alpha|\ge1`$. Applying the bound at the first and last positions yields, for $`\gamma=U_0-U'_0`$,

```math
   |\sigma\gamma|\max(1,|\sigma\alpha|^{n-m})\le mW .
```

For distinct triples there is also a lower bound, uniform in discriminants and conductors:

```math
                         |N_{\mathbb Q(\alpha)/\mathbb Q}(\gamma)|
                         \ge (4X^2)^{-1}.                               \tag{1}
```

Indeed $`pU_0\in O`$ and $`pU_0\bmod p=h V_F(y,\alpha)`$. In $`O/pO`$ the vector $`V_F(y,\alpha)=R(y)V_P(y,\alpha)`$ is nonzero: $`V_P(y,T)`$ is monic of degree $`d-1`$ in $`T`$, and $`R(y)\ne0`$. Multiplication by $`\alpha`$ on this vector has eigenvalue $`y`$. For different primes $`pp'\gamma`$ is nonzero modulo $`pO`$. At the same prime, $`p\gamma`$ is nonzero for different marked roots because their eigenvectors have distinct eigenvalues. If the root is the same, distinct $`h`$ give different multiples of a nonzero vector. In particular $`\gamma\ne0`$, so none of its conjugates vanish.

The evaluation ideal $`I=(p,\alpha-y)`$ has index $`p`$ in the order $`O`$. The eigenvector identity gives $`U_0 I\subset O`$, also at ramified primes. Thus $`\gamma(I\cap I')\subset O`$. The intersection has index at most $`pp'`$, whether the primes are different or coincide. Taking determinants of multiplication gives $`|N(\gamma)|[O:I\cap I']\ge1`$, proving (1).

Scale the coordinate at $`\sigma`$ by $`\max(1,|\sigma\alpha|^{n-m})`$. The separation in maximum norm is at least $`\Delta=(e^{(n-m)H}/(4X^2))^{1/d}`$, and every point lies in a ball of radius $`mW`$ around any one of the points in its class. The ambient real dimension is $`d`$, since conjugate coordinates are paired. Packing disjoint open balls of radius $`\Delta/2`$ gives at most $`(1+2mW/\Delta)^d`$ points per class. At one width the number of bad **prime, root, character triples** is therefore at most

```math
 e^{n f_W(\rho)}\,3^d\left(1+4X^2(mW)^d e^{-(n-m)H}\right).         \tag{2}
```

There are $`O_C(1)`$ widths. For fixed data (2) gives $`O_{P,R,C}(X^{C f_W(\rho)}(1+X^{2-CH}))`$. Choose $`0<\rho\le1/2`$ with $`C f_W(\rho)<\varepsilon`$ when $`CH\ge2`$, or $`C f_W(\rho)<CH-1`$ when $`1<CH<2`$. Outside the counted primes every nonzero character has mean squared angle greater than $`\eta=\rho/W^2`$. The gap conclusion follows from $`1-\cos(2\pi t)\ge8\|t\|^2`$, where $`\|t\|`$ is distance to the nearest integer.

In particular the endpoint $`CH\ge2`$ allows **moving sparse hosts with a uniform gap**. Fix an integer $`W_0`$ and let $`m\le M=M(X)`$, with $`M\ln(2MW_0)=o(\ln X)`$. Use all integer $`F`$ of degree at most $`M`$ with $`\|F\|_1\le W_0`$ and all their monic irreducible unit factors $`P`$ with $`CH\ge2`$. There are $`O_{W_0}((M+1)^{W_0+1})`$ choices of a host and a factor, by specifying at most $`W_0`$ signed monomials with repetition and one of at most $`M`$ factors. As $`H\le\ln W_0`$, the full overhead in (2) is $`X^{o(1)}`$. Taking $`C f_{W_0}(\rho)<\varepsilon/2`$ gives one positive gap $`8\rho/W_0^2`$ at **all** these marked roots with $`(F/P)(y)\ne0`$ off $`O_{C,W_0,\varepsilon}(X^\varepsilon)`$ primes for sufficiently large $`X`$. More generally the same proof applies with $`m\le n`$ whenever $`d\ln(3mW_0)+mH=o(\ln X)`$ uniformly over the retained factors.

The constant $`CH=1`$ is the exact transition for a fixed positive gap outside a density-zero set of primes. On a prefix of length $`j`$, the fixed-source lattice bound supplies a nonzero character with all angles at most $`O_P((e^{jH}/p)^{1/d})`$ whenever this tends to zero. Indeed the lattice of initial phases and their integral translates has covolume $`1/p`$; in conjugate coordinates a symmetric box of volume $`c_P t^d e^{-jH}`$ bounds every prefix angle by $`t`$. Take its volume greater than $`2^d/p`$ and apply Minkowski. A nonzero lattice point in this box cannot have all its initial coordinates integral when $`t<1/2`$. For $`CH<1`$ use $`j=n`$, giving a polynomially small gap on every reduction. When $`CH=1`$ take $`j=n-\lceil 2d\ln n/H\rceil`$. The prefix angles are $`O_P(n^{-2})`$; the missing $`O_P(\ln n)`$ terms contribute at most two each to the Laplacian sum. Thus the gap at the endpoint is $`O_P(\ln n/n)`$ at **every** reduction. For $`CH>1`$, (2) gives a fixed positive gap on all but a vanishing fraction of the dyadic primes. [Fixed-source lattice and its box](the-hilbert-schmidt-profile-and-cubic-crossover-of-the-affine-walk.md#the-symmetric-trace-on-a-fixed-algebraic-source)

## At one prime the spectral count controls ordinary binary sums

Fix $`p,y`$ and retain the preceding host and the condition $`R(y)\ne0`$. The ideal in (1) is now the same for any two characters, giving $`|N(\gamma)|\ge1/p`$. Let $`B`$ count the nonzero $`h`$ with mean squared angle at most $`\eta`$. The identical packing shows

```math
 B\le 3^d e^{n f_W(\rho)}\left(1+p(mW)^d e^{-(n-m)H}\right),
 \qquad \rho=W^2\eta\le 1/2.                                          \tag{3}
```

For a sum of independent fair bits on the original powers let $`J`$ be its collision probability and $`Y_n(y)`$ its support size. Parseval gives $`J=p^{-1}\sum_h\prod_{i<n}\cos^2(\pi h y^i/p)`$. The inequality $`\cos^2(\pi t)\le e^{-\pi^2\|t\|^2}`$ follows by integrating $`\tan u\ge u`$ on $`[0,\pi/2)`$. It gives the finite bounds

```math
      J\le (1+B)/p+e^{-\pi^2\eta n},\qquad Y_n(y)\ge1/J.              \tag{4}
```

For a fixed source choose $`0<\rho<1/2`$ with $`C f_W(\rho)<\tfrac12\min(1,CH)`$. Then (3)–(4) give $`J\ll_{P,R,C}p^{-\gamma}`$ with $`\gamma=\min(\tfrac12,\tfrac12 CH,\pi^2 C\rho/W^2)>0`$ at every sufficiently large reduction with $`R(y)\ne0`$, without exceptional primes. The largest atom is at most $`\sqrt J`$. Uniformly for moving hosts of coefficient one-norm $`W\le W_0`$, the same proof gives $`J\ll p^{-c(C,W_0,\kappa)}`$ if $`(n-m)H\ge\kappa\ln p`$ and $`d\ln(3mW_0)\le\tfrac12\min(1,\kappa)\ln p`$. It suffices to take $`C f_{W_0}(\rho)<\tfrac14\min(1,\kappa)`$. A polynomially small fraction of characters with small angles can therefore coexist with large ordinary support at the same prime.

## Bringing a global gap back to the original power list

A plain power gives a test without an order condition. Choose a prime $`b`$ with $`b-1>d^2`$ and $`CbH\ge2`$. No two conjugates of $`\alpha`$ have the same $`b`$th power, since their quotient would have order $`b`$ and degree at most $`d^2`$. Thus $`\alpha^b`$ has irreducible polynomial $`P^{[b]}`$ of the same degree, log measure $`bH`$ and coefficient one-norm at most $`2^d e^{bH}`$. At every reduction $`x`$ of $`P`$, $`y=x^b`$ is a root of this new polynomial. Outside $`O_{P,C,b,\varepsilon}(X^\varepsilon)`$ primes its graph at width $`n`$ has gap at least $`8\eta`$, taking $`W=\lceil 2^d e^{bH}\rceil`$, $`C f_W(\rho)<\varepsilon`$ and $`\eta=\rho/W^2`$. No congruence on the order of $`x`$ is required.

Write $`Y_n(z)`$ for the number of ordinary binary sums at $`z`$. Its own support has outgoing conductance at most $`(\log_2 Y_n(z))/(2n)`$. By testing its centered indicator, a gap of $`8\eta`$ forces conductance at least $`4\eta`$ on sets of size at most $`p/2`$. Partition the exponent sites $`0,b,\ldots,b(n-1)`$ into the $`b`$ intervals of length $`n`$ covering $`[0,bn)`$. Each piece is a scaled sublist of the original list at $`x`$, proving

```math
 Y_n(x)\ \ge\ Y_n(x^b)^{1/b}
 \ \ge\ \min\!\left((p/2)^{1/b},\,2^{8\eta n/b}\right).               \tag{5}
```

The loss in the original-width exponent is the factor $`1/b`$ in (5). [Conductance of the binary support](the-binary-support-itself-is-a-small-cut-in-the-power-cayley-graph.md)

## Primitive torsion twists in the same subgroup

Return to fixed $`P`$. Take a prime $`\ell`$ unramified in its normal closure and with $`\ell-1>d^2`$. Write $`\zeta`$ for a primitive $`\ell`$th root of unity. The cyclotomic field is disjoint from the normal closure since it is totally ramified at $`\ell`$. The $`(\ell-1)d`$ products $`\alpha_j\zeta^k`$, $`1\le k<\ell`$, are distinct: a ratio of two conjugates of $`\alpha`$ has degree at most $`d^2`$. Hence $`\alpha\zeta`$ has irreducible polynomial $`P_\ell`$ of degree $`(\ell-1)d`$ and log measure $`(\ell-1)H`$. If $`P^{[\ell]}`$ is the monic polynomial with roots $`\alpha_j^\ell`$, then

```math
   P^{[\ell]}(T^\ell)=P(T)P_\ell(T),\qquad
   \big\|P^{[\ell]}(T^\ell)\big\|_1\le2^d e^{\ell H}.                 \tag{6}
```

Use the left side as the carry filter for $`P_\ell`$. Fix $`\ell`$ so that $`C(\ell-1)H\ge2`$. At any reduction $`x`$ of $`\alpha`$ with $`\ell\mid\mathop{\mathrm{ord}}_p(x)`$, every primitive $`\omega\in\mu_\ell(\mathbb F_p)`$ gives $`y=x\omega`$ in the subgroup generated by $`x`$, satisfying $`y^\ell=x^\ell`$. Reduce the factorization $`P_\ell(T)=\prod_{j=1}^{\ell-1}\zeta^{jd}P(T/\zeta^j)`$ by sending $`\zeta`$ to $`\omega`$. The factor with $`j=1`$ gives $`P_\ell(y)=0`$. Also $`P(y)\ne0`$ away from the finitely many primes dividing $`\mathop{\mathrm{Res}}(P,P_\ell)`$.

For each $`\varepsilon>0`$, outside $`O_{P,C,\ell,\varepsilon}(X^\varepsilon)`$ dyadic primes, **every one of these primitive twists has a positive global additive gap at the original width**. Take $`8\eta`$ with $`W=\lceil2^d e^{\ell H}\rceil`$, $`C f_W(\rho)<\varepsilon`$ and $`\eta=\rho/W^2`$. Splitting the $`y`$-word into its $`\ell`$ residue classes gives a scaled sublist of the original $`x`$-word in each class, since $`y^\ell=x^\ell`$. Thus the right-hand bound of (5) holds for $`Y_n(x)`$ with $`b`$ replaced by $`\ell`$. This second test uses every primitive twist with that same power in the subgroup.

For arbitrarily large fixed $`\ell`$ the order condition occurs on a positive density of rational primes. In the fixed normal closure $`K`$, $`\alpha`$ is an $`\ell`$th power for only finitely many primes $`\ell`$, by bounded degree and the height of an $`\ell`$th root tending to zero. A nonpower stays a nonpower in $`K(\zeta)`$ by the norm, since $`[K(\zeta):K]`$ is prime to $`\ell`$. In the normal extension obtained by adjoining $`\ell`$th roots of all conjugates, take an automorphism fixing $`K(\zeta)`$ and moving an $`\ell`$th root of $`\alpha`$. Chebotarev gives a positive-density set of primes splitting $`K(\zeta)`$ with a reduction $`x`$ that is not an $`\ell`$th power. Hence $`\ell\mid\mathop{\mathrm{ord}}_p(x)`$. Outside a zero-density subfamily all these reductions have order at least $`\sqrt p/(\ln p)^2`$: primes admitting a smaller order divide the product of the nonzero norms of $`\alpha^j-1`$ for $`j\le\sqrt{2X}/(\ln X)^2`$, whose logarithm is $`O_P(X/(\ln X)^4)`$. The constants in (5) depend on the source. Obtaining an absolute exponent over arbitrary multipliers remains open.
