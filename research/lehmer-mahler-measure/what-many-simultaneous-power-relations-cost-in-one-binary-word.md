# What many simultaneous power relations cost in one binary word

Let $`n=\lceil\log_2p\rceil`$ at an odd prime $`p`$, and let $`W(T)=\sum_{i<n}(B_i-B'_i)T^i`$ for independent fair bits. A nonconstant monic $`F\in\mathbb F_p[T]`$ with $`F(0)\ne0`$ specifies the observation of a binary word by its remainder modulo $`F`$. A product of powers of distinct linear factors observes values and Hasse derivatives at all the corresponding multipliers. Write $`E=-\ln\Pr(F\mid\overline W)`$ and $`h=E/n`$. There are absolute constants in the following statements, independent of the degree and factorization of $`F`$.

If $`h`$ is sufficiently small, at every sufficiently large prime there exists a monic integral unit polynomial $`D`$ with

```math
 F\mid\overline D,\qquad d=\deg D\ll\frac{E}{\ln(2+n/E)},\qquad
 H=\ln M(D)\ll h.                                                       \tag{1}
```

The same $`D`$ describes the collision probability on every subset $`J`$ of the original sites. If $`u_F(J)`$ is the probability of divisibility over $`\mathbb F_p`$ and $`u_D(J)`$ that of divisibility over $`\mathbb Z`$, then

```math
 0\le\ln\frac{u_F(J)}{u_D(J)}
   \le C\min(|J|,E)\exp[-c\exp(c'/h)].                                  \tag{2}
```

A fixed observed polynomial selects an entire modular factor of one low-measure native polynomial, including its multiplicities. The estimates also apply to the collision entropy for values at any prescribed family of nonzero multipliers by taking $`F`$ to be the product of their distinct linear factors.

## Bounding codimension from the word itself

Use the integral relation lattice $`\Lambda_t=\{V\in\mathbb Z[T]_{<t}:F\mid\overline V\}`$. Set $`Q=\ln p`$ and $`w=(\ln2)Q/(8E)`$. Among primitive sublattices of $`\Lambda_t`$ minimize $`\ln\det M-w\,\mathrm{rank}(M)`$, taking the largest rank in a tie. Write $`V_t`$ for its span, $`k_t`$ for the codimension and $`\Gamma_t`$ for the orthogonal projection of $`\Lambda_t`$ off $`V_t`$. Every rank-$`j`$ quotient of $`M`$ has determinant at most $`e^{wj}`$, and every positive rank-$`j`$ sublattice of $`\Gamma_t`$ has determinant greater than $`e^{wj}`$. These follow by comparison with kernels and saturated inverse images, respectively. They imply that the projections of a binary output fiber in $`t`$ sites occupy at most $`\exp[Ct(1+w)e^{-2w}]`$ points. Indeed the projected points lie in a translated stable lattice in a ball of radius $`\sqrt t/2`$, and its rank is at most $`t`$. The Gaussian mass estimate for this ball is uniform in the dimension of the output ring. [Slope and projected-fiber estimates](when-a-slow-value-and-derivative-come-from-one-native-square.md#why-the-whole-low-dimensional-relation-space-satisfies-both-tests)

Each individual projection has at most $`2^{t-k_t}`$ binary preimages: some $`t-k_t`$ coordinate functions separate points on every translate of $`V_t`$. For $`n\le t\le2n`$ one binary fiber has at least $`2^t e^{-2E}`$ points, obtained by taking a most likely endpoint on each of two consecutive blocks of lengths at most $`n`$. Each block has peak at least the full-window collision probability, by independence and invertibility of the shift. Consequently

```math
 k_t\ln2\le 2E+C t(1+w)e^{-2w}\ll E .                                  \tag{3}
```

This is where the observed atom replaces the ambient index in the proof. If $`\deg F`$ is large, $`\ln\det\Lambda_t`$ alone can give a much larger codimension bound.

The saturation step also has no dependence on $`\deg F`$. By the lattice covering theorem, representatives of $`(V_t\cap\mathbb Z^t)/M`$ have one-norm at most $`C_0 e^w t`$. Any nonzero image of this quotient in the additive observation group has at least $`p`$ elements. Translating a fiber of the wide digit cube of side $`2^j`$ by $`p`$ representatives of distinct values gives a peak at most $`p^{-1}\exp(2t\sqrt{2C_0e^w/2^j})`$. For the least power of two $`2^j\ge C_1e^w`$, with $`C_1`$ large, this is at most $`p^{-3/4}`$. The $`j`$ independent binary digit planes give a peak at least $`e^{-2jE}\ge p^{-1/2}`$, a contradiction. Thus $`V_t\cap\mathbb Z^t=M`$. In particular $`k_t>0`$ since $`1`$ has nonzero output. [Covering and enlargement of a digit cube](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

The spaces $`V_t`$ embed in $`V_{t+1}`$ both by padding and after multiplication by $`T`$. A failure of inclusion would give a projected image of positive rank with determinant exceeding the quotient bound. Thus their codimensions cannot increase, by the top-degree term in $`V_t+TV_t`$. By (3), positive consecutive codimensions agree somewhere between $`n`$ and $`n+O(E)<2n`$. At this plateau the rational points are a primitive polynomial $`D_1`$ times all polynomials of degree below $`\dim V_t`$, with $`\deg D_1\le k_t`$. Saturation puts this generator in $`\Lambda_t`$. The large original binary fiber contains two different words with the same projection, so the generator divides their nonzero signed difference. Remove any initial monomial and normalize the sign. This gives integral monic $`D`$ with unit constant term, and $`F\mid\overline D`$ since $`F(0)\ne0`$. The low-space bound gives $`d\le k_t\ll E`$.

For clarity, the remaining arithmetic costs are independent of $`F`$. On retained masks the projection of a signed difference, denoted $`Z`$, has its atom at $`v`$ bounded by $`\Pr(Z=0)e^{-\|v\|^2/2}`$. A modular return puts $`Z`$ in the projected lattice of the mask, of rank at most $`\min(k_t,|J|)`$, and $`Z=0`$ implies native divisibility by $`D`$. Summing this Gaussian gives (2). The full-mask comparison bounds the native peak exponent by $`E+O(ne^{-c\exp(c'/h)})`$. The reflected Gaussian bound for all integral multiples of $`D`$ gives a native peak exponent at least $`n\ln(D_{1/2}/D_{e^{-H}/2})`$, where $`D_s=\sum_{j\in\mathbb Z}e^{-j^2/(2s^2)}`$. Thus $`H\ll h`$. Finally each consecutive $`d`$-block gives a power basis for $`\mathbb Z[T]/D`$, including when $`D`$ has repeated factors. Haar inversion and Hölder over $`\lfloor n/d\rfloor`$ such blocks give a peak at most $`(C/\sqrt{\lfloor n/d\rfloor})^d`$. Since $`d\ll E`$, shrinking the initial upper bound on $`h`$ proves the degree estimate in (1). [Projected atoms, reflected Gaussians and the power-basis comparison](when-a-slow-value-and-derivative-come-from-one-native-square.md#why-the-whole-low-dimensional-relation-space-satisfies-both-tests)

## The cost at intermediate derivative orders

Let $`x`$ have order greater than $`\sqrt p`$ and take $`F=(T-x)^r`$ for any $`r\ge1`$. Define $`f(n)=(\ln(3+n)/\ln\ln(5+n))^3`$. Uniformly in $`p,x,r`$,

```math
       -\ln\Pr((T-x)^r\mid\overline W)
               \ge c n\min\{1,r/f(n)\}.                                \tag{4}
```

For $`h`$ small apply (1) and write $`m`$ for the greatest native multiplicity among irreducible factors of $`D`$ marked at $`x`$. Such factors are nontorsion since a marked cyclotomic polynomial would have degree at least $`\sqrt{\mathrm{ord}_p(x)/2}>d`$ for large $`p`$. Dobrowolski gives $`H\ge c m/f(n)`$. The squarefree-layer discriminant bound, applied to **this** $`D`$, gives
```math
                  r\le m+\frac{d(\ln d+2H)}{\ln p}
                   \le m+C\,\frac{h\ln(2n)}{\ln(2+1/h)}.               \tag{5}
```
Indeed put $`S_j=\prod_{e_P\ge j}P`$ when $`D=\prod_P P^{e_P}`$. In a layer with multiplicity $`t`$ at the observed residue root, $`(t-1)_+`$ is at most the $`p`$-valuation of $`\mathrm{disc}(S_j)`$, by the rank lost modulo $`p`$ in the discriminant matrix. Sum over all layers and use $`\ln|\mathrm{disc}(S_j)|\le\deg S_j(\ln d+2H)`$. Now $`\ln(2n)=o(f(n))`$, so (5) gives $`r\le C h f(n)`$. This proves (4), the case of larger $`h`$ being immediate. The earlier bound from the gcd of **all** word differences has an additive multiplicity error $`O(n\ln n/\ln p)=O(\ln n)`$. Formula (4) retains the linear improvement in $`r`$ also when $`1\ll r\ll\ln n`$. The earlier result still gives near-full entropy and ultimately exact recovery at high orders. [Squarefree-layer accounting and the full-partition bound, (1)–(4)](how-many-derivatives-distinguish-all-binary-power-words.md#accounting-for-multiplicity-at-every-prime)

## A short menu of ordinary multipliers

Write $`E_n(y)`$ for the scalar collision entropy $`-\ln\Pr(\overline W(y)=0)`$. Put $`I=\lceil\log_2 n\rceil`$. At every sufficiently large prime and every $`x`$ of order $`q>\sqrt p`$,
```math
 \max_{0\le i\le I} E_n(x^{2^i})\ \ge
                  c n\,\frac{\ln\ln n}{\ln n}.                         \tag{6}
```
Consequently at least one of these $`I+1`$ individual binary endpoint sets has size at least the exponential of the right side. The largest exponent of $`x`$ examined is at most $`2n`$. The lower bound for this menu improves the unconditional single-multiplier rate $`n/f(n)`$ by a factor of order $`(\ln n/\ln\ln n)^2`$.

Suppose every cost in (6) is at most $`s=c n\ln\ln n/\ln n`$. At each observed residue choose one marked irreducible factor $`P_i`$ of the polynomial furnished separately by (1). Then $`d_i=\deg P_i\le Cc n/\ln n`$ and $`H_i=\ln M(P_i)\ll s/n`$. No factor is cyclotomic because each residue has order at least $`q/(2n)`$. Fix an algebraic closure of $`\mathbb Q_p`$ and choose a root $`\alpha_i`$ reducing to $`x^{2^i}`$. For each edge let $`B_i`$ be the monic squarefree part over $`\mathbb Q`$ of $`P_i(T)P_{i+1}(T^2)`$. It has degree at most $`3\max d_i`$ and log measure at most $`H_i+H_{i+1}`$. The discriminant bound used in (5) gives $`\ln|\mathrm{disc}(B_i)|<\ln p`$ for sufficiently small absolute $`c`$. Its roots therefore have distinct residues. Exactly one square root of $`\alpha_{i+1}`$ reduces to $`x^{2^i}`$ since $`p`$ is odd. That root and $`\alpha_i`$ both belong to $`B_i`$ and must coincide. Iterating gives $`\alpha_I=\alpha_0^{2^I}`$. By Dimitrov's house bound, the largest conjugate modulus of $`\alpha_0`$ is at least $`2^{1/(4d_0)}`$. Hence $`H_I\ge 2^I(\ln 2)/(4d_0)\gg n/d_0`$, contradicting its upper bound. [Dimitrov, Theorem 1](https://annals.math.princeton.edu/articles/22975)

There is also a fixed positive rate when a common input is observed jointly at a prescribed family of scalar multipliers. Take $`m=\lceil\ln n\rceil`$ and define
```math
 \mathcal Y=\{x^{a2^i}:a=1,3,\ldots,2m-1,\ 0\le i\le I\}.
 \qquad
 -\ln\Pr(\overline W(y)=0\ \text{for all }y\in\mathcal Y)\ge c_1 n.    \tag{7}
```
The exponents are distinct by their odd parts and smaller than $`4nm<q`$ for large $`p`$. All their residues have order at least $`q/(4nm)`$. If the joint entropy density $`h`$ were small, apply (1) to $`F=\prod_{y\in\mathcal Y}(T-y)`$ and put $`S=\mathrm{rad}(D)`$. For each residue choose a root $`\alpha_{a,i}`$ of $`S`$ reducing to it. Every such root is nontorsion. A broken equality $`\alpha_{a,i}^2\ne\alpha_{a,i+1}`$ forces a repeated root at $`x^{a2^i}`$ in the reduction of the single squarefree polynomial $`B=\mathrm{rad}(S(T)S(T^2))`$. This follows from the same square-root argument, and all the broken edges start at distinct residues. Their number is at most
```math
 \frac{\ln|\mathrm{disc}(B)|}{\ln p}
 \le \frac{3d(\ln(3d)+4H)}{\ln p}
 \ll\frac{h\ln(2n)}{\ln(2+1/h)} .
```
For small absolute $`h`$ this is less than $`m`$. At least one of the $`m`$ chains has no broken edges, so the house bound gives $`H\ge 2^I(\ln 2)/(4d)\gg n/d`$. This contradicts (1) and proves (7). All estimates hold at the actual prime, including primes ramified in the splitting fields. Equation (7) counts the distinct joint observations of one word. Equation (6) gives the assertion for an individual ordinary scalar chosen from its specified menu.
