# How many derivatives distinguish all binary power words?

Let $`p`$ be prime, $`x\in\mathbb F_p^\times`$ and $`n\ge2`$. The binary word $`U=(u_0,\ldots,u_{n-1})`$ has polynomial $`U(T)=\sum_{i<n}u_iT^i`$. Its first $`r`$ Hasse derivatives at $`x`$ are the coefficients of $`U(x+Z)\bmod Z^r`$, including the ordinary endpoint as the constant coefficient. Write $`Y_n(x)`$ for the number of ordinary endpoints. All logarithms are natural except $`\log_2`$.

At the original width $`n=\lceil\log_2p\rceil`$, every sufficiently large prime and every multiplier of order at least $`\kappa n`$, where $`\kappa>0`$ is fixed, have the following property. Put

```math
 F(n)=\left(\frac{\ln(e^e+n)}{\ln\ln(e^e+n)}\right)^3 .
```

- With $`O_{\kappa,\epsilon}(F(n))`$ derivatives, every atom of the uniform word has mass at most $`2^{-(1-\epsilon)n}`$, for any fixed $`0<\epsilon<1`$.
- With $`O_\kappa(F(n)\ln\ln(3n))`$ derivatives, all but $`o(2^n)`$ words have a unique image. The error is uniform in the multiplier.
- With $`B=O_\kappa(F(n)\ln n)`$ derivatives, every word has a unique image. Under Lehmer's conjecture $`B=O_\kappa(\ln n)`$ suffices.
- A common choice of two further base-$`p`$ digits for the multiplier, followed by one power-sum evaluation modulo $`p^{2B+1}`$, also distinguishes every word at every eligible multiplier. A uniform choice of those digits succeeds with probability at least $`1-n3^n/p^2`$.

The derivative conclusions also hold for $`n\le C\ln p`$, with constants depending on $`C`$. They concern the original $`n`$ digits. The ordinary endpoint retains only the first coordinate.

## Accounting for multiplicity at every prime

Take a nonconstant monic integral polynomial $`D`$ of degree $`d`$. Write $`D=\prod_P P^{e_P}`$ using the distinct monic irreducibles over the rationals, and set $`S_j=\prod_{e_P\ge j}P`$ for $`1\le j\le\max_P e_P`$. Put $`m_x(D)=\mathop{\mathrm{ord}}_{T=x}(\overline D)`$ after reduction modulo $`p`$, and let $`E_x(D)`$ be the largest $`e_P`$ for which $`P(x)=0\bmod p`$, with empty maximum zero. Then

```math
 \sum_p\sum_{x\in\mathbb F_p}\big(m_x(D)-E_x(D)\big)\ln p
    \ \le\ \sum_j\ln|\mathrm{disc}(S_j)|
    \ \le\ d\big(\ln d+2\ln M(D)\big).                         \tag{1}
```

The difference on the left is $`\sum_j(m_x(S_j)-1)_+`$. For each squarefree $`S_j`$ the nullity modulo $`p`$ of its integral discriminant matrix is at least $`\sum_x(m_x(S_j)-1)_+`$. Indeed multiplication by $`S'_j`$ on $`\mathbb Z[T]/(S_j)`$ has determinant equal up to sign to its discriminant, and after reduction its kernel has dimension $`\deg\gcd(\overline S_j,\overline {S'_j})`$. Rank loss by $`a`$ makes the nonzero determinant divisible by $`p^a`$. For the second inequality use $`|\mathrm{disc}(S)|\le b^b M(S)^{2b-2}`$ for a degree-$`b`$ squarefree polynomial. This follows by Hadamard on the Vandermonde matrix after normalizing its rows. Now $`\sum_j\deg S_j=d`$ and $`M(S_j)\le M(D)`$. [Mahler's discriminant inequality](https://ems.press/content/book-chapter-files/27425)

## One native factor for the whole partition

Fix $`p,x,n,r`$. Take **all** nonzero differences of two length-$`n`$ binary words divisible modulo $`p`$ by $`(T-x)^r`$. If there are none the map is injective. Otherwise trim the initial power of $`T`$ and normalize the leading sign of each difference, obtaining monic polynomials with constant coefficient $`\pm1`$. Write $`D`$ for their monic gcd over $`\mathbb Q`$, allowing $`D=1`$. The logarithmic losses can be taken as

```math
 L=\frac{n\ln n}{\ln p}, \qquad
 m_x(D)\ge r-L,\qquad
 E_x(D)\ge r-3L .                                                \tag{2}
```

Here is a common-minor proof of the first bound. Form the integer matrix of the coefficient rows of all shifts of all the trimmed hosts that have degree $`<2n`$. Their rational span is the space of multiples of $`D`$ in degrees $`<2n`$. To see this, divide the hosts by $`D`$ and let $`A`$ have maximal resulting degree $`b`$. If $`b=0`$, shifts of $`A`$ fill the cofactor space. Otherwise choose a rational linear combination $`G`$ coprime to $`A`$ by avoiding the finitely many proper subspaces specified by the irreducible factors of $`A`$. Modulo $`A`$, the multiples $`T^jG`$ for $`0\le j<b`$ span every remainder; division by $`A`$ supplies the other shifts. All products used for the remainder have degree below $`2b`$, within the available cofactor length $`2n-\deg D`$.

The rational rank is therefore $`2n-\deg D`$. A maximal nonzero minor has absolute value at most $`n^n`$ by Hadamard, since every row has Euclidean norm at most $`\sqrt n`$. The reduced rows are multiples of both $`\overline D`$ and $`(T-x)^r`$. Compared with the rational rank they lose at least $`(r-m_x(D))_+`$ dimensions, by the degree of the least common multiple. This many powers of $`p`$ divide the minor. Finally $`M(D)\le\sqrt n`$ because $`D`$ divides a signed host and its Mahler measure is bounded by its coefficient Euclidean norm. Apply (1) to obtain (2), also valid when $`D=1`$.

If $`s=\lceil r-3L\rceil\ge1`$, there is consequently a **single** monic unit polynomial $`P`$ irreducible over $`\mathbb Q`$, with $`P(x)=0\bmod p`$, such that $`P^s`$ divides every returning word difference. In particular

```math
 s\deg P\lt n,\qquad s\ln M(P)\le\tfrac12\ln n.                    \tag{3}
```

The same factor controls every endpoint fiber, independently of its reference word. If $`q=\mathrm{ord}_p(x)`$, a marked cyclotomic factor $`P=\Phi_b`$ has $`q\mid b`$ and $`\deg P=\varphi(b)\ge\varphi(q)`$. Thus $`s\varphi(q)\ge n`$ excludes it. This holds already at $`s=1`$ for $`q>\sqrt p`$ and $`n=O(\ln p)`$ for sufficiently large $`p`$. More generally, if $`q\ge\kappa n`$, it suffices to take $`s\ge C_\kappa\ln(2n)`$. Indeed $`\varphi(q)\ge\sqrt{q/2}`$, so $`\varphi(q)<n`$ implies $`q<2n^2`$. Ordering the distinct prime factors gives $`q/\varphi(q)\le1+\omega(q)\le1+\log_2 q`$. For the resulting nontorsion unit, Dobrowolski's theorem gives $`\ln M(P)\ge c/F(n)`$. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## How many words remain ambiguous?

Put $`V=M(P)^s`$. The lattice $`\Lambda`$ of length-$`n`$ integral polynomials divisible by $`P^s`$ obeys, at every $`a>0`$,

```math
 \sum_{G\in\Lambda}e^{-a\|G\|_2^2}
 \le \vartheta(aV^2)^n,\qquad
 \vartheta(b)=\sum_{j\in\mathbb Z}e^{-bj^2}.                    \tag{4}
```

For completeness, reflect the factors $`T-\gamma`$ of $`P^s`$ with $`|\gamma|<1`$ to $`1-\bar\gamma T`$. The resulting polynomial has constant coefficient of absolute value $`V`$ and the same boundary modulus on the circle. By Parseval multiplying a cofactor by this polynomial leaves the coefficient norm of the original product unchanged. Sum over integral cofactor coefficients from last to first. In the corresponding product coordinate the last remaining variable has spacing $`V`$, and the Gaussian sum is largest at translation zero by Poisson summation. Dropping product coordinates beyond the cofactor length proves (4), including repeated factors. [Gaussian bound for polynomial multiples](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md#erasing-sites-for-an-arbitrary-digit-alphabet)

For a fixed reference word every competitor has a different signed difference of squared norm at most $`n`$. Its fiber therefore contains at most $`\exp(an)\vartheta(aV^2)^n`$ words. Taking $`a=V^{-1}`$ makes its normalized logarithm at most $`V^{-1}+\ln\vartheta(V)`$, which tends to zero as $`V\to\infty`$. Thus $`s\ge A_\epsilon F(n)`$ with a sufficiently large constant gives the first assertion. In particular a fiber of mass $`e^{-\eta n}`$ also forces $`I(s\ln M(P))\le\eta`$, where $`I(t)=u\,\mathrm{arctanh}(u)-t`$ and $`u=\sqrt{1-e^{-2t}}`$, by the finite atom bound for the full polynomial $`P^s`$. As $`\eta\downarrow0`$ this gives $`\ln M(P)\le(1+o(1))\eta/s`$. [Maximum atom for a monic unit polynomial](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

For a uniform word the mean number of other words in its fiber is bounded by $`\vartheta((\ln2)V^2)^n-1`$. Indeed a signed difference of weight $`j`$ is compatible with a uniform reference with probability $`2^{-j}`$. Choosing $`s`$ so that $`V^2\ge(\ln n)^2`$ makes the displayed mean tend to zero. If $`V>\sqrt n`$, (3) itself forbids any collision. These two thresholds give the second and third assertions, including the improvement under Lehmer. The derivative measurements also bound the ordinary endpoint count. Each derivative is a weighted sum of original sites after multiplication by $`x^j`$. Writing each integer weight $`\binom ij`$ in binary expresses that coordinate as a sum of at most $`1+\log_2\binom{n}{j}`$ scaled masked ordinary endpoints. Each mask has at most $`Y_n(x)`$ endpoints. Hence at any fully separating depth $`B\le n`$,

```math
 \ln Y_n(x)\ge
 \frac{n\ln 2}{\displaystyle\sum_{0\le j\lt B}(1+\log_2\binom nj)}.
                                                                    \tag{5}
```

The support bound from (5) is weaker than the known all-prime rank estimate. [Ordinary rank at the same width](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md)

## A single prime-power measurement

For any $`a\ge1`$ choose $`z`$ uniformly modulo $`p^a`$. Represent each $`x`$ by $`[x]\in\{1,\ldots,p-1\}`$. With probability at least $`1-n3^n/p^a`$ the following holds simultaneously for every $`x`$, every $`p`$-adic integer $`y\equiv[x]+pz\bmod p^{a+1}`$, and every nonzero length-$`n`$ signed word $`G`$:

```math
                    v_p(G(y))\le a\,m_x(G).                       \tag{6}
```

Factor the trimmed monic word over an algebraic closure of $`\mathbb Q_p`$, normalizing $`v_p(p)=1`$. All its roots are integral, and exactly $`m_x(G)`$ of them reduce to $`x`$, counted with multiplicity. Each remaining root contributes zero valuation to $`G(y)`$. Any root $`\gamma`$ reducing to a prime-field $`x`$ rules out at most one residue $`z\bmod p^a`$ for which $`v_p(y-\gamma)>a`$ is possible. Two such lifts differ by a multiple of $`p^{a+1}`$. Over all $`x`$ there are fewer than $`n`$ roots per signed host and fewer than $`3^n`$ nonzero hosts. Outside the stated union each summand in the valuation is at most $`a`$, proving (6).

Thus, at any separating depth $`B`$ one measurement modulo $`p^{aB+1}`$ suffices simultaneously on all the eligible residues. At $`n=\lceil\log_2p\rceil`$ and $`a=2`$ the error is $`O(n p^{\log_2 3-2})=o(1)`$.

## The exact precision at a fixed unit

For a fixed nontorsion algebraic unit $`\alpha`$ with minimal polynomial $`P`$, let $`k(P)`$ be the largest exponent of $`P`$ dividing any nonzero signed word of any length. This maximum is finite. At a contracting conjugate $`\beta`$ choose $`|\beta|<t<1`$. Every trimmed signed host has constant coefficient of modulus one and maximum modulus at radius $`t`$ at most $`1/(1-t)`$. Jensen's formula gives $`k(P)\ln(t/|\beta|)\le\ln(1/(1-t))`$. A contracting conjugate exists by the unit norm and Kronecker's theorem. The known characteristic-zero bounds also control this multiplicity in terms of the distance of a conjugate from the unit circle. [Borwein and Pinner, pp. 891–892](https://doi.org/10.4153/CJM-1997-047-3)

Let $`H=\ln M(P)`$, $`d=\deg P`$, and fix $`C`$ with $`CH<1`$. At every sufficiently large reduction prime, every root $`x`$ of $`P`$ modulo $`p`$ is simple. For any widths $`n\to\infty`$ with $`n\le C\ln p`$ the least positive number of base-$`p`$ digits needed to separate all words by evaluation at a lift $`y`$ of $`x`$ with $`v_p(P(y))=t<\infty`$ is exactly

```math
                              1+t\,k(P).                           \tag{7}
```

Indeed write each trimmed host $`G=P^e R`$ with $`P\nmid R`$. The first nonzero Hasse derivative at $`\alpha`$ is $`G^{[e]}(\alpha)=P'(\alpha)^e R(\alpha)`$. Its nonzero absolute norm is at most $`n^{d(e+1)}e^{nH}<p`$ for all sufficiently large primes since $`e\le k(P)`$. Thus $`R(x)\ne0\bmod p`$, and $`v_p(G(y))=e\,v_p(P(y))`$. A fixed witness for $`k(P)`$ fits in the window once $`n`$ is large, giving equality in (7).

Exactly one second base-$`p`$ digit lifts $`x`$ to a root of $`P\bmod p^2`$. At all other second digits (7) gives precision $`k(P)+1`$ regardless of the subsequent digits. At the coherent Hensel root of $`P`$, the ordinary partition persists at every precision since an ordinary modular collision already has $`P\mid G`$. The example $`P=T^3-T-1`$ has $`k(P)\ge1`$ and meets the strict measure condition at the original width.

## Testing a fixed precision at all its lifts

For $`n=\lceil\log_2p\rceil`$ and an integer $`s\ge1`$, record the joint endpoint of one binary word at **every** lift of $`x`$ modulo $`p^s`$. Let $`Y^{(s)}_n(p,x)`$ be the number of such joint endpoints. Lehmer's conjecture is equivalent to the existence of a fixed $`s`$, a fixed $`\delta>0`$ and a set of primes of relative density one on which $`Y^{(s)}_n(p,x)\ge p^\delta`$ for every $`x`$ of order above $`\sqrt p`$. Under Lehmer the ordinary coordinate already gives this for $`s=1`$ by Breuillard and Varjú's Theorem 4(c), and therefore for each fixed $`s`$. [Breuillard and Varjú, *On the Lehmer conjecture and counting in finite fields*](https://arxiv.org/pdf/1810.13363#page=3)

For the converse, fix any nontorsion algebraic unit $`\alpha`$ of degree $`d`$ and log measure $`H`$. Whenever $`P(x)=0\bmod p`$, a word difference divisible by $`P^s`$ vanishes at every lift modulo $`p^s`$. Native remainders modulo $`P^s`$ are determined by the algebraic integers $`U^{[j]}(\alpha)`$ for $`0\le j<s`$. At an embedding $`\sigma`$ the latter have modulus at most $`n^{j+1}\max(1,|\sigma\alpha|)^n`$. Divide each conjugate coordinate into real and imaginary boxes of side $`1/3`$; different algebraic integers occupy different boxes by the norm. Counting real places once and complex places twice gives

```math
          \ln Y^{(s)}_n(p,x)
          \le snH+O\big(ds^2\ln(2n)\big).                       \tag{8}
```

For each fixed source a positive proportion of primes in every sufficiently large dyad have a reduction of order above $`\sqrt p`$. Comparing (8) at those marks with the asserted lower bound forces $`H\ge\delta\ln 2/s`$. Nonzero nonunit algebraic integers already have Mahler measure at least two. In particular, if full recovery at a fixed precision $`s`$ is required, one necessarily has $`H\ge(\ln2)/s`$ for every nontorsion unit. Indeed whenever $`sH<\ln2`$ the same native box count is eventually below $`2^n`$, giving one fixed nonzero signed word divisible by $`P^s`$. That word survives every choice and every number of lifts at each of the indicated reductions for all sufficiently large widths. [High-order reductions of a fixed nontorsion unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)
