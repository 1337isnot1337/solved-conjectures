# Which binary words agree along repeated squaring at a prime?

Let $`W(T)=\sum_{i=0}^{n-1}b_iT^i`$ with $`b_i\in\{0,1\}`$. At a prime $`p`$ start at $`x\in\mathbb F_p^\times`$ and put $`x_j=x^{2^j}`$. Fix $`C,a>0`$. If $`2\le n\le C\ln p`$ and $`x`$ has order at least $`p^a`$, then for all sufficiently large $`p`$ the map

```math
 W\longmapsto\big(W(x_j)\big)_{0\le j\lt K},
 \qquad
 K=1+\big(1+\lfloor4C\ln(2n)\rfloor\big)
          \big(1+\lceil\log_2(4n)\rceil\big)                              \tag{1}
```

is injective. The same predetermined probes work for every word and every such mark. Each evaluation uses the original $`n`$ binary digits. The largest exponent of the starting multiplier is $`(n-1)2^{K-1}=\exp(O_C(\ln^2(2n)))`$. In particular if $`S_n(y)`$ is the set of ordinary binary endpoints at $`y`$, then

```math
       \sum_{j=0}^{K-1}\ln|S_n(x_j)|\ge n\ln2,\qquad
       \max_{0\le j\lt K}\ln|S_n(x_j)|\gg_C n/\ln^2(2n).                   \tag{2}
```

The bound in (2) selects a member of the orbit segment, which may depend on the starting mark. The joint word map also works at segments whose orders fall below $`p^a`$ under the finite conditions below. A different test with prime strides gives a shorter exponent range under a hypothesis on the largest original atom. [Prime-stride word tests](recovering-full-binary-words-from-prime-power-tests.md)

## Where two different factors can meet

Suppose two words agree on the segment. Trim the power of $`T`$ from their nonzero difference and normalize its leading sign to get a monic signed polynomial $`F`$ of degree $`f\lt n`$ with unit constant term. A constant cannot vanish. Let $`w\le n`$ denote the number of nonzero coefficients. The polynomial $`F^{[2]}`$ with the squares of its complex roots as roots, counted with multiplicity, is monic integral. Let $`G`$ be the monic squarefree part of $`F F^{[2]}`$ over the rationals. Then $`D=\deg G\le2f`$ and $`M(G)\le M(F)^3\le w^{3/2}`$, where $`M`$ is Mahler measure. The last inequality follows by Jensen and Parseval.

For a residue $`y`$, let $`\nu(y)`$ be the number of distinct irreducible rational factors of $`G`$ whose reductions vanish at $`y`$. At one prime,

```math
  2\ln p\sum_{y\in\mathbb F_p}\binom{\nu(y)}2
     \le \ln|\mathop{\mathrm{disc}}G|
     \le D\ln D+(2D-2)\ln M(G).                                          \tag{3}
```

For each pair of distinct factors the Sylvester matrix loses at least one rank per distinct common root modulo $`p`$. The integer resultant therefore contains that many factors $`p`$, by Smith normal form. The square of each such resultant divides the discriminant with the full product of the squares, since the remaining factor discriminants are nonzero integers. For the upper bound apply Hadamard to the Vandermonde determinant. The row belonging to $`z`$ has Euclidean norm at most $`\sqrt D\max(1,|z|)^{D-1}`$. This argument allows ramification and coincident squared roots. In particular there are at most $`B=\lfloor f(\ln(2f)+3\ln w)/\ln p\rfloor`$ distinct residues with $`\nu(y)\ge2`$.

## Following a signed word through all its factors

Suppose the zeros $`x_0,\ldots,x_{k-1}`$ of $`F`$ are distinct and each satisfies $`\varphi(\mathop{\mathrm{ord}}_p x_j)>f`$. For each choose an irreducible factor $`P_j`$ of $`F`$ whose reduction vanishes there. These factors are nontorsion: a root of a reduced cyclotomic polynomial of index $`m`$ has order dividing $`m`$, and then its order has totient at most $`\varphi(m)`$. If $`\alpha`$ is a complex root of $`P_j`$, the minimal polynomial of $`\alpha^2`$ divides $`G`$ and vanishes modulo $`p`$ at $`x_{j+1}`$. Indeed the monic polynomial of all squared conjugates reduces to the polynomial of the squared modular roots, and is a power of that minimal polynomial. Whenever $`\nu(x_{j+1})=1`$, this forces $`P_{j+1}`$ to be that very polynomial. Its house, the largest conjugate modulus, is the square of the house of $`P_j`$.

Cut the path immediately before each target with $`\nu(x_{j+1})\ge2`$. There are at most $`B+1`$ pieces. If a piece has $`m`$ vertices, the last house is the first raised to $`2^{m-1}`$. For a nontorsion unit of degree at most $`f`$, the first house is at least $`2^{1/(4f)}`$ by Dimitrov's theorem applied to the reverse minimal polynomial. Every conjugate at the last vertex has modulus strictly less than two by leading-term dominance for a signed polynomial. Consequently $`2^{m-1}\lt4f`$. This proves the finite inequality

```math
             k\le (1+B)\big(1+\lceil\log_2(4f)\rceil\big).                \tag{4}
```

It applies to a single signed difference with any number of irreducible factors. In particular repeated factors or different assignments of factors at a meeting point do not extend a piece. [Dimitrov, *The Schinzel–Zassenhaus conjecture*](https://annals.math.princeton.edu/articles/22975)

For (1), the starting order $`q`$ eventually exceeds $`2^{K+1}n^2`$ since $`K=O_C(\ln^2(2n))=o(\ln p)`$. All displayed residues are distinct because their exponents are distinct positive integers smaller than $`q`$. Their orders are at least $`q/2^{K-1}>2n^2`$, and $`\varphi(s)\ge\sqrt{s/2}`$ follows prime power by prime power. Now $`B\le\lfloor4C\ln(2n)\rfloor`$. Equation (4) rules out the proposed difference. Counting the $`2^n`$ distinguishable words gives (2).

## Why the number of probes must grow

Fix an integer $`k\ge1`$ and put $`b=2^k`$. Consider the signed polynomial

```math
          F(T)=\prod_{j=0}^{k-1}\left(1-T^{2^j}-T^{b2^j}\right).
```

In the expansion each factor contributes either no binary digit to the exponent, the digit at position $`j`$, or the digit at position $`k+j`$. These pairs of positions are disjoint. All $`3^k`$ exponents are therefore distinct and $`\deg F=b(b-1)`$. Its positive and negative coefficients give two different binary words of length $`n_k=b(b-1)+1`$.

Let $`\beta\in(0,1)`$ solve $`1-\beta-\beta^b=0`$ and take the positive $`\alpha`$ with $`\alpha^{2^{k-1}}=\beta`$. It is a nontorsion algebraic unit since it lies in $`(0,1)`$ and satisfies a monic integral polynomial with unit constant term. For each $`0\le i<k`$, the factor indexed by $`j=k-1-i`$ in $`F(\alpha^{2^i})`$ equals $`1-\beta-\beta^b=0`$. Thus the two words agree at all the first $`k`$ native probes, with $`k\sim\tfrac12\log_2 n_k`$ as $`k\to\infty`$.

For each **fixed** $`k`$, a positive proportion of primes in every sufficiently large dyadic interval admit a reduction $`x`$ of $`\alpha`$ with order greater than $`\sqrt p`$. All $`k`$ equalities reduce at this same $`x`$. At any prescribed width $`n=\lceil C\ln p\rceil`$, $`C>0`$, the two words fit after padding with zeros for all sufficiently large $`p`$. Consequently for every fixed probe count there are high-order prime-field marks where the joint measurements fail to distinguish every word. The prime-density constant and the onset of the dyads may depend on $`k`$. [Prime reductions of a fixed nontorsion unit at order above the square root](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## A bound for visits to one conjugacy class

For a monic irreducible nontorsion unit polynomial $`P`$ of degree $`d`$ and log measure $`H`$, fix positive integers $`k,W`$. Assume the residues $`x_t`$ for $`0\le t\lt W+k-1`$ are distinct. Set $`A=\{j:0\le j\lt W,\ P(x_j)=0\}`$. The minimal polynomials of $`\alpha^{2^i}`$, $`0\le i\lt k`$, are distinct: the positive absolute logarithmic height of $`\alpha`$ doubles at each step. Their product is squarefree of degree at most $`kd`$ and log measure at most $`(2^k-1)H`$. Each $`j\in A`$ provides one vanishing factor at $`x_{j+i}`$ for each $`i`$. Writing $`m_t=\#\{j\in A:0\le t-j\lt k\}`$, (3) therefore yields

```math
 \frac{(k|A|)^2}{W+k-1}-k|A|
 \ \le\ \sum_t m_t(m_t-1)
 \ \le\ \frac{kd}{\ln p}\bigl[\ln(kd)+2(2^k-1)H\bigr].                 \tag{5}
```

The first inequality is Cauchy–Schwarz. For a run of $`W`$ consecutive visits and $`k\ge2`$, there are at least $`W-k+1`$ positions of multiplicity $`k`$ when $`W\ge k`$. Hence $`W\le k-1+d[\ln(kd)+2(2^k-1)H]/((k-1)\ln p)`$. For $`n\asymp\ln p`$, $`d\le n`$, and bounded $`H`$, taking $`k=\lfloor\log_2\ln n\rfloor`$ bounds the run by $`O(\ln n/\ln\ln n)`$. In a segment of length $`W\asymp n`$ satisfying the distinctness assumption, (5) bounds the proportion of visits by $`O(1/\ln\ln n)`$. These conclusions apply to an individual algebraic label, whereas (4) controls simultaneous word collisions from all factors of its signed host.
