# Three fixed block constructions for every prime cycle

There is an absolute $`C`$ with the following property. Fix $`0<\delta\le1`$ and $`L=\lceil C/\delta\rceil`$. Divide the nonnegative positions into consecutive blocks $`I_j`$ of lengths $`Lj`$ for $`j=1,2,\ldots`$. One can fix **three systems** of binary alphabets in advance, each giving $`2^j`$ words on block $`I_j`$. For every prime $`p`$, multiplier $`x\in\mathbb F_p^\times`$ and horizon $`t`$, put $`N=Lt(t+1)/2`$. Suppose at least $`\delta N`$ of the first $`N`$ powers of $`x`$ have distinct binary subset sums. In at least one system, **all** concatenations of an allowed word from each of the first $`t`$ blocks have distinct values at $`x`$. The alphabets can be affine subspaces over $`\mathbb F_2`$. The stretch $`L=O(1/\delta)`$ is the same order as in the [two-system characteristic-zero construction](two-fixed-block-constructions-for-triangular-products-of-binary-sums.md).

## The probability for one test

Use three independent copies of the construction in the companion paper. In each block identify its binary words with $`\mathbb F_{2^{Lj}}`$, fix a $`j`$-dimensional binary subspace of labels and send it to $`a_j v+b_j`$ using independent uniform $`a_j\ne0,b_j`$. Two distinct labels give a uniformly random ordered pair of distinct words. A **test** chooses a nonempty finite set of changed blocks and an ordered pair of different labels in each. Its difference polynomial $`F`$ records exactly these blocks, and its cost $`s`$ is the sum of their indices. There are at most $`8^s`$ tests of cost $`s`$: the index sets number at most $`2^s`$ and the ordered labels number at most $`4^s`$ per set. The active positions $`U`$ number $`Ls`$. After removing a monomial and a sign, $`F`$ is a monic integral polynomial of degree at most $`Ls^2`$, constant coefficient $`\pm1`$ and squared coefficient norm at most $`Ls`$. In particular it remains nonzero in every characteristic.

Write $`b_x(U)`$ for the largest number of positions in $`U`$ with distinct binary subset sums. A test at $`x`$ is *qualifying* if $`b_x(U)\ge\delta Ls/2`$. At a horizon in the theorem all its tests qualify. Indeed, translate a dissociated set of $`\delta N`$ or more positions against $`U`$ over the $`2N-1`$ possible shifts. Some intersection contains at least $`\delta N|U|/(2N-1)`$ sites and stays dissociated by multiplication by a power of $`x`$.

The words in a designated test can be generated as independent fair pairs conditioned to differ in each changed block. This conditioning costs at most $`\prod_{j\ge1}(1-2^{-Lj})^{-1}<2`$ for $`L\ge2`$. Before conditioning, fix the second word and all bits of the first outside a dissociated set in $`U`$. The probability of a zero difference at a qualifying mark is at most $`2^{-\delta Ls/2}`$. We will also bound the maximum point probability for the sum of the first $`L`$ fair bits of one changed block by $`K B`$, where $`K`$ is absolute. All other bits can be fixed for this bound. Set $`\eta=9/10`$ and $`\theta=8\cdot 2^{-\delta L/20}`$. Interpolating the two estimates and counting tests shows that for a fixed mark the probability of **any qualifying zero test of cost at least $`u`$** is at most

```math
                   K_1 B^\eta\frac{\theta^u}{1-\theta}.                \tag{1}
```

Here and below all constants are absolute. The bound with $`B=1`$ always holds.

## Concentration in a prime field

Write $`r=\mathop{\mathrm{ord}}_p(x)`$ and $`k=\min(L,r)`$. For $`k\ge16`$ the $`L`$ successive fair bits have maximum atom

```math
                     O\!\left(\frac1p+\frac1{k\sqrt L}\right).          \tag{2}
```

A common scalar factor from the block start does not affect this maximum. For the steps $`v_i=x^i`$, $`0\le i<L`$, write $`W(h)=\sum_i\|h v_i/p\|_{\mathbb R/\mathbb Z}^2`$ and $`D_y=\{h:W(h)\le y\}`$. At $`y=cL`$, $`c=1/(4\pi^2)`$, the real part of $`\sum_i e^{2\pi i hv_i/p}`$ is at least $`L/2`$ on $`D_y`$. Each step value appears at most $`2L/k`$ times. Parseval gives $`|D_{cL}|\le8p/k<p`$. For $`0<y\le cL`$, take $`m=\lfloor\sqrt{cL/y}\rfloor`$. The triangle inequality gives $`mD_y\subseteq D_{cL}`$. Cauchy–Davenport gives $`|D_y|\le1+|D_{cL}|/m\le1+O(p\sqrt y/(k\sqrt L))`$. Finally the Fourier product of the fair bits has absolute value at most $`e^{-2W(h)}`$, by the elementary cosine bound. Integrate $`2e^{-2y}|D_y|/p`$ below $`cL`$ and bound the remaining integral by $`e^{-2cL}`$. This proves (2). [Halász's finite-field level-set method, Tao and Vu, Lemma 7.15](https://math.bme.hu/~gabor/oktatas/SztoM/TaoVu.AddComb.pdf#page=306)

For comparison, at a complex root $`\alpha`$ of degree at least three the same fair bits have maximum atom $`O(L^{-3/2})`$. Group them in $`m=\lfloor L/3\rfloor`$ disjoint consecutive triples, each linearly independent over $`\mathbb Q`$. On the character torus of the finitely generated additive group of these powers, each triple gives the uniform three-dimensional torus by Haar pushforward. Hölder over triples bounds the Fourier integral by $`(\int_0^1|\cos\pi u|^m\,du)^3=O(m^{-3/2})`$. Complex roots of degree at most two of all possible test polynomials belong to an absolute finite list. Each such root is an algebraic unit, all conjugates have modulus below two by leading-term dominance, and the minimal-polynomial coefficients are consequently bounded.

## Removing common native roots and small orders

We bound the probability that the chosen systems admit a prime and horizon at which all three fail. First we may discard the following configurations at a total cost $`O(\theta)`$, uniformly for $`L\ge16`$ and $`\theta\le1/128`$.

1. Two distinct systems have qualifying zero tests at a common complex root. For the finite degree-one and degree-two list, sum (1) with $`B=1`$. Otherwise expose the library with the cheaper test, say of cost $`s`$. It has at most $`Ls^2`$ distinct roots for each of its $`8^s`$ possible tests. At each root of degree at least three the second independent library must have a qualifying zero test of cost at least $`s`$. By (1) this costs in total $`O(L^{1-3\eta/2}\sum_{s\ge1}s^2(8\theta)^s)=O(\theta)`$, including the bounded number of ordered system pairs.
2. One system has a qualifying zero test at a complex primitive $`r`$-th root with $`16\le r\le2L`$. Integer coefficients permit one fixed representative per order: divisibility by $`\Phi_r`$ and the dissociation ranks are invariant under conjugacy. Each has degree at least three. By (1) the cost is $`O(L^{1-3\eta/2}\theta)=O(\theta)`$.

At the horizons of interest $`r\ge\delta N\ge C`$, since a dissociated family cannot repeat a residue. We take $`C\ge16`$. Consider first the small-prime ranges $`p\le r\sqrt L`$ for $`r\le2L`$ and $`p\le L^{5/4}`$ for $`r>2L`$. In both, (2) gives $`B=1/p`$ up to an absolute constant. At each mark use (1) independently in all three systems with $`u=1`$. There are fewer than $`p`$ marks per prime, so the union costs $`O(\theta^3\sum_{p}p^{1-3\eta})=O(\theta^3)`$. This sum converges, including at the smallest primes.

Now take $`r\le2L`$ and $`p>r\sqrt L`$. Expose a least-cost failing test $`F`$ of cost $`s`$. If $`\Phi_r\mid F`$, this test also qualifies at a complex primitive $`r`$-th root: evaluation at the modular $`x`$ factors through $`\mathbb Z[T]/(\Phi_r)`$, so native dissociation rank is at least modular rank. The second discarded configuration excludes this case. Otherwise the norm of $`F(\zeta_r)`$ is a nonzero integer of absolute value at most $`(Ls)^{\varphi(r)}`$. All primes and marks of exact order $`r`$ with $`F(x)=0`$ together number at most $`\varphi(r)\log_2(2Ls)`$. Indeed multiplication by $`F`$ on $`\mathbb Z[T]/(\Phi_r)`$ has this norm as determinant, and its nullity modulo $`p`$ is at least the number of distinct common roots in $`\mathbb F_p`$. That nullity is at most the valuation of its determinant, by Smith normal form.

The other two tests cost at least $`s`$ and are independent of the exposed library. By (2) take $`B=1/(r\sqrt L)`$ up to an absolute constant. Including all choices of the first test and its order, the probability costs at most a constant times

```math
 L^{-\eta}\sum_{r\le2L}r^{1-2\eta}
          \sum_{s\ge1}8^s\log(2Ls)\frac{\theta^{2s}}{(1-\theta)^2}
       =O\!\left(L^{2-3\eta}\log(2L)\theta^2\right)=O(\theta^2).       \tag{3}
```

All divisions by powers of $`T`$ used to normalize a test preserve its nonzero roots.

## The integral minor for large orders

It remains to treat $`r>2L`$ and $`p>L^{5/4}`$. Expose the two systems with cheapest failing tests $`F,G`$, of respective costs $`s\le u`$. Write $`D=\gcd(F,G)`$, chosen monic over $`\mathbb Z`$. If $`\overline D(x)=0`$, some monic irreducible factor of $`D`$ reduces to zero at $`x`$. At any of its complex roots both tests vanish and have qualifying ranks by specialization. This is the first discarded configuration.

For $`\overline D(x)\ne0`$ there is a finite bound with multiplicities over the whole set of primes. Write $`f=\deg F,\ g=\deg G`$; constant tests have no roots and can be skipped. The integral Sylvester matrix has columns given by the $`g`$ shifts of $`F`$ and the $`f`$ shifts of $`G`$. Its rational rank is $`R=f+g-\deg D`$, because an element of its kernel is a pair $`(A,B)=(KG/D,-KF/D)`$ with $`\deg K<\deg D`$. Fix any nonzero minor $`\Delta`$ of order $`R`$. The same kernel calculation modulo $`p`$ is valid since both leading coefficients are one. Thus the rank loss is $`\deg\gcd(\overline F,\overline G)-\deg D`$, at least the number of distinct common roots outside $`\overline D`$. It is at most $`v_p(\Delta)`$ by applying Smith normal form to the chosen square submatrix. Hadamard on the original shifted signed words gives

```math
 \sum_p\#\{x\in\mathbb F_p:\overline F(x)=\overline G(x)=0,
                                    \overline D(x)\ne0\}
 \ \le\ \log_2|\Delta|
 \ \le\ \tfrac12 L(s^2+u^2)\log_2(2Lu).                              \tag{4}
```

This uses the coefficient norms of the original witnesses and remains valid when they have a nontrivial common factor over $`\mathbb Q`$. For example, take $`F=T^6-1`$ and $`G=T^7-T^6-T^5+T^4+T^3-T^2+T-1`$. Their rational gcd is $`T-1`$. At seven there are two further common roots, $`3,4`$. The Sylvester ranks over $`\mathbb Q`$ and $`\mathbb F_7`$ are $`12,10`$, respectively, and the leading $`12`$-row, $`12`$-column minor in the stated shift order has determinant $`-98`$, divisible by $`7^2`$.

At each charged mark (2) gives $`B=L^{-5/4}`$ up to an absolute constant. Apply (1) to the third independent system, whose test has cost at least $`u`$. The six possible orderings and the $`8^{s+u}`$ choices for the exposed tests give, by (4), a cost

```math
 O\!\left(L^{1-5\eta/4}
        \sum_{u\ge1}\sum_{s=1}^u
        (s^2+u^2)\log(2Lu)\,8^{s+u}\frac{\theta^u}{1-\theta}\right)
       =O\!\left(L^{-1/8}\log(2L)\theta\right)=O(\theta).             \tag{5}
```

Indeed $`\sum_{s\le u}8^s\le2\cdot8^u`$ and $`64\theta\le1/2`$. All probability estimates used only absolute constants; the negative powers of $`L`$ in (3) and (5) absorb their logarithms. Taking the absolute constant $`C`$ large makes $`\theta\le8\cdot2^{-C/20}`$ sufficiently small that the total discarded probability is strictly less than one. These are countable unions over all finite tests, so one triple of infinite systems works for all horizons and all prime cycles simultaneously.

## An unconditional product at logarithmic width

Fix $`C_0>0`$. Three systems of the same affine binary alphabets, now with block lengths $`b_j=\lceil A j f(j)\rceil`$, work without a density assumption, where $`A=A(C_0)`$ and
```math
              f(v)=\left(\frac{\log(e^e+v)}{\log\log(e^e+v)}\right)^3.
```
For every sufficiently large prime $`p`$, **every** integer $`1\le N\le C_0\log p`$ and every $`x\in\mathbb F_p^\times`$ of order at least $`N`$, one of the three systems gives $`2^{t(t+1)/2}`$ distinct sums. Here $`t`$ is the largest complete block boundary, meaning $`\sum_{j\le t}b_j\le N`$. The triple is fixed independently of $`p,x,N`$. As $`N\to\infty`$, $`t\asymp_{C_0}\sqrt{N/f(N)}`$.

First let $`k`$ be the dissociation rank of the first $`N`$ powers. We claim $`k\gg_{C_0}N/f(N)`$. It suffices to consider large $`N`$ and $`k<\varepsilon N/\log N`$ for a sufficiently small $`\varepsilon=\varepsilon(C_0)>0`$, since $`f(N)/\log N\to\infty`$. Take $`m=\lfloor N/(K\log N)\rfloor`$ with $`K>2(C_0+1)`$. Then $`p>m^{m-1}`$ and $`k<m`$. There is a binary collision by width $`m`$. The [short-window partition transfer](two-fixed-block-constructions-for-triangular-products-of-binary-sums.md#transferring-the-whole-partition-to-a-prime-cycle) gives a marked monic unit polynomial of degree $`d\le k`$ and a root $`\alpha`$ with exactly the same partition through $`m`$: its polynomial divides a shortest signed return, whose degree is at most $`k`$ by independence of all preceding powers. A cyclotomic source of conductor $`a`$ would have $`a\ge\mathop{\mathrm{ord}}_p(x)\ge N`$ and $`d=\varphi(a)\gg N/\log(2N)`$, contradicting small $`\varepsilon`$. Indeed, for $`s`$ distinct prime factors in increasing order the $`i`$-th is at least $`i+1`$, giving $`a/\varphi(a)\le s+1\le1+\log_2 a`$.

Put $`H=\log M(\alpha)`$. The [native rank bound](periodic-dissociated-powers-and-the-mahler-gap.md#erasing-positions-from-prescribed-supports) gives $`m\min(1,H)\ll k`$, hence $`H\ll_{C_0}k\log N/N`$ after decreasing $`\varepsilon`$. A signed word of width $`N`$ with nonzero native value has absolute norm at most $`N^d e^{(N-1)H}<p`$, again by small $`\varepsilon`$. Thus the entire width-$`N`$ partition agrees with the native one. Applying the native rank bound again and [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401) gives $`k\gg N\min(1,H)\gg N/f(d)\ge N/f(N)`$. Bounded widths are covered by reducing the implied constant.

For a cost-$`v`$ test let $`M`$ be the prefix ending at its last changed block. As in the [growing-block construction](two-fixed-block-constructions-for-triangular-products-of-binary-sums.md#an-unconditional-product-on-one-pair-of-fixed-lists), $`M\le W_v=(A+1)v^2 f(v)`$, $`|U|\gg A v f(v)`$ and $`f(W_v)\ll(1+\log(2A))^3 f(v)`$. At a permitted prime mark $`M\le N`$, so the rank bound at $`M`$ and shift averaging give $`b_x(U)\gg_{C_0} A v/(1+\log(2A))^3`$. Consequently each qualifying test costs at most $`2\cdot2^{-\gamma v}`$ in probability, with $`\gamma=c_{C_0}A/(1+\log(2A))^3`$, also after conditioning on other systems. Here qualifying means that the active sites meet this last rank threshold. Write $`q=8\cdot2^{-\gamma}`$.

Discard pairs of failures at common nontorsion complex roots as in the companion proof. Also discard pairs at a common root of unity of order $`a`$ when both test prefixes fit within $`a`$ positions. At any such prefix of length $`M`$ the first $`\min(M,\varphi(a))\gg M/\log(2M)`$ consecutive powers are independent. Since $`f(M)\gg\log(2M)`$, shift averaging gives the same qualifying rank. Exposing the cheaper test leaves at most $`W_s`$ roots at cost $`s`$, so these additional pairs cost $`O(\sum_{s\ge1}8^s W_s q^s/(1-q))=o_{A\to\infty}(1)`$. The nontorsion pair estimate in the companion proof also tends to zero.

For a triple of failures order the test costs $`s\le u\le v`$. A common factor of the first two tests reducing to zero at $`x`$ is now impossible: in the cyclotomic case its conductor is at least the order of $`x`$ and thus contains both prefixes within that many positions. Formula (4) charges every remaining prime–multiplier pair to a maximal minor, with bound $`O(W_u\log(2W_u))`$ because both tests have degree and support size at most $`W_u`$. The independent third system costs at most $`2q^u/(1-q)`$ on each mark, summing qualifying tests of cost at least $`u`$. Thus the remaining probability is
```math
 O\!\left(\sum_{u\ge1}\sum_{s=1}^u
                 8^{s+u}W_u\log(2W_u)\frac{q^u}{1-q}\right)=o_{A\to\infty}(1).
```
Indeed $`W_u\ll(A+1)(u+1)^5`$ while $`q`$ tends to zero faster than any negative power of $`A`$. Choosing $`A`$ large in terms of $`C_0`$ gives a single triple with the stated property. Finally $`\sum_{j\le t}b_j\asymp A t^2 f(t)`$ and $`f(\sqrt N)\asymp f(N)`$ imply the claimed block count.
