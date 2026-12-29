# When periodic signs detect dense zero subsets of geometric powers

For $`x\in\mathbb F_p^\times`$ let $`Y_n`$ be the support size of the sum of $`n`$ independent fair bits times $`1,x,\ldots,x^{n-1}`$. For a binary reference $`v`$, let $`I_n(v)`$ be minus the natural logarithm of its endpoint probability, and $`E_n=\min_v I_n(v)`$. Flipping the bits on $`J`$ shows that the number of zero subsets with signs $`1-2v_i`$ is exactly $`2^n e^{-I_n(v)}`$. Write $`w^\infty`$ for the repetition of a length-$`m`$ word, truncated at site $`n`$.

## How long a period suffices?

At all primes, multipliers and $`1\le m\le n`$,

```math
 \min_{w\in\{0,1\}^m} I_n(w^\infty)
 \le \lceil n/m\rceil E_m\le \lceil n/m\rceil E_n.                   \tag{1}
```

If one reference has $`I_n\le E=o(n)`$, every prescribed length $`m\le n`$ with $`E/m\to0`$ admits a repeating word whose zero-subset count is $`2^{n-o(n)}`$. Its cost per site is at most $`E/m+E/n`$. The word in (1) may depend on the mark.

Take a most probable $`m`$-bit endpoint $`z`$, of mass $`e^{-E_m}`$, and put $`r=n\bmod m`$. Write this mass as $`\sum_a P_r(a)P_{m-r}(x^{-r}(z-a))`$, where $`P_j`$ is the $`j`$-bit endpoint law. The second factors sum to at most one over compatible $`a`$. Some compatible prefix endpoint thus has $`P_r(a)\ge e^{-E_m}`$. Choose a representative $`w`$ with endpoints $`a,z`$ on its prefix and full word. Matching each complete block and the final prefix independently proves the first inequality. Convolution with the remaining independent digits proves the second.

There is also a **single computable normal word** $`v`$, independent of $`p,x,n,m`$, whose first $`m`$ bits $`v_{<m}`$ satisfy

```math
 I_n((v_{\lt m})^\infty)
 \le C\lceil n/m\rceil\ln Y_m
 \le C'\lceil n/m\rceil E_n\ln(2+m/E_n).                           \tag{2}
```

The all-mark reference theorem bounds the matching costs of the two prefixes of lengths $`r,m`$ by $`C\ln Y_m`$. A dissociated sublist of length $`b`$ in the first $`m`$ digits gives $`E_n\ge b\ln2`$ by conditioning on its complement. At the maximum such $`b`$, the binary support bound $`Y_m\le\sum_{j\le b}\binom mj`$ proves (2). The same condition $`E_n/m\to0`$ therefore suffices for this prescribed word. For $`0<\delta\le1`$ its repeated prefix has cost per site at most $`\delta`$ whenever $`C''\delta^{-1}\ln(2/\delta)E_n\le m\le n`$, with an absolute $`C''`$. [All-mark reference and binary support bounds](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md)

The new signs in (1)–(2) can differ from the original ones. Given $`2^n e^{-E}`$ original zero subsets and an interval of length $`m>E/\ln2`$, two members agree off the interval by pigeonholing. Their difference is a signed return there, possibly reversing some original signs. To see the difficulty in keeping those signs, take $`n=2p-1`$, $`x=1`$ and all signs positive. The empty set and every $`p`$-element subset give zero, a fraction asymptotic to $`1/\sqrt{\pi p}`$, yet every nonempty return uses more than half the sites. This is the largest possible such family for odd $`n`$. Its nonempty members must form an antichain because a nested pair would give a smaller return. Sperner's inequality gives the claim.

There is a bound that keeps the original signs. Let $`\rho=2^{-n}\#\{J:\sum_{i\in J}(1-2v_i)x^i=0\}`$. Every window of $`m`$ sites contains at least

```math
 D_m=\left\lceil \frac{2^m\rho}{\binom m{\lfloor m/2\rfloor}}\right\rceil-1
```

pairwise disjoint nonempty zero subsets with the original signs. Condition on the exterior of the window to find a local endpoint fiber of size at least $`2^m\rho`$. In this fiber, sets with the same longest-chain length ending there form an antichain. Sperner's inequality therefore supplies a chain with at least $`D_m+1`$ members. Successive differences along the chain give the disjoint returns. In particular $`m\ge C\rho^{-2}`$ guarantees a return in every such window, for an absolute $`C`$. The preceding prime-cycle example shows that the power two cannot be lowered without further hypotheses.

When $`D_m>0`$, a single period-$`m`$ sign pattern agrees on the occupied sites of at least $`\lfloor n/m\rfloor D_m2^{-m/D_m}`$ pairwise disjoint nonempty original returns across the whole list. Select $`D_m`$ returns in each disjoint complete block. A random repeating pattern agrees with a return $`J`$ in that block with probability $`2^{-|J|}`$. By convexity the expected count per block is at least $`D_m 2^{-m/D_m}`$, since their sizes sum to at most $`m`$. Some common pattern achieves that count, and every union of these disjoint returns still vanishes with the original signs.

## A growing period obstruction at the original width

Let $`\tau=1.17628\ldots`$ be Lehmer's Salem number. There is a computable normal reference $`v`$ with the following property. In **every sufficiently large dyad** $`X<p\le2X`$, put $`N=\lfloor\log_2 X\rfloor`$ and choose the largest $`M`$ such that $`L=\mathop{\mathrm{lcm}}(1,\ldots,M)\le N/(\ln N)^2`$. Thus $`M\sim\ln N`$ by the prime number theorem and $`L>N/((M+1)(\ln N)^2)`$. At least $`cX/(\ln X\,\ln M)`$ primes in the dyad have a mark $`x`$ of order greater than $`\sqrt p`$ satisfying, simultaneously at $`n=\lceil\log_2 p\rceil`$,

```math
 I_n(v)\le(\ln\tau+o(1))n,\qquad
 I_n(w^\infty)=n\ln2\quad\text{for every period at most }M.       \tag{3}
```

One reference therefore has at least $`\exp((\ln2-\ln\tau-o(1))n)`$ zero subsets, while all the indicated periodic patterns admit only the empty return. More generally, fix **any original signs**. The number of their zero subsets whose signs disagree with some period at most $`M`$ at at most $`s`$ occupied sites is bounded by

```math
 2^{M+1}\sum_{j=0}^{\min(s,L)}\binom Lj 2^{j\lceil n/L\rceil}.     \tag{4}
```

For $`s=o(L)`$ this is $`\exp(o(n))`$. The original signs and occupied sites may depend on the mark. There is also no nonzero signed return supported in an interval of $`L`$ sites. [The Lehmer polynomial and its measure](when-random-interleaved-power-progressions-first-collide.md)

Start more generally with any fixed algebraic unit $`\gamma>1`$ at a real embedding, with $`H_0=\ln M(\gamma)<\ln2`$, writing $`M(\gamma)`$ for Mahler measure. In $`K=\mathbb Q(\gamma)\subset\mathbb R`$ take a positive root $`\beta`$ of $`\gamma`$ of maximal integral order, so $`\beta^a=\gamma`$ for some $`a\ge1`$. Such an $`a`$ exists by Northcott finiteness in the fixed field. Then $`\mathbb Q(\beta)=K`$, $`H=\ln M(\beta)=H_0/a`$, and $`\beta`$ is no proper power of a positive element of $`K`$. For $`\alpha=\beta^{1/L}>0`$, its degree $`e`$ over $`K`$ equals $`L`$. Indeed the positive element $`|N_{K(\alpha)/K}(\alpha)|`$ has $`L`$-th power $`\beta^e`$. Bézout makes $`\beta`$ a positive $`L/\gcd(e,L)`$-th power in $`K`$, so $`L\mid e`$ and $`e\le L`$. With $`d=[K:\mathbb Q]`$, we have $`\deg\alpha=dL`$ and $`\ln M(\alpha)=H`$.

The first $`n`$ powers of $`\alpha`$ split into $`L`$ independent coordinates over $`K`$, each a string of powers of $`\beta`$. A pattern of period dividing $`L`$ has constant sign in each coordinate. At the real embedding every selected power of $`\beta`$ is positive. Each occupied coordinate of an original return must therefore use both signs, contributing a discrepancy with any such pattern. At most $`s`$ coordinates are occupied in (4). Choosing the coordinates and their subsets and summing over patterns gives that inequality. The native degree also forbids any nonzero signed word of degree less than $`dL`$ after trimming initial zeros.

At any mark $`x^L=y`$ reducing $`\beta`$, the entire binary partition agrees with its native partition for large $`X`$. The minimal polynomial of $`\alpha`$ is that of $`\beta`$ evaluated at $`T^L`$, and every nonzero difference value at $`\alpha`$ has integral norm at most $`n^{dL}e^{nH}<X`$, as $`L\ln n=o(n)`$ and $`H<\ln2`$. An additional modular equality would force $`p`$ to divide this norm.

For high-order marks, take the fixed normal closure of $`\mathbb Q(\sqrt{\beta})`$ with $`\sqrt{\beta}>0`$ and form $`F`$ by adjoining roots of unity of order four and of each odd prime ramified in that normal closure. No further odd prime ramifies. Require Frobenius to be conjugate to complex conjugation in $`F`$. The chosen $`\sqrt{\beta}`$ then has a degree-one reduction, since a prime ideal above $`p`$ may be chosen with Frobenius equal to complex conjugation. Its square is a reduction $`y`$ of $`\beta`$. These primes satisfy $`p\equiv-1\bmod4`$ and $`p\equiv-1`$ modulo each odd ramified prime. For the remaining odd primes $`l\le M`$ exclude $`p\equiv1\bmod l`$. The Murty–Murty positive level of distribution for the fixed Frobenius class at moduli coprime to the discriminant, followed by inclusion–exclusion and Mertens' theorem, gives

```math
 \#\{p\in(X,2X]\text{ remaining}\}
 \gg_\beta \frac{X}{\ln X}
       \prod_{\substack{3\le l\le M,\ l\ \mathrm{prime}\\ l\nmid\mathrm{disc}(F)}}
              \left(1-\frac1{l-1}\right)
 \gg_\beta \frac{X}{\ln X\,\ln M}.                                 \tag{5}
```

Each modulus used occurs once and divides $`L\ll\ln X`$. The distribution theorem thus bounds the sum of the progression errors by $`O_{\beta,A}(X/(\ln X)^A)`$ for any fixed $`A`$. At every remaining prime $`\gcd(L,p-1)=2`$, so the square $`y`$ has an $`L`$-th root. [Murty–Murty distribution theorem as stated in Thorner, Lemma 4.1](https://arxiv.org/pdf/1401.6677#page=7)

Put $`D=\sqrt X/(\ln X)^2`$. Primes where some reduction of $`\beta`$ has order at most $`D`$ divide $`\prod_{j\le D}|N_{K/\mathbb Q}(\beta^j-1)|`$, whose logarithm is $`O_\beta(D^2)`$. For primes with a divisor of $`p-1`$ in $`(D,\sqrt{2X}]`$, Ford's shifted-prime bound gives relative cost $`(\ln X)^{-\delta_0+o(1)}`$ among dyadic primes, where $`\delta_0=1-(1+\ln\ln2)/\ln2>0`$. Cover the divisor range by $`O(\ln\ln X)`$ intervals $`(y,2y]`$ with $`y\le\sqrt{2X}`$ and apply Ford's Theorem 6 and the $`z=2y`$ case of Theorem 1 at $`2X`$. Both removals are negligible in (5). The surviving $`y`$, hence also $`x`$, have order greater than $`\sqrt p`$. [Ford, *The distribution of integers with a divisor in a given interval*, Theorems 1 and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12)

The support of a length-$`b`$ string at $`\beta`$ is at most $`e^{bH}(C_\beta(2+b))^d`$. Indeed its sums are lattice points of $`\mathbb Z[\beta]`$ in a conjugate-coordinate box, with side lengths $`O_\beta((2+b)\max(1,|\sigma\beta|)^b)`$ and two real coordinates per complex pair. For a random reference its native $`I_n`$ is a sum of $`L`$ independent coordinate surprisals. Their means total at most $`nH+O_\beta(L\ln(2+n/L))=nH+o(n)`$, and each lies in $`[0,\lceil n/L\rceil\ln2]`$. Hoeffding bounds the probability of an excess of $`n^{5/6}`$ over the mean by $`O(\exp(-cL n^{-1/3}))`$. These bounds are summable since $`L\gg n/(\ln n)^3`$ and there are only two possible widths $`n`$ for each $`N`$. Almost every infinite word therefore satisfies the claim for all large dyads and is normal. The effective prefix construction in the all-mark reference theorem gives a computable such word: test against the logarithm of the exactly enumerable native support size, plus $`n^{5/6}+O(1)`$ rounded using rational approximations, add the same finite normality tests, and use the effective Hoeffding tail. Taking $`\gamma=\tau`$ proves (3). The positive real conjugate is used to exclude monochromatic coordinate returns; (1) and (2) hold at every finite mark. [Computable selection of a normal reference](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md#choosing-one-computable-word)

## A linear span and a positive fraction of mismatched signs

Fix $`0<\epsilon<\tfrac12\ln2-\ln\tau`$. On $`\gg_\epsilon X/(\ln X\,\ln\ln\ln X)`$ primes of every large dyad there is a mark of order greater than $`\sqrt p`$ where one computable normal reference has at least $`\exp((\ln2-\ln\tau-\epsilon)n)`$ zero subsets. At this same mark **every nonempty signed return spans at least $`c_\epsilon n`$ sites**. Apart from an exponentially small fraction, the original zero subsets of that reference disagree on at least $`c'_\epsilon n`$ occupied sites with **every** pattern of period at most $`M\sim\ln n`$. For any choice of original signs the number of zero subsets with only $`o(n)`$ occupied discrepancies from such a pattern is $`\exp(o(n))`$.

Use the same $`M`$ as in (3), and replace $`L`$ by its largest multiple by a power of two, denoted by $`L'`$, with $`L'\le cN`$ for a sufficiently small fixed $`c=c(\epsilon)>0`$. Then $`cN/2<L'\le cN`$, with the same prime divisors and the same gcd with $`p-1`$. Use $`\alpha=\beta^{1/L'}`$ as before, and put $`n_* = N+2`$. The binary support bound on the coordinates gives

```math
 \ln Y_{n_*}(\alpha)
 \le n_* H+O_\beta\!\left(L'\ln(2+n_*/L')\right)
 \le (\ln\tau+\epsilon/2)n_* .                                     \tag{6}
```

Choose one word for each native endpoint at width $`n_*`$. For a difference between two distinct representatives its nonzero integral norm has logarithm $`O_\beta(L'\ln n_*+n_*H)`$. Hence it has $`O_\beta(\ln n_*)`$ prime divisors in the dyad. Deleting divisors for all representative pairs costs at most $`X^{2(\ln\tau+\epsilon/2)/\ln2+o(1)}`$ primes, negligible in (5). At all remaining reductions the entire partition transfers through $`n_*`$, including any signed word after padding with zero digits. A nonzero signed return needs span at least $`dL'+1`$.

The normal-reference argument with $`L'`$ coordinates gives $`I_n(v)\le(\ln\tau+\epsilon)n`$ for a computable normal word. Estimate (4) applies with $`L'`$ in place of $`L`$. For $`s\le c'n`$ and $`s\le L'/2`$ the logarithm of the bound is at most $`O(M)+L'\mathcal H(s/L')+s\lceil n/L'\rceil`$, where $`\mathcal H(t)=-t\ln t-(1-t)\ln(1-t)`$. Dividing by $`n`$ gives a bound tending to zero with $`c'`$ at fixed $`c`$. Choose $`c'_\epsilon`$ so that it is strictly below $`\ln2-\ln\tau-\epsilon`$. This proves the exponential exceptional fraction. The same argument gives the absolute count $`\exp(o(n))`$ for $`s=o(n)`$ independently of the original signs.
