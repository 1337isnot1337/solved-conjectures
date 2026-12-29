# When one bin already matches the binary repair score

At the binary width $`n=\lceil\log_2p\rceil`$, compare two ways of matching a word whose endpoint changes by one. One may use every nondistinguished bit in a single bin, or add the matching fractions obtained on pairwise disjoint bins. At every sufficiently large prime these scores differ by at most $`O(p^{-1/1000})`$ for all but $`O(p^{0.97})`$ multipliers. The same conclusion holds for all but that many target steps of **every fixed list** of $`n-1`$ elements of the prime field. This includes target steps on one prescribed power cycle, with an exceptional fraction $`O(p^{0.97}/q)`$ for a cycle of length $`q`$. A second bound counts the marks admitting a large fractional score.

## Counting short signed differences with their matching weights

Let $`W`$ be a list of $`N`$ sites with steps $`v_i`$ in a finite abelian group. Fix $`d\ne0`$. On a mask $`A\subseteq W`$ let $`\nu_A`$ be the law of $`Z(U)=\sum_{i\in A}U_i v_i`$ for independent fair bits. Write
```math
 \rho_A(d)=\sum_z\min\{\nu_A(z),\nu_A(z-d)\}.
```
This is the maximum fraction of source words that can be matched injectively to words with endpoint smaller by $`d`$, as seen by matching the words in each pair of endpoint fibers. Let $`R(d)`$ be the maximum sum of $`\rho_A(d)`$ over pairwise disjoint masks. Let $`R_{\mathrm f}(d)`$ maximize $`\sum_A\lambda_A\rho_A(d)`$ subject to $`\lambda_A\ge0`$ and $`\sum_{A\ni i}\lambda_A\le1`$ at every site. Empty masks contribute zero. These are the ordinary and fractional scores for a distinguished step. [Matching fractions for overlapping subsets](how-overlapping-subsets-hide-one-bit-of-a-prime-cycle-sum.md)

For an integer $`0\le t\le N`$ define
```math
 \Omega_t(A,d)=\sum_{\substack{\varnothing\ne S\subseteq A\\ |S|\le t}}
  2^{-|S|}\#\left\{\epsilon\in\{-1,1\}^{S}:
                         \sum_{i\in S}\epsilon_i v_i=d\right\}.
```
For a prescribed signed difference the fraction of source words allowing those flips is exactly $`2^{-|S|}`$. Each nonempty $`S`$ is contained in masks of total weight at most one. The masks of size greater than $`t`$ have total weight at most $`N/(t+1)`$. Therefore
```math
 R_{\mathrm f}(d)\le\frac N{t+1}+\Omega_t(W,d),\qquad
 \sum_{d\ne0}\Omega_t(W,d)\le\sum_{j=1}^t\binom Nj.                       \tag{1}
```
For the list $`v_i=x^i`$, $`1\le i\le N`$, and fixed $`d=1`$ in $`\mathbb F_p`$, the same census over $`x\in\mathbb F_p^\times`$ is at most $`N\sum_{j=1}^t\binom Nj`$. Indeed each signed polynomial has constant term $`-1`$ and at most $`N`$ roots. In both censuses the two choices of sign at each site cancel the matching weight.

In particular the number of multipliers with $`R_{\mathrm f}(1)\ge T`$ is at most
```math
 \frac{N\sum_{j=1}^t\binom Nj}{T-N/(t+1)}
 \quad\text{whenever }T>N/(t+1).                                           \tag{2}
```
For a fixed list and varying target the initial factor $`N`$ can be omitted. At $`N=n-1`$, let $`T\to\infty`$, $`T\le N`$, and take $`t=\lfloor(1+1/\ln T)N/T\rfloor`$. Since $`t+1>(1+1/\ln T)N/T`$, (2) gives a count at most $`\exp((1+o(1))N\ln T/T+O(\ln(2N)))`$. For any fixed $`0<a\le1`$ and $`0<\theta<1/2`$ with binary entropy $`h_2(\theta)<a`$, take $`t=\lfloor\theta N\rfloor`$. Outside $`p^{h_2(\theta)+o(1)}`$ marks one has $`R_{\mathrm f}(1)\le1/\theta+o(1)`$, by testing (2) with an excess $`1/\ln p`$. Thus the bound holds for all but a power-saving fraction of the generators at every prescribed order $`q\mid p-1`$ with $`q\ge p^a`$, since $`\varphi(q)=q^{1-o(1)}`$.

## Long matches on a small bin

Suppose doubling is injective on the group and put $`l=|A|`$. There is a deterministic bound
```math
 \rho_A(d)\le\Omega_t(A,d)+2^{1-l}\sum_{0\le b\lt l-t}\binom{2l}{b}.           \tag{3}
```
Fix an optimal matching. Discard all source words admitting *any* partner within Hamming distance $`t`$ at endpoint difference $`d`$; their fraction is at most $`\Omega_t(A,d)`$. For each remaining pair $`(U,V)`$ record the vector $`K=U+V-\mathbf{1}`$ in integer coordinates. Its $`j`$ nonzero entries identify the common bits of the pair, including their values. Also
```math
                  2Z(U)=d+\sum_{i\in A}(1+K_i)v_i.
```
Consequently all sources of a fixed type $`K`$ have the same endpoint. For two such sources $`U,U'`$, the mate $`V'`$ of the second is a partner at the required displacement for the first. It agrees on the $`j`$ recorded bits and complements $`U'`$ everywhere else. Hence $`\mathrm{dist}(U,U')=l-j-\mathrm{dist}(U,V')\le l-j-t-1`$.

On a cube of dimension $`k`$, a family of diameter $`D\ge0`$ has size at most $`2\sum_{i\le D/2}\binom ki`$, with $`i\ge0`$ in the sum. To see this, split it by parity. For fixed $`u`$ in either class the polynomial $`\prod_{s=1}^{\lfloor D/2\rfloor}(\mathrm{dist}(u,v)-2s)`$ in the bits of $`v`$ vanishes at every other member of that class and is nonzero at $`u`$. These polynomials are linearly independent on the class. After multilinear reduction their space has dimension at most the indicated sum without the factor two. Types of diameter bound below zero are empty. Multiplying by the $`\binom lj2^j`$ choices of type and summing gives at most twice the sum of $`\binom lj2^j\binom{l-j}{i}`$ over $`j+2i<l-t`$. Its coefficient at $`j+2i=b`$ is $`\binom{2l}b`$, by $`(1+2z+z^2)^l=(1+z)^{2l}`$. Division by $`2^l`$ proves (3).

Now put $`t=\lfloor(49/125)N\rfloor`$. At most one disjoint bin has size greater than $`N/2`$. Its score is at most $`\rho_W(d)`$ by contraction of total variation under independent convolution. All other bins together contribute at most $`\Omega_t(W,d)`$ plus the sum of their remainders in (3). A remainder occurs only at $`t<l\le N/2`$, where $`(l-t-1)/(2l)\le1/2-49/125`$. The binary entropy bound on binomial tails, with $`h_2(1/2-49/125)<0.495`$, shows that the sum of those remainders is $`O(N2^{-0.01t})`$. Thus
```math
 0\le R(d)-\rho_W(d)\le\Omega_t(W,d)+O(N2^{-0.01t}).                       \tag{4}
```
For $`N=\lceil\log_2p\rceil-1`$ the error is $`O(p^{-1/1000})`$. Since $`h_2(49/125)<0.967`$, either census in (1) puts $`\Omega_t>p^{-1/1000}`$ on at most $`O(p^{0.97})`$ choices. This proves the two one-bin assertions. Equation (2) applies to overlapping fractional bins as well. The one-bin conclusion (4) uses disjointness to allow at most one large bin.

The input multiplier may also be prescribed across primes. For every integer $`b\ge2`$, every nonzero signed polynomial has nonzero value at $`b`$ by domination of its leading term. At dyadic primes $`X<p\le2X`$ use the common upper width $`N_*=\lceil\log_2(2X)\rceil-1`$ and cutoff $`\lfloor(49/125)N_*\rfloor`$. Each polynomial in the census has $`O((1+N_*\ln(2b))/\ln X)`$ such prime divisors. The identical proof gives (4) with error $`O(p^{-1/1000})`$ apart from $`O(X^{0.97})`$ primes per large dyad, also for $`-b`$ and their inverses, clearing denominators in the last case. Here the assertion with that error concerns $`R-\rho_W`$. It holds uniformly even for a dyad-dependent $`b`$ with $`\ln(2b)=X^{o(1)}`$, for sufficiently large dyads along the chosen sequence and at marks where the reduction is defined.

For $`x=2,-2,2^{-1},-2^{-1}`$ and $`d=1`$ there is exact equality even for fractional bins. With $`M=2^{n-1}<p`$, the full suffix maps injectively onto a dilate and translate of an interval of length $`M`$. Thus each source word has at most one possible partner. All bins allowing that partner contain its nonempty set of changed sites and have total weight at most one. Averaging gives $`R_{\mathrm f}(1)=R(1)=\rho_W(1)`$. After scaling the interval to step one the target is $`\pm 2^{-1}`$ or $`\pm M`$ modulo $`p`$, respectively. As $`M\ge(p+1)/2`$, in both cases the intersection has size $`2M-p`$. Hence the three scores equal $`2-p/M`$ at every odd prime.
