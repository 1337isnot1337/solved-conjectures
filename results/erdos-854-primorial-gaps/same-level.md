# Reusing primes inside a covered interval

**Partial theorem for [Erdős 854](https://www.erdosproblems.com/854), [issue 1351](https://github.com/1337isnot1337/solved-conjectures/issues/1351), 12 December 2026.** Here $`P_k`$ is the $`k`$th primorial, $`D_k`$ the positive consecutive differences of the totatives from 1 to $`P_k-1`$, $`M_k=\max D_k`$, and $`f_k`$ the first missing positive even length. We keep the index $`k`$ fixed throughout a transfer. The bound compares the spectrum to a smaller maximum evaluated on a logarithmic scale. It leaves $`|D_k|\gg M_k`$ for every large $`k`$ open.

## A pointwise bound in terms of the actual maximum

Write $`x=p_k`$, $`G=(M_k-1)/x`$, $`J(z)=M_{\pi(z)}`$, with natural logs. Let $`\beta_2`$ be the dimension-two lower sifting limit used in the [transfer proof](transfer.md), about $`4.2664`$. Fix $`0\lt\epsilon\lt1/2`$ and define

```math
z_b=(1-\epsilon)\min(\log G,b\log x).
```

For all sufficiently large $`k`$,

```math
\begin{aligned}
f_k &> (1-\epsilon)x J(z_{1/\beta_2}),

\\ \#\{d\in D_k:d\le (1-\epsilon)x J(z_{1/2})\}
&\ge (1-o(1))(1-\epsilon)x J(z_{1/2})/2.
\end{aligned} \tag{1}
```

The second conclusion uses the [difference theorem](almost-all.md) of the earlier package. The first only uses the fixed-ratio sieve estimates there. One can also get a positive constant in place of the near-full proportion in the second conclusion by those elementary transfer estimates.

In particular, using the [tilted covering theorem, equation (1.2)](https://github.com/DottedCalculator/ai-math/blob/main/Erdos_4_GPT_5.6_Sol.pdf#page=3) as in the [existing lower bound](transfer.md#prescribed-lengths), one has

```math
f_k\gg x\,\max\left(
\frac{\log x}{\log_3 x},
\frac{(\log G)\log_2 G}{\log_4 G}
\right). \tag{2}
```

Here $`\log_j`$ denotes the $`j`$-fold iterated logarithm. Indeed $`G\to\infty`$ by that covering theorem and $`G\le x`$ eventually by the [quadratic Jacobsthal bound](consequences.md). Thus $`z_{1/\beta_2}\asymp\log G`$, and the same covering theorem at this smaller argument gives (2).

For example, at **every** sufficiently large index with $`M_k\ge x^{1+\delta}`$ for a fixed $`\delta>0`$, this gives

```math
 f_k\gg_\delta x (\log x)\log_2 x/\log_4 x.
```

The multiplicative improvement over the previous pointwise estimate in this regime tends to infinity. We make no claim that such indices exist. Conversely $`f_k=O(x\log x)`$ even along a subsequence implies $`M_k=x^{1+o(1)}`$ along that very subsequence, since (2) then forces $`\log G=o(\log x)`$.

## 1. A simultaneous set of spare primes

Take a cover of $`[1,N]`$ by one residue class per prime through $`x`$. In the application $`N=M_k-1`$. A prime is **spare on a window** if all positions of its class in that window are already covered by classes at primes at most $`z`$, where the prime itself exceeds $`z`$. Such primes can all be reassigned simultaneously without losing the cover of the window.

Let $`B=\prod_{p\le z}p`$ and $`H=J(z)`$. Take an internal maximum gap of length $`H`$ at modulus $`B`$. It yields one class $`b_p`$ for each $`p\le z`$ covering $`1,\ldots,H-1`$. In the original cover, write $`c_p`$ for the class at $`p`$. Fix a prime $`q>z`$ from it. There is an integer $`a_q`$, unique modulo $`qB`$, with

```math
 a_q\equiv c_q\pmod q,\qquad
 a_q\equiv c_p-q b_p\pmod p\quad(p\le z).
```

For each $`1\le j\lt H`$, the position $`a_q+qj`$ lies in at least one original small-prime class. Hence **every** window strictly between $`a_q`$ and $`a_q+qH`$ has $`q`$ spare. This applies to all translates of the two ends by multiples of $`qB`$.

In particular, for integer window length $`L\lt qH`$, there are $`qH-L`$ good starting residues per period $`qB`$ from this construction. They are distinct since $`H\le B`$. Summing over any pool $`\mathcal Q`$ of such primes and averaging over windows contained in $`[1,N]`$, some window has at least

```math
\frac{1}{N-L+1}\sum_{q\in\mathcal Q}
 (qH-L)\left\lfloor\frac{N-L+1}{qB}\right\rfloor \tag{3}
```

simultaneously spare primes. No independence among different periods is required.

Apply (3) with $`z=z_b`$, where $`b=1/\beta_2`$ or $`1/2`$, and

```math
\mathcal Q=\{q\text{ prime}:(1-\epsilon/4)x\lt q\le x\},
\qquad L=\lfloor(1-\epsilon/2)xH\rfloor.
```

The prime number theorem gives $`\log B\sim z`$, so

```math
 B\le G^{1-\epsilon/2},\qquad B\le x^{b(1-\epsilon/2)}
```

eventually. Thus $`qB=o(N)`$ uniformly and also $`L=o(N)`$. Since $`qH-L\ge\epsilon xH/4`$, the window can be chosen with at least

```math
\gg_\epsilon \frac{xH}{B\log x}
 \gg_\epsilon \frac{x^{1-b(1-\epsilon/2)}}{\log x} \tag{4}
```

spare primes, all near $`x`$. Also $`H=O((\log x)^2)`$ by the quadratic bound at the small primorial, so $`L=x^{1+o(1)}`$.

## 2. Repair at the original index

Temporarily remove the spare classes on the selected window. The remaining primes still cover it and include every prime through $`x/2`$. The [endpoint argument](transfer.md#the-cost-of-freeing-a-pair) uses only the presence of all the small primes below its sieve cutoff and a supply of distinct unused odd primes. It works when some larger primes are absent. We recall the details to make the order of the choices explicit.

Take $`a`$ strictly between $`b(1-\epsilon/2)`$ and $`b`$. In particular $`L^a\lt x/2`$. Sieve by the remaining classes below $`L^a`$. Assign each survivor to a remaining larger prime covering it. A prime $`q\ge L^a`$ can have at most $`1+L^{1-a}`$ assigned points. The sum, over all primes, of the numbers assigned is at most $`L`$. An endpoint $`u`$ costs at most the sum of the assigned counts for all classes containing $`u`$, since those classes have to be dropped.

For $`b=1/\beta_2`$ apply the [pair sieve](transfer.md#prescribed-lengths) for each even $`d\le (1-\epsilon)xH`$. The interval of allowable left endpoints has length $`L-d\gg_\epsilon L`$, which suffices in place of $`L/2`$ in that proof. Thus some pair of survivors at distance $`d`$ costs $`O_{\epsilon,a}(L^{1-a}/\log L)`$ together. This plus $`2\log L/\log2+1`$ is smaller than (4), since $`1-a\lt1-b(1-\epsilon/2)`$. Drop the classes meeting those endpoints. Assign distinct spare primes to the holes in between. For each hole $`v`$ exclude primes dividing the product of its two distances to the endpoints, so both endpoints remain free. Assign all remaining unused and dropped primes classes avoiding both endpoints. The [CRT argument](transfer.md#from-congruences-to-an-internal-gap) gives an internal gap of length $`d`$, using persistence for 2.

For $`b=1/2`$ use the cutoff $`\sqrt L/(\log L)^{1/4}`$ in place of $`L^a`$. It too lies below $`x/2`$. The [deletion and difference argument](density.md#removing-expensive-endpoints) with $`\rho=1/4`$ gives a pair of total cost $`O(\sqrt L/(\log L)^{1/4})`$ for all but $`o(L)`$ even differences through $`L`$. Omitting primes outside the cutoff does not increase the upper bounds on the sums over primes in that proof. Again (4) pays for the repairs. This proves (1). Alternatively using $`L^a`$ and the [positive-proportion counting argument](transfer.md#counting-lengths) on a slightly shorter window gives the indicated weaker variant.

## 3. What a failure of the uniform comparison would require

There is also a restriction on the pointwise structure of every long cover in a potential counterexample. Call a hit **private** if only one prime of the cover hits that position. Put $`d=|D_k|`$. Fix $`\eta>0`$ and $`0\lt\rho\lt1/2`$. Let $`I`$ be **any** interval of length $`m=\lceil(2+\eta)d\rceil`$ in a cover by classes through $`x`$. Write $`T`$ for the primes in $`(x/2,x]`$ having no private hit on $`I`$. For large $`k`$ we have

```math
 |T|\ll_{\eta,\rho}\ r+\sqrt{r m/(\log m\log(2+m/x))},
 \qquad
 r=\left\lceil\sqrt m/(\log m)^{1/2-\rho}\right\rceil. \tag{5}
```

To prove this, we may assume $`I`$ exists, so $`m\le M_k-1\le x^2`$ eventually. Removing any group of $`s`$ primes above $`x/2`$ that creates at most $`s/2`$ newly uncovered positions would allow at least $`s/2`$ spare primes. First cover the holes by single distinct removed primes. There are no prescribed endpoints yet. If $`s=\lceil C r\rceil`$ for a sufficiently large constant, the second argument in Section 2 now supplies at least $`(1-o(1))m/2>d`$ different gaps, a contradiction.

Suppose $`|T|\ge s`$ and remove a uniformly random $`s`$-subset of $`T`$. A newly uncovered point must have been covered solely by primes in $`T`$, by at least two of them. There are $`O(m/(\log m\log(2+m/x)))`$ candidate positions. Indeed they all lie in the union of $`O(x/\log x)`$ classes for primes $`q>x/2`$, and in each such progression they avoid every class from primes through $`x/2`$. The [one-dimensional upper sieve](transfer.md#uniform-sieve-estimates) in the progression parameter gives $`O((m/x)/\log(2+m/x))`$ positions per class because $`m/x\to\infty`$ by the existing initial interval estimate and $`m\le x^2`$. Here $`\log m\asymp\log x`$. The probability of simultaneously removing even two specified covering primes is at most $`(s/|T|)^2`$. Thus

```math
 s/2\lt O\left(\frac{m}{\log m\log(2+m/x)}\right)(s/|T|)^2,
```

which implies (5).

For example suppose along some sequence of indices that $`d=o(M_k)`$ and $`M_k\le k^{4/3}`$, or more generally $`M_k\ll k^{4/3}(\log k)^{5/3-\gamma}`$ for a fixed $`\gamma>0`$. Then for each fixed $`A>0`$, **all but $`o(k)`$ primes above $`x/2`$ must have more than $`A`$ private hits in every fixed positive fraction of a maximum covered interval**. Indeed for $`m\le k^{5/4}`$ this follows for a single window from (5) even ignoring the logs. Otherwise $`\log(2+m/x)\asymp\log k`$ and the square-root term in (5) is $`O(m^{3/4}/(\log k)^{5/4-\rho/2})`$. Take $`\rho`$ sufficiently small compared with $`\gamma`$. Partition a maximum covered interval into a fixed sufficiently large number of equal parts up to rounding, so any subinterval of the prescribed fractional length contains more than $`A`$ whole parts. Each part contains a window of length $`m`$ for large $`k`$. Apply (5) to one such window per part and take a finite union. The conclusion applies to each maximum cover, with the exceptional set allowed to depend on the cover.

## Verification and scope

The [finite checker](check_spares.py) tests the progression alignment, period count, simultaneous removal and the counting inequality for private hits. These finite tests do not prove the asymptotic estimates. The argument is written, without independent mathematical review or Lean verification.

The idea of repairing dropped endpoint classes follows [Yi Yu's later-level transfer](https://zenodo.org/records/24767144) and the [earlier work in this directory](transfer.md). Here smaller primorial gaps supply the spare primes at the original index. The [source audit](sources.md) and the [continuation screen](https://github.com/1337isnot1337/solved-conjectures/issues/1351#issuecomment-7649099394) distinguish these bounds from a full answer to the Oberwolfach question.
