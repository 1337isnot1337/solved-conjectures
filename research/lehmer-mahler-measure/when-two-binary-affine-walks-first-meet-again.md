# When two binary affine walks first meet again

On the residues modulo a prime $`p`$, start two independent walks at zero. Each step sends $`z`$ to $`xz`$ or $`xz+1`$ with equal probabilities, where $`x\ne0`$. Write $`u_t`$ for the probability that the walks agree at time $`t`$, and $`f_t`$ for the probability that their first meeting after time zero occurs at $`t`$. In particular $`u_0=1`$ and $`f_1=1/2`$. The following fixed-width assertion is equivalent to Lehmer's conjecture. For some absolute $`c>0`$, at every sufficiently large prime and every $`x`$ of order greater than $`\sqrt p`$,

```math
                     f_{\lceil\log_2p\rceil}\le p^{-c}.                 \qquad (1)
```

The same equivalence holds if one imposes (1) on a density-one set of primes. Thus one can count pairs of binary paths that separate on their first move and meet again for the first time on the very last move. The proof uses full-degree radicals to preserve this exact width in the converse. There is also a quantitative result at the original multiplier, proved next.

## The entries of the punctured transition matrix

For odd $`p`$, delete the zero vertex from the difference walk and call the resulting matrix $`Q`$. For $`n\ge2`$ the two boundary transitions give exactly

```math
     f_n=\frac1{16}\sum_{s,t\in\{-1,1\}}(Q^{n-2})_{s,t x^{-1}}.        \qquad (1a)
```

The ordinary path Laplacian occurs inside this matrix. In the order $`1,\ldots,p-1`$, let $`H`$ have diagonal $`1/2`$ and nearest-neighbor entries $`1/4`$, with zero boundary values at $`0,p`$. Write $`D_x g(z)=g(xz)`$. Then $`Q=D_x H`$, so $`Q^*Q=H^2`$ for every multiplier. The sine basis of the path gives the singular values $`\cos^2(\pi j/(2p))`$, $`1\le j<p`$. Each individual step therefore has exactly the same singular spectrum for every $`x`$. The multiplier enters (1a) through the order in which the permuted path operators act.

Even the spectral radius of the punctured matrix approaches one uniformly in $`x`$. Add the missing $`1/4`$ in each endpoint row of $`H`$ to the diagonal of that row. The resulting matrix is symmetric stochastic, so multiplying it by $`D_x`$ gives a doubly stochastic matrix $`K`$. Its transition edges all have positive $`Q`$ weight. A stationary $`K`$-path has expected log ratio of $`K`$ weight to $`Q`$ weight per step equal to $`3\ln(3/2)/(2(p-1))`$, coming from the two modified transitions. By Jensen the uniform-start survival probability under $`Q`$ at time $`t`$ is at least the exponential of minus $`t`$ times that quantity. Taking $`t`$th roots and using the path norm for the upper bound gives

```math
     \exp\!\left(-\frac{3\ln(3/2)}{2(p-1)}\right)
         \le\rho(Q)\le\cos^2\!\left(\frac{\pi}{2p}\right).              \qquad (1b)
```

## What a slow bridge contains at the same multiplier

Call a part of the difference path between successive visits to zero an excursion. Its length can be one. Let $`n`$ be sufficiently large, $`\mathrm{ord}(x)\ge2n`$ and $`p\ge(2n+1)^{3/2}`$. Put $`h=-\ln(u_n)/n`$. There are absolute constants such that, for all sufficiently small $`h>0`$, a pair of paths conditioned to agree at time $`n`$ has probability at least $`1-u_n`$ of containing an excursion of a length $`t`$ satisfying

```math
 \frac{\ln(1/h)}{8h}\lt t\le n,\qquad
 f_t>\frac{e^{-2ht}}{t^2}\ge e^{-32ht}.                              \qquad (2)
```

Here $`f_t`$ is the *unconditional* probability of a first meeting at this same mark. The selected length can depend on the two paths. This locates the slow decay in one uninterrupted separation. For high-order marks of logarithmic width the two size hypotheses hold automatically for all sufficiently large primes.

First we prove $`u_t\le 1/p+K t^{-3/2}`$ for $`1\le t\le2n`$, with absolute $`K`$. Put $`D(b)=\sum_{j<t}\|b x^j/p\|^2`$, where the double bars denote distance to the nearest integer after lifting the residue. Fourier inversion gives $`u_t=p^{-1}\sum_b\prod_{j<t}\cos^2(\pi b x^j/p)\le p^{-1}\sum_b e^{-4D(b)}`$. Write $`B(v)=\{b:D(b)\le v\}`$. For a small absolute $`a>0`$, every $`b\in B(at)`$ satisfies $`\Re\sum_{j<t}\exp(2\pi i b x^j/p)\ge t/2`$. Since the powers are distinct, orthogonality gives $`|B(at)|\le4p/t`$. For $`t>4`$ this is less than $`p`$. The triangle inequality for $`D^{1/2}`$ gives $`kB(v)\subseteq B(at)`$ when $`k^2v\le at`$. Cauchy–Davenport with $`k=\lfloor\sqrt{at/v}\rfloor`$ therefore yields

```math
            |B(v)|/p\le 1/p+O(\sqrt v\,t^{-3/2})\qquad(0\lt v\le at).
```

Integrating this estimate against $`4e^{-4v}`$ and bounding the remaining tail by $`e^{-4at}`$ proves the claim, after enlarging $`K`$ for the initial times. In particular $`u_t\le K'(1+t)^{-3/2}`$ throughout the required range. [Cauchy–Davenport, Proposition 5.4](https://ems.press/content/serial-article-files/36979#page=28)

Write $`F_s=\sum_{j=1}^s f_j`$. The last visit to zero up to time $`2n`$ gives $`1=\sum_{t=0}^{2n}u_t(1-F_{2n-t})`$, since the difference process follows $`z\mapsto xz+b`$ with independent increments of probabilities $`1/4,1/2,1/4`$ on $`-1,0,1`$. The sum for $`t>n`$ is $`O(n^{-1/2})`$. On $`t\le n`$ it is at most $`(1-F_n)\sum_{t\le n}u_t`$. This gives $`F_n\le1-\delta`$ for an absolute $`\delta>0`$.

Set $`L=\ln(1/h)/(8h)`$. For $`t\le\min(L,n)`$, using $`f_t\le u_t`$, the increase in the total mass on multiplying each $`f_t`$ by $`e^{2ht}`$ is $`O(h e^{2hL}\sqrt L)=o(1)`$. For $`L<t\le n`$ delete the lengths satisfying $`f_t>t^{-2}e^{-2ht}`$. The remaining tilted mass in this range is at most $`\sum_{t>L}t^{-2}=o(1)`$. Thus the tilted mass across all retained lengths is at most one. The renewal recurrence for bridges built exclusively from retained excursions, with initial mass one, bounds their time-$`n`$ probability by $`e^{-2hn}=u_n^2`$. Dividing by $`u_n`$ proves the conditional statement. Finally $`2\ln t/t\le30h`$ for $`t>L`$ and sufficiently small $`h`$, proving the last bound in (2).

## Forcing the first meeting at the prescribed final step

Use the same walks over the number field of a fixed nontorsion algebraic unit $`\beta`$. Write $`e_2(\beta)=\lim_m -\ln(u_m(\beta))/m`$. The limit exists since independent bridges concatenate. Suppose at least one pair of distinct equal-length words agrees at $`\beta`$. Cut its signed difference at successive zero visits and select a nontrivial excursion of length $`\ell\ge2`$. Equivalently we have a signed relation in ascending powers with every strict nonempty partial sum nonzero. For the forward graph these ascending powers have multiplier $`\beta^{-1}`$, obtained by multiplying the state at time $`t`$ by $`\beta^{1-t}`$. A reversed zero word at the inverse multiplier has a nonzero strict prefix exactly when the complementary original prefix is nonzero. Inversion also preserves all ordinary collision probabilities by word reversal.

Such an excursion can be extended to every length $`1+j(\ell-1)`$ for $`j\ge1`$. Join the last site of one copy to the first site of the next and choose the overall sign of the next copy so the two overlapping coefficients cancel. All coefficients remain ternary. Inside a subsequent copy the cumulative sum is the shifted, signed partial sum of that copy, because the preceding copy summed to zero. At the merged site it is nonzero. Induction gives the assertion.

Take $`\alpha^k=\beta`$ of relative degree $`k\ge4`$. In the ascending powers of $`\alpha^{-1}`$ the positions split into $`k`$ residue classes modulo $`k`$. The sums in separate classes are linearly independent over $`\mathbb Q(\beta)`$ in the sense that their total can vanish only when every class sum vanishes. Within a class the multiplier is $`\beta^{-1}`$. We prescribe digits in at most three classes. The class of the first step carries an excursion starting at step one and ending within $`O(k\ell)`$ of time $`n/3`$. The class of the last step carries an excursion ending at time $`n`$ and starting within $`O(k\ell)`$ of time $`2n/3`$. These intervals are disjoint, even when the classes coincide. In a third class, distinct from both, start near $`n/4`$ and finish near $`3n/4`$. Each placement is possible by rounding its length to $`1+j(\ell-1)`$ in class time. Set the other digits of these classes to zero. For all sufficiently large $`n`$ at fixed $`k,\ell`$, at least one class has nonzero partial sum at each of the times $`1,\ldots,n-1`$. At time $`n`$ all prescribed classes sum to zero.

On every remaining class require just an ordinary bridge. Each prescribed difference digit costs at most $`\ln4`$ in negative log probability. The free classes have $`n/k+O(1)`$ sites apiece and are independent. The ordinary bridge at the radical is exactly a product of ordinary bridges in all classes. It follows that

```math
 e_2(\beta)\le\liminf_n\frac{-\ln f_n(\alpha)}n
 \le\limsup_n\frac{-\ln f_n(\alpha)}n
 \le e_2(\beta)+\frac3k\bigl(\ln4-e_2(\beta)\bigr).                \qquad (3)
```

Full-degree radicals exist for arbitrarily large primes $`k`$. Otherwise a relative norm and Bézout give $`k`$th roots of $`\beta`$ in its fixed number field for unbounded $`k`$, contradicting Northcott finiteness. The full-degree extension has $`M(\alpha)=M(\beta)`$. [Radical degree and coordinate decomposition](the-exact-size-exponent-of-a-forward-trap-at-radical-roots.md#minimum-entropy-and-the-coordinate-decomposition)

Under Lehmer the every-prime ordinary atom bound gives $`u_n\le p^{-c}`$ for some $`c>0`$ at the width and order of (1), and $`f_n\le u_n`$. If Lehmer fails, take nontorsion units with $`H=\ln M(\beta)`$ arbitrarily small. At a fixed unit, counting the ordinary endpoints in its conjugate embeddings gives at most $`O_\beta((1+n)^{\deg\beta}e^{nH})`$ possibilities. Thus $`e_2(\beta)\le H`$ by Cauchy–Schwarz, and when $`H<\ln2`$ there exists a nontrivial binary collision. Choose such a unit and then a fixed large $`k`$ to make the right side of (3) arbitrarily small. At any degree-one reduction $`x`$ of $`\alpha`$ and width $`n=\lceil\log_2p\rceil`$, each nonzero native signed word of width at most $`n`$ has absolute norm at most $`n^{\deg\alpha}e^{nH}<p`$ for sufficiently large $`p`$. This preserves even the strict inequalities at every preterminal step, and consequently the entire first-meeting probability agrees with its native value. Such reductions have order greater than $`\sqrt p`$ on a positive proportion of the primes in each sufficiently large dyadic interval. This proves (1)'s equivalence in both versions. The general exponential bound on first meetings remains open. [Every-prime ordinary atom estimate](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) · [Fixed units, native counting and high-order reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## An exponentially small loss in the radical degree

In the ascending-powers description use the inverses of the forward multipliers. This leaves the ordinary probabilities unchanged, and the first-return probabilities agree by the renewal identity. Fix a nontorsion algebraic unit $`\beta`$ admitting a nonzero signed return. Suppose $`\alpha^k=\beta`$ and $`1,\alpha,\ldots,\alpha^{k-1}`$ are independent over $`\mathbb Q(\beta)`$. Write $`D_i`$ for independent differences of fair bits, $`u_m`$ for the probability that $`\sum_{i<m}D_i\beta^i=0`$, and $`e=\lim_m-m^{-1}\ln u_m`$. Write $`f_n(\alpha)`$ for the probability that the corresponding sum at $`\alpha`$ first returns to zero exactly at time $`n`$. For all sufficiently large $`k`$, with constants depending only on $`\beta`$,

```math
 e\ \le\ \liminf_{n\to\infty}\frac{-\ln f_n(\alpha)}n
 \ \le\ \limsup_{n\to\infty}\frac{-\ln f_n(\alpha)}n
 \ \le\ e+C_\beta e^{-c_\beta k}.
```

Here $`k`$ is fixed before $`n\to\infty`$. The return probability of length $`n`$ at $`\alpha`$ is the product of $`k`$ ordinary bridge probabilities at $`\beta`$, each of length $`\lfloor n/k\rfloor`$ or $`\lceil n/k\rceil`$. This proves the first inequality.

Two estimates for a single coordinate suffice. First, the law of a difference of two independent identically distributed sums has its largest atom at zero by Cauchy–Schwarz. Thus $`u_m`$ decreases with $`m`$. Two independent bridges give $`u_{s+t}\ge u_su_t`$, proving existence of $`e`$ by subadditivity. In the other direction, a return split at $`s`$ must have an intermediate value

```math
 z=\beta^{-s}\sum_{i\lt s}D_i\beta^i
   =-\sum_{i\lt t}D_{s+i}\beta^i\ \in\mathbb Z[\beta].
```

At an expanding conjugate the first formula bounds the absolute value of the conjugate of $`z`$ by a constant depending on $`\beta`$. At a contracting conjugate the second does so. At a unit-circle conjugate the bound is $`\min(s,t)`$. The conjugate-coordinate box contains at most $`C_\beta(1+\min(s,t))^d`$ algebraic integers of this field, where $`d=\deg\beta`$. Indeed two points cannot differ by less than one in absolute value at every embedding, by the integral norm. Each possible $`z`$ costs at most $`u_su_t`$ by independence and the maximum-atom bound. Iterating with blocks of size $`m`$ and taking the limit gives

```math
             -\ln u_m\ \le\ m e+O_\beta(\ln(2+m)).
```

Second, choose a shortest nonzero signed return of length $`\ell`$. It has nonzero ends and all strict partial sums are nonzero. If $`j,m-j\ge\ell`$, a bridge that also vanishes at $`j`$ has unconditional probability $`u_j u_{m-j}`$. There is a disjoint way to return. Concatenate a bridge of length $`j-1`$, the prescribed $`\ell`$-step return and a bridge of length $`m-j+1-\ell`$. At time $`j`$ the first digit of the prescribed return has just been read. Its value is nonzero, and the prescribed word has probability at least $`4^{-\ell}`$. Monotonicity of $`u_m`$ now gives

```math
 \Pr(\text{zero at }j\mid\text{zero at }m)
       \ \le\ (1+4^{-\ell})^{-1}=:a<1 .
```

For the construction take $`m=\lfloor a^{-k/2}\rfloor`$. Partition the $`\lfloor n/k\rfloor`$ complete sweeps through the $`k`$ coordinates into blocks of $`m`$ to $`2m-1`$ sweeps, appending the last partial sweep to the last block. This is possible for $`n\ge km`$. We specify a bounded number of digits at each block boundary. Choose a fixed strict excursion of length $`R=1+b(\ell-1)>4\ell+10`$. Such excursions are obtained by overlapping the last and first letters of two successive copies of the shortest return, negating the new copy if necessary so the overlapping letters cancel. Before the shared site the old strict partial sums persist. From that site on the complete old word sums to zero, leaving the strict partial sums of the new copy up to multiplication by a signed power of $`\beta`$. Repeat this operation to reach $`R`$.

Number times from $`1`$ to $`n`$. At each internal block boundary $`t_0=kv`$, put this excursion in the coordinate containing site $`1`$, starting at time $`t_0-k\lfloor R/2\rfloor+1`$ and taking one digit every $`k`$ sites. Its strict interior covers every cut $`|t-t_0|\le k(\ell+1)`$. Put another excursion starting at site $`1`$, and one ending at site $`n`$ in the coordinate of that site. Their interiors likewise cover all strict cuts within $`k(\ell+1)`$ of the corresponding end. For large $`k`$ we have $`m>4R`$, so all prescriptions are disjoint. In every coordinate of every block, require each remaining contiguous string of free coordinate digits to be a bridge. Under these conditions each prescribed excursion starts with its coordinate equal to zero, stays nonzero at every strict cut in its interior, and returns that coordinate to zero. Hence the endpoint at $`n`$ is zero.

There are $`O(k)`$ free bridges per block, each of length at most $`2m`$, and at most $`3R`$ prescribed digits per block. The first single-coordinate estimate and the probability $`\ge1/4`$ of each prescribed digit give a cost in negative log probability of at most $`e n+O_\beta(B k\ln(2m))`$ for these conditions on all $`B`$ blocks. Conditional on them, all free bridges are independent. At a cut outside the guarded boundary intervals, at least $`k-2`$ coordinates are untouched by all prescriptions. Each is at least $`\ell`$ digits from either end of its block bridge. The chance that all of them are zero at that cut is at most $`a^{k-2}`$. In one block a union bound over fewer than $`k(2m+1)`$ cuts gives failure probability at most $`k(2m+1)a^{k-2}\lt1/2`$ for large $`k`$. The sufficient events that these untouched coordinates never vanish simultaneously at the unguarded cuts depend on disjoint free bridges in different blocks. They hold in every block with probability at least $`2^{-B}`$. A nonzero coordinate gives a nonzero total by the radical independence. Thus the constructed words give first returns, and division by $`n\ge Bkm`$ bounds the excess over $`e`$ by $`O_\beta(\ln(2m)/m)=O_\beta(e^{-c_\beta k})`$.

## The sharp correction at a hyperbolic unit

When $`\beta`$ has no unit-circle conjugate, the conjugate box in the bridge proof is bounded independently of time. The normalized carries on all native bridges therefore form a finite set. On this set retain each move $`z\mapsto(z+D)/\beta`$ with its digit probability. The resulting matrix is irreducible because every retained state lies on a path from zero back to zero. It is primitive because zero has a self-loop. Write $`\lambda=e^{-e}`$ for its Perron root, and $`K`$ for its stochastic Perron transform. Then $`a_j=\lambda^{-j}u_j=K^j(0,0)=\pi_0+O_\beta(\theta^j)`$, where $`\pi_0`$ is the stationary probability of zero and $`\theta<1`$. A nonzero signed return supplies an edge leaving zero. Following its self-loop for $`j-1`$ steps and then this edge gives $`a_j<1`$ for every $`j\ge1`$, so $`b=\sup_{j\ge1}a_j<1`$. For $`n=mk+r`$, $`0\le r<k`$, the normalized full-radical return is $`A_n=a_m^{k-r}a_{m+1}^{r}`$. On $`|z|\le1+c_\beta/k`$ with $`e^{c_\beta}\theta<1`$, the analytic series $`B_k(z)=\sum_{n\ge0}(A_n-\pi_0^k)z^n`$ satisfies $`B_k(z)=(1-a_1z)^{-1}+O_\beta(k^2 b^{k-1})`$ uniformly for large $`k`$. Indeed $`A_n=a_1^n`$ for $`n<k`$; for $`m\ge1`$ telescoping the product bounds $`|A_n-\pi_0^k|\le C_\beta k b^{k-1}\theta^m`$. Summing over the $`k`$ remainders proves the estimate.

Decomposition at the first return gives $`\sum_{n\ge1}\lambda^{-n} f_n(\alpha)z^n=1-(1-z)/[\pi_0^k+(1-z)B_k(z)]`$. On $`|z|=1+c_\beta/k`$ the denominator differs from $`(1-z)/(1-a_1z)`$ by $`o_\beta(1/k)`$, whereas the latter has modulus $`\gg_\beta 1/k`$. By Rouché's theorem the denominator has just one zero in the disk, counted with multiplicity. It is real by conjugation, and satisfies $`z_k=1+(1-a_1+o_\beta(1))\pi_0^k`$ by the equation for the zero and the uniform estimate for $`B_k`$. The resulting unique simple pole has nonzero residue since $`z_k\ne1`$. Subtracting that pole and bounding the remaining analytic coefficients on a larger circle gives the actual time limit, for every sufficiently large full radical degree $`k`$,

```math
 \lim_{n\to\infty}\frac{-\ln f_n(\alpha)}{n}
   =e+\ln z_k
   =e+\left(1-\frac1{2\lambda}+o_\beta(1)\right)\pi_0^k
   \qquad(k\to\infty).
```

Here $`a_1=1/(2\lambda)<1`$. For the golden ratio $`\phi`$, the strict bounds $`|z|<\phi`$ and $`|z'|<\phi^2`$ on $`z\in\mathbb Z[\phi]`$ give precisely the five possible states $`0,\pm\phi^{-1},\pm1`$, all reached on bridges by $`1+\phi-\phi^2=0`$ and its negative. Grouping states of opposite sign yields the matrix $`\tfrac14\left(\begin{smallmatrix}2&2&0\\0&0&1\\1&2&0\end{smallmatrix}\right)`$. If $`t`$ is the largest real root of $`t^3-2t^2-2t+2=0`$, then $`\lambda=t/4`$ and the zero-coordinate Perron projection is $`\pi_0=(t^2-2)/(3t^2-4t-2)`$.
