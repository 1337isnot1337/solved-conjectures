# Transferring an interval cover to gaps

Use the [notation and statements](README.md). This proof adapts [Yi Yu's shift and repair argument, section 4](https://zenodo.org/records/24767144). We allow the length of the starting interval to be smaller than the maximum. We assign each surviving position to one prime and charge a lost position only to the class to which it was assigned. For the count of distinct lengths we choose the endpoints separately.

## From congruences to an internal gap

An interval of $`N`$ integers is **covered** at level $`j`$ if we can choose one class per prime through the last prime at that level so that every position belongs to at least one chosen class. Write the classes as $`c_q\bmod q`$. Translate the interval to $`I=[1,N]\cap\mathbb Z`$. A gap of length $`M_j`$ starting at $`u`$ gives such a cover for $`N=M_j-1`$ by taking $`c_q=-u\bmod q`$. We can truncate this cover to any shorter interval.

Suppose classes at level $`k`$ cover all integers strictly between $`x`$ and $`y=x+d`$, leaving both endpoints free. Choose $`b\equiv-c_q\pmod q`$ simultaneously by CRT. Then $`b+x,b+y`$ are consecutive integers coprime to $`P_k`$ in the doubly infinite periodic list. The only gap across a multiple of $`P_k`$ is the length 2 from $`-1`$ to $`1`$ modulo $`P_k`$. Thus $`d>2`$ occurs internally. The length 2 already occurs between 11 and 13 at level 3. Any internal gap persists on adjoining a new prime $`q`$, by choosing one of the $`q`$ translates by multiples of the old primorial that keeps both endpoints nonzero modulo $`q`$. At most two translates are forbidden. Hence $`D_k`$ and $`M_k`$ are nondecreasing under inclusion and ordinary order respectively.

## The cost of freeing a pair

Fix a real cutoff $`z>2`$ and let $`S`$ be the positions of $`I`$ missed by the old classes with $`q<z`$. We use cutoffs for which $`S`$ is nonempty. In applying a lower sieve one can extend the system to any missing primes below $`z`$ with arbitrary classes. A positive lower bound then forces $`p_j`$ to be at least the largest prime below $`z`$, since otherwise the original cover leaves no survivors. Thus the whole small-prime sieve is available.

For each old prime $`q\ge z`$ put $`B_q=\{x\in S:x\equiv c_q\bmod q\}`$. Assign each member of $`S`$ to one such prime covering it and let $`b_q`$ be the number assigned. Define

```math
L(x)=\sum_{q:\,x\in B_q} b_q,\qquad
H=\max_q |B_q|.
```

Here and below the maximum and sum in these definitions run over old primes at least $`z`$. We have

```math
\sum_{x\in S}L(x)=\sum_q b_q|B_q|\le H|S|.
```

For $`x<y`$ in $`S`$, drop all old classes that hit either endpoint. All small classes remain. Any interior position that has lost coverage was assigned to a dropped prime, so there are at most $`L(x)+L(y)`$ holes.

If $`r\ge L(x)+L(y)+2\log N/\log 2+1`$, the next $`r`$ primes suffice. For a hole $`v`$, avoid primes dividing $`(v-x)(y-v)`$. There are at most $`2\log N/\log 2`$ such primes. Even after excluding primes used for earlier holes an available prime remains. Give it the class of $`v`$. All unused primes and all dropped old primes can be assigned classes missing the endpoints, since they are odd. This yields a gap at level $`j+r`$. In particular, writing

```math
T=\{x\in S:L(x)\le 2H\},
```

we have $`|T|\ge |S|/2`$ and all positive differences of $`T`$ occur with $`r\ge 4H+2\log N/\log 2+1`$. Different gaps may use different residue systems.

## Uniform sieve estimates

We use the classical upper and lower sieve with fixed sifting ratio, as in Diamond and Halberstam, [*A Higher-Dimensional Sieve Method*](https://doi.org/10.1017/CBO9780511542909), and the dimension-one linear sieve. Write $`\beta_1=2`$ and $`\beta_2=4.2664\ldots`$ for the lower sifting limits. We give the details of uniformity because the forbidden classes vary with the gap. For even $`d>0`$ define

```math
\sigma(d)=\prod_{\substack{p\mid d\\p>2}}\frac{p-1}{p-2},
```

where products indexed by $`p`$ are over primes.

On an interval of length between $`cN`$ and $`CN`$ with fixed $`0<c<C`$, exclude one class at each prime below $`N^a`$, or that class and its translate by $`-d`$. In the latter case there is one class when $`p\mid d`$ and two otherwise. In particular there is only one at 2. Denote their number by $`\rho(p)`$. The corresponding expected proportions are, up to positive constant factors depending on the fixed $`a>0`$,

```math
\prod_{p\lt N^a}(1-\rho(p)/p)
\asymp_a
\begin{cases}
1/\log N & \text{for one position},
\\ \sigma(d)/(\log N)^2 & \text{for two positions},\quad d\le N.
\end{cases}
```

Indeed the two-position product with two classes at every odd prime has the indicated order by Mertens' theorem and convergence of the product of the factors $`1-1/(p-1)^2`$. Each odd prime dividing $`d`$ below the cutoff multiplies it by the corresponding factor of $`\sigma(d)`$. There are at most $`1/a`$ omitted prime factors of $`d`$ above the cutoff. The sieve dimension condition follows uniformly from Mertens' product estimate on subintervals, with relative error $`O(1/\log w)`$ for lower endpoint $`w\ge2`$, since for $`p\ge3`$ the inverse local factor is at most $`(1-1/p)^{-\kappa}(1+O(1/p^2))`$, for dimension $`\kappa=1`$ or 2.

The count meeting all bad conditions at primes dividing squarefree $`m`$ differs from the interval length times $`\prod_{p\mid m}\rho(p)/p`$ by at most $`2^{\omega(m)}`$ by CRT. Thus for any fixed $`\lambda<1`$ the remainder through $`N^\lambda`$ with fixed exponential divisor weights $`C_0^{\omega(m)}`$ is $`O(N^\lambda(\log N)^{O(1)})`$, by comparison with the divisor function of fixed order at least $`2C_0`$. The lower sieve for $`a<1/\beta_\kappa`$ applies with $`\beta_\kappa a<\lambda<1`$ and gives at least a constant times the interval length times the expected proportion. For an upper bound at any cutoff at least $`N^{a_0}`$, $`a_0>0`$ fixed, sieve just up to a sufficiently small fixed power of $`N`$. This gives the corresponding upper bounds with constants depending on $`a_0`$.

For $`z=N^a`$ with fixed $`0<a<1/2`$, or $`z=c_0\sqrt N\log N`$ with fixed $`c_0>0`$, put $`X=N/z`$. The class of any $`q\ge z`$ in $`I`$ can be parametrized by $`v+q t`$ with $`t`$ in an interval of length at most $`X+1`$. Enlarge to length $`\lceil X\rceil+1`$. Every prime below $`z`$ forbids one class of $`t`$ since $`q`$ is invertible there. Since $`z`$ is at least a fixed power of $`X`$, the one-position upper bound gives

```math
H\ll \frac{N}{z\log N}.
```

For even $`d\le N/2`$, the number of pairs $`x,x+d\in S`$ for which $`x\in B_q`$ is at most

```math
C\,\frac{N\sigma(d)}{z(\log N)^2}.
```

Indeed, in the progression parameter the two classes at a prime $`p<z`$ coalesce exactly when $`p\mid d`$. We may use the full product $`\sigma(d)`$ for this upper bound even if $`d>X`$. The same argument works for the second endpoint.

## Prescribed lengths

Choose $`z=N^a`$ with $`0<a<1/\beta_2`$. For each positive even $`d\le N/2`$ the number of pairs $`x,x+d\in S`$ is $`\gg_a N\sigma(d)/(\log N)^2`$ by the lower bound. Sum $`L(x)+L(x+d)`$ over these pairs. The progression bound just proved gives an upper bound

```math
\ll_a \frac{N\sigma(d)}{z(\log N)^2}\sum_q b_q
=\frac{N\sigma(d)}{z(\log N)^2}\,O_a(N/\log N).
```

The equality uses the one-position upper bound. The average cost is $`O_a(N/(z\log N))`$ uniformly in $`d`$. Use one such pair for each $`d`$ and the repair argument. This proves row one of the table.

To obtain the [initial interval result](README.md), take the old primes through $`p_k/2`$. By the [tilted covering theorem (1.2)](https://github.com/DottedCalculator/ai-math/blob/main/Erdos_4_GPT_5.6_Sol.pdf#page=3) they cover $`[1,N]`$ for $`N`$ the integer part of a sufficiently small constant times $`p_k\log p_k/\log_3 p_k`$. By the prime number theorem the remaining primes number $`\sim p_k/(2\log p_k)`$. For example $`a=1/10`$ makes the required number $`o(p_k/\log p_k)`$. Apply row one. The factor of two from restricting the length to $`N/2`$ is absorbed into the constant. This application uses only the stated interval cover and $`p_k\sim k\log k`$. With the earlier [Ford, Green, Konyagin, Maynard and Tao input (1.2)](https://arxiv.org/abs/1412.5029) the identical argument gives $`f_k\gg k(\log k)^2\log_3 k/\log_2 k`$.

## Counting lengths

For any of our cutoffs let $`E`$ denote the set of positive differences of $`T`$. All are even. By the two-position upper bound on an interval enlarged to length $`N`$,

```math
\binom{|T|}{2}\ll\frac{N}{(\log N)^2}\sum_{d\in E}\sigma(d).
```

For every integer $`m\ge2`$ we have the moment estimate

```math
\sum_{1\le d\le N}\sigma(d)^m\le N(C\log(2m))^m,
```

where the product defining $`\sigma`$ also makes sense for odd $`d`$. To see this, expand the product with factors $`1+((1+1/(p-2))^m-1)\mathbf 1_{p\mid d}`$ and bound the count of multiples by $`N`$ divided by the divisor. The resulting Euler factors are $`1+((1+1/(p-2))^m-1)/p`$. For $`p\le 2m+2`$ bound each by $`(1+1/(p-2))^m`$ and use Mertens' theorem. For larger primes the logarithms sum to $`O(\sum_{p>2m+2}m/p^2)=O(1)`$. Consequently Hölder gives

```math
\sum_{d\in E}\sigma(d)\le C |E|(N/|E|)^{1/m}\log(2m).
```

For $`z=N^a`$ with fixed $`0<a<1/2`$, the one-position lower sieve gives $`|T|\gg_a N/\log N`$. Taking $`m=2`$ yields $`|E|\gg_a N`$, proving row two.

Finally set $`z=\sqrt N\log N/4`$. Theorem 1.2 and (1.4) of [OpenAI](https://github.com/openai/math/blob/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf) apply to the subinterval of length $`\lfloor z^2/(\log z)^2\rfloor\sim N/4`$. If $`z`$ is prime include its class for this lower bound. The result is $`|T|\gg N\log\log N/(\log N)^2`$. Already $`|E|\ge |T|-1`$ by subtracting the least element. Take $`m=\lceil\log\log N\rceil`$ so that $`(N/|E|)^{1/m}=O(1)`$. Combining the last estimates gives

```math
|E|\gg\frac{N(\log\log N)^2}{(\log N)^2\log\log\log N}.
```

As $`H\ll\sqrt N/(\log N)^2`$, this proves row three.
