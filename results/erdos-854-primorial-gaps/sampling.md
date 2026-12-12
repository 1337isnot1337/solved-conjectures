# Smoothing a missing difference in a sifted set

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. A lemma for the [shorter transfer in Erdős 854](short-transfer.md). The sampling argument is inspired by [Croot and Sisask](https://arxiv.org/abs/1003.2978). It uses the exact absence of a difference, so the relevant probability for a sample of size $`m`$ decays like $`\exp(-m t)`$ at threshold $`t`$.

## Lemma

Fix $`0\lt u\lt1/16`$ and $`0\lt\delta\lt1/4`$. Let $`X`$ be a sufficiently large integer, $`L=\log X`$, $`\ell=\log L`$, and use the group $`G=\mathbb Z/(8X)\mathbb Z`$ of order $`M=8X`$. The norm on integer sequences below uses counting measure. All convolutions are sums. Write $`\mu_H=\mathbf1_H/|H|`$ for a nonempty finite set $`H`$.

Let $`B,C\subseteq[0,X]`$ be sets of integers, with

```math
 n=|B|\ge X/L^2,\qquad |C|\le n L^u .
```

Suppose $`B`$ omits at least one residue modulo each prime in $`[L,X^{1/10}]`$. Let $`A\subseteq[-X,X]`$ be a set of integers such that $`(A+B)\cap C=\varnothing`$. There is a nonempty set of shifts $`P\subseteq[-\delta X,\delta X]`$ with

```math
 \begin{aligned}
 F_P &= \mathbf1_A * \mu_B * \mu_{-P},
 \\ \sum_{x\in C}F_P(x)&\ll X\ell/L^{2+u},
 \\ \|\mu_B * \mu_{-P}\|_2^2 &\ll L^{1+4u}/X.
 \end{aligned} \tag{1}
```

The assertion is for ordinary integer convolutions. In proving it we may work in $`G`$. There is no wrap around affecting the first sum or the squared norm, by the stated ranges. The implicit constants may depend on $`u,\delta`$.

## Sampling

Put $`F=\mathbf1_A * \mu_B`$, $`R=nL^2/X`$, $`m=\lceil R L^{2u}\rceil`$ and $`t=12\ell/m`$. For an ordered sample $`\mathbf b\in B^m`$ define

```math
 F_{\mathbf b}(y)=m^{-1}\sum_{i=1}^m\mathbf1_A(y-b_i).
```

For a uniform sample with replacement and $`F(y)>t`$ the probability of $`F_{\mathbf b}(y)=0`$ is at most $`e^{-mt}=L^{-12}`$. Hence at least half of $`B^m`$ consists of good samples, meaning that at most $`2M/L^{12}`$ values of $`y`$ have both $`F(y)>t`$ and $`F_{\mathbf b}(y)=0`$.

Translate every good sample diagonally by every integer in $`[0,\delta X]`$. Some tuple in $`G^m`$ occurs in at least $`(\delta X/2)(n/M)^m`$ ways. Fix one representation with sample $`\mathbf b`$. All the representations then give distinct shifts $`v`$ with $`|v|\le\delta X`$ for which $`\mathbf b+v`$ is good. Let $`P`$ be the set of these shifts. In particular it contains zero, and

```math
 \log(M/|P|)\ll_\delta R L^{2u}\ell . \tag{2}
```

For $`x\in C`$ we have $`F_{\mathbf b+v}(x+v)=0`$ because every entry of $`\mathbf b`$ lies in $`B`$. Therefore for each $`v\in P`$,

```math
 \sum_{x\in C}F(x+v)\le t|C|+2M/L^{12}
 \ll X\ell/L^{2+u}.
```

Average this over $`v`$ to obtain the first inequality in (1).

## A bound for a set of frequencies

Use unnormalized Fourier transforms on $`G`$, with phase $`e(hx/M)=\exp(2\pi i h x/M)`$. If $`R\ge L^{1-4u}`$ then the desired squared norm is already at most $`1/n\le L^{1+4u}/X`$ by averaging translations. Assume $`R\lt L^{1-4u}`$. Set

```math
 Z=\exp(R L^{3u}),\qquad s=\lceil 20\ell\rceil,\qquad V=X^{1/(100s)}.
```

Then $`L\lt Z\lt V\lt X^{1/10}`$ for large $`X`$. Let $`\Xi`$ be any set of frequencies with $`|\Xi|\le Z^{1/3}`$. We show

```math
 \sum_{h\in\Xi}|\widehat{\mu_B}(h)|^2\ll L^{1+4u}. \tag{3}
```

For $`Z\lt p\le V`$ select one class omitted by $`B`$. For each squarefree product $`d`$ of at most $`2s`$ of these primes let $`c_d`$ be the simultaneous class. Include $`d=1`$. On representatives $`0\le x\lt M`$ define

```math
 \nu(x)=\sum_d \mu(d)\mathbf1_{x\equiv c_d\bmod d},
```

where $`\mu(d)`$ is the Möbius function. The even truncation of inclusion-exclusion gives $`\nu\ge\mathbf1_B`$. Every modulus in use satisfies $`d\le X^{1/50}=D_0`$.

The mean of this majorant satisfies

```math
 M^{-1}\widehat\nu(0)\ll \frac{\log Z}{\log V}
 \ll R L^{-1+4u}. \tag{4}
```

Indeed the rounding error in the mean is at most $`D_0/M`$. The full product is $`O(\log Z/\log V)`$ by Mertens' theorem. The omitted absolute tail is at most $`\sum_{j>2s}(2\ell)^j/j!=O(L^{-10})`$, since the sum of reciprocals of the primes used is at most $`2\ell`$ for large $`X`$.

We also have

```math
 \max_{h\ne0}|\widehat\nu(h)|\ll M Z^{-1/2}. \tag{5}
```

Take a reduced approximation $`a/q`$ to $`h/M`$ with $`q\le M^{1/2}`$ and $`|h/M-a/q|\le2/(q M^{1/2})`$, by Dirichlet approximation. The term for $`d=1`$ sums to zero.

If $`2\le q\le Z`$, every $`d`$ is coprime to $`q`$ and the distance of $`dh/M`$ from the integers is at least $`1/(2q)`$ for large $`X`$. The geometric sums cost $`O(qD_0)`$ in total. If $`q=1`$, write $`\beta=h/M-a`$. This is a nonzero multiple of $`1/M`$, with $`|\beta|d=o(1)`$. The length $`j`$ of the progression satisfies $`|jd-M|\le d`$. The geometric sum is bounded by

```math
 \frac{|1-e(jd\beta)|}{|1-e(d\beta)|}\ll 1
```

since $`M\beta`$ is integral. Both bounds suffice as $`\log Z\le L^{1-u}`$.

If $`q>Z`$, on a dyadic block $`U\lt d\le 2U`$ bound the geometric sums by a constant times $`\min(M/U,\|dh/M\|^{-1})`$, with distance to the nearest integer in the second term. The sum even over all $`d`$ in the block is

```math
 \ll M/q+(U+q)\log(2q).
```

For the spacing argument split into groups of at most $`\lfloor q/4\rfloor`$ consecutive integers. Within a group the frequencies have mutual distances at least $`1/(2q)`$. The closest frequency to zero costs $`O(M/U)`$ and the rest cost $`O(q\log(2q))`$. If $`2U\lt q/4`$ all frequencies are also separated from zero by $`1/(2q)`$, removing the lone $`O(M/U)`$ term there. Summing the blocks proves (5).

For complex coefficients $`a_h`$, expand the square against $`\nu`$. The diagonal is bounded by (4), and (5) bounds the total cost of the other entries by $`O(MZ^{-1/2}|\Xi|\sum |a_h|^2)`$. Hence

```math
 \sum_{x\in B}\left|\sum_{h\in\Xi} a_h e(hx/M)\right|^2
 \ll M R L^{-1+4u}\sum_{h\in\Xi}|a_h|^2.
```

Average over $`B`$ and apply Cauchy–Schwarz and duality. Since $`M R/n=8L^2`$, this gives (3).

## Applying the frequency bound

Use $`\Xi=\{h:|\widehat{\mu_P}(h)|\ge L^{-3}\}`$. By Parseval its size is at most $`L^6 M/|P|`$, which is at most $`Z^{1/3}`$ by (2). The sum of $`|\widehat{\mu_B}(h)\widehat{\mu_{-P}}(h)|^2`$ over $`\Xi`$ is bounded by (3). The rest costs at most $`L^{-6}M/n\ll L^{-4}`$. Divide by $`M`$ in Parseval to obtain the last bound in (1).

The elementary [finite checks](check_sampling.py) illustrate the sample translation and the majorant. The estimates for growing parameters are proved above.
