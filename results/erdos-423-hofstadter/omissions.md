# A lower bound for the number of omissions

[Overview](README.md) · [Growth bound](growth.md) · [Prior work](sources.md)

**Theorem.** Let $`A`$ be an infinite set of positive integers such that every sufficiently large element is a sum of at least two consecutive smaller elements of $`A`$ in increasing order. For all sufficiently large $`X`$,

```math
H(X)=|[1,X]\cap(\mathbb N\setminus A)|\gg\frac{\log X}{\log\log X}.
```

In particular Hofstadter’s sequence satisfies $`a_n-n=H(a_n)\gg\log n/\log\log n`$. This improves the order of the lower bound in [Tang, Theorem 5](https://arxiv.org/abs/2603.09939v3). It is compatible with $`a_n\sim n`$.

The proof uses only the representation requirement, without greedy minimality. A missing integer just before a long multiplicative gap supplies a large family of test numbers. Their only ordinary representation by consecutive positive integers crosses that missing integer. To count other representations we use different arguments according to the size of the largest omission they cross.

## 1. Representations and an initial omission

Call an integer missing from $`A`$ a hole. If $`N`$ is represented by consecutive elements starting at $`u`$ and ending at $`v`$, put $`\ell=v-u+1`$ and let $`D`$ be the sum of all holes in $`[u,v]`$. The represented elements are exactly $`A\cap[u,v]`$. Hence

```math
2N+2D=\ell(u+v),\qquad
(2v+1)^2=8N+(2u-1)^2+8D.
```

Here $`v<N`$. The holes making up $`D`$ form a consecutive block in the ordered list of holes up to $`N`$.

First, for all sufficiently large $`Y`$, there is a hole in $`(Y,400Y^4]`$. Otherwise choose $`N=2^j`$ with odd $`j`$ and $`100Y^4<N\le400Y^4`$. This number belongs to $`A`$ and must have a representation. An unbroken interval is impossible because the factors $`\ell`$ and $`u+v`$ have opposite parity and both exceed one. Thus $`D>0`$, $`u\le Y`$ and $`D\le Y^2`$. In the second identity, $`8N`$ is a square and its distance to the next square exceeds $`12Y^2`$, yet $`0<(2u-1)^2+8D\le12Y^2`$. This contradiction gives the claim.

## 2. Choosing the test numbers

Let $`L=\log X`$, with all logarithms natural. Suppose for a large $`X`$ that $`k=H(X)\le L/(2000\log L)`$. The preceding claim with $`Y=X^{1/20}`$ provides a hole between $`X^{1/20}`$ and $`X^{1/4}`$. Starting there, run through the remaining holes up to $`X^{1/3}`$, then append $`X^{1/3}`$ as an endpoint. The sum of logarithms of successive ratios is at least $`L/12`$. There are at most $`k`$ ratios, so one exceeds $`L^{100}`$. Its left endpoint is a hole $`h`$ satisfying

```math
X^{1/20}\le h\le X^{1/3},\qquad
(h,hL^{100}]\text{ contains no holes}.
```

Take a power of two $`d`$ in $`[hL^{40},2hL^{40})`$. For each prime

```math
d+h\le q\le d+3h/2
```

test the integer $`N=dq/2`$. All these numbers are below $`X`$ for sufficiently large $`X`$. There are $`\gg h/L`$ such primes by the [prime number theorem with de la Vallée Poussin’s error term](https://www.math.leidenuniv.nl/~evertsejh/ant16-1.pdf#page=3). Indeed $`\log d\asymp L`$, so the error $`O(d\exp(-c\sqrt{\log d}))`$ at either endpoint is $`o(h/L)`$.

In an ordinary interval representation of length at least two, $`\ell`$ and $`u+v`$ are opposite-parity factors of $`dq`$ with $`1<\ell<u+v`$. The only possibility is $`\ell=d`$, $`u+v=q`$. Its first integer $`(q-d+1)/2`$ is at most $`h`$ and its last integer is above $`h`$. Thus this interval contains a hole and cannot give a representation with $`D=0`$.

There are at most $`k(k+1)/2`$ nonempty blocks of the holes up to $`X`$. Fix one such block and let $`D`$ be its sum and $`w`$ its largest member. We count possible primes for a representation meeting exactly this block. Either $`w\le h`$ or $`w>hL^{100}`$.

## 3. Representations crossing small holes

Here $`u\le h`$ and $`0<D\le kh\le Lh`$. Put $`t=2v+1-(d+q)`$. The square identity in Section 1 gives

```math
t(2v+1+d+q)=(2u-1)^2+8D-(q-d)^2,
\qquad |t|\ll h^2/d.
```

Equivalently,

```math
(2u-1)^2-(q-d+t)^2=4dt-8D.
```

The right side is nonzero because $`0<2D<d`$. For fixed $`t`$, factoring the left side shows that at most $`2\tau(|4dt-8D|)`$ choices of $`q`$ are possible, where $`\tau`$ counts positive divisors. A signed first factor determines the second, hence $`q`$.

We give the divisor estimate needed for this short progression. Set $`T=h^2/d`$. For each fixed $`C>0`$,

```math
\sum_{|t|\le CT}\tau(|4dt-8D|)\ll_C TL^{21}.
```

To prove it, write $`m=|4dt-8D|`$, so $`1\le m\ll_C h^2`$. For large $`h`$ the prime factors of $`m`$ exceeding $`h^{1/5}`$ number at most ten, with multiplicity. Group the remaining prime factors by multiplying until the product reaches $`h^{3/5}`$, then starting a new group. There are at most three full groups and one residual group. Each product is at most $`h^{4/5}`$. Submultiplicativity of $`\tau`$ bounds $`\tau(m)`$ by $`2^{10}`$ times the fourth power of the largest divisor count of these products, allowing the empty product. Thus

```math
\tau(m)\le2^{10}\sum_{\substack{a\mid m\\a\le h^{4/5}}}\tau(a)^4.
```

Write $`a=2^j r`$ with $`r`$ odd. The condition $`r\mid4dt-8D`$ places $`t`$ in a single class modulo $`r`$, since $`d`$ is a power of two. Therefore the number of such $`t`$ is $`O_C(T/r+1)=O_C(T/r)`$ as $`r\le h^{4/5}=o(T)`$. Summing, we obtain the bound

```math
\ll_C T\sum_{j\ll L}(j+1)^4
\sum_{r\le h^{4/5}}\frac{\tau(r)^4}{r}
\ll_C TL^5 L^{16}.
```

For the last estimate, $`\tau(r)^4\le\tau_{16}(r)`$, the number of ordered factorizations into 16 positive integers. On prime powers this is $`(a+1)^4\le\binom{a+15}{15}`$, proved by comparing successive ratios, and both sides are multiplicative. The reciprocal sum is bounded by the sixteenth power of the harmonic sum.

Consequently, the fixed block in this case permits $`O(hL^{-19})`$ test primes.

## 4. Representations crossing a distant hole

Here $`w>hL^{100}`$ and $`D\le kw`$. From $`u\le w\le v`$ and $`\ell(u+v)=dq+2D`$,

```math
\ell\le\frac{dq}{w}+2k\ll hL^{-20},
\qquad
|dq+2D-2w\ell|\le2\ell^2.
```

The last inequality uses $`|u+v-2w|\le2\ell`$. It gives two bounds that will be used separately.

1. For fixed $`\ell`$, the possible $`q`$ lie in an interval of length at most $`4\ell^2/d\ll hL^{-80}`$.
2. As $`|q-d|\le3h/2`$, we have $`|2w\ell-(d^2+2D)|\ll dh`$. Thus all possible lengths lie in an interval about $`(d^2+2D)/(2w)`$ of relative width $`O(h/d)=O(L^{-40})`$.

Fix the exponent $`j`$ in $`\ell=2^j r`$ with $`r`$ odd. There are $`O(L)`$ choices for $`j`$. For $`r\le L^{10}`$ the first bound gives at most $`O(L^{10}(1+hL^{-80}))`$ possible integers $`q`$ for this $`j`$.

For $`r>L^{10}`$ we have $`dq\equiv-2D\pmod r`$, so $`q`$ belongs to one residue class modulo $`r`$. There are $`O(h/r)`$ possibilities since $`r\le\ell<h`$. The second bound places these $`r`$ in an interval of relative width $`O(L^{-40})`$. Their reciprocals sum to $`O(L^{-10}+L^{-40})`$ by retaining the first term and integrating the rest. This gives $`O(hL^{-10})`$ possible integers $`q`$ per $`j`$, and $`O(hL^{-9})`$ in total for the fixed block. Both estimates include any loss caused by powers of two shared by $`d`$ and the length.

## 5. Conclusion

Across all nonempty blocks the number of primes admitting a representation is $`O(k^2 hL^{-9})=o(h/L)`$. Each remaining prime yields a distinct missing integer up to $`X`$, since the test numbers are large enough to require a representation if present. This forces $`k\gg h/L`$, contradicting $`k\le L/(2000\log L)`$. For Hofstadter’s sequence substitute $`X=a_n\ge n`$ and use eventual monotonicity of $`\log X/\log\log X`$.
