# A construction for weighted Sidon sets

## Statement

For fixed nonzero integers $`c_1,\ldots,c_h`$, write $`F_{\boldsymbol c}(N)`$ for the largest size of a set $`A\subseteq [N]=\{1,\ldots,N\}`$ such that

```math
(x_1,\ldots,x_h)\longmapsto \sum_{i=1}^h c_i x_i
```

is injective on the full ordered product $`A^h`$. All inputs use **one and the same set**. Repetitions are allowed.

**Theorem.** Suppose $`h\ge 2`$ and the coefficients can be ordered so that

```math
g_i=\gcd(\lvert c_i\rvert,\ldots,\lvert c_h\rvert),
\qquad
g_1 \lt g_2 \lt \cdots \lt g_h.
\qquad (1)
```

Then, with constants depending only on the coefficients,

```math
N^{1/h}\exp\!\left(-O_{\boldsymbol c}\!\left((\log N)^{(h-2)/(h-1)}\right)\right)
\ \le\ F_{\boldsymbol c}(N)\ \le\ O_{\boldsymbol c}(N^{1/h}).
\qquad (2)
```

More generally, one step of the proof needs just $`g_1 < g_2`$ and a construction for the remaining coefficients. The prime used in one step can differ from the primes used in subsequent steps.

**Consequences.** In the notation following Definition 3.4 of [Deng, Tidor and Zhao](https://doi.org/10.1017/S0305004125000106), this gives

```math
\beta_6=3,\qquad \beta_{10}=5.
```

See the [application below](#binomial-equations) and the [explicit six-term example](six-terms.md). The conjecture for every even length remains open.

## Recovering one more input

Scaling all coefficients by a common nonzero factor or translating the entire set preserves injectivity. We work with nonnegative integers and with the coefficients divided by their gcd. Let $`S=\sum_i\lvert c_i\rvert`$ after this division.

By (1), some prime $p$ divides $`c_2,\ldots,c_h`$ and does not divide $`c_1`$. Take any set $`B\subseteq\{0,\ldots,M-1\}`$ of size $`s\ge 2`$ on which the shorter form $`\sum_{i=2}^h c_i x_i`$ is injective on $`B^{h-1}`$. Set $`u=\lceil\log_p s\rceil`$. Assign a different vector of $u$ digits in base $p$ to every letter $`b\in B`$, writing its digits as $`d_j(b)`$ for $`1\le j\le u`$. For instance, use the digits of its index starting at zero.

For any length $L$ and any word $`w=(b_0,\ldots,b_{L-1})\in B^L`$, define

```math
P(w)=\sum_{t=0}^{L-1} b_t(SM)^t,\qquad
V_j(w)=\sum_{t=0}^{L-1} d_j(b_t)p^t.
```

Encode the word by the integer

```math
E(w)=P(w)+(SM)^L\sum_{j=1}^u V_j(w)(S p^L)^{j-1}.
\qquad (3)
```

The $`s^L`$ encodings are distinct already by reading $P$. All lie in the half-open interval $`[0,H)`$ with

```math
H=(SM)^L(S p^L)^u.
\qquad (4)
```

We claim that the full form is injective on these encodings. Suppose two ordered lists of $h$ words give equal weighted sums. Write $`b_{i,t}`$ for the letters in the first list and use primes for the second.

For each position $t$, subtract the two weighted sums of letters at that position. The difference has absolute value at most $`S(M-1)`$, strictly below $SM$. Reducing the equality modulo $SM$ and dividing after cancellation therefore gives, successively,

```math
\sum_{i=1}^h c_i b_{i,t}=\sum_{i=1}^h c_i b'_{i,t}
\quad (0\le t \lt L).
\qquad (5)
```

Next the difference of the two weighted sums of any $`V_j`$ has absolute value at most $`S(p^L-1)`$. The same argument in radix $`S p^L`$ gives

```math
\sum_{i=1}^h c_i V_j(w_i)=\sum_{i=1}^h c_i V_j(w'_i)
\quad (1\le j\le u).
\qquad (6)
```

This argument with differences also covers negative coefficients. We have separated the whole integers $`V_j`$. Within each of them, carries between successive powers of $p$ are allowed.

Now process positions in increasing order. Suppose all letters at positions below $t$ agree. In (6) subtract their contributions, divide by $`p^t`$ and reduce modulo $p$. All coefficients except $`c_1`$ disappear. Thus

```math
c_1 d_j(b_{1,t})\equiv c_1 d_j(b'_{1,t})\pmod p
\quad (1\le j\le u).
```

The first coefficient is a unit modulo $p$. The digits are equal, so $`b_{1,t}=b'_{1,t}`$. Cancel this term in (5). The injectivity assumption on $B$ now determines all remaining letters at this position. This starts at $`t=0`$ with no previous letters and ends with equality of every word.

## Size calculation

For each integer $`n\ge 1`$ we construct a set of at least $`\exp(n^{h-1})`$ integers in $`[0,H)`$ with

```math
\log H\le h n^{h-1}+O_{\boldsymbol c}(n^{h-2}).
\qquad (7)
```

For $`h=2`$, normalize by the gcd and choose a prime $p$ dividing the second coefficient. Let $`q=p^{v_p(c_2)}`$. The first coefficient and $`c_2/q`$ are both coprime to $p$. Take all integers with $r$ places in base # A construction for weighted Sidon sets

## Statement

For fixed nonzero integers $`c_1,\ldots,c_h`$, write $`F_{\boldsymbol c}(N)`$ for the largest size of a set $`A\subseteq [N]=\{1,\ldots,N\}`$ such that

```math
(x_1,\ldots,x_h)\longmapsto \sum_{i=1}^h c_i x_i
```

is injective on the full ordered product $`A^h`$. All inputs use **one and the same set**. Repetitions are allowed.

**Theorem.** Suppose $`h\ge 2`$ and the coefficients can be ordered so that

```math
g_i=\gcd(\lvert c_i\rvert,\ldots,\lvert c_h\rvert),
\qquad
g_1 \lt g_2 \lt \cdots \lt g_h.
\qquad (1)
```

Then, with constants depending only on the coefficients,

```math
N^{1/h}\exp\!\left(-O_{\boldsymbol c}\!\left((\log N)^{(h-2)/(h-1)}\right)\right)
\ \le\ F_{\boldsymbol c}(N)\ \le\ O_{\boldsymbol c}(N^{1/h}).
\qquad (2)
```

More generally, one step of the proof needs just $`g_1 < g_2`$ and a construction for the remaining coefficients. The prime used in one step can differ from the primes used in subsequent steps.

**Consequences.** In the notation following Definition 3.4 of [Deng, Tidor and Zhao](https://doi.org/10.1017/S0305004125000106), this gives

```math
\beta_6=3,\qquad \beta_{10}=5.
```

See the [application below](#binomial-equations) and the [explicit six-term example](six-terms.md). The conjecture for every even length remains open.

## Recovering one more input

Scaling all coefficients by a common nonzero factor or translating the entire set preserves injectivity. We work with nonnegative integers and with the coefficients divided by their gcd. Let $`S=\sum_i\lvert c_i\rvert`$ after this division.

By (1), some prime $p$ divides $`c_2,\ldots,c_h`$ and does not divide $`c_1`$. Take any set $`B\subseteq\{0,\ldots,M-1\}`$ of size $`s\ge 2`$ on which the shorter form $`\sum_{i=2}^h c_i x_i`$ is injective on $`B^{h-1}`$. Set $`u=\lceil\log_p s\rceil`$. Assign a different vector of $u$ digits in base $p$ to every letter $`b\in B`$, writing its digits as $`d_j(b)`$ for $`1\le j\le u`$. For instance, use the digits of its index starting at zero.

For any length $L$ and any word $`w=(b_0,\ldots,b_{L-1})\in B^L`$, define

```math
P(w)=\sum_{t=0}^{L-1} b_t(SM)^t,\qquad
V_j(w)=\sum_{t=0}^{L-1} d_j(b_t)p^t.
```

Encode the word by the integer

```math
E(w)=P(w)+(SM)^L\sum_{j=1}^u V_j(w)(S p^L)^{j-1}.
\qquad (3)
```

The $`s^L`$ encodings are distinct already by reading $P$. All lie in the half-open interval $`[0,H)`$ with

```math
H=(SM)^L(S p^L)^u.
\qquad (4)
```

We claim that the full form is injective on these encodings. Suppose two ordered lists of $h$ words give equal weighted sums. Write $`b_{i,t}`$ for the letters in the first list and use primes for the second.

For each position $t$, subtract the two weighted sums of letters at that position. The difference has absolute value at most $`S(M-1)`$, strictly below $SM$. Reducing the equality modulo $SM$ and dividing after cancellation therefore gives, successively,

```math
\sum_{i=1}^h c_i b_{i,t}=\sum_{i=1}^h c_i b'_{i,t}
\quad (0\le t \lt L).
\qquad (5)
```

Next the difference of the two weighted sums of any $`V_j`$ has absolute value at most $`S(p^L-1)`$. The same argument in radix $`S p^L`$ gives

```math
\sum_{i=1}^h c_i V_j(w_i)=\sum_{i=1}^h c_i V_j(w'_i)
\quad (1\le j\le u).
\qquad (6)
```

This argument with differences also covers negative coefficients. We have separated the whole integers $`V_j`$. Within each of them, carries between successive powers of $p$ are allowed.

Now process positions in increasing order. Suppose all letters at positions below $t$ agree. In (6) subtract their contributions, divide by $`p^t`$ and reduce modulo $p$. All coefficients except $`c_1`$ disappear. Thus

```math
c_1 d_j(b_{1,t})\equiv c_1 d_j(b'_{1,t})\pmod p
\quad (1\le j\le u).
```

The first coefficient is a unit modulo $p$. The digits are equal, so $`b_{1,t}=b'_{1,t}`$. Cancel this term in (5). The injectivity assumption on $B$ now determines all remaining letters at this position. This starts at $`t=0`$ with no previous letters and ends with equality of every word.

## Size calculation

For each integer $`n\ge 1`$ we construct a set of at least $`\exp(n^{h-1})`$ integers in $`[0,H)`$ with

```math
\log H\le h n^{h-1}+O_{\boldsymbol c}(n^{h-2}).
\qquad (7)
```

For $`h=2`$, normalize by the gcd and choose a prime $p$ dividing the second coefficient. Let $`q=p^{v_p(c_2)}`$. The first coefficient and $`c_2/q`$ are both coprime to $p$. q^2`$ and digits in $`\{0,\ldots,q-1\}`$, allowing leading zeros. In an equality of two weighted sums, reduction modulo $q$ gives equality of the first inputs’ low digits. After subtracting these, reduction modulo $`q^2`$ and division by $q$ gives equality of the second inputs’ low digits. Subtract both contributions, divide by $`q^2`$ and repeat. With $`r=\lceil n/\log q\rceil`$, the size is $`q^r`$ and $`H=q^{2r}`$, proving (7).

For $`h\ge3`$, apply (7) to the shorter form, which still satisfies the strict gcd conditions after normalization. Take a subset of exactly $`s=\lceil\exp(n^{h-2})\rceil`$ letters. Then

```math
\log M\le (h-1)n^{h-2}+O_{\boldsymbol c}(n^{h-3}),\qquad
u\log p=n^{h-2}+O_{\boldsymbol c}(1).
```

Use (3) with $`L=n`$. The size is $`s^n\ge\exp(n^{h-1})`$. Formula (4) gives

```math
\log H=n\log M+nu\log p+(n+u)\log S
\le h n^{h-1}+O_{\boldsymbol c}(n^{h-2}).
```

To obtain (2) for every sufficiently large $N$, fix a positive constant $C$ covering the error in (7) and take the largest $n$ with $`h n^{h-1}+C n^{h-2}\le\log N`$. The failed inequality at $`n+1`$ gives $`\log N\le h n^{h-1}+O_{\boldsymbol c}(n^{h-2})`$. Translate the set by one. This proves the lower estimate. The upper estimate follows because the $`\lvert A\rvert^h`$ sums lie in an integer interval of length at most $`S(N-1)`$.

## Binomial equations

For even $`k=2h`$ the equation in [Definition 3.4 and the preceding paragraph](https://arxiv.org/pdf/2307.06914v2#page=7) is

```math
\sum_{j=0}^{k-1}(-1)^j\binom{k-1}{j}a_{j+1}=0.
```

A solution is trivial if, for each value occurring among the variables, the coefficients at that value sum to zero. The positions indexed by $j$ and $`k-1-j`$ have opposite signs and the same magnitude. Moving all negative terms to the right and ordering both sides by the pairs gives equality of two sums with the same positive coefficients.

| $k$ | Ordered coefficients | Successive suffix gcds | Prime choices after division |
| --- | --- | --- | --- |
| 6 | 1, 5, 10 | 1, 5, 10 | 5, 2 |
| 10 | 1, 9, 36, 84, 126 | 1, 3, 6, 42, 126 | 3, 2, 7, 3 |

Both rows satisfy (1). For either row the subset sums of the coefficients are distinct. Indeed, in any purported equality of different subset sums, cancel common indices and take the first remaining index $i$. If it is the last index the equality is impossible. Otherwise divide by $`g_i`$ and reduce modulo a prime dividing $`g_{i+1}/g_i`$. Only that first term survives.

Consequently, triviality means exactly that the two ordered tuples agree. To see this, for each value compare its sets of indices on the two sides. Equality of their coefficient sums forces equality of those index sets. Thus the maximum size in the definition is precisely $`F_{\boldsymbol c}(N)`$ for each displayed row. Applying (2) proves the claimed exponents.

For eight terms, the row $`(1,7,21,35)`$ leaves $`(1,3,5)`$ after removing the first entry and dividing by seven. No ordering of that triple satisfies (1). The proof also makes no assumption that subset sums are distinct for general binomial rows.
