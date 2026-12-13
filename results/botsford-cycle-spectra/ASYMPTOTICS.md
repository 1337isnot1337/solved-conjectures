# Exponential convergence for positive difference sets

The [interval theorem](DIFFERENCES.md) determines the order of [OEIS A067247](https://oeis.org/A067247). We can go further. There are positive constants $`c_0,c_1,\eta`$ such that

```math
            d(m)=2^{m/2}\big(c_{m\bmod 2}+O(2^{-\eta m})\big).
```

We give limiting expressions for the constants. No numerical extrapolation is needed.

Let $`g(n)`$ count positive difference sets of inputs with endpoints $`0,n`$, so

```math
                     d(m)=1+\sum_{1\le n\lt m}g(n).
```

Use the following two families of outputs of span $`n`$.

* $`\mathcal I_n`$ consists of outputs having a representation with every nonzero input position at least $`0.49n`$.
* $`\mathcal P_n`$ consists of outputs having a representation in one parity class except for exactly one point of the other parity. Here there is **no** restriction on how close the exceptional point is to an endpoint.

By [stability](DIFFERENCES.md#1-stability-with-an-exponential-error), these two families miss only $`O(2^{(1/2-\rho)n})`$ outputs. Reflection has no effect on the set of differences. In the following proof an exponentially small error in a normalized count means $`O(2^{-c n})`$ for some absolute $`c>0`$, which may decrease from line to line.

## 1. The interval contribution

Write $`H_L`$ for the number of anchored plain boundary pairs and let

```math
 h_i=\lim_{L\to\infty,\ L\equiv i\bmod 2} 2^{-3L/2}H_L .
```

These limits exist with exponential convergence by [the boundary estimate](BOUNDARY.md#4-removing-the-outer-positions).

For any integer $`M`$ with $`L=n+1-2M`$ and $`1\le L\le M`$, take all inputs with endpoints $`0,n`$ and remaining points in $`[M,n]`$. The number of distinct **projections** of their difference sets on $`[M,n]`$ is exactly

```math
                         2^{M-L}H_L .
```

Indeed the [plain boundary decomposition](DIFFERENCES.md#2-counting-the-interval-case-without-a-polynomial-loss) gives one anchored header, its boundary output, and an arbitrary subset of an interval of length $`M-L`$. Conversely these data always have a realizing input. The anchor is precisely the requirement that $`n`$ belongs to the input.

With $`M=\lceil 0.49n\rceil`$ this gives a lower bound for $`|\mathcal I_n|`$. With $`M=\lfloor 0.45n\rfloor`$ it gives an upper bound except for inputs missing some difference below $`M`$. In $`[ \lceil0.49n\rceil,n]`$ each such difference has at least $`0.06n-O(1)`$ pairs. The matching bound makes the total number of exceptional inputs at most

```math
                 O\big(n2^{0.51n}(3/4)^{0.03n}\big)
                       =O(2^{(1/2-c)n}).
```

Both choices of $`M`$ have $`L=\Omega(n)`$, $`L\equiv n+1\bmod2`$ and $`M+L/2=(n+1)/2`$. Thus

```math
           2^{-n/2}|\mathcal I_n|
               =\sqrt2\,h_{(n+1)\bmod 2}+O(2^{-cn}).
```

The intersection with $`\mathcal P_n`$ is negligible. Apart from the exceptional choices just counted, every positive difference below $`0.45n-O(1)`$ is present. Also apart from $`O(2^{(1/2-c)n})`$ outputs of $`\mathcal P_n`$, every even difference through $`0.99n`$ is present, by [the matching estimate for even differences](DIFFERENCES.md#3-counting-the-parity-case) with $`T=0.01n`$ and a sum over the exceptional point. Together these two restrictions leave at most $`0.28n+O(1)`$ bits free.

## 2. The parity contribution

For $`n=2r+1`$ the exceptional point has to be one endpoint. By reflection take it to be zero. The input at the remaining odd positions is read off exactly from the odd differences, and $`n`$ is selected. Hence $`|\mathcal P_{2r+1}|=2^r`$.

For $`n=2r`$ both endpoints are even and the exceptional point is odd. Reflect so it is $`q`$ for some odd $`1\le q\le r`$. Write the input as

```math
                  \{q\}\cup 2B,\qquad 0,r\in B\subseteq[0,r].
```

The largest odd difference is $`2r-q`$, so the different $`q`$ give disjoint outputs. Let $`p_{q,r}`$ be the number of distinct outputs at this $`q`$ divided by $`2^r`$. By the [fixed-point count for the parity case](DIFFERENCES.md#3-counting-the-parity-case) with $`T=q/2`$, uniformly up to $`q=r`$ we have

```math
                              p_{q,r}\ll 2^{-c q}.
```

For $`q\le t`$ and $`2t<r`$ project an output to all odd differences together with just those even differences $`2d`$ for which $`d>r-t`$. The number of distinct projections divided by $`2^r`$ depends only on $`q,t`$. Here is why.

* The odd differences are $`|2b-q|`$ for $`b\in B`$. Those above $`q`$ recover all bits $`b>q`$, and the smaller ones including $`q`$ depend only on the bits at $`b\le q`$.
* The selected even differences are specified by the deficits $`r-d<t`$. Such a deficit has the form $`b+(r-b')`$ for $`b,b'\in B`$ and is determined by the two end intervals $`[0,t]`$ and $`[r-t,r]`$ in coordinates measured from their respective ends.
* The high end bits are individually recovered by the odd differences. Once these bits are recorded in end coordinates, the count of possibilities for the small odd differences and the even deficits depends only on $`q,t`$. Each choice has $`2^{r-2t-1}`$ choices of the middle bits. All these choices are distinguishable and do not change the end data.

The projections count the full outputs up to $`O(2^{r-c t})`$ exceptions. In fact the omitted even positions are all present unless some even difference through $`2r-2t`$ is missing, and the matching estimate with $`T=2t`$ bounds such inputs. Therefore for $`r'\ge r`$ and $`q\le\lfloor r/4\rfloor`$, taking $`t=\lfloor r/4\rfloor`$ for **both** spans gives

```math
                      |p_{q,r}-p_{q,r'}|\ll 2^{-c r}.
```

It follows that $`p_q=\lim_{r\to\infty}p_{q,r}`$ exists. Summing the last estimate for $`q\le r/4`$, and using the geometric bound for the rest, gives

```math
                2^{-r}|\mathcal P_{2r}|=
                    \sum_{q\ge1,\ q\ \mathrm{odd}}p_q+O(2^{-c r}).
```

## 3. Summation over spans

Put

```math
 b_0=\sqrt2\, h_1+\sum_{q\ge1,\ q\ \mathrm{odd}}p_q,
 \qquad b_1=\sqrt2\, h_0+1/\sqrt2 .
```

We have shown that $`2^{-n/2}g(n)=b_{n\bmod 2}+O(2^{-cn})`$. Sum over spans $`n=m-j`$. Odd positive $`j`$ have total geometric weight $`\sum 2^{-j/2}=\sqrt2`$, and even positive $`j`$ have total weight one. Thus

```math
                    c_i=b_i+\sqrt2\, b_{1-i}.
```

The exponentially small error remains exponential after convolution with these geometric weights, as is seen by splitting at $`j=m/2`$. This proves the claim.
