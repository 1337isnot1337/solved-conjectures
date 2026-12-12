# Binary small bias using delayed quadratic products

**Partial result on [Hatami–Hoza Open Problem 2.1](https://williamhoza.com/research/papers/HH/fnt-tcs.pdf#page=36).** For all $n,R\ge1$ there is a uniform deterministic generator of $n$ bits with bias at most $2^{-R}$ against every nonzero parity. It takes
```math
 \log_2 n+2R+O(\sqrt R)
```
uniform seed bits. Sampling takes time polynomial in $n$ for $R\le n$. For $R>n$ output $n$ independent bits. This gives explicit binary linear codes of dimension $n$ and length $`O(n\,4^R\,2^{O(\sqrt R)})`$ in which each nonzero word has relative weight between $(1-2^{-R})/2$ and $(1+2^{-R})/2$.

The question asks for **constant** additive overhead. The $\sqrt R$ term above remains. Taking $R=\lceil\log_2(1/\epsilon)\rceil$ gives the corresponding result for general bias $\epsilon$ with dyadic rounding. We count seed strings, allowing output repetitions.

## How to sample

The [initial construction](operators.md) gives a square set $X$ with $|X|=O(n)$ a power of four. For every nonzero parity the same list of labeled permutations on $X$ gives a family of signed permutation matrices of mean norm at most $1/2$. A label is an $n$-bit column. The sign is the value of the parity in sign notation. The construction of a sample never needs to know which parity will be tested.

1. Set $T=2R$. Build the [separated word](schedule.md) of length $T$ on group indices $c_t$, with $s=O(\sqrt T)$ bit positions partitioned into consecutive groups $I_h$. Use $k_h=(Mh)^4$ bits in group $h$. Here $M$ is a sufficiently large absolute integer.
2. Select uniformly a starting point in $X$, $s$ initial bits $z_i$, and $T$ new bits $x_t$, all independently. For nonpositive subscripts set $x_t=0$.
3. At time $t$ add $x_t x_{t-i}$ to $z_i$ modulo two for every $i$. Use the current bits in group $I_{c_t}$ as the input to the [internal walk](operators.md#a-short-internal-walk). Follow the resulting product of labeled permutations from the current point of $X$, accumulating all encountered columns by addition modulo two.
4. Return the accumulated $n$ bits.

For a given parity the expected sign is the matrix coefficient between constant unit vectors of the averaged product on $X$. Indeed a sample starting at a point has just one terminal point and acquires the product of all its signs. The [path estimate](walk.md) and [sum over paths](summation.md) bound this operator norm by $2^{-T/2}$. The sum of the three seed lengths proves the stated bound. The product has polynomial length and each selected transition is computable in polynomial time. The implied constants are large. For example one can take $M=2^{32}$ in these estimates.

To obtain the code, use the generator outputs on all seeds as the columns of a binary matrix. The bias bound gives the claimed weight bounds by writing the sign average as one minus twice the relative weight. In particular no nonzero message maps to zero. The construction also works to amplify the operator bias of a fixed dyadically indexed family of contractions by the same method, as explained in the [internal walk](operators.md).

## Why the update uses products of bits

In the usual register walk a spectral bound costing a fixed multiple of the inverse square root of the degree can compound at every step. See [Cohen and Cohen, §1.3.1 and equation (8)](https://doi.org/10.4230/LIPIcs.CCC.2026.21), [Hsieh, Mohanty and Zhang, §3.2](https://arxiv.org/abs/2601.12606) and [our earlier application to abelian groups](https://github.com/1337isnot1337/solved-conjectures/blob/ef9344d62a60928d5cc29f72eac9df64bedff650/research/jalan-moshkovitz-abelian-bias/amplification.md). The earlier application incurred $O(\sqrt{R\log R})$ extra bits in the logarithm of the list size.

Here the same bit $x_t$ enters all the delayed products. On a nonzero Fourier frequency, select the largest delay present. Whenever its old bit is used for the last time, the update is a **scaled two-point Fourier transform** with norm exactly $1/\sqrt2$. Its input may be vector-valued. Changes of the largest delay can cost steps. The word ensures enough intervening operations are averaged to pay for these losses, including the sum over possible changes. Its length is quadratic in the number of initial register bits. This is the source of the remaining overhead.

This is a written research argument under author review, without independent review or Lean verification. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1660) records the scope and source search.

If you use this result, please credit the authors and cite [Cinna Davis](https://itsdavis.com/) and the [specific proof or source you used](https://github.com/1337isnot1337/solved-conjectures/issues/1660).
