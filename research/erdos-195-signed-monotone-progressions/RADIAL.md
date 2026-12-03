# A signed permutation with linear position bounds

For any nonzero common difference $`h`$, write $`v=v_2(h)`$. There exists a single permutation of $`\mathbb Z`$ in which the position of every nonzero $`x`$ is comparable to $`|x|`$ with absolute constants, and which has the following two properties.

- Every monotone four-term progression of odd difference is absent.
- For even $`h`$, a monotone four-term progression can occur only if at least one of its terms has magnitude at most $`(17/2)|h|2^v v(v+1)`$.

In particular, each fixed difference has only finitely many exceptional translates. The order addresses [Erdős problem 195](https://www.erdosproblems.com/195). The construction itself contains the increasing progression $`(-1,1,3,5)`$. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/810)

## Ordering the signed integers

Let $`b_j(x)`$ be the binary digit of $`x`$ in position $`j`$, given by $`\lfloor x/2^j\rfloor\bmod 2`$ for either sign of $`x`$. Let $`H(x)=b_0(x)`$ for $`x\ge0`$ and $`H(x)=1-b_0(x)`$ for $`x\lt0`$. Define $`L_j=2^{-j}/(j+1)`$ for $`j\ge0`$ and put

```math
w(x)=1+15H(x)+\sum_{j\ge1}(L_{j-1}-L_j)b_j(x),
\qquad F(x)=|x|w(x).
```

Enumerate in increasing order of $`F(x)`$, breaking ties by increasing integer value. The sum of the coefficients of the higher digits is one, so the two weight ranges are $`[1,2]`$ and $`[16,17]`$. In particular $`|x|\le F(x)\le17|x|`$. Only finitely many entries precede each $`x`$. Every integer of magnitude strictly below $`|x|/17`$ precedes it, and every predecessor has magnitude at most $`17|x|`$. These assertions give the position bounds and show the enumeration has order type $`\omega`$.

## Odd differences

It suffices to inspect four terms in increasing numerical order, checking both directions of index order. Let $`h>0`$ be odd. Discard a term nearest zero, choosing either in a tie. The three remaining terms in numerical order have alternating $`H`$ values. If a discarded endpoint is nearest, the three survivors are on one side of zero and their parities alternate. If the second term is discarded, the first survivor is negative and the last two are positive. The first and third original terms have equal parity but opposite signs, and the third and fourth have opposite parity and the same sign. Discarding the third term gives the reversed sign pattern and the same conclusion.

The smallest surviving magnitude is at least $`h/2`$, since two distinct terms cannot both have magnitude strictly below $`h/2`$. The largest and smallest magnitudes differ by at most $`3h`$, so their ratio is at most seven. Among these three survivors every high-weight term has strictly larger score than every low-weight term, since $`16>7\cdot2`$. Their alternating labels give either a strict peak or a strict valley. The four original terms cannot have monotone positions.

## Even differences

Suppose $`h>0`$, $`v=v_2(h)\ge1`$, and all four magnitudes exceed $`(17/2)h2^v v(v+1)`$. The four terms have the same sign, since any progression of step $`h`$ crossing zero has a term of magnitude at most $`h/2`$. They also have the same parity. At position $`v`$ the bits alternate, while all lower bits agree. Therefore the sign of each adjacent weight difference is determined by bit $`v`$. Even the worst cancellation from higher bits leaves a gap of at least

```math
(L_{v-1}-L_v)-L_v = \frac{2^{1-v}}{v(v+1)}.
```

Write $`X`$ for the smallest of the four magnitudes. For an adjacent pair with larger weight $`w_2`$ and smaller weight $`w_1`$, its two magnitudes differ by at most $`h`$. The score of the larger-weight term exceeds that of the smaller-weight term by at least $`X(w_2-w_1)-17h>0`$. The scores therefore alternate at adjacent steps, as required.

For the exceptional progression above the four scores in order are $`2,16,201/4,485/6`$.

Alex Lopez previously gave an explicit signed parity-weight permutation with linear position bounds and no odd-step monotone four-term progression. The proof here perturbs that type of weight with higher binary digits to bound the magnitude of the nearest term for an exceptional even step. A separate construction of Lopez gives a single permutation with only finitely many exceptions for each entire valuation and no exceptions at valuations zero and one. [Lopez’s signed parity-weight construction](https://github.com/Alex-lop/erdos-195-odd-difference/tree/a0599ecf4141d0c1c47b0fd96783ab053324aa1c) · [Lopez’s valuation-band theorems](https://github.com/Alex-lop/erdos-195-valuation-bands/tree/a2da7af3c13e20929c34527bb042f321b89a15f9) · [Factor three for the parity-only order](FOLDING.md)

The earlier [signed reflection construction](REFLECTION.md) also avoids odd steps. LeSaulnier and Vijay and, more generally, Adenwalla obtained restricted-difference constructions on the positive integers. [LeSaulnier–Vijay](https://arxiv.org/abs/1004.1740) · [Adenwalla](https://arxiv.org/abs/2302.09662)
