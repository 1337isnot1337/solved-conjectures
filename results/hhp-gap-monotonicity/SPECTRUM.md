# Exact orders of a restricted basis with one exception

This strengthening of the [elementary disproof](COUNTEREXAMPLE.md) uses a [small finite certificate](verify.py) in place of decimal labels. The elementary proof stands on its own.

**Theorem.** For each integer $`h\ge27`$ there is an infinite set $`A`$ of positive integers whose sums of exactly $`r`$ pairwise distinct elements are cofinite precisely at the orders

```math
\{h\}\cup\{h+2,h+3,h+4,\ldots\}.
```

At the exceptional order $`h+1`$ the limsup of the gaps equals two.

## The certificate

Use the digit sets $`D_i`$, word values $`X_i`$ and four-element patterns $`P_i`$ from Section 1 of the [elementary proof](COUNTEREXAMPLE.md). In particular the partner triple for index 6 is $`2,1,9`$ and that for index 7 is $`2,1,8`$. Put $`M=900`$. In order from index 0 through index 9 use labels

```math
(u_i)=(606,285,417,332,0,681,758,849,14,347).
```

Let $`V_0`$ be the following ordered list of 24 values. Write $`V_{16}`$ for the first 16 of them.

```text
1858, 1537, 2773, 2028, 1042, 1723, 2565, 2414, 1967, 2633,
4, 10, 136, 188, 214, 305, 308, 369, 491, 538, 563, 582, 714, 858
```

Two finite facts suffice. All residues below are taken modulo 900.

1. Among all multisets of five indices, the only label sums congruent to any entry of $`V_0`$ are the ten patterns $`P_i`$ with one extra occurrence of $`i`$. For each $`i`$ the sum equals entry $`i`$ of the list, starting at zero, **as an integer**. In particular no sum is congruent to 4.
2. Call a four-element set $`P`$ of indices admissible if $`\sum_{j\in P}D_j`$ contains $`0,\ldots,22`$. Let $`R_t`$ be the residues of label sums for one admissible $`P`$ and $`t`$ extra indices outside $`P`$, allowing repetitions among those extras. When $`t\ge1`$ also require $`0\notin P`$. Let $`B`$ be the residues of sums of two distinct entries of $`V_{16}`$. The last column of the table gives the size of the difference set $`R_t-W`$ in each row.

| Extra indices | Number of residues in the label sums | Set W to subtract | Number in W | Number of differences |
| --- | --- | --- | --- | --- |
| 0 | 116 | $`V_0`$ | 24 | 900 |
| 1 | 154 | $`B`$ | 116 | 900 |
| 2 | 449 | $`V_0`$ | 24 | 900 |
| 5 | 900 | $`\{0\}`$ | 1 | 900 |

To reproduce the calculation, iterate through the 2,002 nondecreasing five-tuples from 0 through 9 and compare their sums with each of the 24 entries, testing divisibility of the difference by 900. For the second fact, test each of the 210 increasing four-tuples by forming its digit sumset. There are 119 admissible patterns. For each permitted pattern enumerate all nondecreasing lists of $`t`$ of the six remaining indices. Record the sum of all $`4+t`$ labels, reduce modulo 900 and subtract each indicated residue. This is the procedure in `check_spectrum` in [the verifier](verify.py). The verification is exhaustive and involves no bound on the integers represented by the eventual basis.

## Construction and omissions

Set $`q=h-3\ge24`$. Form $`V`$ from $`V_0`$ by adjoining $`4+900j`$ for $`1\le j\le q-24`$. Thus $`V`$ has exactly $`q`$ distinct positive values, and each added value has a residue forbidden to five labels. Put $`C=\sum_{v\in V}v`$ and

```math
A=\{qv:v\in V\}\cup
  \{1+q(u_i+900x):0\le i\le9,\ x\in X_i\}.
```

The markers $`qv`$ are all different and divisible by $`q`$. The other elements, called words, are 1 modulo $`q`$ and determine their type and value uniquely.

At order $`h+1=q+4`$, each

```math
5+q\big(C+900(23^s-1)\big),\qquad s\ge1,
```

would require exactly five words and all markers but one. If the omitted marker is $`qv`$, then the five labels sum to $`v`$ modulo 900. The first finite fact gives the precise repeated pattern and equality of the label sum to $`v`$ over the integers. Hence the five word values sum to $`23^s-1`$. The base-23 argument in Section 1 of the elementary proof forces equality of the two words of the repeated type. This rules out the representation.

No smaller order than $`h`$ is cofinite either. At order below $`q`$ a multiple of $`q`$ can only use markers. At order $`q`$ a number congruent to 1 modulo $`q`$ needs exactly one word and omits one marker. For such a number $`n`$, the residue of $`(n-1)/q-C`$ must be among at most $`10\cdot24`$ possibilities, since the omitted value has only 24 possible residues modulo 900. Thus infinitely many targets are missed at each of these orders.

For the two remaining orders write $`r=q+k-1`$ with $`k=2`$ or $`3`$. Choose arbitrarily large positive integers $`N\equiv3\pmod{23}`$ and consider

```math
n=k+q\big(C-(5-k)u_2+900N\big).
```

The number of words would be $`k`$ modulo $`q`$. Since $`r\lt q+k`$, exactly $`k`$ words and all but one marker must occur. If the missing marker is $`qv`$, the word labels together with $`5-k`$ additional copies of $`u_2`$ sum to $`v`$ modulo 900. By the first finite fact these five labels form a pattern with exactly one repeated index, occurring twice. This rules out $`k=2`$, which would require three copies.

For $`k=3`$ the repeated index must be 2. The actual word types are therefore 3, 6 and 7. The five labels sum to $`v`$ as an integer, since none of the added marker values can match. Thus the three word values must sum to $`N`$. Their units digits have sum at most $`6+8+8=22`$ and cannot sum to 3, since each of the last two digits must then be 0 or 1 and the first must be 0. This excludes every such $`N`$.

## Coverage at every remaining order

Fix $`r=h+a`$ with $`a\ge0`$. For a target $`n`$ choose the unique $`k`$ in $`[4+a,q+3+a]`$ congruent to $`n`$ modulo $`q`$. Use $`k=4+t`$ words and omit $`j=t+1-a`$ markers. Then $`1\le j\le q`$ and the number of summands is $`r`$.

As in Section 4 of the elementary proof, we need the label sum of an admissible pattern and $`t`$ extras, minus the sum of the $`j`$ omitted values, to equal

```math
\frac{n-k}{q}-C\pmod {900}.
```

The extra words are fixed to distinct values within each type, for instance the first available values in increasing order. Repeated extra indices are harmless, since the type sets are infinite and avoid the four free types. For fixed $`r`$ there are only finitely many choices to make, one per $`k`$ and residue. The four free word values must consequently sum to a nonnegative integer once $`n`$ is sufficiently large. Admissibility supplies those words digit by digit.

The difference table gives every required residue except possibly when $`t=j=1`$.

- If $`t=0`$ then $`j=1`$. Use the first row.
- If $`t\ge5`$, fix any $`j`$ omissions. Use $`t-5`$ additional words of type 0 and the last row.
- Suppose $`1\le t\le4`$ and $`j\ge2`$. Fix $`j-2\le3`$ omissions outside $`V_{16}`$. Use $`t-1`$ additional words of type 0 and the second row.
- Suppose $`2\le t\le4`$ and $`j=1`$. Use $`t-2`$ additional words of type 0 and the third row.

In the last three cases the free pattern excludes type 0, so one can allocate all the extra words of that type together. The fixed choices translate the full residue set and leave it full.

The exception $`t=j=1`$ requires $`a=1`$ and $`k=5`$. Thus at order $`h+1`$ all sufficiently large omissions belong to a single residue class modulo $`q`$. Since $`q\ge24`$, they cannot be consecutive, and the infinite family of omissions above proves that the limsup gap is exactly two. Every other order at least $`h`$ is cofinite as claimed.
