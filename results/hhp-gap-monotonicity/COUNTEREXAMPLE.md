# A restricted additive basis can fail at the next order

Cinna Davis with OpenAI Codex · 11 December 2026 · [Issue 1359](https://github.com/1337isnot1337/solved-conjectures/issues/1359)

Let $`S_h(A)`$ consist of sums of exactly $`h`$ pairwise distinct elements of an infinite set $`A`$ of positive integers. For $`S=\{s_1\lt s_2\lt\cdots\}`$ put $`\Delta(S)=\limsup_{n\to\infty}(s_{n+1}-s_n)`$. Hegyvári, Hennecart and Plagne asked in [Conjecture 6, p. 3 of their manuscript](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf#page=3) whether $`\Delta(S_h(A))`$ is non-increasing in $`h`$.

**Theorem.** For every integer $`h\ge 2\cdot10^{10}+3`$ there exists such a set $`A`$ for which $`S_h(A)`$ is cofinite and $`S_{h+1}(A)`$ misses infinitely many positive integers. In particular,

```math
1=\Delta(S_h(A))\lt\Delta(S_{h+1}(A)).
```

The set can depend on the order. The large bound on the order is for convenience.

Four suitably chosen types of summands together represent every integer. At particular targets, using an extra summand of a specified type would force two summands to coincide. We use congruences to force just these configurations at the higher order.

## 1. Four words suffice, but a fifth can force equality

For each index $`i`$ in the table let $`X_i`$ be the set of nonnegative integers whose base-23 digits all belong to $`D_i`$. Each set contains zero and is infinite. Write $`J_i`$ for the three partner indices and $`P_i=\{i\}\cup J_i`$. Each $`P_i`$ has four different indices. Equal digit sets at different indices will receive different labels.

| Index | Allowed digits | Partner indices |
| --- | --- | --- |
| 0 | 0, 2, 7 | 1, 8, 9 |
| 1 | 0, 5, 7 | 0, 8, 9 |
| 2 | 0, 1, 4 | 3, 6, 7 |
| 3 | 0, 4, 6 | 4, 0, 6 |
| 4 | 0, 7 | 5, 8, 9 |
| 5 | 0, 2, 5, 7 | 4, 8, 9 |
| 6 | 0, 1, 8 | 2, 1, 9 |
| 7 | 0, 1, 8 | 2, 1, 8 |
| 8, 9 | 0, 1, 11 | 3, 6, 7 |

Put $`T_i=\sum_{j\in J_i}D_j`$ using ordinary sumsets. Here are the sums for checking the table. Ranges are inclusive.

| Index | Elements of the partner sumset | Twice the maximum digit plus the maximum partner sum |
| --- | --- | --- |
| 0 | 0–2, 5–9, 11–12, 16–19, 22, 27, 29 | 43 |
| 1 | 0–2, 5–7, 11–14, 18–19, 22, 24, 29 | 43 |
| 2 | 0–2, 4–9, 12–16, 20, 22 | 30 |
| 3 | 0–3, 7–10, 14–15, 17, 22 | 34 |
| 4 | 0–9, 11–14, 16–19, 22, 24, 27, 29 | 43 |
| 5 | 0–2, 7–8, 11–12, 18–19, 22, 29 | 43 |
| 6, 7 | 0–2, 4–12, 15–20, 22 | 38 |
| 8, 9 | 0–2, 4–9, 12–16, 20, 22 | 44 |

In each row the translates $`a+T_i`$ for $`a\in D_i`$ together cover $`0,\ldots,22`$. Also, for $`a,b\in D_i`$,

```math
22-a-b\in T_i\quad\Longleftrightarrow\quad a=b .
```

These small calculations are also reproduced by [the checker](verify.py). It follows that

1. Every nonnegative integer is a sum of one word from each $`X_j`$ with $`j\in P_i`$. Choose the digits independently without carrying.
2. If one word from each of these four sets and a further word from $`X_i`$ sum to $`23^s-1`$ for $`s\ge1`$, the two words of type $`i`$ are equal. Indeed, the units column totals at most 44 and is congruent to 22 modulo 23. It must total 22, giving equal digits and no carry. Repeat this through all $`s`$ columns. Higher digits vanish by nonnegativity.

## 2. Selecting the five types

Fix $`M=10^{10}`$. Set $`u_i=10^i`$ for $`0\le i\le9`$. Write $`U=\{u_0,\ldots,u_9\}`$ and $`p_i=\sum_{j\in P_i}u_j`$. Any sum of at most nine labels is below $`M`$ and has the multiplicities as its decimal digits. Even modulo $`M`$ it determines the multiset.

Let $`5U`$ denote sums of five labels **allowing repetitions**. Choose a set $`V_0`$ as follows.

- Include the representative in $`[1,M]`$ of every residue modulo $`M`$ outside $`5U`$.
- From $`5U`$ include just the actual integers $`p_i+u_i`$ for $`0\le i\le9`$.

We need two facts about the available residues.

**One omitted value.** For every residue $`b`$ modulo $`M`$ there are an index $`i`$ and a $`v\in V_0`$ with $`p_i-v\equiv b`$. For $`b\equiv-u_i`$ this is built into the second rule. Otherwise consider $`p_2-b`$ and $`p_4-b`$. If both belonged to $`5U`$ modulo $`M`$, write their five-label representatives as $`f,g`$ respectively. Then

```math
p_2+g\equiv p_4+f\pmod M .
```

Both sides have nine labels, so the multisets agree. Since $`P_2`$ and $`P_4`$ are disjoint, all four labels of $`P_2`$ must occur in $`f`$. The fifth gives $`f=p_2+u_i`$ for some $`i`$, contradicting the assumption on $`b`$. Thus the first rule works for at least one of the two patterns.

**Two omitted values.** Every residue $`b`$ is a sum modulo $`M`$ of two different members of $`V_0`$. In choosing $`x`$ modulo $`M`$, at most $`2\cdot10^5`$ choices have $`x`$ or $`b-x`$ in $`5U`$, and at most two satisfy $`2x\equiv b`$. Choose any other $`x`$ and use the first rule for both $`x`$ and $`b-x`$.

## 3. The set and the missing sequence

Put $`q=h-3\ge 2M`$. Extend $`V_0`$ to a set $`V`$ of exactly $`q`$ elements by adding successive multiples $`2M,3M,\ldots`$. This adds no residue in $`5U`$ and supplies at least $`M`$ extra values since $`|V_0|\le M`$. Let $`C=\sum_{v\in V}v`$. Take

```math
A=\{qv:v\in V\}
 \ \cup\quad
 \{1+q(u_i+Mx):0\le i\le9,\ x\in X_i\}.
```

Call the first set of $`q`$ elements markers and the others words of type $`i`$. Markers and words differ modulo $`q`$. The residue of $`u_i+Mx`$ modulo $`M`$ distinguishes the types, and within a type different words give different elements.

For $`s\ge1`$ consider

```math
N_s=5+q\big(C+M(23^s-1)\big).
```

A representation by $`h+1=q+4`$ distinct elements would have a number of words congruent to 5 modulo $`q`$, between 4 and $`q+4`$. Hence it would have exactly five words, with indices $`i_1,\ldots,i_5`$ and values $`x_1,\ldots,x_5`$, omitting just one marker $`qv`$. Subtraction gives

```math
\sum_{\ell=1}^5 u_{i_\ell}+M\sum_{\ell=1}^5 x_\ell
   =v+M(23^s-1).
```

Modulo $`M`$ this forces $`v=p_i+u_i`$ for some $`i`$. Decimal uniqueness forces the five indices to be precisely $`P_i`$ with $`i`$ repeated. The label sum equals $`v`$ as an integer, so the five word values sum to $`23^s-1`$. By Section 1 the two words of type $`i`$ coincide, which contradicts distinctness.

## 4. Every sufficiently large integer is covered at order h

Given $`n`$, take the unique $`k\in[4,q+3]`$ congruent to $`n`$ modulo $`q`$. We will use $`k`$ words and omit $`k-3`$ of the markers, giving exactly $`h`$ summands. Define

```math
b=\frac{n-k}{q}-C .
```

It suffices to choose a pattern $`P_i`$, another $`k-4`$ fixed words of types **outside** $`P_i`$, and $`k-3`$ distinct values $`W\subseteq V`$ to omit, so that

```math
p_i+\sum_{\rm fixed}u_j-\sum_{v\in W}v\equiv b\pmod M .
```

Indeed, the required sum of the four free word values is then

```math
\frac{b+\sum_{v\in W}v-p_i-\sum_{\rm fixed}u_j}{M}
-\sum_{\rm fixed}x .
```

We will make these choices using only $`k`$ and $`b\bmod M`$. There are finitely many such choices for fixed $`h`$, so this integer is nonnegative for all sufficiently large $`n`$. Section 1 supplies the four free words. Their types guarantee distinctness both among themselves and from the fixed words.

- If $`k=4`$, use the one-omission assertion of Section 2.
- If $`5\le k\le M+4`$, use $`P_2`$ and the first $`k-4`$ words of type 0. Omit $`k-5`$ extra multiples of $`M`$ from $`V\setminus V_0`$. By the two-omission assertion choose two distinct values from $`V_0`$ to obtain the desired congruence.
- If $`k\ge M+5`$, omit any fixed $`k-3`$ values. Use $`P_2`$ and take $`t`$ words of type 1 and $`k-4-t`$ of type 0, always using the first words of each type. Both types are outside $`P_2`$. Their label sum is $`k-4+9t`$. As $`t`$ ranges from 0 through $`M-1`$ this takes every residue since $`\gcd(9,M)=1`$.

This proves cofiniteness. The strictly increasing sequence $`N_s`$ of omissions at the next order gives gaps of at least two arbitrarily far out, proving the theorem.

The counterexample concerns the [adjacent-order conjecture](https://doi.org/10.1017/S0963548306008224). It is consistent with the authors' two-to-three result and their theorems on non-increasing subsequences. It leaves open the least order at which an increase can occur.
