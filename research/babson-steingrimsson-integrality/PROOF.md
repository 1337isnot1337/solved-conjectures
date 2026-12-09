# Counterexamples to higher-degree vincular integrality

**The same-length integrality extension in Babson–Steingrímsson’s Question 7 is false.** For each integer $j\ge4$, there is an integer-valued statistic on all permutations with mean of degree $j$, a nonnegative half-integer open $(7j-2)$-expression, and no nonnegative integer open $(7j-2)$-expression. This concerns the proposed extension of Theorem 5, which preserves the maximum pattern length. [Original statement](https://arxiv.org/html/2612.05763#Thmquestion7).

An open vincular pattern specifies the relative order of a list of selected letters and some required adjacencies between them. It imposes no endpoint requirements. An open $d$-expression is a finite linear combination of the counts of patterns of length at most $d$.

[Lean formalization and replay](FORMALIZATION.md) · [Exact Python verifier](verify.py) · [Source and proof audit](AUDIT.md)

## 1. An integer table without a nonnegative integer decomposition

There are three gaps in the basic construction. At each gap there are two bits $a_i,b_i$. The four local literals, numbered $0,1,2,3$, assert respectively $a_i=0,a_i=1,b_i=0,b_i=1$. A cylinder is a conjunction of one local literal per gap. Number a cylinder by its three base-four digits in left-to-right gap order. Number an assignment by the six-bit binary word $a_1 b_1 a_2 b_2 a_3 b_3$, reading the leftmost bit first.

Let $h$ be half the sum of the following sixteen cylinder indicators.

```text
3 5 11 14 18 20 26 31 32 38 40 45 49 55 57 60
```

Checking the 64 assignments gives integer values $0,1,2$. The zero assignments are $2,13,16,24,35,43,49,62$. Any coefficient of a cylinder meeting one of these assignments must be zero in a nonnegative decomposition. Write $x_c$ for the coefficient of cylinder $c$. The following rows have target value one and give the indicated equations after those zero coefficients are removed.

| Assignment | Left side of equation |
| --- | --- |
| 6 | $x_{13}+x_{14}+x_{45}+x_{46}$ |
| 7 | $x_3+x_{13}+x_{45}$ |
| 20 | $x_{14}+x_{60}$ |
| 21 | $x_3+x_{60}+x_{63}$ |
| 22 | $x_{13}+x_{14}+x_{49}$ |
| 26 | $x_5+x_{57}$ |
| 29 | $x_{55}+x_{60}+x_{63}$ |
| 30 | $x_5+x_{13}+x_{14}$ |
| 52 | $x_{18}+x_{28}+x_{60}$ |
| 54 | $x_{18}+x_{49}$ |
| 59 | $x_{55}+x_{57}$ |

Combine rows $6-7-20+21$ to obtain $x_{46}+x_{63}=0$, and rows $-20+22+52-54$ to obtain $x_{13}+x_{28}=0$. Nonnegativity forces all four coefficients to be zero. Rows $-20-26-29+30+59$ then give $2x_{60}=1$. This rules out a nonnegative integer decomposition. `Certificate.lean` verifies the entire table parity and the arithmetic obstruction without relying on a solver. `verify.py` independently checks the same certificate with exact integers.

For any $b>3$, extend $h$ to $b$ gaps by multiplying it by the indicator that $a_i=0$ for every $i>3$. The extended table has the same half-integer representation, with appended literals. An integer decomposition would give one for $h$ by restricting the new bits to zero. Write $h_b$ for this table, also allowing $b=3$.

## 2. Transfer to open vincular patterns

Fix $b\ge3$. Build a marker pattern of $b+1$ contiguous blocks separated by optional gaps. Every block has five low letters. In each of the first $b$ blocks insert one high threshold letter between the fourth and fifth low letters. The low letters, in positional order across all blocks, are strictly decreasing. The thresholds increase from block to block and all exceed every low letter. Thus the marker pattern uses $6b+5$ letters. Put $d=7b+5$.

In any permutation $\pi$, count only marker occurrences for which each gap contains at least one omitted letter. For each such occurrence let $a_i$ and $b_i$ be the bits recording whether the first and last omitted letter, respectively, in gap $i$ exceed the threshold of the marker block to its left. The two bits can agree, and when the gap contains a single letter they necessarily agree. Define $F(\pi)$ as the sum of $h_b$ on these assignments over the eligible occurrences. This is integer-valued even when there are many marker occurrences.

A cylinder chooses one literal per gap. Extend the marker pattern by choosing the omitted letter adjacent to the specified side of each gap. Retain the split between the marker blocks on the other side of this new letter, and sum over all relative orders of the extended letters that satisfy the literals. Each eligible occurrence satisfying the cylinder extends uniquely in this way. Conversely every occurrence of one of the resulting open patterns recovers its unique eligible marker occurrence by deleting the selected filler letters. Hence this expansion uses only open $d$-letter patterns with $b+1$ specified contiguous blocks. The table in Section 1 gives a nonnegative half-integer open $d$-expression for $F$.

This use of the first or last gap letter extends the one-dash construction in the source paper. The cylinder obstruction couples the choices across several gaps. [Babson–Steingrímsson, Section 2](https://arxiv.org/html/2612.05763#S2).

The mean on $S_n$, for $n\ge d$, of any $d$-letter open pattern with $k$ contiguous blocks is $\binom{n-d+k}{k}/d!$. The placement count distributes the $n-d$ unused positions among the $k-1$ internal gaps and two ends. Every relative order has probability $1/d!$. This proves that the mean of our nonzero $F$ has degree $b+1$.

Suppose $F$ has a nonnegative integer open $d$-expression. It vanishes on all shorter permutations, so every term has length exactly $d$ by evaluation on the underlying order of any shorter term.

## 3. Test permutations recover the table

For each assignment of the $2b$ bits, make a permutation by starting with the marker blocks and inserting two letters in every gap. Put all low letters below all thresholds and fillers. Use a separate value band for each threshold together with its two fillers, and let the bands increase across gaps. Within a band, put a filler above or below the threshold according to its assigned bit. If both fillers are on the same side of the threshold, make their values increase from left to right. Standardize the resulting word of distinct values.

The marker is unique in these test permutations, even within their subwords. Let $D=5(b+1)$. A decreasing subsequence that uses a high letter or filler uses such letters from only one band, at most three letters. Its first high letter or filler is after at least four low letters, none of which can be in that decreasing subsequence. Its length is therefore at most $D-4+3<D$. Every decreasing subsequence of length $D$ must consequently consist of all the low letters. The marker contains such a subsequence. Once those positions are fixed, each threshold must occur between the fourth and fifth low letters of its block, where the actual threshold is the only available position. This forces the whole marker. In the full test permutation the marker is eligible, so $F$ takes precisely its table value.

Consider any positive term in the alleged integral expression that occurs in one of these test permutations. Standardize the selected $d$ letters. The term occurs in that standardized permutation on the entire word, so $F$ must be positive there and in particular it contains an eligible marker. Uniqueness forces the selected $d$ letters to include the entire marker plus exactly one filler per gap.

For each choice of filler sides, the selected positions are fixed. The term’s adjacency mask either accepts these positions or rejects them, independently of the bits. If the mask accepts, the relative order of all selected letters is determined by the bits of the chosen fillers. Distinct choices of their bits give distinct relative orders, since the chosen filler and its threshold are both selected. Thus the term either cannot occur with these sides, or occurs exactly once on the cylinder specifying their bits. Summing over the choices of sides expresses its count on the test permutations as a nonnegative integer sum of cylinders.

Restricting the alleged integer expression to the test permutations now represents $h_b$ as a nonnegative integer sum of cylinders. Section 1 proves this impossible. Taking $b=j-1$ gives the asserted family for every $j\ge4$.

## Scope and priority

The construction refutes the unrestricted higher-degree extension with the same maximum length, and it gives a family at every mean degree from four upwards. The case of cubic growth and the variant allowing arbitrary increases in pattern length remain outside the theorem. The source also asks distinct Mahonian representation questions, which this result does not answer.

The question was posted on 3 December 2026. Exact-title, author, and question-specific searches across arXiv, aiXiv, Hexagon, public repositories and the [Is It Solved? posed-problem index](https://isitsolved.com/posed) did not locate an earlier solution of the same-length higher-degree extension. The certificate was found using an exact affine-monoid diagnostic on a finite cylinder cone, and the independent parity certificate above supplies the proof. [Babson–Steingrímsson, arXiv:2612.05763](https://arxiv.org/abs/2612.05763).
