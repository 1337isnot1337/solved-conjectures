# Primary rows and exact separation at close levels

This is the first half of the primary construction lemma in [the proof](proof.md). We use its constants, level convention and reserved digits. The related [nearby-level lemma](nearby.md) illustrates the three tests with ordinary coordinate projections. Here the projections are random and a level identifier is appended to their outputs.

## 1. Labels and low parts

Write $`t(n)=(t_i(n))_{i\ge1}`$ for the balanced digits, so $`n=\sum_i t_i(n)p^{i-1}`$ with $`|t_i(n)|\le(p-1)/2`$. Put $`e_i(n)\in\{0,1\}`$ equal to the parity of $`t_i(n)`$ and set

```math
e(n)=\sum_i e_i(n)p^{i-1},\qquad
L_n^\pm=\frac{\pm n+e(n)}2.
```

The two low parts are integers of absolute value below $`p^k`$ for a label of level $`k`$. The high part will be common to both endpoints. We denote a sign by $`\sigma\in\{-1,1\}`$.

Let $`q`$ be the least odd integer at least $`p^{0.0005}`$. Omit for now the labels with every digit zero modulo $`q`$. There are at most $`(p/q+1)^k\le p^{0.99951k}`$ of these. Give every other label the identifier

```math
g(n)=(k,t(n)\bmod q).
```

The second component is a nonzero vector. Its purpose is to distinguish equal signs from opposite signs when comparing two endpoints with the same identifier.

## 2. Lifetimes and projections

For this construction set

```math
K_i=\lfloor1.01^i\rfloor.
```

Use large indices only. At each boundary between blocks $`[K_i,K_{i+1})`$ renew one test, cycling through $`A,B,C`$. A lifetime of a test consists of three consecutive blocks. A lifetime starting at $`K`$ contains only levels $`K\le k\lt1.031K`$. If $`0\le k-l\le0.0095k`$, then the two levels are in the same or adjacent blocks, since $`K_{i+1}/K_i\gt1.0098`$ eventually. They share at least two tests.

Choose two independent lists $`U_1,U_2,\dots`$ and $`V_1,V_2,\dots`$ of random linear functionals over $`\mathbb F_p`$ on finite digit vectors. All their coefficients are independent and uniform. Write $`U^{[r]}`$, $`V^{[r]}`$ for the first $`r`$ rows of the two lists. These lists are global.

For a lifetime starting at $`K`$, take a field $`F`$ of order $`p^m`$ with

```math
m=\lceil0.56K\rceil\quad(A,B),\qquad
m=\lceil0.53K\rceil\quad(C).
```

Use a tag $`\tau(k)`$ consisting of a 1 followed by the ordinary base-$`p`$ digits of $`k`$, padded to a common length $`h=O(\log K)`$ sufficient for the lifetime. Distinct levels in a lifetime have linearly independent tags in pairs. Put $`r=m-h`$. To form a $`U`$ input, concatenate

```math
\big(U^{[r]}t(n),\ \tau(k)\big)
```

and apply a uniform random $`\mathbb F_p`$-linear isomorphism to $`F`$. Form a $`V`$ input similarly. Use one isomorphism per input per lifetime, independently of each other and of the functionals. Denote the resulting elements by $`U_A(n),V_B(n),U_C(n),V_C(n)`$. The field values to store are

```math
A(n)=U_A(n)^2,\qquad B(n)=V_B(n)^2,\qquad C(n)=U_C(n)V_C(n).
```

The two inputs to $`C`$ use the same field. The number of ordinary rows in $`C`$ is at most that in either other test at the level, since $`0.56/1.031\gt0.53`$.

Call a level **good** if each ordinary projection used there has full row rank on the first $`k`$ digits and the combined ordinary projections for $`C`$ are injective on those digits. Almost surely every sufficiently large level is good. For an $`r\times k`$ random matrix with $`r\lt k`$, the probability of a row dependence is at most $`p^{r-k}`$, by summing over nonzero combinations. With $`2r`$ rows the probability of a nonzero kernel is at most $`p^{k-2r}`$. The individual row counts are at most $`0.57k`$ and the combined count is at least $`1.02k`$ eventually. These failure bounds are summable.

## 3. Storage in integers

Each primary endpoint is its low part plus a common high part on positions $`b(k)\le i\lt H(k)`$. Use the stage digits of [Section 2 of the proof](proof.md) in their reserved positions. For each test use the specified number of successive **unreserved** positions beginning at or just above the indicated power. The choices are fixed throughout its lifetime.

| Test | Start | Number of positions |
| --- | --- | --- |
| $`A`$ | $`\lceil1.09K\rceil`$ | $`\lceil0.562K\rceil`$ |
| $`B`$ | $`\lceil1.71K\rceil`$ | $`\lceil0.562K\rceil`$ |
| $`C`$ | $`\lceil2.35K\rceil`$ | $`\lceil0.532K\rceil`$ |

Here $`K`$ is the starting level of that particular test. For large $`k`$ the three ranges are disjoint. Indeed $`1.652\lt1.71/1.031`$ and $`2.272\lt2.35/1.031`$, with room for rounding and the sparse reserved positions. They all lie between $`1.05k`$ and $`2.89k`$.

The first $`m`$ positions of each range store the field value in a fixed basis. More precisely, for a coordinate represented by $`0\le z\lt p`$ store $`\lfloor z/16\rfloor`$ there and store the remainders in the extra positions. Pack the latter in groups of $`10^9`$ in radix 64. Also store the parity vector $`(e_i(n))`$ in the same manner, padded through the largest level of the lifetime. In a four-term equality of packed digits the differences agree component by component, since every signed four-term combination has absolute value at most 30. Each packed digit is below $`p/16`$.

In the remaining space include a Sidon encoding of $`g(n)`$ common to the lifetime. Enumerate the possible identifiers by indices $`1,\ldots,J`$ and store $`(4J^2+1)i+i^2`$ for index $`i`$ in radix $`\lfloor p/16\rfloor`$, one radix digit per position. Here

```math
J\le 2K q^{1.031K}\le p^{0.00052K}.
```

The encoding uses at most $`0.0016K`$ positions for large $`K`$, so it fits together with the packed remainders and parity bits. Fix all conventions per lifetime and pad unused places in each test with zero. All other unreserved high positions are filled independently and uniformly from $`[0,\lfloor p/16\rfloor)\cap\mathbb Z`$, independently for every label, and independently of the field construction.

The high part gives positive endpoints with the stipulated size bound and separation within each row. At a good level, two different labels cannot have identical high parts. Equality of both squares would force equality of both inputs up to signs. Their identical nonzero tags allow only the positive signs, and the combined ordinary projections are injective. Consequently every cross difference exceeds $`p^{b(k)}-2p^k\gt p^{k+10M}`$ eventually.

## 4. Close levels

We show that cross differences cannot repeat at one good level or between two good levels $`k\ge l`$ with $`k-l\le0.0095k`$. Assume equality of two directed differences of endpoints, the first pair at level $`k`$ and the second at $`l`$. Since $`b(l)\ge1.01(1-0.0095)k`$, the low parts have equal differences. Indeed, their four-term expression is smaller than $`p^{b(l)}`$ in absolute value and divisible by it. The remaining equality holds at every high digit by successive reduction. In particular, common test differences agree in the fields, and the parity vectors and the Sidon encodings have equal differences.

The identifier sums therefore match as multisets. For different levels this puts the two labels of each pair in the same identifier class. At the same level we can rearrange to ensure this too. In detail, if the identifiers in $`x_1-x_2=x_3-x_4`$ match as $`g_1=g_3`$ and $`g_2=g_4`$, use $`x_1-x_3=x_2-x_4`$. A zero difference after rearranging gives the trivial equality. We allow two endpoints of one row in a rearranged pair.

Set $`t_i=\sigma_i t(n_i)`$ for the signed input of each endpoint. Doubling the low equality and cancelling the parity terms gives

```math
t_1-t_2=t_3-t_4
```

digit by digit. Indeed each coefficient of the four-term expression is even by the parity-vector equality and has absolute value at most $`2(p-1)`$. The only even multiple of $`p`$ in this range is zero.

Within an identifier class the difference of signed vectors is zero modulo $`q`$ for equal signs, and is twice a nonzero vector up to sign for opposite signs. Since $`q`$ is odd, the two pairs must have the same sign pattern in this sense. If both pairs have opposite signs, their orientations agree by the sign of the scalar difference of signed labels. This is possible only at the same level, since two labels from the larger level would have larger sum.

It follows that the difference equality holds also for the signed inputs with their tags. The tags cancel for equal signs within each pair. For opposite signs within each pair the two signed tag differences are equal. This is the reason for the residue classes.

For each common test, apply its projections to the signed inputs. Write $`D`$ for the first pair's difference, equal to the second's, and $`W`$ for the difference between the two pair sums. These symbols include the corresponding signed tag combinations for each test. When discussing ordinary digits alone they denote their reductions modulo $`p`$. The ordinary vector $`D`$ is nonzero since distinct signed balanced labels are distinct modulo $`p`$. The equations on the common outputs give, where applicable,

```math
\begin{aligned}
U_A(D)U_A(W)&=0,\\{}
V_B(D)V_B(W)&=0,\\{}
U_C(D)V_C(W)+V_C(D)U_C(W)&=0.
\end{aligned}
```

Here the projection notation means the linear operation of applying the ordinary rows, adjoining the combined tag and using the field isomorphism. The third identity comes from doubling the difference of products. Vanishing of $`U_A`$ on either vector implies vanishing of $`U_C`$ there whenever both apply, by the prefix property and consistency of zero tags. The analogous implication holds for $`V`$.

At distinct levels every shared projection of $`W`$ is nonzero, since the tag is a combination with coefficients $`\pm2`$ of two independent tags. If $`A,B`$ are common, both ordinary projections of $`D`$ in $`C`$ would vanish. If $`A,C`$ are common, the first equation forces $`U_C(D)=0`$, and the third forces $`V_C(D)=0`$. The case $`B,C`$ is symmetric. In each case the injectivity at the larger level gives a contradiction.

At the same level all three equations hold. If $`U_A(D),V_B(D)`$ are both nonzero then the first two equations give $`W=0`$ on the ordinary digits. If $`U_A(D)=0`$, we have $`U_C(D)=0`$ and $`V_C(D),V_B(D)`$ nonzero by injectivity. The second and third equations then give $`V_B(W)=U_C(W)=0`$, again forcing the ordinary vector $`W`$ to vanish. The remaining case is symmetric. Equality of the two sums and of the two differences recovers the signed balanced labels exactly, as $`p`$ is odd. Thus the only possible equality was trivial.
