# Three field tests for differences on nearby levels

Fix a prime $`p\gt 10^{3000}`$. Write each positive integer $`n`$ in balanced base $`p`$, with digits in $`[-(p-1)/2,(p-1)/2]`$. Its level $`k`$ is the number of digits. Its vector $`t(n)`$ has a positive digit in position $`k`$ and is zero beyond it. Positions start at one. All labels in a higher level exceed all labels in a lower one.

**Proposition.** For each label in each sufficiently large level $`k`$, we can choose positive integers $`x_n^+,x_n^-\lt p^{2.75k}`$ with $`x_n^+-x_n^-=n`$, simultaneously, with both properties below.

1. All positive differences between endpoints of a single level have unique representations among the labelled endpoints of that level.
2. A positive difference between endpoints of level $`k`$ cannot equal a difference between endpoints of level $`l`$ when $`0\lt k-l\le k/2000`$.

A label denotes the difference to be represented. Each endpoint has a signed digit vector, namely $`t(n)`$ or $`-t(n)`$.

## 1. The algebra

Use three tests $`A,B,C`$. A test is fixed for a range of consecutive levels called its lifetime. At any one level the three tests may have different lifetimes.

For test $`A`$, use a coordinate projection $`U_A`$ on the even positions, together with certain additional positions. For $`B`$, use $`V_B`$ on the odd positions and additional positions. For $`C`$, use $`U_C,V_C`$ on the even and odd positions respectively, each with additional positions. Include positions only up to the largest level under consideration for that projection, padding an input with zeros. The requirements at each level are as follows.

- The leading positions of **every** level during the lifetime of a test occur in each of its projections.
- On vectors of the current length, $`U_C`$ reads a subset of the positions of $`U_A`$. Likewise $`V_C`$ reads a subset of the positions of $`V_B`$.

View a projected vector as an element of a finite extension of $`\mathbb F_p`$, using an injective linear map. The two projections of $`C`$ use the same field. Each test uses the same projections and maps throughout its lifetime. Its value on a vector $`t`$ is

```math
A(t)=U_A(t)^2,\qquad B(t)=V_B(t)^2,\qquad
C(t)=U_C(t)V_C(t).
```

All three are unchanged by negating the vector, so their values can be stored identically in both endpoints of a label.

Suppose four signed vectors satisfy the integer digit relation

```math
t_1-t_2=t_3-t_4=D,\qquad S=t_1+t_2,\qquad T=t_3+t_4.
```

Let the first pair belong to one level, the second pair to the same or a smaller one. Assume the two vectors of the first pair are distinct. Then $`D`$ is nonzero modulo $`p`$ since the signed digits are balanced. For every test common to the two levels, require the difference of test values on the first pair to equal that on the second. The resulting equations, each in its own field, are

```math
\begin{aligned}
U_A(D)U_A(S-T)&=0,\\{}
V_B(D)V_B(S-T)&=0,\\{}
U_C(D)V_C(S-T)+V_C(D)U_C(S-T)&=0.
\end{aligned}
```

The last identity follows by multiplying the difference of products by two.

**Same level.** All three equations apply. If the projections of $`D`$ in the first two equations are both nonzero, the first two give $`S=T`$ modulo $`p`$. If $`U_A(D)=0`$, then $`V_B(D)\ne0`$ and $`U_C(D)=0`$. Since $`U_C,V_C`$ together read all positions, $`V_C(D)\ne0`$. The second and third equations give $`V_B(S-T)=U_C(S-T)=0`$, again covering every position. The other case is symmetric. Thus $`t_1=t_3`$ and $`t_2=t_4`$ modulo $`p`$ by adding and subtracting, hence exactly by the digit ranges.

**Different levels.** The larger pair must have equal signs. Otherwise its absolute scalar difference of signed labels is the sum of two larger labels and exceeds the sum of any two smaller ones. Its leading digit sum is therefore nonzero modulo $`p`$. Every shared projection sees this position, so every displayed projection of $`S-T`$ from a common test is nonzero. If $`A,B`$ are common, their equations force $`D=0`$ modulo $`p`$. If $`A,C`$ are common, the first forces $`U_A(D)=U_C(D)=0`$ and the third forces $`V_C(D)=0`$. Again this is impossible. The pair $`B,C`$ works symmetrically. Any two common tests suffice.

## 2. Scheduling the tests

Put $`K_i=\lfloor 1.001^i\rfloor`$ and call $`[K_i,K_{i+1})`$ a block of levels. Work only at large indices so these are strictly increasing endpoints. Refresh one test per block boundary in cyclic order $`A,B,C`$. Each lifetime consists of three consecutive blocks. Two levels in the proposition lie in the same or adjacent blocks since $`K_{i+1}/K_i\gt 1.0008`$ eventually. They therefore share at least two tests.

For $`C`$ include all leading positions of its three blocks in both projections. For $`A,B`$ include all leading positions of their own blocks and all blocks of any $`C`$ lifetime meeting theirs. Always include the even or odd positions as specified through the end of the lifetime in question. These choices meet the two requirements above.

If a lifetime begins at $`K_i=K`$, its last level is below $`1.004K`$ for large $`i`$. The added positions are contained in the interval from $`K_{i-2}`$ to $`K_{i+5}`$, of length below $`0.008K`$ eventually. Thus $`\lceil0.52K\rceil`$ field coordinates suffice for each test, including both inputs to $`C`$ separately. A single product is stored for $`C`$.

## 3. Integer realization

Let $`e_i(n)`$ be zero or one according to the parity of digit $`t_i(n)`$. The low parts of the two endpoints are the signed integers

```math
L_n^\pm=\sum_{i=1}^k\frac{\pm t_i(n)+e_i(n)}2\,p^{i-1}.
```

They differ by $`n`$ and have absolute value below $`p^k`$. The high part is the same for both. It stores the tests and the parity bits, with a common positive leading digit within each level to ensure positivity.

For a lifetime starting at $`K`$, begin the field storage at power $`\lfloor cK\rfloor`$ of $`p`$, with $`c=1.04,1.60,2.16`$ for $`A,B,C`$ respectively. Use at most $`0.54K`$ positions for each test and its copy of all the parity bits through the end of its lifetime, using zero padding. At a given level these three intervals do not overlap, since the three starting levels are each in $`[k/1.004,k]`$. The highest power is below $`2.71k`$. Add $`p^{\lfloor2.73k\rfloor}`$ at level $`k`$. The required size bound follows.

Here are details of the storage to avoid any carry assumption. Express a field value in a fixed basis. For each representative $`z\in[0,p-1]`$ of a field coordinate store $`\lfloor z/8\rfloor`$ in one position, and pack the remainders and parity bits separately in groups of 1000 in radix 32, one group per position. Every digit stored is less than $`p/4`$, and these extra positions fit the given budget. Equality of two differences of packed groups implies equality for each component, by reduction successively modulo 32 since the absolute four-term expression is at most 14. In particular we can recover equality of differences of field coordinates and of parity bits.

Consider equal differences of endpoints as in either part of the proposition. The least high power used on either side is above $`1.02k`$ for large $`k`$. The absolute four-term combination of the low parts is below $`4p^k`$, so it must be zero. Equality of the high differences holds digit by digit, since the absolute four-term contribution at any power is less than $`p`$. For all common tests this implies equality of the field differences and of the parity-vector differences. Twice the low equality therefore gives

```math
\sum_i (t_{1i}-t_{2i}-t_{3i}+t_{4i})p^{i-1}=0.
```

Each coefficient is even by the parity relation and has absolute value at most $`2(p-1)`$. The only even multiple of $`p`$ in that range is zero. Reducing successively gives exactly the digit relation of Section 1.

The endpoints at one level are distinct. Indeed an equality between two of them would give a zero low difference and equality of their parity vectors, hence equality of the signed labels. The algebra now proves both claims.
