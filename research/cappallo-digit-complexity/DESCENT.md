# A restriction on the first failure of count recovery

OpenAI Codex and [Cinna Davis](https://itsdavis.com/) · 27 December 2026 · [Issue 3655](https://github.com/1337isnot1337/solved-conjectures/issues/3655)

Research note. This is a partial result on the criterion in [Cappallo, A common irrationality exponent for block images of a morphic word, §6](https://hexagonmath.org/abs/2612.01803v1). It leaves the exact exponent open.

Put $`\varphi(0)=100`$, $`\varphi(1)=1001`$ and $`\omega=01\varphi(\omega)`$. For a binary word $`u`$ set $`s_i(u)=\sum_{k\lt i}u_k`$, and let
```math
 A_u(i,j)=s_{i+j}(u)-s_i(u).
```
All indices begin at zero. For a field $`K`$ let $`V_{m+1}(u)`$ consist of the vectors $`v=(v_0,\ldots,v_m)`$ over $`K`$ satisfying the polynomial identities
```math
 \sum_{i=0}^m v_i T^{A_u(i,j)}=0\qquad(0\le j\le m).
```
Cappallo proves that over $`\mathbb Q`$ the vanishing of all these spaces for $`u=\omega`$ is equivalent to the smaller sharp constant in [the digit complexity question](https://hexagonmath.org/abs/2612.01802v2).

**Proposition.** Suppose $`m`$ is the least index with $`V_{m+1}(\omega)\ne0`$ and $`m\ge49`$. Every nonzero coordinate of any vector in this space has index $`i`$ satisfying
```math
 i\ge2,\qquad i-s_i(\omega)\equiv1\pmod2,\qquad i\equiv m\pmod2 .
```
The middle condition rules out every start at the second zero of a pair. The last condition also fixes the parity of the number of earlier ones.

## 1. The two decompositions

Use the three codes
```math
 \eta(0)=00,\quad\eta(1)=1,\qquad
 \tau(0)=10,\quad\tau(1)=110,\qquad
 \chi(0)=010,\quad\chi(1)=0110 .
```
Set $`w=1\omega`$ and $`u=\tau(w)`$. We have
```math
 \omega=\chi(w)=0\eta(u).
```
Indeed $`\chi(1)=01\,10`$, and $`10\chi(a)=\varphi(a)\,10`$ for either letter $`a`$. Also $`\chi(a)=0\tau(a)`$ and $`\chi(a)0=0\eta(\tau(a))`$. Passing to infinite words gives the identities.

In $`\omega`$ every one has an odd number of earlier zeros. Consequently, for a relation $`v`$ the two subvectors selected by the parity of $`i-s_i(\omega)`$ satisfy the same identities if $`m\ge3`$. To see this, subtract consecutive identities and divide by $`T-1`$. The result is
```math
 \sum_{\omega_{i+j}=1}v_i T^{A_\omega(i,j)}=0 \quad(0\le j\lt m).
```
The coefficient at exponent $`r`$ here only uses one parity, since $`i-s_i(\omega)+j-r`$ is odd. Thus the two partial polynomials are each constant as functions of $`j`$. At length zero they have only a constant term, and at length three they have none, since $`000`$ does not occur. Both vanish.

By minimality any nonzero relation uses index $`m`$, as dropping a zero there would give a shorter relation. In particular the space is one-dimensional, and only one of the two parities occurs on its support.

## 2. Excluding starts with an even number of earlier zeros

These starts are exactly the boundaries before letters in $`\chi(w)`$. Each block starts and ends with zero and has no internal zero. Suppose the support consists of these starts. Write $`m=3J+s_J(w)`$ and denote by $`v'_k`$ the coefficient at the start of block $`k`$ for $`0\le k\le J`$.

We first check an endpoint estimate for $`w`$. Every length-$`j`$ factor of $`w`$ has at most $`s_j(w)+1`$ ones. We include the argument since an extra unit would affect the last observation.

In the notation of Cappallo write $`p_k=1+k+2b_k`$ for the position of one number $`k`$ in $`\omega`$. The differences of $`b`$ are zero or one, and their zeros occur at
```math
 q_0=0,\qquad q_{i+1}=3+2(i+b_i).
```
Indeed those zeros mark adjacent ones. The pair at the beginning of the substituted part starts with the one in $`01`$. Each other pair starts at the final one of a block for an input one. Before the block for input position $`p_i`$ there are $`1+p_i+i`$ ones, so its last one has index $`2+p_i+i`$. In particular no two zeros of the differences are consecutive.

Write $`L_h=\min_i(b_{i+h}-b_i)`$. We claim $`L_h\ge b_h-1`$. Otherwise take the first failure and put $`k=h-b_h`$. This counts the $`q_i`$ strictly below $`h`$. A length-$`h`$ interval contains at least $`k+2`$ such markers, so $`k+1\lt h`$, and $`k\ge1`$. If its first marker is indexed by $`r`$, then $`r\ge1`$ and
```math
 h> q_{r+k+1}-q_r\ge 2(k+1)+2L_{k+1}
 \ge 2(k+1)+2b_{k-1}.
```
The last inequality uses induction and the absence of consecutive zero differences. But $`h\le q_k=2k+1+2b_{k-1}`$.

For $`j\ge1`$ set $`r=s_j(w)\ge1`$. The next one has index $`r`$ and position $`r+1+2b_{r-1}`$ in $`w`$. Hence $`j\le r+1+2b_{r-1}`$. A length-$`j`$ factor away from position zero containing $`r+2`$ ones needs length at least $`r+2+2L_{r+1}\ge r+2+2b_{r-1}`$ by the span of those ones. This proves the estimate.

Starting at a block boundary, the count $`j+r`$ at length $`3j+r`$ says exactly that $`j`$ whole blocks were read and the input count is $`r`$. In fact the zero count is $`2j`$, attained just at that boundary. For $`0\le j\le J`$ the longest length needed is at most $`3j+s_j(w)+1\le m+1`$ by the estimate. Thus for each $`j`$ at most one count is missed, and its coefficient sum is also zero since the total sum is zero. We obtain $`v'\in V_{J+1}(w)`$.

In $`w`$ all ones except the first have odd preceding zero count. The parity argument of Section 1 applies for $`1\le j\lt J`$. The two partial polynomials are constant over lengths $`1,\ldots,J`$. They vanish because length one gives degree at most one and length six has at least two ones. Here $`J\ge6`$ since $`m\le4J`$. Evaluation at $`T=1`$ gives zero total in each part. At length one the even part has only the initial one contributing to its coefficient of $`T`$. Thus $`v'_0=0`$. Dropping this entry gives a nonzero relation in $`V_J(\omega)`$, contrary to minimality.

## 3. Separating the remaining starts

The starts with an odd number of earlier zeros are exactly the boundaries of the code $`\eta`$ after the initial zero of $`0\eta(u)`$. Call their coefficients $`c_i`$ in the order of the letters of $`u`$. Only finitely many are nonzero. For all $`j,r\ge0`$ with $`2j-r\le m`$ we have
```math
 \sum_{A_u(i,j)=r}c_i=0. \tag{1}
```
Indeed we may assume $`r\le j`$. An output with $`r`$ ones at length $`2j-r`$ has an even zero count, so stops at a boundary, having read precisely $`j`$ letters of $`u`$.

The word $`u=\tau(w)`$ has no $`00`$. Its occurrences of $`11`$ begin at the starts of the blocks for ones of $`w`$. Except for the first, each such start has odd preceding one count in $`u`$. This follows since the numbers of ones in the two blocks are one and two respectively, and we know the preceding zero count in $`w`$.

For $`e\in\{0,1\}`$ set
```math
 H_j^e(T)=\sum_{s_i(u)\equiv e\bmod 2} c_i T^{A_u(i,j)},\qquad
 E_j^e(T)=\sum_{\substack{s_i(u)\equiv e\bmod 2\\u_{i+j}u_{i+j+1}=11}}
 c_i T^{A_u(i,j)} .
```
Since the two-letter words have either one or two ones,
```math
 H_{j+2}^e-T H_j^e=T(T-1)E_j^e. \tag{2}
```
For $`j\ge1`$ the coefficient of $`T^r`$ in $`E_j^0+E_j^1`$ involves only the parity $`e\equiv 1-r\bmod 2`$. By (1) the left hand side of (2), summed over both parities, has zero coefficient at every exponent $`r+2`$ with $`2j-r\le m-2`$. Descending from the highest powers gives
```math
 [T^r]E_j^e=0\qquad(j\ge1,\ r\ge0,\ 2j-r\le m-2).
```

In particular $`H_{j+2}^e=T H_j^e`$ from $`j=1`$ through $`31`$. Indeed $`r\ge\lfloor j/2\rfloor`$ in every term of $`E_j^e`$ since $`00`$ is absent, so $`2j-r\le47\le m-2`$. The starts of successive $`11`$ in $`u`$ are at distance at most seven, as there are at most two zeros between ones of $`w`$. Each factor of length eight therefore contains $`11`$. Every factor of length $`32`$ or $`33`$ contains at least four such pairs. In a binary word of length $`d`$ without $`00`$ the number of ones minus the number of zeros equals the number of adjacent $`11`$ plus the two endpoint digits minus one. Hence the minimum exponents at lengths $`32`$ and $`33`$ are at least $`18`$. But $`H_{32}^e=T^{15}H_2^e`$ and $`H_{33}^e=T^{16}H_1^e`$ have degrees at most $`17`$. This gives $`H_1^e=H_2^e=0`$ and, by summing coefficients, $`H_0^e=0`$. Now (2) at zero gives $`E_0^e=0`$, in particular $`c_0=0`$ because only the initial $`11`$ has even preceding one count.

Induction by (2) now gives $`[T^r]H_j^e=0`$ for $`2j-r\le m`$. In fact the coefficients on the right for exponent $`r`$ use only indices $`r-1,r-2`$ at length $`j-2`$, both in the covered region. Negative exponents contribute zero.

It remains to recover the observations ending inside a pair of zeros. For one fixed parity let $`O_{j,r}`$ be the coefficient sum defining $`[T^r]H_j^e`$ restricted to $`u_{i+j}=1`$. For $`2j-r\le m-1`$ we have
```math
 0=[T^{r+1}]H_{j+1}^e=[T^{r+1}]H_j^e-O_{j,r+1}+O_{j,r}.
```
Descending in $`r`$ gives $`O_{j,r}=0`$ throughout this range. Thus the complementary sum for $`u_{i+j}=0`$ is also zero. This is exactly the count constraint at output length $`2j-r+1`$ and count $`r`$, ending inside $`00`$. Along with the even zero count case this proves that both parity parts lift separately to $`V_{m+1}(\omega)`$.

Only the part containing the last index can be nonzero. The start corresponding to $`i`$ in $`u`$ has position $`1+2i-s_i(u)`$ in $`\omega`$. These positions consequently have fixed parity, and position one is excluded by $`c_0=0`$. This proves the proposition.

## Limit

The restriction is valid in positive characteristic as well. For example, the eight indices in the first dependence modulo two reported by Cappallo at size 58 are all odd. The argument does not rule out a rational relation supported on one parity class. A further descent would have to keep the possible starting offsets inside the substituted blocks.
