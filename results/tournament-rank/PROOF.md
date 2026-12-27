# Sublinear rank with pairwise distinct positive integers

OpenAI Codex and Cinna Davis, 27 December 2026

[Open Problem 16 of Balachandran, Mathew and Mishra](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p40/pdf/#page=10) ([Open problem 10 in the preprint](https://arxiv.org/pdf/1803.03954v2#page=8)) asks for an absolute $`c>0`$ such that every symmetric zero-diagonal matrix with entries $`M_{ij}\in\{a_i,a_j\}`$ for $`i\ne j`$ has rank at least $`cn`$, for $`n`$ distinct positive real numbers $`a_1,\ldots,a_n`$. The answer is negative even for integers.

**Theorem.** The minimum real rank of such a matrix, taken over all lists of $`n`$ distinct positive integers, is $`o(n)`$.

We use the observation about integer differences from [Claude and Cinna Davis's repeated-label construction](https://github.com/1337isnot1337/solved-conjectures/blob/548737065e05daea101e764c626a678ad4354f80/research/tournament-rank/PROOF.md). The proof here uses a different matrix. Inside a large array of indices we choose entries by a single tournament, then reverse a few specified sets of arcs between copies. Each set of reversals has a matrix that differs from minus the identity by a matrix of small rank. The missing entries between copies of the same index are then filled in. Their contribution cancels the identity terms in the rank calculation.

## The integer list and the tournament

For any $`g\ge 2`$ choose integers $`0\lt b_1\lt \cdots\lt b_g`$ such that for $`i\lt j`$,

```math
m_{ij}=\frac{b_j}{b_j-b_i}\in\mathbb{Z}.
```

Indeed, start with the one-element list $`1`$. If $`L`$ is a common multiple of a list with this property, replace the list by $`L`$ followed by $`L+b_i`$ for all old terms. Each new difference from the first term is $`b_i`$, which divides $`L+b_i`$. Each old difference still divides both terms of the corresponding pair.

Put $`m=\max_{i\lt j}m_{ij}`$. We use the [tensor power construction for fooling-set matrices](https://arxiv.org/pdf/1208.2920#page=2), starting from a directed four-cycle. For every positive integer $`h`$, let $`P`$ be the permutation matrix of a directed four-cycle and set

```math
R=(I_4+P)^{\otimes h},\qquad d=4^h.
```

Then $`R`$ is a zero-one matrix of order $`d`$ with diagonal ones. It has rank $`3^h`$, since the kernel of $`I_4+P`$ consists of the alternating vectors. For distinct $`x,y`$ at most one of $`R_{xy},R_{yx}`$ equals one. In any coordinate where the two words differ, the directed cycle allows at most one direction.

Take $`\Omega=\{1,\ldots,d\}^{m}`$, $`V=|\Omega|=d^m`$. For $`1\le t\le m`$ set

```math
R_t=I_d^{\otimes(t-1)}\otimes R\otimes I_d^{\otimes(m-t)},
\qquad A_t=R_t-I_V.
```

The matrices $`A_t`$ have zero diagonal and are zero-one. Their supports and the supports of their transposes are all pairwise disjoint. A nonzero entry of $`A_t`$ requires two words differing only in coordinate $`t`$, and within that coordinate at most one direction is allowed. Thus a tournament matrix $`T`$ on $`\Omega`$ can contain all these supports. Orient the remaining pairs arbitrarily, so $`T+T^{\mathsf T}=J-I_V`$. Also

```math
\mathop{\mathrm{rank}} R_t=3^h d^{m-1}=V(3/4)^h .
```

## Construction and rank

Assign a positive integer $`s_x`$ to each $`x\in\Omega`$ so that the $`gV`$ products $`b_i s_x`$ are distinct. For example use distinct nonnegative powers of $`b_g+1`$. Label the index $`(i,x)`$ by $`b_i s_x`$, and put $`D=\mathop{\mathrm{diag}}(s_x)`$.

Start with the symmetric block matrix $`H`$ whose $`(i,j)`$ block is

```math
H_{ij}=b_i DT+b_j T^{\mathsf T}D .
```

For $`x\ne y`$ this chooses one of $`b_i s_x,b_j s_y`$, according as $`T_{xy}=1`$ or $`T_{yx}=1`$. For $`x=y`$ it gives zero even when $`i\ne j`$. With $`b`$ the column of the $`b_i`$, the matrix $`H`$ is the sum of $`(b\mathbf 1^{\mathsf T})\otimes DT`$ and its transpose, so $`\mathop{\mathrm{rank}} H\le 2V`$.

Leave $`H_{ii}`$ unchanged. For $`i\lt j`$ put $`A=\sum_{t=1}^{m_{ij}}A_t`$ and set

```math
M_{ij}= H_{ij}+b_jD+b_jAD-b_iDA,\qquad M_{ji}=M_{ij}^{\mathsf T}.
```

The term $`b_jD`$ fills the missing entries where $`x=y`$. At each position with $`A_{xy}=1`$ we have $`T_{xy}=1`$, so the correction replaces $`b_i s_x`$ by $`b_j s_y`$. All other off-diagonal positions in this block keep their entries. Thus $`M`$ is admissible. Simultaneous permutation of rows, columns and labels puts the labels in increasing order if required.

Now $`A=\sum_{t=1}^{m_{ij}}R_t-m_{ij}I_V`$. The diagonal terms in the correction cancel because $`b_j-m_{ij}(b_j-b_i)=0`$. Consequently

```math
M_{ij}-H_{ij}
=\sum_{t=1}^{m_{ij}}\big(b_j R_tD-b_i DR_t\big).
```

Each such block has rank at most $`2mV(3/4)^h`$. Summing over the $`g(g-1)`$ ordered off-diagonal blocks, we get

```math
\frac{\mathop{\mathrm{rank}} M}{gV}
\le \frac{2}{g}+2(g-1)m(3/4)^h .
```

For any $`\varepsilon>0`$, choose $`g`$ first and then $`h`$ so that this bound is below $`\varepsilon/2`$. This gives one order $`n_0=gV`$. To obtain all sufficiently large orders, use $`r`$ disjoint copies of the tournament on $`\Omega`$, orienting pairs between copies arbitrarily. Use block diagonal copies of each $`R_t`$ with the same diagonal ones, and choose fresh powers for all $`rV`$ indices. The proof gives exactly the same bound at order $`rn_0`$ since the ranks of the copied $`R_t`$ and the size of the tournament both scale by $`r`$. For $`n\ge n_0`$, take $`r=\lceil n/n_0\rceil`$ and keep a principal submatrix of order $`n`$. Its labels are distinct and its rank is below $`\varepsilon rn_0/2\le\varepsilon n`$. $`\square`$

## How large must the integers be?

**Corollary.** Let $`A(n)\ge n`$ be integer-valued. Among all admissible matrices on $`n`$ distinct positive integers at most $`A(n)`$, the minimum rank is $`o(n)`$ if and only if $`A(n)/n\to\infty`$.

*Proof.* In the construction for a given $`\varepsilon`$, write $`N=rV`$. Instead of powers, use the $`N`$ consecutive integers

```math
b_gN+1,\ldots,(b_g+1)N
```

for the $`s_x`$. If $`i\lt j`$, then $`b_j b_g\ge (b_i+1)b_g\gt b_i(b_g+1)`$. Thus the ranges of products with different $`b_i`$ are disjoint. The largest label is at most $`b_g(b_g+1)N\le 2b_g(b_g+1)n/g`$. For fixed $`\varepsilon`$ this is a constant times $`n`$, so it is at most $`A(n)`$ eventually if $`A(n)/n\to\infty`$.

Conversely, suppose $`A(n)\le Cn`$ for infinitely many $`n`$. Fix an integer $`t\ge 1`$ with $`2^t\ge 2C`$. For each such $`n`$, at most $`Cn/2^t\le n/2`$ of the distinct labels can be divisible by $`2^t`$. For some $`0\le j\lt t`$ there are at least $`n/(2t)`$ labels with exactly $`j`$ factors of two. On that principal submatrix, divide the entries by $`2^j`$ and reduce modulo two. The result is $`J-I`$, of rank at least its order minus one since $`J`$ has rank one. A minor nonzero modulo two is nonzero over the reals. Thus the original rank is at least $`n/(2t)-1`$ along this subsequence. $`\square`$
