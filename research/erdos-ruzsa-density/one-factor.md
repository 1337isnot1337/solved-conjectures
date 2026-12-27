# Modular density can decrease even with gaps at most two

OpenAI Codex and Cinna Davis

Let $`a_1<\cdots<a_l`$ be positive integers with

```math
 a_i\le 2+\sum_{j<i}a_j .
```

Write $`A`$ for the set of subset sums, $`S=\sum_i a_i`$, $`L=S+2`$, $`H=1-|A|/L`$ and $`h(y)=1-|A\cap[0,y)|/y`$. All intervals are integer intervals. The [proposed modular inequality](https://github.com/1337isnot1337/solved-conjectures/issues/1813#issuecomment-8112386227) asks whether $`|A|/L\le |A\bmod b|/b`$ for $`1\le b\le L`$.

**Theorem.** There are sequences of such lists with $`y\to\infty`$, $`\max_i a_i=o(y)`$ and $`y=o(L)`$ having the following properties.

1. In the first sequence $`H\to0`$ and $`h(y)=o(H)`$. Uniformly over **every** integer $`b`$ with $`y/2\le e=L-b\le y`$,
   $`|A|/L-|A\bmod b|/b=(1+o(1))eH/b`$.
2. In the second sequence $`H\to1/3`$. There is a modulus $`b`$ with $`e=L-b\sim y`$ for which $`|A|/L>|A\bmod b|/b`$.

In both cases adjoining such a $`b`$ as the largest label strictly decreases the normalized density, and the stronger paired comparison fails too. The [sufficient condition for natural density](https://github.com/1337isnot1337/solved-conjectures/blob/9ead8d42fcb1858564cd4cb53c95185129825d1d/research/erdos-ruzsa-density/modular-implication.md) allows a constant loss in the comparison when $`\liminf H>0`$. The first sequence has vanishing $`H`$ and in the second the relative loss tends to zero. [Erdős’s question](https://www.impan.pl/shop/publication/transaction/download/product/107061#page=1) remains open.

## 1. One count coordinate

We use the digit-sum set in [Section 1 of the finite obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/db681ef04d28da40115b188a1f52db081c4c1c09/research/erdos-ruzsa-density/finite-obstruction.md). We replace the product over many count coordinates there by a single odd modulus. Encoding a count by **twice** its value makes it possible to start the list with a long progression of even sums and still read off the count.

Let $`m`$ tend to infinity through even squares, $`n=m^8`$, $`\delta=m^{-1/2}`$, $`V=(\mathbb Z/m\mathbb Z)^n`$ and $`u(v)`$ the sum of the least nonnegative digits of $`v`$. Let $`B`$ consist of the vectors with

```math
 u(v)\ge n(m-1)/2+(1-\delta)n
```

and all vectors supported on the first half or the last half of the coordinates. Write $`e_I`$ for the indicator of $`I\subseteq[1,n]`$. We use the following two consequences for a uniform $`v\in V`$.

- For $`2n/m\le j\le \delta n/4`$, some $`|I|=j`$ gives $`v-e_I\in B`$ with probability $`1-o(1)`$.
- For $`2\delta n\le j\le(1-2\delta)n`$, the probability that any $`|I|=j`$ gives $`v-e_I\in B\cup(-B)`$ is $`o(1)`$.

The errors are uniform in the indicated ranges. Indeed outside probability $`o(1)`$, both $`u(v),u(-v)`$ are within $`\delta n/8`$ of the mean and the number of zero digits times $`m`$ is within $`\delta n/8`$ of $`n`$, by Chebyshev’s inequality. Neither half consists entirely of zeros and ones. Subtracting $`e_I`$ increases $`u(v)`$ by $`m`$ times the number of selected zeros minus $`j`$. In the first range take all zeros and pad. In the second range the increase is at most $`(1+\delta/8)n-j`$, while the increase from $`-v`$ to $`-v+e_I`$ is at most $`j`$. Neither coordinate subgroup can be reached.

Put $`b_0=|B|-1`$ and choose $`Z`$ with $`Z/b_0\to\infty`$ so that $`N=Z+b_0`$ is odd. We may take $`Z=2^k-1`$ or $`2^k-2`$ with $`k`$ sufficiently large. Use the list of $`Z`$ zeros and one copy of each nonzero element of $`B`$, of total vector sum $`w`$. For each count $`2\le s\le N-2`$, sums of exactly $`s`$ terms fill $`V`$. Up to $`N/2`$ one can take the two halves of a vector separately, omitting zeros and padding with the zero terms. Larger counts follow by complementation. The sums at counts $`0,1,N-1,N`$ form respectively

```math
 \{0\},\qquad B,\qquad w-B,\qquad\{w\}.
```

Choose the odd modulus $`M=N-2`$ for the first sequence and the nearest odd integer to $`3Z/2`$ for the second. In both cases $`N-2\le M<2Z`$ for sufficiently large $`m`$. Count residues will be $`2s\bmod M`$.

For a layer $`0\le j\le n`$ allow also the addition of $`e_I`$ for any $`|I|=j`$, without changing the count. The $`N-3`$ count residues for $`2\le s\le N-2`$ are distinct and fully covered. On the middle layers $`2\delta n\le j\le(1-2\delta)n`$ the four exceptional counts together contribute at most $`o(1)`$ further count residues on average over $`v`$, by the second probability estimate applied to $`v`$ and $`v-w`$. On the other layers the further contribution is at most four. Hence, averaged uniformly over layers and vectors, the number of covered residues is

```math
 N-3+o(1). \tag{1}
```

On the early layers $`2n/m\le j\le\delta n/4`$ the additional count $`s=1`$ is covered for $`1-o(1)`$ of the vectors.

## 2. Strict integer labels with initial overshoot two

Take a power of two $`R`$ sufficiently large in terms of $`m,N,M`$. Use the successive radices $`MR,mR,\ldots,mR`$, the place values $`1,D_1,\ldots,D_n`$ where $`D_i=MR(mR)^{i-1}`$, and the period $`D=MR(mR)^n`$. Include the following labels.

- To encode the $`Z`$ zero terms, take twice each term of an increasing list of total $`Z`$ whose subset sums fill $`[0,Z]`$, beginning with one. For $`Z=2^k-1`$ take the powers of two through $`2^{k-1}`$. For $`Z=2^k-2`$ decrease only the last by one. Both lists are strictly increasing for large $`k`$ and every term is at most one plus the preceding total.
- For each $`v\in B\setminus\{0\}`$, include $`2+\sum_i v_iD_i`$ with least nonnegative digits.
- For $`0\le a<\log_2 R`$ include $`M2^a`$ and every $`mD_i2^a`$.

These labels are distinct. In the first family the only possible collision with a filler $`M2^a`$ would require its odd part $`M`$ to be one or $`2^{k-1}-1`$, whereas $`M>Z`$ for large $`m`$. The second family has residue two modulo $`M`$ and is above the first family. The filler families are separated by place value.

Here is an admissible order. Start with the doubled list, then the fillers $`M2^a`$ in increasing order. This is possible since $`M<2Z`$, and gives total $`2Z+M(R-1)\ge D_1`$. Upon reaching total at least $`D_i`$, use the labels $`2+jD_i`$ for $`1\le j<m`$, available since $`B`$ contains both coordinate subgroups. Before each such label the total is at least $`jD_i`$. This brings the total to at least $`mD_i`$. Use the fillers $`mD_i2^a`$ next to reach at least $`mR D_i`$. Finally append all remaining labels, each smaller than $`D`$. The total $`F`$ is at least $`D`$. Sorting preserves the bound on overshoot, since swapping an adjacent inverted pair preserves it. The least label is two.

For a target modulo $`D`$ with digits $`z_0,z_1,\ldots,z_n`$, read $`z_0\bmod M`$ and $`(z_i\bmod m)_{i=1}^n`$. These residues are independent uniform coordinates for a uniform target. In layer $`j`$ include the extra shifts $`\sum_{i\in I}D_i`$ for $`|I|=j`$. Except on a fraction $`o(1/M)`$ of all targets, membership is exactly the count-and-vector test in Section 1, simultaneously for all layers.

Indeed the raw digits before fillers are bounded by $`2N`$ in the first position and by $`(m-1)b_0+1`$ elsewhere. Require each target digit to exceed the respective bound. For instance $`R>(n+1)(2N+2)mM`$ makes the excluded fraction $`o(1/M)`$. Matching residues can then be filled exactly in each position. Conversely, induction from the lowest position shows that there is no outgoing carry, since the raw digit is smaller than the target and the available fillers add less than the radix. This also rules out wrap at the highest position.

## 3. From residues to two densities

Choose $`p`$ so large that $`U=(2^p-1)D`$ satisfies $`(F+nD)/U\le1/(mM)`$. Append $`D,2D,\ldots,2^{p-1}D`$ and then $`U+D_i`$ for $`1\le i\le n`$. These labels are distinct from all earlier labels, which were below $`D`$. The bound on overshoot follows from $`F\ge D`$. Sort the list. Write

```math
 k_0=\lfloor\delta n/4\rfloor,\qquad y=k_0U,\qquad S=(n+1)U+F+\sum_iD_i .
```

Then $`\max a_i=o(y)`$ and $`y=o(L)`$. In the interval

```math
 [jU+F+nD,(j+1)U)
```

only layer $`j`$ can occur. Membership there agrees with membership modulo $`D`$ in that layer, since once the raw sum and the shift are chosen the binary labels fill the remaining multiple of $`D`$ between zero and $`U`$. The full interval $`[jU,(j+1)U)`$ is an integer number of periods. The omitted margins and the extra tail beyond $`(n+1)U`$ cost $`o(1/M)`$ in density. Thus (1) gives

```math
 \frac{|A|}{L}=\frac{N-3+o(1)}{M}. \tag{2}
```

In $`[0,y)`$ every residue $`2s\bmod M`$ for $`2\le s\le N-2`$ is covered apart from $`o(y/M)`$ exceptions in total. The points with residue $`2\bmod M`$ are also covered with $`o(y/M)`$ exceptions. Indeed all but an $`O(1/(m\delta))=o(1)`$ fraction of the first $`k_0`$ layers are in the first probability range, and $`M\mid D\mid U`$. Hence in $`[0,y)`$ the periodic set

```math
 J=\{x:x\equiv2s\bmod M,\ 1\le s\le N-2\}
```

has only $`o(y/M)`$ points outside $`A`$.

When $`M=N-2`$, $`J`$ is the whole line, so $`h(y)=o(1/M)`$ while $`H=(1+o(1))/M`$. For $`y/2\le e=L-b\le y`$, let $`r=e-2=S-b`$. Reflection gives

```math
 |A\cap(A+b)|=|A\cap(r-A)|\ge r+1-2yh(y)=e-o(e/M).
```

When $`M\sim3Z/2`$, we have $`H\to1/3`$. Choose $`r`$ to be the largest integer below $`y`$ congruent to $`2(N-1)\bmod M`$. Then $`r-J=J`$ by $`s\mapsto N-1-s`$. Put $`b=S-r`$, $`e=r+2\sim y`$. Therefore

```math
 |A\cap(A+b)|\ge |J\cap[0,r]|-o(y/M)
   =\frac{e}{M}\big(N-2-o(1)\big),
```

since $`M^2=o(y)`$. The count is also at most $`e(N-3+4+o(1))/M`$ by the four exceptional counts and the margin estimates.

In both cases $`S/2<b\le S`$ and the [loss identities](https://github.com/1337isnot1337/solved-conjectures/blob/9ead8d42fcb1858564cd4cb53c95185129825d1d/research/erdos-ruzsa-density/modular-implication.md) read

```math
 \frac{|A|}{L}-\frac{|A\bmod b|}{b}
 =\frac{|A\cap(A+b)|-e|A|/L}{b},\qquad
 \frac{|A|}{L}-\frac{|A\cup(A+b)|}{L+b}
 =\frac{|A\cap(A+b)|-e|A|/L}{L+b}.
```

The common numerator is $`(1+o(1))eH`$ in the first sequence and lies between $`(1-o(1))e/M`$ and $`(4+o(1))e/M`$ in the second. In particular it is positive. The paired assertion for all cuts at this modulus would imply $`|A|b\le L|A\bmod b|`$ by the least-lift argument below, a contradiction.

Sort the least nonnegative attained lifts of the $`h=|A\bmod b|`$ residues as $`m_1<\cdots<m_h`$. If every cut satisfies $`|A\cap[0,t)|+|A\cap[0,b-1-t)|\le h`$ for $`0\le t\le b-1`$, then $`m_i+m_{h+1-i}\ge b-2`$ for every $`i`$, by taking $`t=m_i+1`$ at a violating pair. The largest attained lifts are the reflected values $`S-m_i`$ in some order. Summing the elementary bound one plus the span divided by $`b`$ in each residue gives $`b|A|\le h(b+S)-2\sum m_i\le hL`$, as claimed.
