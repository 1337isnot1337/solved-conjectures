# Logarithmic subcubic growth for the least-choice sequence

[Research overview](README.md) · [Erdős 1977, p. 71](https://static.renyi.hu/~p_erdos/1977-27.pdf#page=29)

Start with $`a_1=1`$. At step $`t`$ take the least integer above $`a_{t-1}`$ for which the sums over nonempty intervals in the new list are all different. Put $`B_0=0`$, $`B_t=\sum_{r=1}^t a_r`$ and $`d_t=a_t-a_{t-1}`$, using $`a_0=0`$.

**Theorem.** The greedy sequence satisfies

```math
\sum_{n\le X}\frac{a_n}{n^4}=O(\log\log X).
```

In particular, for each $`\eta>0`$ the indices with $`a_n\ge\eta n^3`$ have logarithmic density zero. Moreover,

```math
a_n=o(n^3)\quad\Longleftrightarrow\quad d_n=o(n^3).
```

Every jump $`d_n>n^2`$ requires $`B_{n-1}\le 2n^3`$. The pointwise question reduces to excluding individual cubic jumps from such prefixes. We do not exclude them here.

The main estimate is stronger than needed for the average. Define

```math
s=s(N)=\max\{t\le N:B_{t-1}\le 2N^3\}.
```

Then

```math
a_N-a_s\ll N^{20/7}. \qquad (1)
```

It follows that $`a_n=O(n^{20/7})`$ along an infinite subsequence. If $`a_n/n^2\to\infty`$ then this bound holds for all $`n`$.

## Rejection witnesses

For $`a_{t-1}\lt x\lt a_t`$ an integer, the new mark $`Y=B_{t-1}+x`$ fails. Two intervals ending at the new mark cannot tie because all terms are positive. Canceling any common part of a new interval and an old one leaves a witness

```math
Y=B_j+B_k-B_i,\qquad 0\le i\lt j\le k\lt t. \qquad (2)
```

In fact the old block is $`(i,j]`$ and the new one consists of the terms in $`(k,t-1]`$ followed by $`x`$. Adjacent intervals are allowed. At each step there are only finitely many forbidden choices. Choose one witness per rejected integer, keeping the same choice throughout the proof. Each triple determines $`Y`$, hence the unique $`t`$ with $`B_{t-1}\lt Y\lt B_t`$, and then $`x`$. This already gives $`a_N\le N+N^3`$.

If $`t>s`$, (2) gives $`2B_k\ge Y>2N^3`$, so $`a_k>N^2`$. Fix $`i,j,t`$. The possible values of $`B_k`$ are in an interval of length $`d_t`$ and successive eligible ones are more than $`N^2`$ apart. There are at most $`N(N-1)/2`$ choices for $`i,j`$. Thus

```math
d_t-1\le\frac{N(N-1)}2\left(1+\frac{d_t}{N^2}\right).
```

This gives $`d_t\le N^2`$ for $`N\ge2`$, by rearranging. Taking $`N=t`$ also gives the asserted necessary condition for a large jump.

## Bounding the rejections after the crossing

Count only $`s\lt t\le N`$. At most $`N^{5/2}`$ rejected integers are smaller than $`U=N^{5/2}`$. If any larger ones occur, let $`r`$ be the first index with $`a_r\ge U`$.

**Small earlier endpoint.** If $`a_j\le N^2`$, then $`B_{t-1}-B_k\lt B_j\le N^3`$. When $`k\ge r`$ this implies $`t-k\le 1+N^3/U`$. For fixed $`i,j`$ and $`L=t-k`$, at most one rejection is possible. Indeed

```math
x=B_j-B_i-(B_{t-1}-B_{t-L})
```

is nonincreasing as $`t`$ increases, whereas the rejection intervals are strictly ordered. When $`k\lt r`$ we have $`t\ge r`$ and $`(t-r)U\le N^3`$, leaving at most $`1+N^3/U`$ possible steps, each with at most $`N^2`$ rejections. Both counts together are $`O(N^{5/2})`$.

**Two nearby witnesses.** Keep the remaining triples, so $`a_k\ge a_j>N^2`$. Put $`H=\lceil N^{1/7}\rceil`$. In each line with $`i,k`$ fixed, mark a triple as exceptional if there is no other remaining triple on that line with $`j`$ increased by between 1 and $`H`$. There are at most $`1+N/H`$ exceptional triples on a line by spacing. Do the same with $`i,j`$ fixed and $`k`$ increased, using the same original collection of remaining triples for both tests. The union costs $`O(N^3/H)`$.

For a nonexceptional triple, take one forward neighbor in each direction. Denote the changing coordinate by $`z`$ (either $`j`$ or $`k`$), its increase by $`q\in[1,H]`$, and the other rejection by $`t',x',Y'`$. We have

```math
Y'-Y=B_{z+q}-B_z>N^2 .
```

Since $`Y`$ increases and the rejection interval at $`t`$ has length at most $`N^2`$, we have $`p=t'-t\ge1`$. Also $`p\le q`$. If $`t+q\le N`$ this follows from $`Y\lt B_t`$ and $`B_{z+q}-B_z\le B_{t+q}-B_t`$, and otherwise it is automatic. Hence

```math
\frac{B_{z+q}-B_z}{p}
=\frac{a_t+\cdots+a_{t+p-1}}p+\frac{x'-x}{p}.
```

The first term lies between $`x`$ and $`a_{t+p-1}`$. The second is positive and at most $`(a_{t+p}-a_{t-1})/p`$. All jumps from $`t`$ through $`t+p`$ are at most $`N^2`$. In particular each of the two centers on the left is within $`W=3HN^2`$ of $`x`$.

**Counting the common locations.** Make a list of centers for all $`z,q,p`$ with $`1\le p\le q\le H`$ and $`0\le z\le N-q`$, retaining multiplicities. Divide the real line into half-open bins of integer width $`W`$. For each bin $`I`$, let $`L_I`$ count list entries in it and its two immediate neighbors combined. Then $`\sum_I L_I=O(NH^2)`$. A rejected integer in $`I`$ from a nonexceptional triple determines two eligible list entries, one with coordinate $`j`$ and one with coordinate $`k`$. Their labels give $`j,k`$, leaving at most $`N`$ choices of $`i`$, and (2) determines the rejection. There are also at most $`W`$ integers in the bin. The total is at most

```math
\sum_I\min(W,NL_I^2)
\le\sqrt{WN}\sum_I L_I
\ll N^{5/2}H^{5/2}.
```

Including the accepted terms, the total after $`s`$ is $`O(N+N^{5/2}+N^3/H+N^{5/2}H^{5/2})`$. This proves (1).

## Consequences

If $`a_n/n^2\to\infty`$, then $`B_{n-1}/n^3\to\infty`$ by summing the last half of the terms, whence $`s(N)=o(N)`$. Iterating (1) with $`s(N)\le N/2`$ for large $`N`$ gives the uniform $`O(N^{20/7})`$ bound. Otherwise $`a_n=O(n^2)`$ on some infinite subsequence.

If $`a_N\ge\eta N^3`$ for arbitrarily large $`N`$, then $`a_s\ge\eta N^3/2`$ for those large $`N`$. Let $`h`$ be the first index with $`a_h\ge\eta N^3/4`$. Since $`B_{s-1}\le2N^3`$, we have $`s-h\le8/\eta`$. The sum of the jumps from $`h`$ through $`s`$ is at least $`\eta N^3/4`$. Some $`d_t`$ in this bounded list is therefore $`\ge c_\eta N^3\ge c_\eta t^3`$ for a positive constant $`c_\eta`$, with $`t`$ necessarily unbounded. The reverse implication follows from $`d_t\le a_t`$.

For the logarithmic estimate it suffices by monotonicity to bound the sum of $`a_N/N^3`$ over powers of two $`N\le 2X`$. The terms with $`a_N\lt N^{5/2}`$ have bounded total. Starting from dyadic indices at least 4, take the first remaining one $`P`$ and group with it all dyadic indices up to $`P^{5/4}`$. Repeat beyond the group. The number of groups is $`O(\log\log X)`$ because each new starting point exceeds the previous one raised to $`5/4`$.

For $`P\le N\le P^{5/4}`$, the inequality $`(s-P)_+ a_P\le B_{s-1}\le2N^3`$ implies $`s\le P+2N^3/P^{5/2}`$. Using (1) and the elementary cubic estimate on $`a_s`$ gives

```math
\frac{a_N}{N^3}\ll N^{-1/7}
+\left(\frac{P}{N}\right)^3
+\left(\frac{N}{P^{5/4}}\right)^6 .
```

Each of these three terms has bounded sum on the dyadic group by a geometric series. This proves the theorem.
