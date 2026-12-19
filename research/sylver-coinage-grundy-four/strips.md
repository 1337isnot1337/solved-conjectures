# A finite test at fixed even coin and finite level

Use the [notation for the values](coverage.md). For each $k$ let $R_k$ be the set of nonnegative integers that **do not** occur as $T(i,k)$ for any $i\ge1$. The finite values available from $(4,b_k)$ are 2, the finite $B_t$ with $t\lt k$, and the complement of $R_k$. Its other moves give $\omega$ and any infinite $B_t$ with $t\lt k$. Thus $B_k$ is finite exactly when

```math
R_k\setminus\bigl(\{2\}\cup\{B_t:t\lt k\}\bigr)
\ne\varnothing .
\tag{2}
```

In that case $B_k$ is the least element of this difference. If the first infinite $B_k$ exists, it equals $\omega+1$, contradicting the proposed value of $G(4)$. Conversely, if all $B_k$ are finite then only the reply 2 has infinite value, so [finite coverage](coverage.md) gives $G(4)=\omega+1$.

More precisely, let $d$ be the order type of the set of $k$ failing (2), so $d$ is finite or $\omega$. The infinite $B_k$ in order are $\omega+1,\omega+2,\ldots$ by the same mex rule. Hence

```math
G(4)=\omega+1+d .
```

This is ordinal addition, giving $\omega\cdot2$ when $d=\omega$.

## Which values recur far out on a fixed strip?

For fixed $k$, a particular $r$ can occur at most twice as $T(i,k)$, once for each parity, by absorption. Thus $T(i,k)$ eventually exceeds any fixed finite bound. For $r\in R_k$ other than 2, take $i$ sufficiently large. A move to $r$ from $(4,a_i,b_k)$ cannot be 2, which gives $i$, or 3, which gives 2. Nor can it be an even coin $b_t$ for $t\lt k$, since all finitely many $T(i,t)$ eventually exceed $r$. A smaller coin of the same odd class gives another $T$ on the same level $k$, again impossible.

The move must therefore give $F(i,j,k)=r$ for an opposite-parity label $j$ with

```math
\lvert i-j\rvert\le 2k+1 .
```

The upper bound on $j$ follows by legality and parity. The lower bound follows since $i\ge j+2k+3$ would give $T(j,k)$. Conversely if $r=T(p,k)$, then all positions $F(i,j,k)$ with both labels sufficiently large can move to this value by adjoining $a_p$, so their values differ from $r$.

In particular $`R_k\setminus\{2\}`$ has size at most $2k+2$. Otherwise apply the preceding argument simultaneously to $2k+3$ of its elements at a single sufficiently large $i$. There are only $2k+2$ possible partners. Each missing value other than 2 occupies one place in every sufficiently late row, uniquely since distinct legal $j$ give distinct option values. This gives a sufficient condition for (2), namely more than $k$ such values. We have no uniform proof of that lower bound.

## Deciding membership of a fixed integer in a fixed set

For any integers $K,M\ge0$, one can determine **all** $R_k\cap[0,M]$ for $k\le K$ by a terminating procedure. Represent every value above $M$ by the same symbol. Computing a mex in this truncated alphabet is exact up to the cutoff since a larger option cannot affect which of $0,\ldots,M$ are present.

Process rows $i=1,2,\ldots$. For $0\le k\le K$ use $k'=\min(k,i)$, since $b_i=2a_i$. Compute in increasing $k'$ the entries

```math
F(i,i+2a+1,k'),\qquad 0\le a\le k'+1,
```

in increasing $a$. The final entry is $T(i,k)$ by absorption. Any greater $a$ would give the same entry. Up to that endpoint the least representatives of the three nonzero classes are the two odd coins and $b_{k'}$. In particular these stored positions have the following options.

1. The moves 2 and 3 give $i$ and either 1 or 2, respectively, as in the [proof](coverage.md).
2. Lowering the larger odd label to one still above $i$ gives an earlier entry in the same layer. Lowering it to $i-d$ with $d$ odd gives an earlier row with offset $(d-1)/2$.
3. Lowering the smaller odd label to $i-d$ with $d$ even gives an earlier row with offset $a+d/2$.
4. Lowering the even index to $t\lt k'$ gives an earlier layer at the same offset.

In each lookup use the last entry when the offset would be too large. These rules also handle the final entry itself, at which the largest odd coin is already generated. All smaller coins in that class remain available.

For any earlier row $p\le i-(2K+3)$, the odd label difference is at least $2K+3$, so both types of lookup in an earlier row return the terminal $T(p,k')$. Every such $p$ occurs, in one type or the other according to parity. Thus the following finite data suffice once $i>\max(2K+3,M)$.

* Store the previous $2K+2$ rows in full, truncated at $M$.
* For each $k\le K$ store the set of terminal values at most $M$ on all preceding rows no longer in the window.
* Store the parity of $i$.

The move 2 now always gives the overflow symbol and 3 gives 2, truncated if necessary. The state determines the next row and the next state. Eventually a state repeats, and the entire future in the truncated alphabet repeats with it. No previously unseen terminal at most $M$ can then appear. This decides the asserted finite list. It does not bound the first element of the difference in (2) uniformly in $k$.

## Reproducible check

Run the [standard-library checker](check.py) from this directory.

```sh
python3 -I -B check.py
```

For $K=11$ and $M=18$ it compares the entire states before rows 1,213 and 2,653 and verifies equality. It finds the following values for the **infinite** positions.

| Second coin | 6 | 10 | 14 | 18 | 22 | 26 | 30 | 34 | 38 | 42 | 46 | 50 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Grundy ordinal | 0 | 1 | 4 | 6 | 7 | 10 | 11 | 12 | 13 | 15 | 17 | 18 |

For the first 28 rows a second calculation uses direct moves on the three least positive representatives, closing under sums after each move. It evaluates 1,970 distinct finite positions and agrees with every truncated entry compared. The [finite coverage theorem](coverage.md) needs no computation.
