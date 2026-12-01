# A reduction uniform over subexponential progression steps

Suppose a strategy for Erdős 483 tries to find an arithmetic progression and discard one colour from its pairwise distances at bounded density cost. The following reduction addresses *any* prescribed subexponential bound on the step. It applies even to families attaining the unrestricted asymptotic growth rate.

Let $T=T(k)\ge1$ be integers with $\log(2T)=o(k)$. There are Schur-free colourings of $[1,N]$ with $N\ge S(k)$ using $K=k+O(\sqrt{k}+\log(2T))$ colours. There is a bound $Q\le k^{O(1)}(2T)^4$ such that for **every** progression of step $e\le T$ with $n\ge Q$ vertices in $[0,N]$, and **every** colour, any subset avoiding that colour in its pairwise distances has size at most $nK^{-1/50}$. The implicit constants are absolute. A superexponential counterexample exists if and only if it exists within families satisfying this property, for the prescribed $T$. The forward implication follows from $K/k\to1$. The reverse implication just uses that the new colourings are Schur-free.

The construction below replaces the common multiple of all steps in the [first reduction](every-colour.md). Its size instead depends polynomially on the number of steps.

## Partition of residues

Use $t=\lfloor k^{1/8}\rfloor$ and the graph labels $u_j\in[0,M]$ from the [distance graph construction](README.md). Write $D$ for their positive edge differences and $s=|D|$. We have $M=O(t^7)$, $s\le t^2$, and $\alpha(H)/|V(H)|=O(t^{-1/5})$. Choose a prime $P$ between $U$ and $2U$, where

```math
U=100(M+1)(s+1)^3(T+1)^2 .
```

In particular $P>3M$ and $P>T$. The set $D$ remains sum-free in the prime field, has distinct nonzero elements there, and contains no pair summing to zero.

As before take $N=P S(k)$. The multiples of $P$ receive the $k$ original colours by their quotient. This time partition the nonzero residues into **intervals** $B$ of size at most $w=\lfloor P/(16(s+1)^2)\rfloor$. First split the lower half by the dyadic intervals $[2^j,2^{j+1}-1]$, and take the negatives of these blocks on the upper half. Each block is sum-free modulo $P$: within the lower half there is no wrap and the sum exceeds the maximum of its dyadic interval. Intersect these blocks with an interval partition of mesh $w$ along $[1,P-1]$. The total number of pieces is $O(\log P+s^2)$ by counting endpoints of the two partitions. Give each piece its own colour. This gives the required bound on $K$.

For a fixed piece $B$, choose a nonzero multiplier $v$ so that $B\cup vD$ is sum-free modulo $P$. Require $vD$ to miss $B+B$ and $B-B$, and $B$ to miss $v(D+D)$ and $v(D-D)$. The first pair excludes at most $4sw$ multipliers because $B$ is an interval. The second pair excludes at most $2s^2w$ multipliers, as $0\notin B$. Together these exclude fewer than $P-1$. The multiplier works for all steps assigned to this colour.

## Placing the copies for an original colour

A starting class supported on multiples of $P$ needs a different precaution. For each step $e\le T$ choose a nonzero field multiplier $v_e$. We can arrange that the union of all $v_eD$ in the field is sum-free, its pieces are disjoint, and it contains no opposite pair.

To see this, let $A$ be the union of earlier pieces, with $a=|A|\le Ts$. Exclude multipliers for which $vD$ meets $A$, $-A$, $A+A$ or $A-A$, or for which $A$ meets $v(D+D)$ or $v(D-D)$. The total number excluded is at most

```math
s(2a+2a^2)+2s^2a\lt P-1 .
```

Zero coefficients in the last condition cannot produce a member of $A$. Each new piece on its own is sum-free with no opposite pair. The exclusions give the induction. The disjointness ensures that two actual reserved integers of the same original colour cannot have the same residue, provided that each piece is used once and contains just one representative per element. This last detail prevents a difference between two new integers from equalling a positive old multiple of $P$.

For each pair (colour, step $e$), select a positive integer $h$ divisible by $e$ and congruent to its chosen multiplier modulo $P$. Reserve the integers $hD$ for that colour. By the Chinese remainder theorem the possible $h$ form a class modulo $eP$. There are at most $KT s^2$ forbidden integer values of $h$ arising from an overlap with an already reserved set, since each equality $hd=y$ forbids at most one $h$. One can therefore take all $h\le (KT s^2+2)TP$. Put $Q=M(KT s^2+2)TP$. The choice of $P$, $K=O(k)$ and the bounds on $s,M$ give $Q\le k^{O(1)}(2T)^4$ for sufficiently large $k$. In particular $Q<N$, since $S(k)\ge 2^k-1$.

Reassign each reserved point to its designated colour. In a fresh colour every remaining or reserved point projects into the sum-free set $B\cup vD$. In an original colour, the old multiples of $P$ form a Schur-free class. One new point cannot form a triple with two old points. Two new points cannot sum to a multiple of $P$ or differ by a positive multiple of $P$, by the opposite-pair and distinct-residue properties. Three new points would project to a triple in the sum-free union of pieces. Thus all new classes satisfy the original rule, including repeated summands.

For a progression with step $e$ use the reserved copy for that particular step and colour. Its labels, in progression indices, have span at most $Q/e$. The translation count from the [first reduction](every-colour.md) bounds the independent fraction by $(1+Q/(en))\alpha(H)/|V(H)|$. For $n\ge Q$ this is $O(k^{-1/40})\le K^{-1/50}$ for large $k$, as claimed.

## Where this leaves a positive proof

The obstruction uses distances in $[1,Q]$. An upper-bound argument may discard some distances and control how large a vertex set they support. In fact let $E\subset[1,N]$ be any set of exceptions. For each colour $A_i$, let $F_i$ be the distance graph for $A_i\setminus E$, and let $b(E)$ be the largest number of vertices in $[0,N]$ whose pairwise positive differences all belong to $E$. Normalized fractional colourings and independent sampling across the $F_i$ give the exact inequality

```math
N+1\le b(E)\prod_i\chi_f(F_i).
```

Indeed each joint intersection has at most $b(E)$ vertices. Thus it would suffice to bound the product exponentially while finding an $E$ with $b(E)\le (N+1)^{1-\delta}$ for an absolute $\delta>0$. Counting from a least vertex gives $b(E)\le |E|+1$, although a dense exception set can also have small $b(E)$. The placement theorem controls individual colours and progressions; it does not supply this exceptional set for arbitrary colourings.
