# Sparse signed pair designs and a positivity obstruction

A signed pair design of order $n$ assigns integer weights to permutations of $n$ letters. For every prescribed bijection on two distinct inputs, the sum of the weights extending it must equal one. Positive solutions give the graphs of the non-axis lines of an affine plane. The [previous construction](integer-permutations.md) established integer feasibility even when each permutation has at most two agreements with a prescribed permutation. Here the total absolute weight can also be kept cubic. A second result bounds the agreements that any solution with negative weight must exhibit.

## Insertion construction

Let $D_{n,t}$ cover each prescribed bijection on $t$ inputs with weight one. For $n=t$ take every permutation with coefficient one. For $t=1$ use the $n$ rows of a Latin square, viewed as matchings between its row and column indices by taking the cells of each symbol. Write $\iota g$ for the extension fixing a new letter, and $I_a g$ for the insertion replacing the arrow from $a$ to $g(a)$ by two arrows through the new letter. Extend both operations linearly. For $t\ge2$ set
```math
D_{n+1,t}=\iota D_{n,t}-(n-t)\iota D_{n,t-1}+\sum_a I_a D_{n,t-1}.
```

For an old constraint on $t$ inputs, the insertion preserves it at exactly $n-t$ positions of each permutation satisfying it. An unsatisfied old constraint cannot become satisfied. Thus the last two terms cancel there. A constraint fixing the new letter is covered $n-t+1$ times by the first term, by summing over the allowed choices of one further old image, and $-(n-t)$ times by the second. If just the new input occurs, the preimage of its desired output specifies the insertion position. If just the new output occurs, its specified preimage gives that position. In each case the remaining $t-1$ old prescriptions have total weight one. If both occur in different arrows, contract those arrows through the new letter. They prescribe one old arrow and the insertion position, giving $t-1$ prescriptions again. This proves the recursion. The increase in total absolute weight is at most $(2n-t)$ times the absolute weight at $(n,t-1)$. Summing in $n$ gives $O_t(n^{2t-1})$ by induction from the linear bound at strength one.

For strength two and final order $N\ge4$, mark the successor permutation on the letters $0,\ldots,N-1$, with wraparound. At every core order $k\ge3$, take a Latin square with distinct diagonal entries. For odd $k$ use the half-sum of its row and column modulo $k$. For even $k$, start from the odd square of order $k-1$. The cells with column one past the row cyclically form a transversal disjoint from its diagonal. In each such cell replace its symbol by the new symbol and copy the displaced symbol to its row in the new column and its column in the new row. Put the new symbol in the corner. Every row and column still contains each symbol once, and the diagonal is still a transversal. Shift all columns cyclically by one, so each symbol matching hits the local successor mark exactly once.

Every word appearing in the recursion at strength two is now an extension by fixed letters of a base word, a symbol matching, or a symbol matching with one insertion. Fixed tail letters give no global hits. On an old core the global marked edges form a subset of the local marked edges. The inserted arrows can both be global hits only in the last insertion, at $a=k-1$ with $g(a)=0$ and $k=N-1$. This consumes the matching's unique local hit. Otherwise at most one hit is added. Core orders at most three extended by fixed letters have at most two hits on the global successor. Hence every support word has at most two hits, at total absolute weight $O(N^3)$. Relabeling outputs gives any prescribed mark.

## A signed matching analogue

In the [abstract hyperoval equations](fractional-completion.md), let $E_m$ cover every pair of disjoint edges of the complete graph on $m$ vertices with total weight one by perfect matchings, for even $m\ge4$. Start with the three perfect matchings at four vertices. Take a one-factorization $T_m$, for instance the round-robin schedule. Adjoin vertices $u,v$. Extend each matching by $uv$, denoting this by $\iota$. For every oriented edge $ab$ of each factor $M$, take the matching $B_{ab}M$ replacing $ab$ by $ua,vb$. Set
```math
E_{m+2}=\iota\big(E_m-(m-4)T_m\big)+\sum_{M\in T_m}\ \sum_{ab\ {\rm oriented\ in}\ M} B_{ab}M .
```

A pair of old edges in the same factor survives exactly $m-4$ oriented breaks. If they are in different factors no break contributes. The pair consisting of $uv$ and an old edge has weight $(m-3)-(m-4)=1$, since the one-edge marginal of $E_m$ equals $m-3$ by fixing a vertex outside that edge and summing over its partners. For $ua,vb$ there is one factor containing $ab$, in the required orientation. For $ua$ and an old edge disjoint from it, choose the factor containing the old edge and break at $a$ in the required orientation. The same count works for $vb$. The absolute-weight increase is $O(m^2)$ per stage, hence the final weight is $O(m^3)$. This solves the signed equations only. A hyperoval in a plane has further incidence requirements. [Matching interpretation, Polster, §2](https://ajc.maths.uq.edu.au/pdf/16/ocr-ajc-v16-p29.pdf)

## An agreement bound for negative coefficients

Cancel identical permutations with opposite weights and expand the absolute integer weights as copies. Let $f(g,h)$ count the agreements of two permutations. If there is any negative copy, some positive copy $g$ satisfies
```math
\sum_{h\ {\rm negative}}(f(g,h)-1)^2\ \ge\ n/7 .
```
In particular, if there are $u$ negative copies and cross-agreements are bounded by $K\ge1$, then $7u\max(1,(K-1)^2)\ge n$. With one negative copy and $n>7$, some positive permutation agrees with it in at least $1+\sqrt{n/7}$ places.

For the proof work in the real space of matrices with row and column sums zero, of dimension $d=(n-1)^2$. Represent $g$ by its permutation matrix minus the all-ones matrix divided by $n$. The columns of $U$ and $V$ are these vectors for the positive and negative copies respectively, in orthonormal coordinates. Two columns have scalar product $f(g,h)-1$. The one-cell marginal is $n-1$, and the two-cell marginal for different rows and columns is one. Consequently
```math
UU^\top-VV^\top=nI_d.
```
Indeed for a centered test matrix $X$, the diagonal terms in the quadratic form contribute $`(n-1)\|X\|^2`$ and the different-row, different-column sum contributes $`\|X\|^2`$, by the zero row and column sums.

Write $M=nI-U^\top U$. This is integral with diagonal one. It has a negative eigenvalue when $V$ is nonempty, since the top eigenvalue of $UU^\top=nI+VV^\top$ then exceeds $n$. The matrix
```math
Z=U^\top V(nI+V^\top V)^{-1}V^\top U
```
is positive semidefinite. The inverse formula for $UU^\top$ gives $M+Z=n(I-U^\top(UU^\top)^{-1}U)$, a nonnegative multiple of an orthogonal projection. Also $Z_{gg}$ is at most the sum of squared cross scalar products for $g$ divided by $n$.

It remains to show that any integral symmetric matrix $M$ with diagonal one and a negative eigenvalue requires $\max_i Z_{ii}\ge1/7$ for such a correction. A positive semidefinite $Z$ satisfies $`x^\top Zx\le(\max_i Z_{ii})\|x\|_1^2`$. If an off-diagonal entry has magnitude at least two, choose a two-coordinate sign vector to give $`-x^\top Mx/\|x\|_1^2\ge1/2`$. Otherwise view the nonzero off-diagonals as signed edges. A component that is not a clique contains an induced path on three vertices. Switching coordinate signs makes both path edges positive. The vector with value three at its center and minus two at the ends gives ratio $7/49$. In a clique a triangle with negative sign product can be switched to all negative edges, giving ratio $1/3$ on the all-ones vector. If no such triangle occurs, switching by the signs at one vertex makes the entire clique all ones. All components would then be positive semidefinite. This proves the bound. The matrix constant is sharp: for the three-vertex positive path with center first, add $ss^\top/7$ with $s=(1,-1,-1)^\top$. The resulting matrix has eigenvalues $0,1,17/7$. Sharpness for permutation designs is open.

## What small negative mass leaves behind

For $1\le u=o(\sqrt n)$ negative copies, deleting $O((u^2+u)n)$ positive copies leaves disjoint families of parallel lines in the permutation grid. More precisely, the remaining words fall into at most $n-1+2u$ classes; within a class every pair has zero agreements, and across classes every pair has one.

Write $E_g$ for the left side of the agreement bound. Summing over positive copies gives
```math
\sum_g E_g=n\,u(n-1)+\mathop{\mathrm{tr}}\big((V^\top V)^2\big)\le (u+u^2)n^2 .
```
Discard copies with $E_g\ge n/7$. This costs at most $7(u+u^2)n$ copies. On the remaining indices the preceding matrix argument applies to every principal submatrix with correction diagonal strictly less than $1/7$. Therefore the restricted $M$ breaks into signed all-ones clique blocks. The number of blocks is its rank, at most $n-1+2u$: the rank of $M+Z$ is the number of positive copies minus $d$, namely $n-1+u$, and the rank of $Z$ is at most $u$.

In each block, words on the same sign side are disjoint and opposite-side words agree twice. A twice-covered pair of cells must occur on a negative word by the pair equations. For a fixed word $g$ the two cells it shares with each opposite-side word are disjoint as these opposite-side words vary. The number of cells of $g$ lying on any negative word is at most
```math
\sum_{h\ {\rm negative}} f(g,h)\le u+\sqrt{u E_g}.
```
If both sides are nonempty, each side thus has size at most $(u+\sqrt{un/7})/2$. A mixed block has size $o(n)$, whereas any single-sign block has size at most $n$. There are at most $n-1+2u$ blocks, and the deficit from giving each of those slots $n$ words is $O((u^2+u)n)$ by the deletion count. Each mixed block uses at least $n/2$ of that deficit for large $n$. Discarding all mixed blocks therefore costs at most another $O((u^2+u)n)$ words. This gives the claimed partial classes. The estimate does not complete the missing lines or produce a plane.

The [finite checker](check_signed_sparsity.py) verifies the pair counts, marked support, matching recursion, and the sharp three-vertex correction exactly in the ranges printed by the script.
