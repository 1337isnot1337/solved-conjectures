# The consecutive-two digraph of a prime cycle

For an odd prime $`p`$ and $`x\in\mathbb F_p^\times`$, draw the two directed edges $`a\to xa`$ and $`a\to xa+1`$ at every residue. This is the **consecutive-two digraph** $`G(2,p,x,0)`$. It is also the directed Schreier graph of the two affine permutations. At $`x=2`$ it is the generalized binary de Bruijn digraph. [Du, Hsu, Ngo and Peck, definition of consecutive-$`d`$ digraphs](https://doi.org/10.1016/S0012-365X%2802%2900436-3)

Let $`S_j(x)`$ be the set of binary sums on the powers $`1,x,\ldots,x^{j-1}`$, let $`Y_j=|S_j(x)|`$, and put $`S_0=\{0\}`$. Following all words of $`j`$ edge choices from $`a`$ gives precisely the set $`x^ja+S_j(x)`$ of endpoints. If $`B_t(a)`$ is the directed ball of radius $`t`$, then

```math
\min_a |B_t(a)|=|B_t(0)|=Y_t,\qquad
Y_t\le |B_t(a)|\le \min\!\left(p,\sum_{j=0}^tY_j\right).
```

At zero, the loop allows every shorter word to be padded. At any vertex there are $`Y_t`$ endpoints at time $`t`$. Thus the original subset-sum question at $`t=\lceil\log_2 p\rceil`$ asks how large the smallest directed ball is at that radius.

The outward vertex boundary of the ball at zero has size $`r_j=|(xS_j+1)\setminus xS_j|=Y_{j+1}-Y_j`$. This is the number of runs of $`xS_j`$ in the common-predecessor cycle below when $`xS_j`$ is a proper subset, and is zero once it is full. Put $`u_j=r_j/Y_j`$. Since $`0\le u_j\le1`$,

```math
(\ln2)\sum_{j=0}^{t-1}u_j
\le \ln Y_t=\sum_{j=0}^{t-1}\ln(1+u_j)
\le \sum_{j=0}^{t-1}u_j .
```

If $`\ln Y_t\ge ct`$, at least $`ct/2`$ of the first $`t`$ balls have $`u_j\ge c/2`$. Conversely if $`u_j\ge a>0`$ on at least $`bt`$ of them, then $`Y_t\ge(1+a)^{bt}`$. Thus positive exponential growth asks for a positive boundary fraction at a positive fraction of radii along this one sequence of balls.

## Recovering the multiplier from the unlabelled graph

Join two distinct vertices in an auxiliary undirected graph when they have a common predecessor. The resulting edges are exactly the pairs $`\{u,u+1\}`$ because $`xa`$ runs through all residues. They form a cycle of length $`p`$. Any directed isomorphism from the graph at $`x`$ to the graph at $`y`$ preserves this cycle, hence acts by $`a\mapsto\epsilon a+b`$ with $`\epsilon=\pm1`$. The means in $`\mathbb F_p`$ of the two outneighbors, after transporting the first graph and in the second graph, must agree. This gives

```math
\epsilon xa+b+\epsilon/2=y(\epsilon a+b)+1/2
\qquad\text{for every }a .
```

Comparing coefficients gives $`x=y`$. The identity gives the converse. For $`x\ne1`$ the only other automorphism is $`a\mapsto (1-x)^{-1}-a`$, interchanging the two vertices with loops. The multiplier can therefore be recovered even when the digit labels and the root have been erased.

## Reaching a random target at several lengths

Suppose $`t`$ is smaller than the multiplicative order of $`x`$. Choose a start $`a`$ and a target $`b`$ independently and uniformly. Let $`N`$ count the lengths $`0\le j\le t`$ at which a directed walk from $`a`$ reaches $`b`$. The length indicators are pairwise independent. Indeed the event at length $`j`$ is $`b-x^ja\in S_j`$, and for distinct $`j,k`$ the map $`(a,b)\mapsto(b-x^ja,b-x^ka)`$ is an invertible linear map of $`\mathbb F_p^2`$. In particular, putting $`q_j=Y_j/p`$ and $`M=\sum_{j=0}^t q_j`$, one has

```math
\mathbb E N=M,\qquad
\mathbb E N^2=M+M^2-\sum_{j=0}^t q_j^2,\qquad
\frac{M^2}{M+M^2-\sum_{j=0}^t q_j^2}
\le \Pr\big(\mathrm{dist}(a,b)\le t\big)\le\min(1,M).
```

The bounds follow by Cauchy–Schwarz and the union bound. In particular the reachable fraction of ordered pairs is $`M+O(M^2)`$ when $`M\to0`$ and tends to one whenever $`M\to\infty`$.

## Two primitive generators at the same prime

At $`p=1019`$, both $`2`$ and $`152`$ have order $`1018=2\cdot509`$. Each has $`509`$th power $`-1`$, and their squares are $`4`$ and $`686`$. Exact iteration of $`S_{j+1}=x S_j+\{0,1\}`$ from $`S_0=\{0\}`$ gives the following ball sizes.

| Multiplier | 0 steps | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1019 |
| 152 | 1 | 2 | 4 | 8 | 14 | 24 | 38 | 59 | 90 | 134 | 196 |

At the second multiplier the relation $`152^3+152^2\equiv1\bmod 1019`$ already creates collisions at width four. The two fair transition operators have identical eigenvalue lists, as all primitive multipliers do at a fixed prime. Moreover every word of length $`j`$ acts as an affine map with a unique fixed point whenever $`x^j\ne1`$, so the total number of closed directed walks is exactly $`2^j`$ at every such length. The directed balls record the loss of distinct endpoints directly. [Eigenvalues and finite-time singular values of the same walks](one-singular-value-identifies-a-high-order-binary-affine-walk.md)
