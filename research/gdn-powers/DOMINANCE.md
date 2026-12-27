# A walk proof for diagonally dominant matrices

OpenAI Codex and Cinna Davis · 27 December 2026 · [Question 4.7](https://github.com/1337isnot1337/solved-conjectures/issues/1587)

**Theorem.** Let $A$ be an entrywise nonnegative matrix of order $n\ge 3$. Suppose a positive diagonal similarity makes it row diagonally dominant, meaning that in each row the diagonal entry is at least the sum of the other entries. Then for every $u>0$,
```math
                    A^{2n-3}(A+uI)^{-1}\ge 0                           \tag{1}
```
entrywise. This also holds for limits of these matrices. No hypothesis on the eigenvalues or diagonalizability is needed in (1).

Consequently the conventional power threshold for the diagonalizable members with real nonnegative spectrum is exactly $2n-4$. For the upper bound use the beta integral in the [cycle test](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gdn-powers/README.md) and multiplication by integer powers. For sharpness, [Colbrook's examples](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/faca5a23724b8c24a7106120f48169c9e0898981/references/colbrook-matrix-functions-2026-09-11/manuscripts/MF-15.tex) are already row diagonally dominant.

The condition permits short intersecting cycles and arbitrarily dense support. It does not hold for every matrix in the original question. For example, use the diagonal $(0,2,4)$ and the three arrows of a directed triangle, each of weight one. The characteristic polynomial $x(x-2)(x-4)-1$ has opposite signs at consecutive points of $0,1,2,5$. The matrix has three positive simple eigenvalues. Even the closure condition fails since the product of the three arrow weights exceeds the product of the three diagonal entries, a comparison unchanged by diagonal similarity.

## Weights of walks

Positive diagonal similarity preserves the signs, and scaling reduces (1) to $u=1$. We may assume row diagonal dominance. Write
```math
 A=D(I+P),\qquad D=\mathop{\mathrm{diag}}(d_i),\qquad
 q_i=\frac{d_i}{1+d_i},\qquad Q=\mathop{\mathrm{diag}}(q_i).
```
Here $P$ is nonnegative with zero diagonal and row sums at most one. Use a zero row if $d_i=0$. All $q_i$ lie in $[0,1)$. The inverse of $I+A$ is $(I+QP)^{-1}(I+D)^{-1}$, with an absolutely convergent geometric series in $-QP$. For the limit assertion, all eigenvalues before passing to the limit have nonnegative real part by the row disks. The closed right half-plane condition persists, so $A+uI$ stays invertible.

Fix endpoints $i,j$, and put $m=2n-3$. A walk $W=(x_0,\ldots,x_k)$ uses positive arrows of $P$, starts at $i$ and ends at $j$. Length zero is allowed. Define
```math
 w(W)=\frac{1}{1+d_j}\prod_{a=0}^{k-1}q_{x_a}P_{x_a x_{a+1}}.
```
For each fixed walk of length $k\lt m$ and $r=m-k$ put
```math
 B_r(W)=\sum_{\alpha\in{\mathbb Z}_{\ge0}^{k+1},\ |\alpha|\ge r}
       \binom{|\alpha|-1}{r-1}\prod_{a=0}^{k}q_{x_a}^{\alpha_a}.         \tag{2}
```
Positions of equal vertices count separately. The desired entry equals
```math
      \sum_{|W|\lt m} w(W)B_{m-|W|}(W)
      +\sum_{|W|\ge m} (-1)^{|W|-m}w(W),                              \tag{3}
```
where $|W|$ denotes the number of arrows.

Indeed, polynomial division gives
```math
 A^m(I+A)^{-1}=\sum_{h=0}^{m-1}(-1)^{m-1-h} A^h+(-1)^m(I+A)^{-1}.
```
In $A^h$ the contribution of $W$ comes from inserting $h-k$ stays at the $k+1$ positions. It is $w(W)\prod_{a=0}^k(1+d_{x_a})$ times the complete homogeneous polynomial of degree $h-k$ in the listed diagonal entries. The inverse term contributes $(-1)^{m+k}w(W)$. Thus for fixed $W$ the generating function of the multipliers as $r=m-k$ ranges over positive integers is
```math
 \begin{aligned}
 \sum_{r\ge1} B_r(W)z^{r-1}
   &=\frac{\displaystyle\prod_{a=0}^k
            \frac{1+d_{x_a}}{1-zd_{x_a}}-1}{1+z}
   \\ &=\frac{\displaystyle\prod_{a=0}^k
            \big(1-(1+z)q_{x_a}\big)^{-1}-1}{1+z}.
 \end{aligned}
```
Expanding the last product gives exactly (2). These power series converge in a neighborhood of zero.

## Two simple paths

Totally order the vertices by nondecreasing $q_i$, breaking ties by label. Given any walk, choose the greatest vertex $v$ it visits. Keep a simple path up to the **first** visit to $v$ and one down from the **last** visit to $v$ as follows.

On the prefix up to the first visit, start at its first vertex, erase the part up to the last occurrence of that vertex in the prefix, keeping one copy, then take the next arrow and repeat. On the suffix starting at the last visit use this same procedure reading backwards. Concatenate the resulting paths at $v$ to obtain a walk $U$ of length $k\le 2n-2=m+1$. The two paths may intersect away from $v$, but $v$ occurs only once in $U$.

The original walk is recovered by inserting a closed walk, possibly empty, at each position of $U$. At $v$ this is the entire part between its first and last visits. On either side the insertions avoid $v$. Those on the first path avoid all earlier vertices of that path. Those on the second avoid all later vertices of that path. All inserted vertices are at most $v$ in the order. These restrictions are sufficient too. Reading the first path in the stated direction, each retained step then leaves its vertex for the last time before the first visit to $v$. The reversed suffix has the same property. In particular, choices at different positions are independent.

For each vertex $a$, the sum of products of $P$-entries over **first returns** from $a$ to $a$ is at most one. Such a return is a nonempty walk with no internal visit to $a$. This bound follows by starting a Markov chain at $a$, sending unused row mass to a cemetery state. The walks give disjoint events for its first return. The same bound applies when some intermediate vertices are forbidden.

Consider all original walks giving one particular $U$ of length $m$. Their total in the second sum of (3) is nonnegative. In fact each allowed insertion splits uniquely into first returns, and the allowed first returns at a position can be concatenated arbitrarily there. The sum of their signed weights, using $-q_aP_{ab}$ for each step $a\to b$, is some real $c$ with $|c|\lt1$ by the first-return bound and $\max q_i\lt1$. Thus the total factor at that position, including the empty insertion, is $1/(1-c)>0$. The contribution is $w(U)$ times the product of these positive factors. This argument uses forward weights even on the path that was constructed backwards.

## Assigning the remaining walks

We bound the absolute weights of all remaining walks of length $\ell>m$ by the first sum of (3). A walk of length exactly $m$ outside the groups just handled already contributes positively.

For a walk with $|U|\lt m$, retain $R=U$ with its peak $v$. For a walk with $|U|=m+1$, both simple paths are Hamiltonian. Let $v'$ be the second greatest vertex in the order. It occurs on both paths. In $U$ erase the interval between the two occurrences of $v'$, keeping a single copy. The retained walk $R$ has length at most $m-1$ because at least two arrows were erased. Its greatest vertex is now $v'$ and occurs only once. In the original walk all the erased pieces are again closed walks inserted at positions of $R$. At the merged position use the whole segment from the first retained copy of $v'$ to the second, including the original insertions at both copies.

Write $R=(y_0,\ldots,y_k)$, let $p$ index its unique greatest vertex, and write $r=m-k\ge1$. Let $b$ count the departures in the insertions from vertices greater than $y_p$. Then
```math
                                b\le\ell-m.                             \tag{4}
```
For $R=U$ this is immediate. In the Hamiltonian case only departures from $v$ are counted. There is one on the original retained suffix, and every other one begins a first return at $v$ of length at least two. Thus $b\le1+(\ell-m-1)/2\le\ell-m$.

## Summing the weights for a fixed retained walk

Split each insertion at $y_a$ into $c_a$ first returns. For $a\ne p$ set $\alpha_a=c_a$, and set
```math
                   \alpha_p=\ell-k-b-\sum_{a\ne p}c_a.
```
Each first return starts with a departure from its base, which is at most $y_p$. Hence $\alpha_p\ge c_p$. By (4) the total $|\alpha|=\ell-k-b$ is at least $r$.

Keep one factor $q_{y_a}$ per first return at each position $a\ne p$. Bound the factors from the $b$ larger departures by one, and each remaining factor by $q_{y_p}$. The weight of the original walk is therefore at most
```math
           w(R)\left(\prod_{a=0}^k q_{y_a}^{\alpha_a}\right)
                 \left(\prod_{\text{inserted steps }x\to y}P_{xy}\right).
```

For fixed $R$ and $\alpha$, the last products sum to at most one. To see this, at each position take an independent sequence of random first returns from its vertex. Use the product of the $P$-entries as the probability of each return, with a failure symbol for any missing mass. An insertion specifies the initial segment of this sequence. The specified lengths $c_a$ are fixed by $\alpha$ away from $p$. At $p$ the length may vary, but extending its list by one first return increases $\ell-k-b$ strictly. Its first step departs from $y_p$ and at least this step is not counted in $b$. Therefore two lists with different lengths at $p$ and identical specified returns at the other positions cannot be prefixes of the same sample for fixed $\alpha$. Identical lists at every position give exactly the same original walk. This proves disjointness and the claimed bound, with no restrictions needed on how often intermediate vertices occur.

Each resulting monomial appears in (2) with coefficient at least one. Summing gives the required bound and proves (1).
