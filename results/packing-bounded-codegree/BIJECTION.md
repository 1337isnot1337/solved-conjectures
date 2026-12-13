# The middle range by a random partial bijection

This proves [Theorem 1](PROOF.md) when $`D^{20/19}\le n\lt 2D^5`$. Here $`F`$ has maximum degree at most $`D`$, every triple has at most $`t`$ common neighbors, and $`H`$ has maximum degree at most

```math
 L=10^{-14} n\log D/D .
```

We take $`D`$ sufficiently large in terms of $`t`$. We use $`H`$ for rows and $`F`$ for columns. This direction makes a particular local second moment available. For each column $`z`$, put $`c(z,w)=|N_F(z)\cap N_F(w)|`$, including $`w=z`$. Then

```math
 \sum_w c(z,w)\le D^2,\qquad
 \sum_w \binom{c(z,w)}3\le t\binom D3,\qquad
 \sum_w c(z,w)^2=O_t(D^{5/2}).
```

The middle inequality counts triples in $`N_F(z)`$. It bounds the third moment by $`O_t(D^3)`$ using the first bound for terms below three. Apply Cauchy–Schwarz to the first and third moments.

## 1. Balancing a square array

We recall the fractional matching argument from the [triangle-free packing proof](https://github.com/1337isnot1337/solved-conjectures/blob/be454a8d3bb770575fd87cf1db951fccd922e254/research/abss-triangle-free-packing/COMPLETION.md), with rows and columns interchanged. Suppose a nonnegative array $`W`$ of order $`u`$ has every row and column mean at least $`0.9`$ and satisfies

```math
 \frac1u\sum_k\left(\frac1u\sum_z W_{iz}W_{kz}-1\right)_+\le 0.01
 \quad\text{for every row }i .
```

Then there exists a doubly stochastic matrix $`M`$ with $`M_{iz}\le16 W_{iz}/u`$. Indeed for sets of rows and columns of relative sizes $`a,b`$ their total weight divided by $`u^2`$ is at most $`\sqrt{b(a^2+0.01a)}`$, by squaring column totals over the rows and using Cauchy–Schwarz. If $`a+b>1`$ and $`a\le1/2`$, subtract the bound for the complementary columns from the full mass of the rows to get at least $`a(0.9-\sqrt{0.51})`$. If $`a>1/2`$, subtract the bound for the complementary rows from the full mass of the columns. Here $`1-a\le\min\{1/2,b\}`$, giving at least $`b(0.9-\sqrt{0.51})`$. Thus the capacities $`16W_{iz}/u`$ across these sets sum to at least $`u(a+b-1)`$. These are precisely the cut conditions for unit supply and demand, so max-flow min-cut gives $`M`$.

## 2. Quantities to maintain

After $`s`$ assignments write $`A,B`$ for the remaining rows and columns and $`u=n-s`$ for their common size. Each remaining row $`i`$ has a list $`S_i\subseteq B`$ of allowed columns. Initially all entries are allowed. We stop with $`u=\lceil\rho n\rceil`$, where

```math
 \rho=D^{-0.001},\qquad
 \varepsilon=D^{-0.01},\qquad
 \theta=64 LD/n^2,\qquad p=p_s=(1-\theta)^s .
```

In particular $`p\ge D^{-0.0001}`$, since $`(1-\theta)^n\ge\exp(-2n\theta)`$. We have $`L\ge D^{0.05}`$ for large $`D`$. Call distinct rows $`i,k`$ ordinary if their original common neighborhood in $`H`$ has size at most $`L D^{-0.04}`$. Each row has at most $`L D^{0.04}`$ other exceptional partners, by the first moment of codegrees in $`H`$.

We require the following bounds at every step. All row or column degrees refer to the indicated remaining sets. The first and third lines of the display test every original vertex where the expression makes sense.

```math
\begin{aligned}
 |N_H(i)\cap A|&\le(1+\varepsilon)Lu/n,
 & |N_F(z)\cap B|&\le(1+\varepsilon)Du/n,
\\ |S_i|&=(1\pm\varepsilon)pu,
 & |\{i\in A:z\in S_i\}|&=(1\pm\varepsilon)pu\quad(z\in B),
\\ |S_i\cap N_F(z)|&\le(1+\varepsilon)pDu/n,
\\ |S_i\cap S_k|&\le(1+\varepsilon)p^2 u\quad(i,k\text{ ordinary}).
\end{aligned}
```

Lists are tested only for remaining rows. The notation $`1\pm\varepsilon`$ denotes the whole indicated interval. The initial state satisfies the bounds. At any such state the balancing lemma applies to the list indicator matrix divided by $`p`$. Indeed ordinary rows contribute at most $`\varepsilon`$ in the positive-part test, and the other terms, including the diagonal, contribute at most

```math
 \frac{1+LD^{0.04}}{up^2}=o(\varepsilon).
```

## 3. One step

Take $`M`$ as in Section 1. Choose a row $`j`$ uniformly from $`A`$, then choose $`w`$ according to row $`j`$ of $`M`$. Assign $`j`$ to $`w`$. Both marginals are uniform. The support condition ensures the assignment respects the past.

An entry $`iz`$ is struck if $`ij\in E(H)`$ and $`zw\in E(F)`$. Write $`h_{iz}`$ for the conditional probability of a strike, given the state before choosing the pair. For each fixed $`j`$ the conditional probability of $`w\in N_F(z)`$ is at most

```math
 \frac{16}{pu}|S_j\cap N_F(z)|\le32D/n .
```

Thus $`h_{iz}\le (2L/n)(32D/n)=\theta`$. Delete struck entries. For every other present entry, independently given the chosen pair, delete it with probability

```math
 r_{iz}=\frac{\theta-h_{iz}}{1-h_{iz}}\le\theta .
```

This equalization uses the idea of [Yu, Theorem 1](https://aixiv.online/abs/2612.00130). Each entry has deletion probability exactly $`\theta`$ before we restrict the matrix to the remaining indices. Remove row $`j`$ and column $`w`$. Even if a test index leaves, evaluate its last update on the old domain with only the **summed** indices restricted. For instance the last update of the list of $`j`$ still removes column $`w`$, and the last update for column $`w`$ removes row $`j`$. Stop tracking such a test afterwards. This convention avoids conditioning on the survival of fixed indices.

## 4. Conditional means

Normalize each test count $`X_s`$ by the main term $`a_s`$ on its right in Section 2, omitting $`1\pm\varepsilon`$. Thus $`Z_s=X_s/a_s`$ has target one or an upper bound near one. In all cases

```math
 a_s=R p_s^b u/n,\qquad b\in\{0,1,2\},
```

where the respective initial scales $`R`$ are $`L,D,n,n,D,n`$ in display order. We use $`a_s\ge R D^{-0.002}`$ through the stopping size. Denote conditional expectation before the step by $`\mathbb E_s`$.

- For either residual degree the normalization gives zero drift, by the uniform marginals.
- In a single-list test the removal of its summation index has probability $`1/u`$ and precludes a strike, since both graphs are loopless. Thus the retention probability for an individual entry is

```math
 1-\theta-1/u+r_{iz}/u
 =(1-\theta)(1-1/u)+(r_{iz}-\theta)/u .
```

This holds for a row, a column or a row restricted to a fixed neighborhood. While the bounds hold, the absolute conditional drift of $`Z_s`$ is at most $`4\theta/u`$.

- For an ordinary pair of rows, a joint strike at one common column has probability at most
  $`(LD^{-0.04}/u)(32D/n)`$. The remaining ways to delete both entries by strikes or coins have probability at most $`3\theta^2`$. Removing the column precludes strikes and interacts with the two coin deletions with probability at most $`2\theta/u`$ in total. Inclusion-exclusion bounds the conditional probability of retaining both entries in the sum by

```math
 (1-\theta)^2(1-1/u)
 +O\!\left(\theta D^{-0.04}/\rho+\theta^2+\theta/u\right).
```

Consequently the same big-oh expression bounds the upward drift of the normalized pair test. In every case the accumulated drift in each required direction is $`o(\varepsilon)`$, since $`n\theta=O(\log D)`$ and $`u\ge\rho n`$.

## 5. Concentration, including large codegrees

We give the details as some of the neighborhood counts can drop a large fraction in one step. For any one test, take martingale differences from revealing the chosen pair first and the independent coins one at a time, for the next normalized count $`Z_{s+1}`$. Their sum over that step is $`Z_{s+1}-\mathbb E_s Z_{s+1}`$. For a row-pair test one can reveal the two coins for a common column together. Stop all tests after the first failure of any required bound. Pad stopped processes with zero differences.

A coin group changes the count by at most one and has conditional variance at most $`2\theta`$ before normalization. There are at most $`R`$ such groups relevant to a test per step. The total conditional variance from coins, after normalization and over all steps, is therefore $`O(D^{0.004}n\theta/R)`$.

Here are bounds for the pair exposure. For the counting estimates work first in unnormalized units. Given the pair, let $`Y`$ count terms lost to removal of a summation index or to strikes, before coins. The conditional expected loss after also averaging over coins is between $`Y`$ and $`Y+2\theta R`$. Hence the pair-exposure variance is at most $`2\mathbb E_s Y^2+8\theta^2 R^2`$. In upper-tail tests a positive fluctuation at this exposure is at most $`\mathbb E_s Y+2\theta R`$. The following estimates sum the variances over at most $`n`$ steps, multiplying by at most $`D^{0.004}/R^2`$ for normalization.

1. For a residual degree $`Y`$ is an indicator of mean at most $`R/u`$, with no coins. The resulting sum is $`O(D^{0.004}/(\rho R))`$.
2. For a full row or an ordinary row pair, $`Y\le 1+2D`$. For a column, $`Y\le 1+L`$. In each of these tests $`\mathbb E_sY\le1+2\theta n`$ by summing deletion probabilities. Thus the sum is at most

```math
 O\!\left(D^{0.004}\left(\frac{(1+D+L)(1+n\theta)}{n}+n\theta^2\right)\right).
```

3. For the local test $`S_i\cap N_F(z)`$, deletion of the chosen column has probability at most $`D/u`$. The number of struck entries is at most $`c(z,w)`$ if $`j`$ is a neighbor of $`i`$, and zero otherwise. The probability of such a row choice is at most $`2L/n`$, and conditional on that row each column has probability at most $`16/(pu)`$. By the moment bound at the start,

```math
 \mathbb E_sY^2\le 2D/u+O_t\!\left(\frac{L D^{5/2}}{npu}\right).
```

The normalized variance sum is at most

```math
 O_t\!\left(D^{0.004}
 \left(\frac{1}{\rho D}+
 \frac{L D^{1/2}}{n p_{\min}\rho}+ n\theta^2\right)\right),
 \qquad p_{\min}=D^{-0.0001}.
```

Here $`\mathbb E_sY\le D/u+\theta D`$. We need only an upper-tail bound for this test. In particular a large downward jump need not be truncated or excluded.

Combining the bounds, each normalized martingale in a required direction has total conditional variance at most $`D^{-0.035}`$ for sufficiently large $`D`$. Indeed $`D/n\le D^{-1/19}`$, $`L/n=10^{-14}\log D/D`$ and $`L\ge D^{0.05}`$. Every increment in the required direction is also at most $`D^{-0.035}`$. For coins and residual degrees use $`D^{0.002}/R`$. For full rows, columns and ordinary pairs use $`D^{0.002}(1+2D+L+2\theta n)/n`$. For a local upper tail use $`D^{0.002}(1/u+3\theta)`$.

For clarity, if centered conditional increments are bounded above by $`v=D^{-0.035}`$ and the sum of their conditional variances is at most $`v`$, the probability that their sum exceeds $`\varepsilon/2`$ is at most $`\exp(-\varepsilon^2/(16v))`$. Take $`\lambda=\varepsilon/(4v)`$ and use $`e^x\le1+x+x^2`$ for $`x\le1`$. Exponentiating the partial sum times $`\lambda`$ minus the running conditional variance sum times $`\lambda^2`$ gives a nonnegative supermartingale of initial value one. Markov's inequality gives the claim. Apply it to the stopped increments at each prefix. There are $`O(n^3)`$ test-prefix pairs, polynomial in $`D`$. Since the accumulated drift is $`o(\varepsilon)`$, a union bound gives positive probability of reaching the stopping size with all required bounds intact.

## 6. Completing the bijection

At the stopping size apply Section 1 again. The resulting doubly stochastic matrix gives a perfect matching on the allowed entries by Hall's theorem. We show that the matching can be chosen conflict-free.

First observe that if $`I,J`$ are any remaining row and column sets of sizes at least $`pu/4`$, then there are at least $`p|I||J|/2`$ allowed pairs between them. Put $`f_z=|\{i\in I:z\in S_i\}|`$. Expanding the square, using the lower row bound for the linear term and separating the exceptional pairs and diagonal, gives

```math
 \sum_{z\in B}(f_z-p|I|)^2
 \le 3\varepsilon p^2 u|I|^2+u|I|(1+LD^{0.04})
 =o(p^2 |I|^2 |J|).
```

For the last estimate use $`\varepsilon/p=o(1)`$ and $`(1+LD^{0.04})/(p^4u)=o(1)`$. Cauchy–Schwarz on $`J`$ proves the observation.

Choose an allowed bijection $`f`$ with fewest conflicts among remaining rows. Temporarily delete an allowed pair $`(i,z)`$ if some remaining neighbor $`k`$ of $`i`$ has $`f(k)`$ adjacent to $`z`$. The number deleted in any row or column is at most the product of the remaining maximum degrees, at most $`4LD(u/n)^2=o(p^2u)`$ since $`u/n\sim\rho`$. Each remaining graph has maximum degree $`o(p^2u)`$ as well.

If $`x`$ is an endpoint of a conflict, put $`y=f(x)`$. Let $`I`$ consist of the rows $`j`$ such that $`(x,f(j))`$ survives these deletions. Let $`J`$ consist of the columns $`f(k)`$ such that $`(k,y)`$ survives. Exclude $`x`$ and its remaining neighbors from both row choices $`j,k`$. Still $`|I|,|J|\ge pu/4`$. By the observation, we can find an allowed pair $`(j,f(k))`$ between these sets that survives and has $`j\ne k`$ with $`jk`$ a nonedge. Indeed the exclusions per row are $`o(p^2u)`$, less than $`p|J|/2`$.

Reassign $`x,j,k`$ to $`f(j),f(k),y`$, respectively. They are pairwise nonadjacent in $`H`$, and the surviving entries cannot conflict with unchanged assignments. This removes the conflict at $`x`$ and creates none. Minimality proves the desired completion.
