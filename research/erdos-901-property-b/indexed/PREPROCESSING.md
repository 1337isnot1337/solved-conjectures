# Trading record count for preprocessing time

OpenAI Codex and Cinna Davis, 26 December 2026

This corollary uses the table lemma and geometry of *A construction for Property B with polynomial-time access to each edge*. For any fixed $`\gamma>4/5`$ one can retain polynomial-size tables, polynomial time per indexed edge and $`2^k k^{O_\gamma(1)}`$ records while computing the tables in $`2^{O_\gamma(k^\gamma)}`$ bit operations. The number of vertices is $`\Theta(k^2)`$. The construction also covers every prescribed half-set with these guarantees. This tradeoff gives numerical exponents for the record count. The common-palette construction allows any fixed positive setup exponent with an unspecified polynomial overhead.

More precisely, fix an integer $`r\ge2`$ giving the number of tables. Write

```math
\delta=\frac{4}{5-3/2^r},\qquad
 \beta_j=\delta(1-2^{j-1-r})\quad (1\le j\le r),\qquad
 \beta_0=1,\qquad x_j=\beta_{j-1}-\beta_j.
```

All $`x_j`$ are positive. The preprocessing time is $`2^{k^{\delta+o(1)}}`$. For two colors the record count is at most

```math
2^k k^{2+\delta(2r-1+2^{1-r})+o(1)}.
```

For half-sets add $`\delta`$ to the exponent of $`k`$. For example, two tables give $`\delta=16/17`$ and two-color exponent $`90/17`$. With three tables the corresponding quantities are $`32/37`$ and $`242/37`$. Taking $`r`$ large enough that $`\delta\lt\gamma`$ gives the assertion above.

## Construction

Use the constants $`h=\lceil\log_2 k\rceil`$, $`p=k^4`$, $`C=10^6`$, $`G=16`$, $`B_0=10^8`$ from the table lemma. Set $`w_0=k`$, $`t_j=\lfloor k^{x_j}\rfloor`$ and divide

```math
w_{j-1}=t_j w_j+f_j,\qquad 0\le f_j\lt t_j.
```

Then $`w_j\sim k^{\beta_j}`$. Let $`d`$ be the least power of two at least $`k^\delta h`$, and $`P_1=m`$ the least power of two at least $`k^2/d`$. Use the original affine planes and the same arrangement rule, with $`a=t_1`$ and $`b=w_1`$. Set

```math
\rho_1=\lceil d h^{12}/a^2\rceil,\quad
 D_1=\lceil B_0\rho_1 a^2/d\rceil,\quad M_1=P_1\rho_1.
```

For $`2\le j\le r`$, let $`P_j`$ be the least power of two at least $`w_j/h^8`$. Put

```math
\rho_j=w_j h^{20},\qquad
 M_j=P_j\rho_j,\qquad
 T_j=M_{j-1}/P_j,\qquad
 D_j=\left\lceil B_0\rho_j t_j^2(D_{j-1}+1)/T_j\right\rceil.
```

For large $`k`$ we have $`d\mid m`$ and $`P_j\mid P_{j-1}`$ for every $`j\ge2`$, since the latter power of two has strictly larger exponent.

With constants depending on $`r`$ we obtain

```math
M_j=\Theta(w_j^2 h^{12}),\qquad
 D_j=\Theta(h^{12}),\qquad
 T_j=\Theta(t_j^2 w_j h^{20})\quad(j\ge2).
```

Indeed $`md=\Theta(k^2)`$ and $`k/a\sim w_1`$, giving the first two estimates at $`j=1`$. At each subsequent step divide $`M_{j-1}`$ by $`P_j`$ to obtain the third estimate. Substituting it in the degree bound proves the second by induction, and $`P_j\rho_j`$ gives the first. In particular $`T_j/(t_j^2 w_j(D_{j-1}+1))`$ tends to infinity.

For the first table use the two-color or the half-set parameters of the companion proof with the new $`a,b,d,m,\rho_1,D_1`$ and extension size $`f_1`$. The estimates needed for the cubic argument and the exceptional case follow from $`1+3x_1=2\delta`$. In particular,

```math
\frac{b a^4}{d^2}=O(h^{-2}),\quad \frac{a^2}{d}=o(1),
 \quad b/d=o(1),\quad b a/d^2=o(1).
```

For $`m_*=\lceil10ka/d\rceil`$ we have $`m_*=o(d/a)`$ and $`m_*\log k=o(k/a)`$ since $`2x_1\lt\delta`$. Trimming therefore leaves the required surplus. The lost exceptional contributions multiplied by $`b`$ are $`O(bm_* a^2/(md))=o(1)`$ and $`O(bm_*a^3/(md^2))=o(1)`$. Thus some arrangement and first table list yield $`M_1`$ marked slots for the target, with maximum conflict degree $`D_1`$ and no conflicts across the $`P_1`$ columns.

For each later table use the second-table rule with

```math
(V,q,t,f,w,\rho,D,D')=(pT_j,p,t_j,f_j,w_j,\rho_j,D_{j-1},D_j).
```

Group whole preceding blocks into $`P_j`$ blocks of $`P_{j-1}/P_j`$ each. No previous conflicts cross the new block boundaries. A block containing at least $`\lceil T_j(1+2/t_j)\rceil`$ marks can be covered directly on this many marks by $`O((E_j+1)p^{w_{j-1}})`$ choices, with $`E_j=100 T_j(D_{j-1}+1)h`$. This uses $`w_{j-1}(D_{j-1}+1)/T_j=o(1/t_j)`$ as in the dense-block argument. In this branch stop the upward construction and retrieve the witnesses in previous tables.

Otherwise the counts of marks average $`T_j`$ when exactly $`M_{j-1}`$ marks are retained. The mean parameter $`g`$ is at least $`1-2/w_j`$. The table lemma yields a common list with at least $`M_j`$ marks and maximum conflict degree $`D_j`$. Again keep exactly $`M_j`$. The new conflicts are confined to the $`P_j`$ blocks because each witness uses only slots from its own block. At this step the two numerical requirements for the concentration proof remain valid. Indeed $`\rho_j\le w_j^2`$ eventually for all $`j`$, $`\rho_1=k^{\beta_1/2+o(1)}`$, and $`\rho_j=k^{\beta_j+o(1)}`$ for $`j>1`$. Each $`\beta_j\lt1`$, so $`O(\rho_j G^2/p)=o(k^{-2})`$, and $`\mu\Pr(\text{discard})+\sqrt{\mu\Pr(\text{discard})}=o(\rho_j/w_j)`$. The first and later degree estimates use the same coefficient $`B_0`$ and all output degrees grow faster than $`h`$. In the estimate for discarded rows one can use $`w_j\le k`$ and $`\rho_j\ge1`$, since the probability is $`o(k^{-2})`$. The table proof consequently gives (1) with the indicated parameters.

At the last stage a uniform $`w_r`$-subset of $`pM_r`$ positions hits any marked graph with probability at least

```math
p^{-w_r}\exp(-w_r^2(D_r+1)/M_r)\ge c_r p^{-w_r}
```

for a positive constant $`c_r`$, by the product argument. One may compute the exact rational product as a lower bound. There are at most $`2^{E_{r+1}}`$ targets with $`E_{r+1}=100 M_r(D_r+1)h`$. Use the same greedy batches. On each downward step replace the chosen $`w_j`$ slots by their bases and one extension at the first slot. The full-witness test ensures $`w_{j-1}`$ distinct compatible positions. Repeat until the $`k`$ points are obtained.

## Complexity

The equalities

```math
2\beta_{j-1}-\beta_j=\delta\quad(2\le j\le r),\qquad
 2\beta_r=\delta
```

give $`E_j=k^{\delta+o(1)}`$ at every stage including the first and last. All local seeds have bit lengths $`O((1+\max_j t_j)h^3)`$, apart from greedy batches whose lengths in bits for one seed are $`O((1+w_1)h)`$, with constants depending on $`r`$. Each exponent $`x_j`$ and $`\beta_1`$ is strictly below $`\delta`$. The target enumeration and row selection therefore take $`2^{k^{\delta+o(1)}}`$ bit operations. The polynomial storage of the chosen seeds and the indexed decoding bound remain valid for the fixed number of layers.

The first list count has exponent $`\delta+2\beta_1-\beta_1/2=2`$. For $`j\ge2`$ the list count has exponent $`\delta+\beta_j=2\beta_{j-1}`$. A dense branch at level $`j`$ has prefactor $`P_j(E_j+1)`$ of the same exponent, omitting all later prefactors. The last greedy cover contributes exponent $`2\beta_r`$. Since $`B_j^{w_j}H_j p^{w_j}\le O(h)e^{C+1} q_j^{w_{j-1}}`$ with $`q_1=2`$ and $`q_j=p`$ otherwise, the terms exponential in $`w_j`$ cancel down the layers and leave $`2^k`$. The remaining exponent for two colors is

```math
\delta+2+2\sum_{j=1}^r\beta_j
 =2+\delta(2r-1+2^{1-r}).
```

The half-set arrangements contribute an additional $`\delta`$. This proves the claims.
