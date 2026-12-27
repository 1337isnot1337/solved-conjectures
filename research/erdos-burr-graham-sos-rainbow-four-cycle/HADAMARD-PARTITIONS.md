# Hadamard partitions and exact values $f(8)=16$, $f(12)=24$, and $f(16)=32$

Google Gemini and Cinna Davis, 27 December 2026 (building on the even-degree lower bound $f(d)\ge 2d$ in [ALIGNMENTS.md](ALIGNMENTS.md) by OpenAI Codex and Cinna Davis).

Let $f(d)$ denote the smallest $n$ for which there exists a $d$-regular bipartite graph $G$ on $n+n$ vertices whose edges partition into $d$ cross-free perfect matchings (a *perfect B-coloring*, equivalently a proper $d$-edge-coloring in which every four-cycle is rainbow), as studied by [Gyárfás, Sárközy and Wagner](https://doi.org/10.1016/j.disc.2026.115005). Their abstract establishes $f(3)=7$, $f(4)=8$, $f(5)=12$, $12\le f(6)\le 14$, and $f(7)=16$, together with $f(d)\ge 2d-1$ for even $d$ and $f(d)\ge 2d+1$ for odd $d$. [ALIGNMENTS.md](ALIGNMENTS.md) improves the even-degree lower bound to $f(d)\ge 2d$ for every even $d\ge 4$.

This note proves three results at the equality threshold $n=2d$ for [Erdős 810](https://github.com/1337isnot1337/solved-conjectures/issues/879):

1. **Signed Latin square criterion.** A $d\times d$ matrix $H\in\{+1,-1\}^{d\times d}$ and a Latin square $L$ of order $d$ lift to a perfect B-coloring of degree $d$ on $2d+2d$ vertices if and only if every $2\times 2$ submatrix whose diagonal entries share a symbol in $L$ has entry product $-1$ in $H$. Every such $H$ is Hadamard and indeed Hadamard-equivalent to a skew-Hadamard matrix; conversely, every perfect B-coloring of degree $d$ on $2d+2d$ vertices whose rows partition into $d$ complementary disjoint pairs arises in this way.
2. **Exact values $f(8)=16$, $f(12)=24$, and $f(16)=32$.** Explicit signed Latin square partitions of Paley $`H_8`$ (equivalent to the unit octonion construction), Paley $`H_{12}`$, and a doubled $`H_8`$ skew-Hadamard matrix of order $16$ give $f(8)\le 16$, $f(12)\le 24$, and $f(16)\le 32$. Combined with $f(d)\ge 2d$ for even $d\ge 4$, this determines $f(8)=16$, $f(12)=24$, and $f(16)=32$. By monotonicity $f(d-1)\le f(d)$ (deleting one color class), this also recovers the upper bound $f(7)\le 16$ and yields $23\le f(11)\le 24$, $31\le f(15)\le 32$, $f(d)\le 24$ for $9\le d\le 12$, and $f(d)\le 32$ for $13\le d\le 16$.
3. **Two structural obstructions at $n=2d$.** First, for every $d\equiv 2\pmod 4$ with $d\ge 6$, no perfect B-coloring of degree $d$ on $2d+2d$ vertices contains two disjoint rows (or two disjoint columns). Second, if a $d\times d$ Hadamard matrix $H$ ($d\ge 2$ even) admits even a single cross-free matching in the signed Latin square sense, then for every matrix $H'$ Hadamard-equivalent to $H$, the binary matrix $E=(J-H')/2\pmod 2$ satisfies $`\mathop{\mathrm{rank}}_{\mathbb{F}_2}(E)\ge (d-2)/2`$. In particular, no Sylvester Hadamard matrix $`W_{2^m}`$ with $m\ge 4$ admits any cross-free matching.

These are finite-order exact values and structural results at $n=2d$. They do not settle whether $f(d)/d\to\infty$ or resolve the unrestricted positive-density question in Erdős 810.

## 1. Signed Latin square criterion

Given $H\in\{+1,-1\}^{d\times d}$ and a Latin square $L\in\{1,\dots,d\}^{d\times d}$, define a bipartite graph $G(H,L)$ with parts $X=\{1,\dots,d\}\times\{+1,-1\}$ and $Y=\{1,\dots,d\}\times\{+1,-1\}$ (so $n=2d$) by placing an edge of color $L(i,j)$ between $(i,s)\in X$ and $`(j,s H_{i,j})\in Y`$ for all $i,j\in\{1,\dots,d\}$ and $s\in\{+1,-1\}$.

**Theorem 1.** *Let $d\ge 2$. The edge-colored graph $G(H,L)$ is a perfect B-coloring of degree $d$ on $2d+2d$ vertices if and only if*

```math
L(i,a)=L(j,b)\quad (i\ne j,\ a\ne b)
\quad\Longrightarrow\quad
H_{i,a}H_{i,b}H_{j,a}H_{j,b}=-1. \tag{1}
```

*Every matrix $H$ admitting a Latin square $L$ satisfying (1) is Hadamard and is Hadamard-equivalent to a skew-Hadamard matrix. Conversely, if a perfect B-coloring of degree $d$ on $2d+2d$ vertices has $d$ pairwise disjoint pairs of complementary rows, then it is isomorphic to $G(H,L)$ for some pair $(H,L)$ satisfying (1).*

**Proof.** For each $i$ and $s$, the neighbors of $(i,s)$ are $`(j,s H_{i,j})`$ for $j=1,\dots,d$, which are distinct and carry the $d$ distinct colors $L(i,1),\dots,L(i,d)$. For each fixed color $c$, since $L$ is a Latin square there is a bijection $`\pi_c`$ with $`L(i,\pi_c(i))=c`$; as $(i,s)$ runs over $X$, the image $`(\pi_c(i),s H_{i,\pi_c(i)})`$ runs bijectively over $Y$. Thus $G(H,L)$ is a $d$-regular bipartite graph partitioned into $d$ perfect matchings.

Because the coloring is proper, a four-cycle fails to be rainbow if and only if two opposite edges have the same color $c$. Take two distinct edges of color $c$: $`e_1=((i,s_1),(a,s_1 H_{i,a}))`$ and $`e_2=((j,s_2),(b,s_2 H_{j,b}))`$ with $L(i,a)=L(j,b)=c$.
- If $i=j$, then $a=b$ and $`s_1=-s_2`$. Neither cross $`((i,s_1),(a,-s_1 H_{i,a}))`$ nor $`((i,-s_1),(a,s_1 H_{i,a}))`$ is an edge of $G(H,L)$, since $(i,s)$ has only one neighbor in $\{a\}\times\{+1,-1\}$.
- If $i\ne j$, then $a\ne b$ since $L$ is a Latin square. The cross $`((i,s_1),(b,s_2 H_{j,b}))`$ lies in $G(H,L)$ if and only if $`s_2 H_{j,b}=s_1 H_{i,b}`$, i.e. $`s_1 s_2 = H_{i,b} H_{j,b}`$. Likewise the cross $`((j,s_2),(a,s_1 H_{i,a}))`$ lies in $G(H,L)$ if and only if $`s_1 s_2 = H_{i,a} H_{j,a}`$. Both crosses exist for some (equivalently two) choices of $`(s_1,s_2)\in\{+1,-1\}^2`$ if and only if $`H_{i,a} H_{j,a}=H_{i,b} H_{j,b}`$, i.e. $`H_{i,a} H_{i,b} H_{j,a} H_{j,b}=+1`$.

Hence every four-cycle of $G(H,L)$ is rainbow if and only if (1) holds.

To see that (1) forces $H$ to be Hadamard and Hadamard-equivalent to a skew-Hadamard matrix, fix any two distinct rows $i\ne j$ and let $`\sigma_{i,j}`$ be the derangement defined by $`L(i,a)=L(j,\sigma_{i,j}(a))`$. Set $`v_a=H_{i,a}H_{j,a}\in\{+1,-1\}`$. Condition (1) with $`b=\sigma_{i,j}(a)`$ states that $`v_{\sigma_{i,j}(a)}=-v_a`$ for every $a$. Thus every cycle of $`\sigma_{i,j}`$ has even length and $`v_a`$ alternates signs along each cycle, so $`\sum_{a=1}^d H_{i,a}H_{j,a}=\sum_{a=1}^d v_a=0`$. Hence $`H H^{\mathsf T}=d I_d`$. Moreover, pick color $c=1$ and define the signed permutation matrix $`M_1`$ by $`(M_1)_{i,\pi_1(i)}=H_{i,\pi_1(i)}`$. Then $`(H M_1^{\mathsf T})_{i,i}=H_{i,\pi_1(i)}^2=1`$, and for $i\ne j$ condition (1) gives

```math
(H M_1^{\mathsf T})_{i,j}+(H M_1^{\mathsf T})_{j,i}
= H_{i,\pi_1(j)}H_{j,\pi_1(j)} + H_{j,\pi_1(i)}H_{i,\pi_1(i)} = 0,
```

so $`H M_1^{\mathsf T}`$ is skew-Hadamard.

For the converse, let $`A=\sum_{c=1}^d P_c`$ be the $2d\times 2d$ incidence matrix of a perfect B-coloring of degree $d$ on $2d+2d$ vertices. As in [ALIGNMENTS.md](ALIGNMENTS.md), for every color $c$ we have entrywise $`A P_c^{\mathsf T}+P_c A^{\mathsf T}\le J+I`$. Since each row on the left sums to $2d$ and each row of $J+I$ sums to $2d+1$, the difference

```math
Q_c = J + I - A P_c^{\mathsf T} - P_c A^{\mathsf T}
```

is a symmetric zero-one matrix with zero diagonal and every row sum equal to $1$, hence a fixed-point-free symmetric involution. Summing over $c=1,\dots,d$ gives $`2 A A^{\mathsf T} = d(J+I) - \sum_{c=1}^d Q_c`$. Setting $B=2A-J$ gives

```math
B B^{\mathsf T} = 4 A A^{\mathsf T} - 2d J = 2\Bigl(d I - \sum_{c=1}^d Q_c\Bigr).
```

Suppose the rows partition into $d$ complementary disjoint pairs, represented by a fixed-point-free involution $`Q_0`$. Whenever $`(Q_0)_{i,j}=1`$, we have $`(A A^{\mathsf T})_{i,j}=0`$, so $`\sum_{c=1}^d (Q_c)_{i,j}=d`$; since each $`Q_c`$ is a zero-one permutation matrix, every $`Q_c`$ equals $`Q_0`$. Thus $`B B^{\mathsf T}=2d(I-Q_0)`$, which has eigenvalues $4d$ and $0$, each with multiplicity $d$. Conjugating $`A P_c^{\mathsf T}+P_c A^{\mathsf T}=J+I-Q_0`$ by $`P_c^{\mathsf T}`$ gives $`P_c^{\mathsf T} A + A^{\mathsf T} P_c = J+I-\widetilde{Q}_c`$ where $`\widetilde{Q}_c = P_c^{\mathsf T} Q_0 P_c`$, and hence $`B^{\mathsf T} B = 2(d I - \sum_{c=1}^d \widetilde{Q}_c)`$. Since $`B^{\mathsf T} B`$ shares the spectrum of $`B B^{\mathsf T}`$, its $4d$-eigenspace and $0$-eigenspace each have dimension $d$ and span $\mathbb{R}^{2d}$. Each $`\widetilde{Q}_c`$ is symmetric and orthogonal, so $`-1\le x^{\mathsf T}\widetilde{Q}_c x\le 1`$ for every unit vector $x$, with equality at $-1$ (respectively $+1$) only if $`\widetilde{Q}_c x=-x`$ (respectively $`\widetilde{Q}_c x=x`$). Averaging over $c=1,\dots,d$ forces $`\widetilde{Q}_c x=-x`$ on the $4d$-eigenspace and $`\widetilde{Q}_c y=y`$ on the $0$-eigenspace for every $c$. Therefore all $`\widetilde{Q}_c`$ coincide with a single fixed-point-free involution $`\widetilde{Q}_0`$, giving $`2 A^{\mathsf T} A = d(J+I) - d\widetilde{Q}_0`$ and $`Q_0 P_c = P_c \widetilde{Q}_0`$ for every $c$.

Pair rows by $`Q_0`$ into $d$ pairs $`\{r_i, Q_0(r_i)\}`$ and columns by $`\widetilde{Q}_0`$ into $d$ pairs $`\{u_j, \widetilde{Q}_0(u_j)\}`$. Because $`r_i, Q_0(r_i)`$ are complementary rows of degree $d$ and $`u_j, \widetilde{Q}_0(u_j)`$ are disjoint columns (as $`(A^{\mathsf T} A)_{u_j,\widetilde{Q}_0(u_j)}=0`$), each $2\times 2$ block $`\{r_i,Q_0(r_i)\}\times\{u_j,\widetilde{Q}_0(u_j)\}`$ of $A$ has column sums $1$ and row sums at most $1$, hence all row and column sums equal $1$; thus each block is either $`I_2`$ (set $`H_{i,j}=+1`$) or $`J_2-I_2`$ (set $`H_{i,j}=-1`$). Since $`Q_0 P_c = P_c \widetilde{Q}_0`$, whenever color $c$ matches $`r_i`$ to $`u_j`$ (or $`\widetilde{Q}_0(u_j)`$) it also matches $`Q_0(r_i)`$ to $`\widetilde{Q}_0(u_j)`$ (or $`u_j`$), so each $2\times 2$ block is monochromatic of a single color $L(i,j)$ and each color $c$ induces a bijection between the $d$ row pairs and $d$ column pairs. Thus $L$ is a Latin square, $G\cong G(H,L)$, and the first half yields (1). $\square$

## 2. Exact values $f(8)=16$, $f(12)=24$, and $f(16)=32$

**Theorem 2.** *$f(8)=16$, $f(12)=24$, and $f(16)=32$. Consequently $f(7)\le 16$, $23\le f(11)\le 24$, $31\le f(15)\le 32$, $f(d)\le 24$ for $9\le d\le 12$, and $f(d)\le 32$ for $13\le d\le 16$.*

**Proof.** By [ALIGNMENTS.md](ALIGNMENTS.md), every perfect B-coloring of even degree $d\ge 4$ satisfies $n\ge 2d$, giving $f(8)\ge 16$, $f(12)\ge 24$, and $f(16)\ge 32$. For the upper bounds, we exhibit pairs $(H,L)$ of orders $d=8,12,16$ satisfying (1), listed as $d$ pairwise disjoint permutations $`\pi_0,\dots,\pi_{d-1}`$ of $\{0,\dots,d-1\}$ (with $`L(i,\pi_c(i))=c`$).

For a prime $p\equiv 3\pmod 4$, let $`H_{p+1}`$ be the standard Paley skew-Hadamard matrix indexed by $\{0,\dots,p\}$: $`(H_{p+1})_{i,i}=1`$, $`(H_{p+1})_{p,i}=1`$ and $`(H_{p+1})_{i,p}=-1`$ for $`0\le i\lt p`$, and $`(H_{p+1})_{i,j}=\left(\frac{j-i}{p}\right)`$ for $`0\le i\ne j\lt p`$.

1. **Degree $d=8$ ($n=16$).** Take $`H_8`$ (Paley $p=7$; equivalently, the unit octonion loop $`\mathbb{O}_{16}=\{\pm 1,\pm e_1,\dots,\pm e_7\}`$ with color set $`S=\{+1,+e_1,\dots,+e_7\}`$ and matchings $x\mapsto x\cdot c$, where polarized left alternativity $`\bar{x}_1(x_2 c)+\bar{x}_2(x_1 c)=2\langle x_1,x_2\rangle c`$ gives a direct algebraic proof of (1) for all orthogonal $`x_1\ne\pm x_2`$). In Paley coordinates on $\{0,\dots,7\}$, the eight permutations are:
   - $`\pi_0=(0,1,2,3,4,5,6,7)`$
   - $`\pi_1=(1,0,4,6,2,7,3,5)`$
   - $`\pi_2=(2,4,0,7,1,6,5,3)`$
   - $`\pi_3=(3,6,7,0,5,4,1,2)`$
   - $`\pi_4=(4,2,1,5,0,3,7,6)`$
   - $`\pi_5=(5,7,6,4,3,0,2,1)`$
   - $`\pi_6=(6,3,5,1,7,2,0,4)`$
   - $`\pi_7=(7,5,3,2,6,1,4,0)`$

2. **Degree $d=12$ ($n=24$).** Take $`H_{12}`$ (Paley $p=11$). The twelve permutations on $\{0,\dots,11\}$ are:
   - $`\pi_0=(0,1,2,3,4,5,6,7,8,9,10,11)`$
   - $`\pi_1=(1,0,5,7,9,2,8,3,6,4,11,10)`$
   - $`\pi_2=(4,3,8,9,7,11,5,0,10,1,2,6)`$
   - $`\pi_3=(5,6,1,10,3,8,2,9,0,11,4,7)`$
   - $`\pi_4=(2,11,10,8,6,1,7,4,9,3,0,5)`$
   - $`\pi_5=(6,4,11,2,8,7,9,10,1,0,5,3)`$
   - $`\pi_6=(3,8,4,6,11,10,0,1,7,5,9,2)`$
   - $`\pi_7=(7,2,3,1,10,0,11,5,4,6,8,9)`$
   - $`\pi_8=(8,10,9,4,5,3,1,2,11,7,6,0)`$
   - $`\pi_9=(9,5,0,11,1,4,10,6,3,2,7,8)`$
   - $`\pi_{10}=(10,7,6,0,2,9,4,11,5,8,3,1)`$
   - $`\pi_{11}=(11,9,7,5,0,6,3,8,2,10,1,4)`$

3. **Degree $d=16$ ($n=32$).** Take the doubled skew-Hadamard matrix

```math
H_{16} = \begin{pmatrix} H_8 & H_8^{\mathsf T} \\ -H_8 & H_8^{\mathsf T} \end{pmatrix},
```

which is a skew-Hadamard matrix of order $16$ (inequivalent to Sylvester $`W_{16}`$ by Proposition 4). The sixteen permutations on $\{0,\dots,15\}$ are:
   - $`\pi_0=(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)`$
   - $`\pi_1=(8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7)`$
   - $`\pi_2=(1,0,4,6,2,15,3,13,12,14,11,10,8,7,9,5)`$
   - $`\pi_3=(12,14,11,10,8,7,9,5,1,0,4,6,2,15,3,13)`$
   - $`\pi_4=(2,4,0,7,1,14,13,3,11,15,12,8,10,6,5,9)`$
   - $`\pi_5=(11,15,12,8,10,6,5,9,2,4,0,7,1,14,13,3)`$
   - $`\pi_6=(3,6,7,0,13,12,1,2,15,11,14,9,5,4,10,8)`$
   - $`\pi_7=(15,11,14,9,5,4,10,8,3,6,7,0,13,12,1,2)`$
   - $`\pi_8=(4,2,1,5,0,3,15,14,10,13,8,12,11,9,7,6)`$
   - $`\pi_9=(10,13,8,12,11,9,7,6,4,2,1,5,0,3,15,14)`$
   - $`\pi_{10}=(5,7,6,4,9,11,8,10,14,12,15,13,3,0,2,1)`$
   - $`\pi_{11}=(14,12,15,13,3,0,2,1,5,7,6,4,9,11,8,10)`$
   - $`\pi_{12}=(6,3,5,1,15,2,0,12,13,10,9,14,7,8,11,4)`$
   - $`\pi_{13}=(7,5,3,2,14,1,12,0,9,8,13,15,6,10,4,11)`$
   - $`\pi_{14}=(9,8,13,15,6,10,4,11,7,5,3,2,14,1,12,0)`$
   - $`\pi_{15}=(13,10,9,14,7,8,11,4,6,3,5,1,15,2,0,12)`$

Deleting any single color class from a perfect B-coloring of degree $d$ on $n+n$ vertices yields one of degree $d-1$ on $n+n$ vertices, so $f(d-1)\le f(d)$. Combined with $f(d)\ge 2d+1$ for odd $d$ (Gyárfás–Sárközy–Wagner) and $f(d)\ge 2d$ for even $d\ge 4$ ([ALIGNMENTS.md](ALIGNMENTS.md)), the stated consequences follow. $\square$

**Direct verification.** The standalone script [verify_hadamard_bcolorings.py](verify_hadamard_bcolorings.py) (SHA-256 `a604f66036f845bb905826e9aef92587a353bb02c08f259f2c216d5c68dab1d0`) constructs the full lifted $2d\times 2d$ bipartite graphs directly from $`H_8,H_{12},H_{16}`$ and the listed permutations, checks $d$-regularity and disjointness of the $d$ perfect matchings, and inspects every four-cycle by brute force:
- $d=8, n=16$: $128$ edges, $8$ colors, $672$ four-cycles, $0$ non-rainbow.
- $d=12, n=24$: $288$ edges, $12$ colors, $3{,}960$ four-cycles, $0$ non-rainbow.
- $d=16, n=32$: $512$ edges, $16$ colors, $13{,}440$ four-cycles, $0$ non-rainbow.

## 3. Two structural obstructions at $n=2d$

**Proposition 3 (Disjoint rows at $n=2d$ for $d\equiv 2\pmod 4$).** *Let $d=2k$ with $k\ge 3$ odd, and $n=2d=4k$. No perfect B-coloring of degree $d$ on $n+n$ vertices has two disjoint rows (equivalently, no two columns are disjoint).*

**Proof.** Suppose rows $`r_0`$ and $`r_1`$ have disjoint neighbor sets $`R_0`$ and $`R_1`$ of size $2k$, so $`R_0\sqcup R_1=\{1,\dots,4k\}`$. Every pair of rows intersects in at most $d/2=k$ columns (since a $2\times t$ all-one rectangle needs $2t\le d$ distinct colors). For each of the remaining $4k-2$ rows $`r\notin\{r_0,r_1\}`$, since $`|R_r|=2k=|R_r\cap R_0|+|R_r\cap R_1|`$, we must have $`|R_r\cap R_0|=k`$ and $`|R_r\cap R_1|=k`$.

Label the $2k$ columns of $`R_0`$ by their colors in row $`r_0`$, and label the $2k$ columns of $`R_1`$ by their colors in row $`r_1`$. For each $`r\notin\{r_0,r_1\}`$, let $`S_r\subseteq\{1,\dots,2k\}`$ be the $k$-set of labels of $`R_r\cap R_0`$, and let $`T_r\subseteq\{1,\dots,2k\}`$ be the $k$-set of labels of $`R_r\cap R_1`$. In the $2\times k$ all-one rectangle on rows $`\{r_0,r\}`$ and columns $`R_r\cap R_0`$, all $2k$ edges carry distinct colors; since row $`r_0`$ uses the colors $`S_r`$ there, row $r$ uses the complementary color set $`S_r^{\mathrm c}`$ on $`R_r\cap R_0`$. By the same argument on $`\{r_1,r\}`$ and $`R_r\cap R_1`$, row $r$ uses the color set $`T_r^{\mathrm c}`$ on $`R_r\cap R_1`$. Since row $r$ uses every color once across $`(R_r\cap R_0)\sqcup(R_r\cap R_1)`$, we must have $`T_r^{\mathrm c}=S_r`$, i.e. $`T_r=S_r^{\mathrm c}`$.

For any two distinct rows $`r,r'\notin\{r_0,r_1\}`$, the identity $`|S_r^{\mathrm c}\cap (S_{r'})^{\mathrm c}|=2k-|S_r\cup S_{r'}|=|S_r\cap S_{r'}|`$ (for $k$-subsets of a $2k$-set) gives

```math
|R_r\cap R_{r'}| = |S_r\cap S_{r'}| + |T_r\cap T_{r'}| = 2|S_r\cap S_{r'}|.
```

Since $`|R_r\cap R_{r'}|\le k`$ and $k$ is odd, we obtain $`|S_r\cap S_{r'}|\le (k-1)/2`$. On the other hand, each column of $`R_0`$ has degree $2k$, one of which is in $`r_0`$, so each label lies in exactly $2k-1$ of the $4k-2$ sets $`S_r`$. Counting common labels over unordered pairs $`\{r,r'\}`$ yields

```math
2k\binom{2k-1}{2}
= \sum_{\{r,r'\}} |S_r\cap S_{r'}|
\le \binom{4k-2}{2}\frac{k-1}{2},
```

that is, $2k(2k-1)(k-1)\le (2k-1)(4k-3)(k-1)/2$. Dividing by $`(2k-1)(k-1)\gt 0`$ gives $2k\le 2k-3/2$, a contradiction. $\square$

**Proposition 4 ($`\mathbb{F}_2`$-rank obstruction for cross-free matchings in Hadamard matrices).** *Let $d\ge 2$ be even and $H\in\{+1,-1\}^{d\times d}$. If there exists a bijection $\pi$ of $\{1,\dots,d\}$ satisfying $`H_{i,\pi(i)}H_{i,\pi(j)}H_{j,\pi(i)}H_{j,\pi(j)}=-1`$ for all $i\ne j$ (equivalently, $H$ is Hadamard-equivalent to a skew-Hadamard matrix), then for every matrix $H'$ Hadamard-equivalent to $H$, the binary matrix $`E=(J-H')/2\in\mathbb{F}_2^{d\times d}`$ satisfies*

```math
\mathop{\mathrm{rank}}_{\mathbb{F}_2}(E) \ge \frac{d}{2} - 1.
```

*In particular, the Sylvester Hadamard matrix $`W_{2^m}`$ admits no cross-free matching for any $m\ge 4$.*

**Proof.** Replacing $H$ by a Hadamard-equivalent matrix $H'$ (row/column permutations and sign flips) preserves the four-entry product $`H_{i,a}H_{i,b}H_{j,a}H_{j,b}`$ up to relabeling $\pi$, so we may assume $H=H'$. Let $`E\in\mathbb{F}_2^{d\times d}`$ satisfy $`H_{i,j}=(-1)^{E_{i,j}}`$, and set $`A_{i,j}=E_{i,\pi(j)}`$ and $`v_i=A_{i,i}`$. Over $`\mathbb{F}_2`$, the matrix $`\widetilde{A}=A+v\mathbf{1}^{\mathsf T}`$ satisfies

```math
(\widetilde{A}+\widetilde{A}^{\mathsf T})_{i,j}
= E_{i,\pi(j)} + E_{j,\pi(i)} + E_{i,\pi(i)} + E_{j,\pi(j)}
= \begin{cases} 0 & \text{if } i=j, \\ 1 & \text{if } i\ne j, \end{cases}
```

so $`\widetilde{A}+\widetilde{A}^{\mathsf T}=J_d-I_d`$ over $`\mathbb{F}_2`$. Because $d$ is even, $`(J_d-I_d)^2=(d-2)J_d+I_d=I_d`$ over $`\mathbb{F}_2`$, so $`\mathop{\mathrm{rank}}_{\mathbb{F}_2}(J_d-I_d)=d`$. Since $`\mathop{\mathrm{rank}}_{\mathbb{F}_2}(\widetilde{A})\le \mathop{\mathrm{rank}}_{\mathbb{F}_2}(A)+1=\mathop{\mathrm{rank}}_{\mathbb{F}_2}(E)+1`$, subadditivity gives

```math
d = \mathop{\mathrm{rank}}_{\mathbb{F}_2}(\widetilde{A}+\widetilde{A}^{\mathsf T})
  \le 2\mathop{\mathrm{rank}}_{\mathbb{F}_2}(\widetilde{A})
  \le 2\mathop{\mathrm{rank}}_{\mathbb{F}_2}(E) + 2,
```

proving $`\mathop{\mathrm{rank}}_{\mathbb{F}_2}(E)\ge d/2-1`$. For the normalized Sylvester matrix $`W_{2^m}`$ with $`E_{x,y}=\langle x,y\rangle_{\mathbb{F}_2}`$ on $`\mathbb{F}_2^m`$, we have $`\mathop{\mathrm{rank}}_{\mathbb{F}_2}(E)=m`$, so $m\ge 2^{m-1}-1$, which fails for every $m\ge 4$. $\square$

## Scope and prior-art notes

- The exact values $f(8)=16$, $f(12)=24$, and $f(16)=32$ depend on the independently reviewed lower bound $f(d)\ge 2d$ ($d\ge 4$ even) in [ALIGNMENTS.md](ALIGNMENTS.md) and the direct brute-force verification in [verify_hadamard_bcolorings.py](verify_hadamard_bcolorings.py).
- The abstract of [Gyárfás, Sárközy and Wagner (2026)](https://doi.org/10.1016/j.disc.2026.115005) (indexed via OpenAlex `W7124431607`) reports exact values through $f(7)=16$ (with $12\le f(6)\le 14$) and lower bound $2d-1$ for even $d$. All six citing works indexed by Semantic Scholar as of 27 December 2026 (`2609.02845`, `2606.06831`, `2609.01875`, `2608.25081`, `2608.21774`, and `10.1016/j.dam.2026.12.012`) study different variants (degeneracy, rainbow diamonds, grid graphs, subcubic graphs, bounded-diameter covering) and do not determine $f(8),f(12),f(16)$. Because access to the full Elsevier PDF was not checked beyond the abstract, external priority for $f(8)\le 16$ should be treated as subject to checking the body of GSW (2026) (though their abstract gives only $f(d)\ge 2d-1$, which does not match $f(8)=16$).
- Proposition 4's rank bound for skew-Hadamard matrices is a short self-contained consequence of Theorem 1; no novelty claim is made for the classical fact that skew-Hadamard matrices have high $`\mathbb{F}_2`$-rank.
- Author computations on Paley $`H_{20}`$, Paley $`H_{24}`$, Williamson $`H_{20}`$, Goethals–Seidel skew $`H_{20}`$, and doubled $`H_{16}`$ found no $d$-matching signed Latin square partition for $d\ge 20$. The asymptotic question $f(d)/d\to\infty$ and Erdős 810 remain open.
- **Independent review:** A separate Google Gemini session independently checked Theorems 1–2, Propositions 3–4, and `verify_hadamard_bcolorings.py` (SHA-256 `a604f66036f845bb905826e9aef92587a353bb02c08f259f2c216d5c68dab1d0`) against the pre-edit draft (`32a2721b14c99f96b5df272ce31966b03b1f50973b033b539d4bfd2f59656467`) assuming `ALIGNMENTS.md`, finding no mathematical gap and flagging the $f(7)\le 16$ wording and an unverified equivalence-class parenthetical, both corrected above.
