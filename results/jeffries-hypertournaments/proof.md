# Prescribing who wins in every group

Let $V$ be a set of $n$ players. Each has a fair die with $F$ faces. In a game on $S\subseteq V$, each player in $S$ rolls once, independently. Let $W_i(S)$ count the tuples of faces in which player $i$ rolls strictly highest. All labels below are distinct, so the winning probability is $W_i(S)/F^{|S|}$.

**Theorem.** Fix $n\ge r\ge 2$. For every $S\subseteq V$ of size $2\le s\le r$, prescribe any partition of $S$ into linearly ordered classes. All these prescriptions can be realized simultaneously. In fact, the dice can partition the integers from $1$ through $nF$, with one label per die in each successive interval of length $n$, and satisfy

```math
 W_i(S)=\frac{F^s}{s}
   +\#\{j\in S:i\text{ ranks above }j\}
   -\#\{j\in S:j\text{ ranks above }i\}.
```

One can take $F=O_r(n^r)$, or alternatively $F=g(r)n!$ for a single integer function $g$ independent of $n$ and of all the prescriptions.

Equally ranked players therefore tie exactly. For consecutive classes of sizes $a,b$, the score of each player in the higher class exceeds that of each player in the lower one by $a+b$. Restricting to the $r$-sets proves [Jeffries's Conjecture 6.27](prior-art.md). For $r=1$ or $n<r$ the original assertion is vacuous.

We first construct layers with equal scores. Then we give a set of switches that transfers one win between two players in a single specified game. All switches for all the games will fit into the same construction.

## 1. The score of a layer

Number the layers from $0$ to $F-1$. In layer $h$ put the labels $nh+1,\ldots,nh+n$ on the dice in some order, written from smallest to largest. Write $v\prec_h i$ if $v$ precedes $i$ in this order. The contribution to $W_i(S)$ from using the face of $i$ in this layer is

```math
 \prod_{v\in S\setminus\{i\}} (h+\mathbf 1_{v\prec_h i}).
```

Each opponent has $h$ smaller faces in earlier layers, plus possibly one in this layer. In particular, the contribution is independent of the orders in all other layers.

Call a set of layers **balanced** if its contributions to $W_i(S)$ are the same for all $i\in S$, for every game under consideration. Scores add across disjoint sets of layers, even when the sets interleave.

## 2. Balanced layers with prescribed opportunities to switch

Let $q$ be the smallest power of two at least $n+r$. Use the field of $q$ elements. Identify the players with distinct field elements and choose another $r$ distinct elements $d_1,\ldots,d_r$ outside $V$. Fix a numbering of the field by the digits from $0$ to $q-1$, starting with the field zero.

Set

```math
 m=r!,\qquad E=m^{r-1},\qquad D=q^r E.
```

We construct a balanced collection on **any arithmetic progression** of layer indices $h=h_0+cx$, $0\le x<D$, with $h_0\ge0$ and $c\ge1$ integers. Write

```math
 x=b+q^r e,\qquad 0\le b\lt q^r,\qquad 0\le e\lt E.
```

The $r$ base-$`q`$ digits of $b$ specify the values at $d_1,\ldots,d_r$ of a unique monic polynomial $f_b$ of degree $r$. Indeed, subtract $X^r$ and interpolate.

Order the players by the numbered values of $f_b$ on $V$. Every fiber has size at most $r$. In each fiber assign the players distinct slots in $1,\ldots,r$ in any fashion fixed for this $b$ and this progression, independently of $e$. To break ties, read the occupied slots in the order given by a permutation $\pi_e$ of the $r$ slots. List all $m$ permutations with indices $0,\ldots,m-1$. Choose the one indexed by the sum of the $r-1$ base-$`m`$ digits of $e$, reduced modulo $m$.

**Balance claim.** For every $A\subseteq V$ of size $t$ with $2\le t\le r$, every $i\in A$ and $0\le k\le r-t$,

```math
 \sum_x h^k\mathbf 1_{i\text{ last in }A}
   =\frac1t\sum_x h^k.
```

First fix $b$. The sums of $e^j$ within the $m$ permutation classes are the same for $0\le j\le r-2$. To see this, expand $e^j$ in its digits. Each monomial omits at least one digit. Varying that digit alone passes once through each class without changing the monomial. This is the digit-sum construction of Prouhet. Since $k\le r-2$, the same equality holds with weight $h^k$ at fixed $b$. We may thus replace the indicator in the sum by its average over a uniform ordering of the slots. This average is zero unless $i$ attains the largest numbered value on $A$, in which case it is the reciprocal of the number of maximizers. Players outside $A$ do not affect it.

Now fix $e$ and expand $h^k$ in the ordinary integer digits of $b$. Each monomial involves at most $k$ digits. Fix the digits it involves and range over the others. The vector of polynomial values on $A$ is uniform on the $t$-fold product of the field. In fact the fixed digits and the values on $A$ prescribe evaluations at at most $k+t\le r$ distinct points, so every specification has the same number of monic extensions by interpolation. By symmetry the average share of the maximum is $1/t$. This proves the claim for each monomial and hence for the sum.

Expand the product in Section 1. Its leading term $h^{s-1}$ is common to all players. A nonempty $`U\subseteq S\setminus\{i\}`$ gives a term of degree $s-1-|U|$ times the indicator that $i$ is last in $`U\cup\{i\}`$. The claim applies with $t=1+|U|$. The number of terms of each size is the same for every player, proving balance.

**Available orders.** For each game $S$ of size $s$ use the polynomial

```math
 f_S(X)=(X-d_1)^{r-s}\prod_{v\in S}(X-v).
```

Its zero fiber on $V$ is exactly $S$, so different games have distinct digit strings $b_S$. At this string $S$ comes first, and every ordering of $S$ occurs as $e$ varies. We can exchange any two players' slots for this polynomial in another copy of the construction without affecting balance. These facts will let us assign switches independently.

## 3. Progressions and signs

Write

```math
 M=2^{r-1},\qquad L=M-1,\qquad
 H=\mathop{\rm lcm}(1,\ldots,L),\qquad C=\binom r2.
```

For $1\le l\le L$ put $\lambda_l=(-1)^{1+\nu(l)}$, where $\nu(l)$ is the number of ones in the binary expansion. Every polynomial $P$ of degree at most $r-2$ satisfies

```math
 \sum_{l=1}^L\lambda_l P(l)=P(0).
```

Indeed, expand in the $r-1$ binary digits and sum with sign $(-1)^{\nu(l)}$ over $0\le l\le L$. A missing digit cancels every monomial. For example, when $r=3$ the identity is $P(1)+P(2)-P(3)=P(0)$ for affine $P$.

Take $F_0=MHCD$ layers. For each $l=1,\ldots,L$ designate the indices

```math
 h=l(1+Mx),\qquad 0\le x\lt CD.
```

These sets are disjoint by their residues modulo $M$. In each, split $x$ into $C$ consecutive intervals of length $D$, indexed by the unordered pairs of positions in $1,\ldots,r$. Fill each interval using Section 2 with local index $x$ minus its left endpoint. The same pair indices and digit conventions are used for every $l$.

The remaining indices can also be filled with balanced progressions. In residue $l$ write $h=l+My$ with $0\le y<HCD$. Partition $y$ by its residue modulo $l$. Each class is a progression of length $(H/l)CD$. In the zero class $y=lx$, only the first $CD$ indices are designated. Split the remaining $((H/l)-1)CD$ indices into $((H/l)-1)C$ progressions of length $D$. Split each other class into $(H/l)C$ progressions of length $D$ as well. Residue zero modulo $M$ itself has length $HCD$. Thus the entire baseline is balanced.

## 4. One exact transfer

Take a game $S$ and two members $i,j$ with $i$ prescribed above $j$. Order $S$ first by a fixed global numbering of the players, ignoring the prescription, to determine the two position indices for their interval. Put $`R=S\setminus\{i,j\}`$. For each $U\subseteq R$ write $\epsilon_U=(-1)^{|R|-|U|}$.

In the interval for these two positions use $b_S$. For $l=1$ choose an index $e_U$ whose layer starts with $U$, followed immediately by the two players, then the rest of $S$. Put $i$ just before $j$ if $\epsilon_U=1$ and just after $j$ otherwise. Such orders occur by Section 2. Distinct $U$ require distinct orders. Denote by $x_U$ the resulting full index in $0,\ldots,CD-1$, including the interval offset.

For every other $l$ keep the same slot assignment at $b_S$ if $\lambda_l=1$, and interchange the slots of $i,j$ there if $\lambda_l=-1$. This assignment is fixed for **all** $e$ at this $b_S$. Thus for each $U$ the two players start in the desired orientation with sign $\lambda_l\epsilon_U$ at layer $l(1+Mx_U)$. At this stage we still have a balanced baseline.

Now swap the adjacent $i,j$ at precisely these selected layers. No two instructions use a common layer. The residue identifies $l$, the interval identifies the pair of positions, the polynomial identifies $S$, and the selected slot order identifies $U$. Thus all baseline choices for all transfers can be made before any swaps.

For another game $T$ no score changes unless both $i,j$ belong to $T$, since the players swapped are adjacent. Even then only those two scores change, by opposite amounts. With $`B=T\setminus\{i,j\}`$, the change for $i$ at the indicated layer is

```math
 \lambda_l\epsilon_U
 \prod_{v\in B}\bigl(l(1+Mx_U)+\mathbf 1_{v\in U}\bigr).
```

In particular the sign is positive when $i$ moves from just before to just after $j$. The product has degree at most $r-2$ in $l$. Summing over $l$ evaluates it at zero, leaving $\epsilon_U\mathbf 1_{B\subseteq U}$. Summing over $U$ gives

```math
 \sum_{B\subseteq U\subseteq R}(-1)^{|R|-|U|}
 =\mathbf 1_{B=R}.
```

If $B$ contains an outsider the sum is empty. If $B$ is a proper subset of $R$, a free element cancels the sum. The transfer therefore adds one win to $i$ and takes one from $j$ in $S$ alone.

Perform one such transfer for each strictly ranked pair in every game. The initial scores in a game of size $s$ were $F_0^s/s$, since all scores were equal and every tuple has one winner. The transfers give the asserted formula. Here $q<2(n+r)\le4n$, so $F_0=O_r(n^r)$.

## 5. The exact factorial face count

Unmodified progressions of length $D$ may be appended in consecutive layers at any offset. They contribute equally to all players in each game. Appending layers does not change any earlier contribution. Hence the same formula holds for every multiple of $D$ at least $F_0$.

For fixed $r$ we have $D=(r!)^{r-1}q^r$ with $q$ a power of two less than $4n$. For sufficiently large $n$, $D$ divides $n!$. The odd part is fixed, and the exponent of two in $D$ is $O_r(\log n)$ whereas $n!$ contains at least $\lfloor n/2\rfloor$ factors of two. Also $n!\ge F_0$ eventually. For the finitely many smaller $n\ge r$ take $g(r)$ to be a common multiple of their values of $F_0$, taking $1$ if there are none. Then $g(r)n!$ meets both requirements for **every** $n\ge r$, as claimed.
