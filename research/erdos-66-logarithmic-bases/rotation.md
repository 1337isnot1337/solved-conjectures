# Translating the rows to average the carries

This is a strengthened partial result for [Erdős 66](https://www.erdosproblems.com/66). See [the source comparison](sources.md). Here $`r_A(n)`$ counts ordered pairs from $`A`$ with sum $`n`$, diagonal included.

**Claim.** There is one set $`A`$ of positive integers and an absolute constant $`c>0`$ such that

```math
c\log n\le r_A(n)\le\log n
```

for every sufficiently large integer $`n`$. In addition $`r_A(n)/\log n\to1`$ on a set of logarithmic density one. We can arrange that the ratio is at most $`1/2`$ on infinitely many intervals $`[x,2x]`$. So the construction falls short of the requested all-integers limit.

The [earlier argument](README.md) loses a divergent factor at the changes of scale. The new ingredient is to put a different translate of a nested set in each row. The two translations add to a constant when the row sum is fixed. This makes it possible to average the carries of each field solution separately. The rows can start with a small **fixed** positive density relative to the intended profile.

## 1. Rows and their self-counts

Use the [nested sets](nested.md) and their parameters $`p,M=p^{32}, L=\log M, H=\lfloor\sqrt L\rfloor`$. Identify $`[0,M)`$ with the digit vectors in $`V=\mathbb F_p^{32}`$, units first. Write $`[z]`$ for the integer of digit vector $`z`$. Choose a fixed vector $`\theta\in(0,1)^{32}`$ such that 1 and its coordinates are linearly independent over the rationals, and put $`t=\lfloor p\theta\rfloor`$ coordinatewise. The choices of linear bijection $`G`$ and functions in the nested sets are arbitrary for now.

For a common parameter $`L^{-1/16}\le d\le1`$, row $`h`$ consists of

```math
Mh+[z],\qquad z\in ht+G^{-1}T_d(h).
```

Use rows $`1\le h\le 2H`$ for the auxiliary set $`U_d`$. This extended range is only for estimating the upper end of a block. Write $`n=Mv+[a]`$, $`a\in V`$. The key estimate is

```math
\frac{r_{U_d}(n)}{d^2 L}\longrightarrow1
\qquad\text{as }v\to\infty,\quad 2\le v\le 2H.
\tag{1}
```

The convergence is uniform over all low digits, $`d`$, the bijection and the functions. For every $`v`$ there is also the absolute upper bound $`r_{U_d}(n)\le C_2 d^2 L`$. The proof follows.

### Carry weights

Guess the outgoing carries $`\delta=(\delta_1,\ldots,\delta_{32})\in\{0,1\}^{32}`$, with $`\delta_0=0`$. The two row numbers must satisfy $`h+h'=w=v-\delta_{32}`$. If the corresponding two points of the unshifted transformed sets are $`y,y'`$, we require

```math
y+y'=G(a-(\delta_0,\ldots,\delta_{31})-wt).
\tag{2}
```

In particular the right side is independent of $`h`$ once $`\delta`$ is fixed. For a solution of (2) the actual first low digit vector is $`z=G^{-1}y+ht`$. It gives the desired integer sum precisely when each representative $`z_i`$ lies in the following interval of integers in $`[0,p)`$.

- If $`\delta_i=0`$, require $`z_i\le a_i-\delta_{i-1}`$.
- If $`\delta_i=1`$, require $`z_i>a_i-\delta_{i-1}`$.

Indeed the second digit is forced modulo $`p`$ by the incoming carry. Its ordinary representative gives outgoing carry zero exactly in the first case. This also covers $`a_i-\delta_{i-1}=-1`$. The box of allowable first digits has normalized volume

```math
\beta_\delta=\prod_{i=1}^{32}
\begin{cases}
(a_i-\delta_{i-1}+1)/p &\delta_i=0,\\[2pt]
1-(a_i-\delta_{i-1}+1)/p &\delta_i=1.
\end{cases}
```

The two outgoing weights sum to one for each incoming state, so $`\sum_\delta\beta_\delta=1`$. Crucially, both values of the last carry are included, even though their row sums differ.

### Averaging within an interval of rows

For any interval of consecutive row numbers of length $`N\to\infty`$ inside $`[1,2H]`$, the fraction of $`h`$ with $`G^{-1}y+ht`$ in this box is $`\beta_\delta+o(1)`$, uniformly in the vector, the box and the starting index. To see it, the sequence $`h\theta`$ modulo 1 is uniformly distributed by the Kronecker–Weyl theorem. Equivalently its nonzero integral Fourier modes average to zero by a geometric sum. The discrepancy over boxes tends to zero by approximation on a fixed fine grid. Changing the starting index and adding the fixed vector just translate the box on the torus, splitting it into at most $`2^{32}`$ boxes. Replacing $`\theta`$ by $`t/p`$ moves every point by at most $`2H/p=o(1)`$ in each coordinate, covered by enlarging and shrinking the boxes. This is an additive error in the proportion, even for boxes of very small volume.

### Bounding the changing sets

For every admissible $`h,h'=w-h`$ the count for a guessed carry, even before imposing its box, is at most

```math
C_1 k_d(h)k_d(h')\big(m(h)m(h')\big)^{15}
\le\frac{C_1d^2 L}{\pi\sqrt{hh'}}.
\tag{3}
```

Here $`k_d,m`$ are the indices defined in [Part 2 of the nested-set note](nested.md). Sum over $`1\le h < w`$ and all carries, using the boundedness of $`\sum_{h=1}^{w-1}(h(w-h))^{-1/2}`$. This proves the crude estimate, including for $`v>2H`$ by ignoring missing rows. The same bound holds with $`dd'`$ in place of $`d^2`$ for a pair of sets with different parameters.

Fix $`0<\epsilon<1/4`$. The ends $`h<\epsilon w`$ or $`h' < \epsilon w`$ cost $`O(\sqrt\epsilon\,d^2 L)`$ in total by (3). On the interior, partition $`h/w\in[\epsilon,1-\epsilon]`$ into finitely many intervals of fixed positive lengths, at most $`\eta`$ each. For such an interval take the minimum and maximum of each of the two indices separately, for the first and the second row. Nesting sandwiches the count between those for two fixed pairs of sets. The direction of change of the two indices need not agree.

On each interval the largest and smallest values of $`m(h)`$ have ratio $`1+o(1)`$, uniformly as $`v\to\infty`$, since $`h`$ is comparable to $`v`$. The ratio for $`k_d(h)`$ is at most $`1+O_\epsilon(\eta)+o(1)`$ by its definition and the uniform divergence before rounding. The same estimates hold for $`h'`$. Thus the two first indices in any bounding pair are comparable and diverge, and likewise the remaining indices. By the nested plane estimate, the number of solutions to (2) in either pair of fixed sets, for **any** $`h`$ in the interval, equals

```math
\left(1+O_\epsilon(\eta)+o(1)\right)
\frac{d^2 L}{\pi\sqrt{h(w-h)}}.
```

Each such field solution passes the carry box for $`(\beta_\delta+o(1))`$ times the number of integers in the interval. We can sum this over the solutions since the discrepancy estimate is uniform. After adding the intervals and dividing by $`d^2 L`$, the interior contribution for this carry differs from

```math
\frac{\beta_\delta}{\pi}\int_\epsilon^{1-\epsilon}\frac{dx}{\sqrt{x(1-x)}}
```

by at most $`O_\epsilon(\eta)+o(1)`$, by the Riemann sums for each of $`w=v`$ and $`w=v-1`$. There are only $`2^{32}`$ carries. Let $`v\to\infty`$, then $`\eta\to0`$, then $`\epsilon\to0`$. The full integral is $`\pi`$ and the carry weights sum to one. This proves (1).

## 2. Uniform control of the old summands

Now keep only rows $`1\le h\le H`$ and allow the parameter $`d_h`$ to vary in $`[d_0,1]`$, where $`d_0\in(0,1/2)`$ is fixed and the prime will be sufficiently large. Call this set $`U`$. Put $`Y=MH`$. It is contained in $`[M,2Y)`$ and has

```math
|U|\le C_3\sqrt{Y\log M}
\tag{4}
```

by the size bound for $`T_1(h)`$ and summation of $`h^{-1/2}`$. The constant does not depend on $`d_0`$.

Let the earlier set $`P`$ lie in $`[0,BM)`$ with $`|P|\le B\sqrt{M L}`$, for a fixed $`B`$. Take as $`D`$ the distinct digit vectors of its residues modulo $`M`$. Use [Part 3 of the nested-set note](nested.md) to choose $`G`$ and the functions, testing the two values $`1,d_0`$.

In a sum of an old element and an element of row $`h`$, the possible $`h`$ satisfy $`v-B-1\le h\le v`$. For each guess of the carries on the low digits the new transformed point must lie in $`G(b-D)`$ for a vector $`b`$ fixed by the output, the carries and $`h`$. Each old digit vector comes from at most $`\lceil B\rceil+1`$ old integers. Each old integer determines at most one partner. Thus

```math
2r_{P,U}(n)\le L\,q_B(v,d),
\qquad
q_B(v,d)=C'_B\sup_{h\ge\max(1,v-B-1)}\psi_B(h,d)
\tag{5}
```

when all relevant $`d_h\le d`$ and $`d\in\{1,d_0\}`$. The supremum is over integers. The constant absorbs both orders, the $`2^{32}`$ guesses, the bounded number of rows and the multiplicity. In particular $`q_B(v,1)\to0`$ as $`v\to\infty`$ and $`\sup_v q_B(v,d_0)\to0`$ as $`d_0\downarrow0`$.

## 3. Choice of constants and rows

We give the order of choices to ensure that small initial rows and the previous block can coexist.

By (1) take a decreasing nonnegative error bound $`E(v)\to0`$ for the relative error in (1) at all row sums at least $`v`$ within its stated range. One can take the supremum over the indicated primes, parameters and functions beyond a fixed absolute prime threshold. In particular choose a **fixed** integer $`v_0\ge 3`$ with $`E(v_0)\le1/2`$. This is independent of the later choice of $`d_0`$ because (1) was uniform down to $`L^{-1/16}`$.

Given an earlier endpoint $`X`$, choose a prime between $`(X/(2v_0))^{1/32}/2`$ and twice this number by Bertrand's postulate. Then

```math
X/C_0\le M\le X/(2v_0),\qquad C_0=2^{33}v_0.
\tag{6}
```

Starting sufficiently far out and repeating with $`X=Y`$ for the next step, the successive endpoints grow by a factor at least $`10 C_0`$, tending to infinity. In fact $`Y/X\ge H/C_0`$. Take $`B`$ large enough for every past union: all past points are below $`2X`$ and by (4) their total number is at most $`2 C_3\sqrt{X\log X}`$ by geometric growth. This determines $`B`$ from $`C_0,C_3`$ alone.

Choose an integer $`V_0>5C_0`$ so large that $`E(v)+q_B(v,1)\le1/4`$ for $`v\ge V_0`$. Fix $`d_0>0`$ small enough that

```math
C_2 d_0^2+\sup_v q_B(v,d_0)\le1/8,
\qquad 2C_2 d_0\le1/8,\qquad d_0<1/2.
\tag{7}
```

We may increase the initial scale so $`L^{-1/16}\le d_0`$ and $`H>10C_0 V_0`$ at every step. Use

```math
d_h=
\begin{cases}
d_0 & h\le V_0\ \text{or}\ h\ge H/(4C_0),\\[2pt]
1-E(h)-q_B(h,1) & \text{otherwise}.
\end{cases}
\tag{8}
```

Before the final cutoff the parameters are nondecreasing. If $`V_0 < v\le 2H`$, every participating row has parameter at most $`b_v=1-E(v)-q_B(v,1)`$, even after the cutoff. Hence by nesting, (1) and (5),

```math
r_U(n)+2r_{P,U}(n)
\le L\big(b_v^2(1+E(v))+q_B(v,1)\big)\le L.
\tag{9}
```

The last inequality uses $`0\le b_v\le1`$ and $`b_v=1-E(v)-q_B(v,1)`$. For $`v\le V_0`$ the same total is at most $`L/8`$ by (7).

There is also a useful end estimate. For $`n\ge Y/C_0`$, any self-sum has $`h+h'\ge H/C_0-2`$, hence at least one row in the final cutoff. Apply the two-parameter crude bound following (3) to each order, with $`d_0,1`$. This gives $`r_U(n)\le 2 C_2 d_0 L\le L/8`$. By (5) the mixed contribution is $`o(L)`$ uniformly in this end range. Consequently the total there is at most $`L/4`$ for sufficiently large primes. This also covers $`v>2H`$.

Conversely, for $`v_0\le v\le H`$ all participating positive rows are present at parameter at least $`d_0`$. Thus (1) gives $`r_U(n)\ge d_0^2 L/2`$. If $`v\to\infty`$ with $`v\le H/(8C_0)`$, then

```math
r_U(n)\ge(1-o(1))L.
\tag{10}
```

Indeed, for each fixed $`b<1`$ close to 1, all rows after a fixed index and before the final cutoff contain the common-parameter rows for $`b`$. In the common-parameter count the omitted boundedly many initial indices, in either order, contribute $`o(L)`$ by (3). Apply (1) and then let $`b\uparrow1`$.

## 4. The infinite set

Start with the empty past and sufficiently large $`Y_0`$. Construct $`U_j`$ by taking $`X=Y_{j-1}`$ in (6), $`P=\bigcup_{i < j}U_i`$, and the choices above. Write $`M_j,H_j,Y_j,L_j`$ for its parameters. Take $`A=\bigcup_j U_j`$ as an ordinary set.

To upper bound the number of pairs, add the self-count and twice the mixed count at each step. Any overcount from overlapping sets is harmless. Step $`j`$ is supported in $`[M_j,4Y_j]`$. These intervals can meet only for consecutive steps by the growth condition. Away from overlaps (9) and the end estimates give the bound $`L_j\le\log n`$. In an overlap between steps $`j-1,j`$, we have $`n\ge M_j\ge Y_{j-1}/C_0`$, so the earlier step contributes at most $`L_{j-1}/4`$. Also $`n/M_j\le4C_0 < V_0`$, so the later one contributes at most $`L_j/8`$. In particular the ratio is at most $`1/2`$ throughout $`[M_j,2M_j]`$ for large $`j`$, since $`2M_j\le Y_{j-1}`$.

The intervals $`[v_0M_j,Y_j]`$ cover a tail by (6). On each such interval $`\log n\sim L_j`$ uniformly since $`\log H_j=o(L_j)`$. The single-block lower bound gives $`r_A(n)\ge (d_0^2/4)\log n`$ eventually. Finally, take the union of the integer intervals

```math
[M_j\log H_j,\ Y_j/(8C_0)].
```

By (10) and the uniform upper bound the ratio tends to 1 on this union. Its logarithmic density is one. Indeed each interval $`(Y_{j-1},Y_j]`$ has harmonic mass $`\log H_j+O(1)`$ and loses at most $`\log\log H_j+O(1)`$. This loss is a vanishing fraction on complete intervals and is $`o(\log Y_{j-1})`$ for the last incomplete interval. This proves the claim.

The argument does not imply ordinary density one. The intervals of low counts in the overlap have length comparable to their position. In particular a proof of the full conjecture would have to replace the deliberate loss in (7)–(8) or use a different construction.

## Finite identity check

[check_rotation.py](check_rotation.py) compares the carry boxes against direct ordinary addition for four small examples. It uses changing sets in the rows and a nonidentity linear map. It also sums the integer box volumes for each target and checks that they add up to the whole low digit space. Both values of the terminal carry occur. These are finite consistency checks. Neither the discrepancy estimate nor the asymptotic conclusion depends on them.

| Prime | Digits | Rows | Set size | Distinct sums | No terminal carry | Terminal carry |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 3 | 7 | 31 | 223 | 477 | 484 |
| 3 | 4 | 8 | 102 | 954 | 5189 | 5215 |
| 5 | 3 | 9 | 96 | 1306 | 4662 | 4554 |
| 7 | 3 | 8 | 134 | 3097 | 8832 | 9124 |
