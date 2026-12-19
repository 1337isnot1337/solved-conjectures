# Logarithmic representation counts with sparse exceptional intervals

For a set $`A`$ of positive integers write $`r_A(n)=|\{(a,b)\in A^2:a+b=n\}|`$. Thus a diagonal pair counts once, and two distinct summands count in both orders. All logarithms are natural.

**Theorem.** Given any nondecreasing real function $`F(x)\to\infty`$, there are a set $`A`$ of positive integers, a constant $`c>0`$, and an exceptional set $`E\subseteq\mathbb N`$ of logarithmic density zero such that

```math
c\log n\le r_A(n)\le\log n\quad(n\text{ sufficiently large}),\qquad
\frac{r_A(n)}{\log n}\longrightarrow1\quad(n\to\infty,\ n\notin E),
```

and

```math
\sum_{\substack{n\le x\\ n\in E}}\frac1n=o(F(x)\log\log x).
```

In this construction $`r_A(n)/\log n\le1/2`$ throughout infinitely many intervals $`[x,2x]`$. Thus the proof leaves [Erdős 66](https://www.erdosproblems.com/66) open.

## 1. Overview and parameters

In one block we write a possible summand as $`Mh+[z]`$. Its row number is $`h`$, and $`[z]`$ has 32 base-$`p`$ digits. The low digit sets in different rows are translates of nested sets with controlled pair sums. The translation in row $`h`$ is linear in $`h`$. For a fixed sum of two row numbers the total translation is fixed, so we can average the integer carries of **each field solution** over an interval of possible rows.

The sizes start with an inverse square root profile in the row number. Beyond a cutoff we hold the size fixed and randomly omit entire rows to continue that profile in expectation. The concentration argument counts only the boxes cut out on the translation orbit. This permits very long blocks. At their endpoints we reduce the sizes to allow for representations involving two different blocks.

Let $`p`$ tend to infinity through primes. Put $`M=p^{32}`$, $`L=\log M`$, and

```math
J=\left\lfloor\min\{F(p)^{1/100},\,\log\log\log p\}\right\rfloor,\qquad
W=\lfloor L/J^{64}\rfloor,\qquad
H=\lfloor\exp(L/J^{80})\rfloor .
```

Then $`J,W\to\infty`$, $`W=o(H)`$, $`H=p^{o(1)}`$ and $`\log H=o(W/J^4)`$. Write $`b_h=\min(h,W)`$.

Use the sets $`T_d(b_h)`$ of [the finite-field argument](PLANES.md). In each row their first index is $`k_d(b_h)`$ and the other fifteen indices are $`m(b_h)`$. Here $`1/J\le d\le1`$. Use the same functions in all sets. For $`z\in V=\mathbb F_p^{32}`$ let $`[z]`$ be the integer in $`[0,M)`$ given by its digits, units first. Fix $`\theta\in(0,1)^{32}`$ with 1 and its coordinates linearly independent over the rationals. Put $`t=\lfloor p\theta\rfloor`$ coordinatewise.

## 2. Selecting rows

Choose independent indicators $`X_h`$ for $`1\le h\le 2H`$ with probabilities $`\rho_h=\sqrt{b_h/h}`$. Rows up to $`W`$ are all present. Use the same indicators for all choices of the row parameters and all field targets.

For $`2\le w\le4H`$, take any interval of integers $`I`$ restricted to $`h,h'=w-h\in[1,2H]`$. Let $`Q`$ be any product of circular intervals in the 32-dimensional unit torus. There is a single outcome such that uniformly in $`w,I,Q`$,

```math
\sum_{\substack{h\in I\\ ht/p\bmod1\in Q}}
\frac{X_h X_{w-h}}{\sqrt{b_h b_{w-h}}}
=
\sum_{\substack{h\in I\\ ht/p\bmod1\in Q}}
\frac{1}{\sqrt{h(w-h)}}+o(1).
\tag{1}
```

This includes the unrestricted sum by using the full torus. For $`w\le W`$ the identity is exact. For $`w>W`$, apart from a possible diagonal term of size $`O(1/W)`$, the right side is the expectation of the left. Drop both ends where $`\min(h,w-h)< W/J^2`$. Their total on either side is deterministically $`O(1/J)`$: the larger truncated index is at least $`W/2`$, and one sums the inverse square root of the smaller index.

For the remaining terms group $`h`$ and $`w-h`$ as an unordered pair, deleting the diagonal. The resulting random terms are independent since distinct unordered pairs at a fixed sum share no index. Each is in $`[0,2J^2/W]`$ and their sum has expectation bounded by an absolute constant, by the integral comparison for $`\sum_{h=1}^{w-1}1/\sqrt{h(w-h)}`$. Thus their total variance is $`O(J^2/W)`$. Bernstein's inequality bounds the probability of deviation larger than $`1/J`$ by $`2\exp(-c_1 W/J^4)`$ for an absolute $`c_1>0`$.

On the $`2H`$ orbit points, a circular interval in one coordinate induces at most $`O(H^2)`$ subsets, by the two positions cutting the circular ordering, also when some coordinates coincide. Thus the number of tests including $`w`$ and $`I`$ is $`O(H^{67})`$. The union bound gives (1). In particular only rows are sampled, not the individual points of each row.

## 3. Averaging the integer carries

For a common parameter $`1/J\le d\le1`$, let $`U_d`$ consist of the rows

```math
Mh+[z],\qquad z\in ht+G^{-1}T_d(b_h),
\qquad 1\le h\le 2H,\quad X_h=1.
```

The linear bijection $`G`$ and the functions inside the sets are still arbitrary. Rows beyond $`H`$ are auxiliary and will be removed. Write $`n=Mv+[a]`$. The key estimate is

```math
\frac{r_{U_d}(n)}{d^2 L}\longrightarrow1
\qquad\text{as }v\to\infty,\quad 2\le v\le 2H.
\tag{2}
```

The convergence is uniform in the low digits, $`d`$, the bijection and the functions. There is also an absolute bound $`r_{U_d,U_{d'}}(n)\le C_2 dd'L`$ for every integer $`n`$, where the two arguments specify the two sets for the ordered sum.

### Carry weights

Guess the outgoing carries $`\delta=(\delta_1,\ldots,\delta_{32})\in\{0,1\}^{32}`$, with $`\delta_0=0`$. The two row numbers must satisfy $`h+h'=w=v-\delta_{32}`$. If the corresponding two points of the unshifted transformed sets are $`y,y'`$, we require

```math
y+y'=G(a-(\delta_0,\ldots,\delta_{31})-wt).
\tag{3}
```

In particular the right side is independent of $`h`$ once $`\delta`$ is fixed. For a solution of (3) the actual first low digit vector is $`z=G^{-1}y+ht`$. It gives the desired integer sum precisely when each representative $`z_i`$ lies in the following interval of integers in $`[0,p)`$.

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

### Allowing the sets to change

By Part 2 of [the finite-field argument](PLANES.md), for each admissible row pair $`h,h'=w-h`$ and each carry guess the mixed count, even without its box, is at most

```math
\frac{C_1 dd'L X_h X_{h'}}{\pi\sqrt{b_h b_{h'}}}.
\tag{4}
```

Sum using (1) for the full torus. The comparison sum $`\sum_{h=1}^{w-1}1/\sqrt{h(w-h)}`$ is bounded by an absolute constant by integration on each half. This proves the crude bound, also when $`v>2H`$, by restricting to valid row numbers. We absorb the fixed $`2^{32}`$ guesses into $`C_2`$.

For (2) take $`d'=d`$ and fix $`0<\epsilon<1/4`$. The ends $`h<\epsilon w`$ or $`h' < \epsilon w`$ contribute $`O(\sqrt\epsilon\,d^2 L)+o(d^2 L)`$ by (1) and (4). Partition $`h/w\in[\epsilon,1-\epsilon]`$ into intervals of fixed positive lengths at most $`\eta`$. On one such interval $`I`$ take the minimum and maximum of each index separately, for each row of the pair. By nesting, every pair of row sets **before translation and selection** lies between two fixed pairs of sets. The direction of change of the indices need not agree.

Write $`u_h=1/\sqrt{b_h b_{h'}}`$ and take $`u_*`$ to be any one of these values on $`I`$. The largest and smallest values of $`m(b_h)`$ on the interval have ratio $`1+o(1)`$ and diverge as $`v\to\infty`$. The ratio for $`k_d(b_h)`$ is at most $`1+O_\epsilon(\eta)+o(1)`$ by its formula and uniform divergence before rounding. These statements hold also for $`h'`$. The two first indices in each bounding pair are comparable, and the same holds for the remaining indices. Thus the number of field solutions of (3) in either bounding pair is

```math
\left(1+O_\epsilon(\eta)+o(1)\right)d^2 L u_*/\pi.
```

For each such solution, the number of row choices passing its box with both rows selected, multiplied by $`u_*`$, is between factors $`1+O_\epsilon(\eta)`$ times the left side of (1), since $`u_h/u_*=1+O_\epsilon(\eta)`$. Use the box translated by $`-G^{-1}y/p`$ in digit representatives. The right side of (1) is

```math
\beta_\delta\sum_{h\in I}\frac1{\sqrt{h(w-h)}}+o(1).
```

Indeed, approximate the continuous weight $`(x(1-x))^{-1/2}`$ on the interior by a step function and apply the uniform rotation discrepancy on each subinterval. All errors here are uniform in the field solution. Their additive form is important for boxes of small volume.

Multiplying by the number of field solutions cancels $`u_*`$. After summing over intervals and dividing by $`d^2 L`$, the interior contribution for this carry differs from

```math
\frac{\beta_\delta}{\pi}\int_\epsilon^{1-\epsilon}\frac{dx}{\sqrt{x(1-x)}}
```

by at most $`O_\epsilon(\eta)+o(1)`$ using the Riemann sums for each of $`w=v`$ and $`w=v-1`$. Let $`v\to\infty`$, then $`\eta\to0`$, then $`\epsilon\to0`$. The full integral is $`\pi`$ and the carry weights sum to one. This proves (2).

## 4. Uniform control of the old summands

Now keep only rows $`1\le h\le H`$ and allow the parameter $`d_h`$ to vary in $`[d_0,1]`$ on the selected rows, where $`d_0\in(0,1/2)`$ is fixed and the prime will be sufficiently large. Call this set $`U`$. Put $`Y=MH`$. It is contained in $`[M,2Y)`$ and has

```math
|U|\le C_3\sqrt{Y\log M}
\tag{5a}
```

since the square of its size is bounded by the sum of all self-counts of $`U_1`$, supported below $`6Y`$ and bounded by $`C_2 L`$ each. The constant does not depend on $`d_0`$.

Let the earlier set $`P`$ lie in $`[0,BM)`$ with $`|P|\le B\sqrt{M L}`$, for a fixed $`B`$. Take as $`D`$ the distinct digit vectors of its residues modulo $`M`$. Use [Part 3 of the nested-set note](PLANES.md) to choose $`G`$ and the functions, testing the two values $`1,d_0`$.

In a sum of an old element and an element of row $`h`$, the possible $`h`$ satisfy $`v-B-1\le h\le v`$. For each guess of the carries on the low digits the new transformed point must lie in $`G(b-D)`$ for a vector $`b`$ fixed by the output, the carries and $`h`$. Each old digit vector comes from at most $`\lceil B\rceil+1`$ old integers. Each old integer determines at most one partner. Thus

```math
2r_{P,U}(n)\le L\,q_B(v,d),
\qquad
q_B(v,d)=C'_B\sup_{h\ge\min(W,\max(1,v-B-1))}\psi_B(h,d)
\tag{5b}
```

when all relevant $`d_h\le d`$ and $`d\in\{1,d_0\}`$. The supremum is over integers. We suppress the dependence of $`q_B`$ on $`p`$. The constant absorbs both orders, the $`2^{32}`$ guesses, the bounded number of rows and the multiplicity. The threshold in the supremum uses $`W`$ because rows after the cutoff repeat the last field set before translation. In particular $`q_B(v,1)\to0`$ as $`v\to\infty`$ with $`v\le 2H`$ and $`\sup_v q_B(v,d_0)\to0`$ as $`d_0\downarrow0`$.

## 5. Choice of constants and rows

The following order of choices avoids a dependency between the lower constant and the amount of overlap.

By (2) take a decreasing nonnegative error bound $`e_*(v)\to0`$ for the relative error in (2) at all row sums at least $`v`$ within its stated range. One can take the supremum over the indicated primes, parameters and functions above a fixed sufficiently large prime threshold. In particular choose a **fixed** integer $`v_0\ge 3`$ with $`e_*(v_0)\le1/2`$. This is independent of the later choice of $`d_0`$ because (2) was uniform down to $`1/J`$.

Given an earlier endpoint $`X`$, choose a prime between $`(X/(2v_0))^{1/32}/2`$ and twice this number by Bertrand's postulate. Then

```math
X/C_0\le M\le X/(2v_0),\qquad C_0=2^{33}v_0.
\tag{6}
```

Starting sufficiently far out and repeating with $`X=Y`$ for the next step, the successive endpoints grow by a factor at least $`10 C_0`$, tending to infinity. In fact $`Y/X\ge H/C_0`$. Take $`B`$ large enough for every past union: all past points are below $`2X`$ and by (5a) their total number is at most $`2 C_3\sqrt{X\log X}`$ by geometric growth. In particular we may choose a fixed $`B`$ independently of $`d_0`$.

Choose an integer $`V_0>5C_0`$ so large that $`e_*(v)+q_B(v,1)\le1/4`$ for $`v\ge V_0`$ with $`v\le 2H`$. Fix $`d_0>0`$ small enough that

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
1-e_*(h)-q_B(h,1) & \text{otherwise}.
\end{cases}
\tag{8}
```

Before the final cutoff the parameters are nondecreasing. If $`V_0 < v\le 2H`$, every participating row has parameter at most $`\gamma_v=1-e_*(v)-q_B(v,1)`$, even after the cutoff. Hence by nesting, (2) and (5b),

```math
r_U(n)+2r_{P,U}(n)
\le L\big(\gamma_v^2(1+e_*(v))+q_B(v,1)\big)\le L.
\tag{9}
```

The last inequality uses $`0\le \gamma_v\le1`$ and $`\gamma_v=1-e_*(v)-q_B(v,1)`$. For $`v\le V_0`$ the same total is at most $`L/8`$ by (7).

There is also a useful end estimate. For $`n\ge Y/C_0`$, any self-sum has $`h+h'\ge H/C_0-2`$, hence at least one row in the final cutoff. Apply the two-parameter crude bound following (4) to each order, with $`d_0,1`$. This gives $`r_U(n)\le 2 C_2 d_0 L\le L/8`$. By (5b) the mixed contribution is $`o(L)`$ uniformly in this end range. Consequently the total there is at most $`L/4`$ for sufficiently large primes. This also covers $`v>2H`$.

Conversely, for $`v_0\le v\le H`$ all participating selected positive rows are present at parameter at least $`d_0`$. Thus (2) gives $`r_U(n)\ge d_0^2 L/2`$. If $`v\to\infty`$ with $`v\le H/(8C_0)`$, then

```math
r_U(n)\ge(1-o(1))L.
\tag{10}
```

Indeed, for each fixed $`b<1`$ close to 1, all rows after a fixed index and before the final cutoff contain the common-parameter rows for $`b`$. In the common-parameter count the omitted boundedly many initial indices, in either order, contribute $`o(L)`$ by (4), since the other truncated index tends to infinity. Apply (2) and then let $`b\uparrow1`$.

## 6. The infinite set

Start with the empty past and sufficiently large $`Y_0`$. Construct $`U_j`$ by taking $`X=Y_{j-1}`$ in (6), $`P=\bigcup_{i < j}U_i`$, and the choices above. Write $`M_j,H_j,Y_j,L_j`$ for its parameters. Take $`A=\bigcup_j U_j`$ as an ordinary set.

To upper bound the number of pairs, add the self-count and twice the mixed count at each step. Any overcount from overlapping sets is harmless. Step $`j`$ is supported in $`[M_j,4Y_j]`$. These intervals can meet only for consecutive steps by the growth condition. Away from overlaps (9) and the end estimates give the bound $`L_j\le\log n`$. In an overlap between steps $`j-1,j`$, we have $`n\ge M_j\ge Y_{j-1}/C_0`$, so the earlier step contributes at most $`L_{j-1}/4`$. Also $`n/M_j\le4C_0 < V_0`$, so the later one contributes at most $`L_j/8`$. In particular the ratio is at most $`1/2`$ throughout $`[M_j,2M_j]`$ for large $`j`$, since $`2M_j\le Y_{j-1}`$.

The intervals $`[v_0M_j,Y_j]`$ cover a tail by (6). On each such interval $`\log n\sim L_j`$ uniformly since $`\log H_j=o(L_j)`$. The single-block lower bound gives $`r_A(n)\ge (d_0^2/4)\log n`$ eventually.

For step $`j`$ let $`J_j`$ denote the parameter just chosen. Retain

```math
[M_j\exp(J_j),\ Y_j/(8C_0)]\cap\mathbb N
```

and take $`E`$ to be the complement of the union. Here $`\log H_j\sim L_j/J_j^{80}\gg J_j`$, so estimate (10) gives the asymptotic on the retained set. Within $`(Y_{j-1},Y_j]`$ the harmonic mass lost is $`O(J_j+1)`$, including if we stop partway through that interval.

Put $`s_j=\log Y_j`$. We have $`L_j=s_{j-1}+O(1)`$ and

```math
s_j-s_{j-1}=L_j/J_j^{80}+O(1),
\qquad
\log s_j-\log s_{j-1}\gg J_j^{-80}.
```

Here $`L_j/J_j^{80}\to\infty`$. For any step met before $`x`$, we have $`p_j\le M_j\le Y_{j-1}\le x`$, so $`J_j\le F(x)^{1/100}`$. Summing the lower bound for the logarithmic increments over the completed steps bounds their number by $`O(F(x)^{80/100}\log\log x)`$. Including one last interval, the loss is therefore $`O(F(x)^{81/100}\log\log x)`$, proving the theorem's harmonic estimate. The additional cap $`J_j\le\log\log\log p_j`$ gives logarithmic density zero by the same calculation, replacing $`F(x)^{1/100}`$ by $`\log\log\log x`$.

This leaves the all-integers transition problem open. The bounds on exceptional mass allow gaps of fixed multiplicative size at the changes of scale.
