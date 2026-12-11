# Longer blocks and a bound for the exceptional set

**Strengthening of the [rotation theorem](rotation.md).** For any nondecreasing real function $`F(x)\to\infty`$, there exist a set $`A`$ of positive integers, a constant $`c>0`$ and a set $`E`$ of positive integers such that

```math
c\log n\le r_A(n)\le\log n\quad(n\text{ sufficiently large}),\qquad
\frac{r_A(n)}{\log n}\longrightarrow1\quad(n\to\infty,\ n\notin E),
```

and

```math
\sum_{\substack{n\le x\\ n\in E}}\frac1n=o(F(x)\log\log x).
\tag{11}
```

We can require logarithmic density zero for $`E`$ regardless of how large $`F`$ is. The order of the quantifiers matters. The construction may depend on $`F`$. The intervals with ratio at most $`1/2`$ persist.

The proof uses a random selection of distant rows. The number of low digits is too large for a direct union bound over integer targets at the concentration scale used here. Instead, for each row sum we control **all translations of all boxes** along the same orbit. The number of different tests on the orbit is polynomial in its length.

## 1. Modified parameters

Retain $`p,M=p^{32},L=\log M`$. Take

```math
J=\left\lfloor\min\{F(p)^{1/100},\,\log\log\log p\}\right\rfloor,\qquad
W=\lfloor L/J^{64}\rfloor,\qquad
H=\lfloor\exp(L/J^{80})\rfloor.
```

We only use sufficiently large primes. Then $`J,W\to\infty`$, $`W=o(H)`$, $`H=p^{o(1)}`$, and $`\log H=o(W/J^4)`$. Write $`b_h=\min(h,W)`$. Replace the row indices in [the nested construction](nested.md) by

```math
m_h=\min\{J,\lceil(\log(e+b_h))^{1/4}\rceil\},\qquad
k_d(h)=\left\lfloor\frac{d\sqrt L}{\sqrt{\pi b_h}\,m_h^{15}}\right\rfloor
\qquad(J^{-1}\le d\le1).
```

They lie between 1 and $`\lceil\log p\rceil`$, and the expression before rounding is $`\gg J^{16}`$ even at the smallest parameter. On any range of large comparable indices $`h`$ the $`m_h`$ have ratio $`1+o(1)`$ and diverge. The number $`b_h`$ has relative variation at most that of $`h`$. These are precisely the rounding and comparison properties needed for the interval argument in (1) of the rotation theorem.

One may first choose the prefix functions just for the indices $`h\le W`$. The proof in [Part 3 of the nested construction](nested.md) has at most $`2WM`$ tests and is unchanged. The last mean bound uses $`k_d(h)m_h^{15}\le d\sqrt{L/(\pi h)}`$ on these indices. Thus the single-row mixed bound uses $`\psi_B(b_h,d)`$, or an upper bound obtained using the original uncapped fourth root in its numerator. For larger rows the same test at $`W`$ applies since it covers every translated target. In particular for a bounded range of possible row numbers near $`v`$, the mixed upper bound divided by $`L`$ tends uniformly to zero as $`v\to\infty`$ since $`W\to\infty`$. For a sufficiently small fixed $`d_0`$, the uniform small-parameter bound in (5) persists.

## 2. Uniform weighted estimates for the selected rows

Choose independent indicators $`X_h`$ for $`1\le h\le 2H`$ with probabilities $`\rho_h=\sqrt{b_h/h}`$. Rows up to $`W`$ are all present. Use the same indicators for all choices of the row parameters and all field targets.

Let $`t`$ be the vector of digit translations from the rotation theorem. For $`2\le w\le4H`$, take any interval of integers $`I`$ restricted to $`h,h'=w-h\in[1,2H]`$. Let $`Q`$ be any product of circular intervals in the 32-dimensional unit torus. There is a single outcome such that uniformly in $`w,I,Q`$,

```math
\sum_{\substack{h\in I\\ ht/p\bmod1\in Q}}
\frac{X_h X_{w-h}}{\sqrt{b_h b_{w-h}}}
=
\sum_{\substack{h\in I\\ ht/p\bmod1\in Q}}
\frac{1}{\sqrt{h(w-h)}}+o(1).
\tag{12}
```

This includes the unrestricted sum by using the full torus. For $`w\le W`$ the identity is exact. For $`w>W`$, apart from a possible diagonal term of size $`O(1/W)`$, the right side is the expectation of the left. Drop both ends where $`\min(h,w-h)< W/J^2`$. Their total on either side is deterministically $`O(1/J)`$: the larger truncated index is at least $`W/2`$, and one sums the inverse square root of the smaller index.

For the remaining terms group $`h`$ and $`w-h`$ as an unordered pair, deleting the diagonal. The resulting random terms are independent since distinct unordered pairs at a fixed sum share no index. Each is in $`[0,2J^2/W]`$ and their sum has expectation bounded by an absolute constant, by the integral comparison for $`\sum_{h=1}^{w-1}1/\sqrt{h(w-h)}`$. Thus their total variance is $`O(J^2/W)`$. Bernstein's inequality bounds the probability of deviation larger than $`1/J`$ by $`2\exp(-c_1 W/J^4)`$ for an absolute $`c_1>0`$.

On the $`2H`$ orbit points, a circular interval in one coordinate induces at most $`O(H^2)`$ subsets, by the two positions cutting the circular ordering, also when some coordinates coincide. Thus the number of tests including $`w`$ and $`I`$ is $`O(H^{67})`$. The union bound gives (12). In particular only rows are sampled, not the individual points of each row.

## 3. The row argument with thinning

Form the auxiliary set $`U_d`$ of [the rotation proof](rotation.md) with the modified indices and only rows with $`X_h=1`$. For each choice of carries equation (2) there still has the same right side for every row pair with sum $`w`$. Its box for $`G^{-1}y+ht`$ is a test of the type in (12), with the box translated by $`-G^{-1}y/p`$ in digit representatives.

The crude bound for one row pair in (3) becomes $`C_1 d^2 L X_h X_{h'}/(\pi\sqrt{b_h b_{h'}})`$. By (12) it still sums to $`O(d^2 L)`$ at any target, and to $`O(\sqrt\epsilon\,d^2 L)+o(d^2 L)`$ at the ends of the range. As before this works with $`dd'`$ for two different parameters. It also bounds counts for $`v>2H`$ by restricting to valid rows with $`w\le4H`$.

For clarity, on an interior interval of the rotation proof put $`u_h=1/\sqrt{b_h b_{h'}}`$. Its largest and smallest values differ by a factor at most $`1+O_\epsilon(\eta)`$. Let $`u_*`$ be its value at any one index of the interval. The upper and lower bounding sets obtained by nesting give field counts

```math
\left(1+O_\epsilon(\eta)+o(1)\right)d^2 L u_*/\pi.
```

For each solution in one of these fixed bounding pairs, the number of selected rows passing its box, multiplied by $`u_*`$, is bounded above and below by factors $`1+O_\epsilon(\eta)`$ times the left side of (12). Its right side is

```math
\beta_\delta\sum_{h\in I}\frac1{\sqrt{h(w-h)}}+o(1)
```

uniformly for these boxes. Indeed $`H/p=o(1)`$ as before, so the rotation discrepancy tends to zero on every fixed interior interval of positive relative length. Approximate the continuous weight $`(x(1-x))^{-1/2}`$ on $`[\epsilon,1-\epsilon]`$ by a step function to get the weighted version. Thus the field count times the box proportion has the same bounds after summation as in the unthinned proof. Taking the limits there proves (1), uniformly now for $`J^{-1}\le d\le1`$.

For the size estimate, the square of the number of points is the sum of all ordered self-counts. The crude uniform estimate and support in $`[0,6MH]`$ give (4) for the auxiliary set with $`d=1`$ and hence for its subsets.

We can therefore apply Parts 2–4 of the rotation proof. More explicitly, in (5) use the supremum starting at $`\min(W,\max(1,v-B-1))`$. This bound is nonincreasing in $`v`$ for each prime, is uniformly small when $`d=d_0`$ is small, and tends to zero as $`v\to\infty`$ for $`v\le 2H`$ and $`d=1`$. As with $`E(v)`$, take the supremum for all larger row sums within that range and all allowed primes to get a decreasing majorant independent of the prime. For $`v>2H`$ the same estimate at $`2H`$ suffices. The choices of $`v_0,C_0,B,V_0,d_0`$ and the subsequent scale thresholds go through, requiring $`J^{-1}\le d_0`$ eventually. The common-parameter lower comparison omits at most a fixed number of initial indices in each order. Their contribution is $`o(L)`$ since the other truncated index tends to infinity. Finally $`\log H=o(L)`$, so all comparisons of $`\log n`$ with $`L`$ remain valid.

## 4. Counting the discarded intervals

For step $`j`$ let $`J_j`$ denote the parameter just chosen. Retain

```math
[M_j\exp(J_j),\ Y_j/(8C_0)]\cap\mathbb N
```

and take $`E`$ to be the complement of the union. Estimate (10) gives the asymptotic on the retained set. The ratio still dips in the overlap intervals. Within $`(Y_{j-1},Y_j]`$ the harmonic mass lost is $`O(J_j+1)`$, including if we stop partway through that interval.

Put $`s_j=\log Y_j`$. We have $`L_j=s_{j-1}+O(1)`$ and

```math
s_j-s_{j-1}=L_j/J_j^{80}+O(1),
\qquad
\log s_j-\log s_{j-1}\gg J_j^{-80}.
```

Here $`L_j/J_j^{80}\to\infty`$. For any step met before $`x`$, we have $`p_j\le M_j\le Y_{j-1}\le x`$, so $`J_j\le F(x)^{1/100}`$. Summing the lower bound for the logarithmic increments over the completed steps bounds their number by $`O(F(x)^{80/100}\log\log x)`$. Including one last interval, the loss is therefore $`O(F(x)^{81/100}\log\log x)`$, proving (11). The additional cap $`J_j\le\log\log\log p_j`$ gives logarithmic density zero by the same calculation, replacing $`F(x)^{1/100}`$ by $`\log\log\log x`$.

This leaves the all-integers transition problem open. A small harmonic sum of exceptions cannot give the required positive limit along the discarded intervals.
