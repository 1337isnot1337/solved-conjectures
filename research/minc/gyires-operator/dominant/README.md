# Gyires's permanent inequality for diagonally dominant matrices

**Partial theorem in [issue 56](https://github.com/1337isnot1337/solved-conjectures/issues/56), 12 December 2026.** Let $`A`$ be a real nonnegative doubly stochastic matrix of order $`n`$. Suppose that some permutation $`\pi`$ satisfies $`A_{i,\pi(i)}\ge1/2`$ for every $`i`$. Then with $`d_n=n!/n^n`$,

```math
 d_n\max\{\mathrm{per}(AA^t),\mathrm{per}(A^t A)\}\le \mathrm{per}(A)^2 .
 \tag{1}
```

Both comparisons are strict away from the uniform matrix. Hence [Gyires's four-term inequality](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14) holds with its equality characterization on this class. In fact $`\mathrm{per}(A^2)`$ is at most the geometric mean of the two Gram permanents by the [Fischer inner product argument](../README.md). The unrestricted conjecture remains open.

There is no bound on the second singular value below one here. For example take $`A=(I+B)/2`$ for an arbitrary doubly stochastic $`B`$, including positive matrices arbitrarily close to the identity. The [operator norm result](../README.md) instead allows arbitrary supports with second singular value at most $`1/4`$.

**Proof status.** The new argument for $`n\ge10`$ uses only an entropy calculation with explicit scalar inequalities. The refinement for $`5\le n\le9`$ uses a finite enumeration with [two implementations](AUDIT.md). We use previous results below order five. There is no independent mathematical review or Lean verification of this argument.

## Reduction and constants

The three quantities in (1) are invariant under independent row and column permutations. We may assume the specified entries are diagonal, so $`B=2A-I`$ is doubly stochastic. Write

```math
 H=I+B,\qquad G=HH^t,\qquad
 c_n=\begin{cases}
 2.524 & 5\le n\le9,
 \\ 2.535 & n\ge10 .
 \end{cases}
```

We will show that $`\mathrm{per}(G)\le (c_n^n/4)\mathrm{per}(H)^2`$ for $`n\ge5`$. This is enough because

```math
 d_n c_n^n\lt4.
 \tag{2}
```

Check (2) directly for $`5\le n\le10`$. Thereafter the ratio of successive left sides is $`2.535(n/(n+1))^n\le2.535(10/11)^{10}\lt1`$, since $`(1+1/n)^n`$ increases. Both sides of the resulting Gram inequality scale by $`4^{-n}`$ upon passing from $`H`$ to $`A`$. Apply the same proof to $`A^t`$.

For $`n=1`$ the claim is immediate. For $`n=2`$ write $`u=2A_{11}-1`$. Then $`\mathrm{per}(A)=(1+u^2)/2`$ and $`\mathrm{per}(AA^t)=(1+u^4)/2`$, giving (1) directly. For orders three and four we invoke [McBee, Theorems 2.5 and 1.1](https://hexagonmath.org/pdf/2612.00116v1), which apply to all doubly stochastic inputs in those orders.

## Cycles give a lower bound

For the rest assume $`n\ge5`$. Independently for each vertex $`i`$, choose one outgoing edge $`i\to j`$ with probability $`b_{ij}`$. Let $`C`$ count directed cycles, loops included. Each weak component of the resulting map contains exactly one cycle. We have

```math
 \mathrm{per}(H)=\mathbb E 2^C .
```

Indeed expand the permanent by choosing a subset of rows from $`B`$ and taking identity factors elsewhere. The subset must map bijectively to itself, so it consists of a selection of directed cycles. Every selection contributes once.

Write $`d_i'=b_{ii}`$ and let $`\eta_{ij}=\eta_{ji}`$ be the probability that $`\{i,j\}`$ is a whole weak component, for $`i\ne j`$. Put $`D=\sum_i(d_i')^2`$ and $`E=\sum_{i\lt j}\eta_{ij}`$. The probability that $`i`$ alone forms a component is at least

```math
 d_i'\prod_{k\ne i}(1-b_{ki})\ge d_i'\left(1-\sum_{k\ne i}b_{ki}\right)=(d_i')^2 .
```

If $`L`$ counts components of sizes one and two, then $`C-1\ge 2L/3`$. Indeed if any larger component exists we have $`C-1\ge L`$. Otherwise $`C=L\ge3`$ because $`n\ge5`$. Therefore Jensen's inequality gives

```math
 \mathrm{per}(H)^2\ge 4\exp\left(\frac43\log(2)\,(D+E)\right).
 \tag{3}
```

The point is that one cycle is guaranteed, giving the factor four. Small isolated components give a further gain. We next bound the extra cost of large entries of $`G`$ by the same two quantities.

## Bounding each Gram row

Fix $`i`$ and write $`d=b_{ii}`$. All Gram row sums are four. The diagonal satisfies

```math
 1\le G_{ii}=1+2d+\sum_k b_{ik}^2\le2+2d^2.
```

For any $`j\ne i`$, use $`x=b_{ij}`$, $`y=b_{ji}`$, $`f=b_{jj}`$. We have $`G_{ij}=x+y+\sum_k b_{ik}b_{jk}\le2`$, since the summand at $`k=i`$ is at most $`1-x`$ and the rest sum to at most $`1-y`$. Set

```math
 \lambda=d+y,\quad \mu=x+f,\quad
 \ell=(\lambda+\mu-1)_+,\quad u=1-d-x .
```

Both column sums $`\lambda,\mu`$ restricted to the chosen rows are at most one. The probability of a two-vertex component is

```math
 \eta_{ij}=(dy+xf+xy)\prod_{k\ne i,j}(1-b_{ki}-b_{kj})
 \ge x(y+f)\ell \ge x\ell^2.
 \tag{4}
```

Indeed the internal choices must stay inside the pair and cannot both be loops. The chance that no outside edge enters is at least $`\ell`$ by the union bound and the column sums. Also $`d+x\le1`$ gives $`\ell\le y+f`$.

The sum of two entries in row $`i`$ obeys

```math
 \begin{aligned}
 G_{ii}+G_{ij}
 &=(1+d)(1+\lambda)+x(1+\mu)+\sum_{k\ne i,j}b_{ik}(b_{ik}+b_{jk})
 \\ &\le(1+d)(1+\lambda)+x(1+\mu)+u(1-\ell)
 \\ &=3+d-(1+d)(1-\lambda)+x\mu-u\ell
 \\ &\le3+d+x\ell .
 \end{aligned}
 \tag{5}
```

For the first inequality each $`b_{ik}+b_{jk}`$ is at most both one and $`2-\lambda-\mu`$. The last line uses $`\mu\le1-\lambda+\ell`$ and $`x\le1+d`$.

Choose $`j=j(i)`$ attaining the largest off-diagonal entry. With these choices let $`h=d+x\ell`$, so $`d\le h\le1`$. The sum of two off-diagonal entries is at most three since $`G_{ii}\ge1`$. Thus (5) bounds the two largest entries in the row by $`3+h`$ in sum. The row is majorized by

```math
 (2+2d^2,\ 1+h-2d^2,\ 1-h,\ 0,\ldots,0).
 \tag{6}
```

The displayed vector is decreasing since $`h\ge d^2`$ and $`h\le1`$. If $`d\lt1`$, it equals the convex combination of $`(4,0,\ldots)`$ with weight $`d^2`$ and

```math
 (2,1+a,1-a,0,\ldots),\qquad a=\frac{h-d^2}{1-d^2},
```

with weight $`1-d^2`$. For $`d=1`$ just use the first row type, setting $`a=0`$.

## Combining the estimates

By the majorization theorem, the actual row is a convex combination of permutations of (6). Equivalently, for a linear functional on the row, sort its coefficients decreasingly and apply summation by parts to the partial-sum inequalities. This bounds the functional by its value on some permutation of (6).

The [row estimate](rows.md) bounds the permanent of any matrix with rows of the two specified types by a product, allowing the entries to be permuted separately in each row. The factors are $`4`$ for the first type and $`c_n(1+0.19a^2)`$ for the second. Multilinearity therefore gives

```math
 \mathrm{per}(G)\le c_n^n\prod_i
 \left(1+(4/c_n-1)d^2+0.19(1-d^2)a^2\right),
 \tag{7}
```

with each factor using its own row parameters. By (4), $`x\le1-d`$, and the weighted square inequality,

```math
 \begin{aligned}
 (1-d^2)a^2
 &=\frac{(d(1-d)+x\ell)^2}{1-d^2}
 \\ &\le 1.71d^2+(1+1/0.71)\eta_{ij}
 \end{aligned}
```

for $`d\lt1`$, and the bound holds trivially for $`d=1`$. Indeed $`d^2(1-d)^2/(1-d^2)\le d^2`$ and $`x^2\ell^2/(1-d^2)\le x\ell^2`$. Each unordered pair can be chosen at most twice. Taking logs in (7) and using $`\log(1+z)\le z`$ gives

```math
 \begin{aligned}
 \log\frac{\mathrm{per}(G)}{c_n^n}
 &\le (4/2.524-1+0.19\cdot1.71)D
     +2\cdot0.19(1+1/0.71)E
 \\ &\le0.92(D+E)\le\frac43\log(2)(D+E).
 \end{aligned}
```

For the last constant use $`\log2\ge2(1/3+1/81)`$. This and (3) give the required comparison. The strictness in (2) finishes the proof.
