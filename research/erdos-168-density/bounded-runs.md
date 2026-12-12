# A transcendence criterion from long bounded runs

**Partial result for [Erdős 168(ii)](https://github.com/1337isnot1337/solved-conjectures/issues/1362), 12 December 2026.** We use the [fixed labels and order](README.md#1-replace-the-boundary-correction-by-fixed-labels) and the [exact formula of Li, Li and Yang](https://arxiv.org/pdf/2612.11149v1). The proof is written, without independent review or Lean verification.

**Theorem.** Let $`\theta\in(19/12,8/5)`$ be irrational. Suppose there exists a **fixed** $`A_0`$ such that the regular continued fraction of $`\theta`$ contains arbitrarily long consecutive runs of partial quotients at most $`A_0`$. Then

```math
T(\theta)=\sum_{i\ge0,\ j\ge1} e_\theta(i,j)2^{-i}3^{-j}
```

is transcendental. In particular this holds for every badly approximable slope in this interval.

For $`\theta=\alpha=\log_2 3`$ we have $`\rho=49/54-T(\alpha)/3`$. The theorem covers a regime missing from the [large-digit criterion](README.md#5-the-infinite-criterion). We do **not** know that the hypothesis holds for $`\alpha`$. In particular one cannot infer arbitrarily long bounded runs from a finite computation.

The proof compares two pieces of the same irrational order. If $`T`$ were algebraic, the Subspace Theorem would force their weighted sums to agree to high accuracy. The two pieces see opposite orders of one horizontal and one vertical step, and counting the actual labels separates their sums.

## 1. A word in two kinds of blocks

Order horizontal steps $`H_i`$ at times $`i`$, $`i\ge1`$, and vertical steps $`V_j`$ at times $`\theta j`$, $`j\ge1`$. For bookkeeping place $`H_0`$ at the origin. Take consecutive convergents at the centers of the bounded runs, labeling the upper one $`p/q`$ and the lower one $`r/s`$. Suppress the sequence index $`n`$ and put

```math
P=p,\qquad ps-qr=1,\qquad
h=p-\theta q,\quad l=\theta s-r,\quad \xi=l/(h+l).
```

Pass to a subsequence on which their order in the continued fraction is fixed and the digit strings in both directions converge coordinatewise. Then $`r/p\to\beta`$ and $`\xi\to\xi_0`$, both irrational of bounded type, with $`\beta>0`$ and $`0\lt\xi_0\lt1`$. Indeed ratios of consecutive denominators in reverse order are continued fractions with the digits read backwards, and the absolute errors of consecutive convergents have ratio given by the forward complete quotient or its reciprocal. These follow by the convergent recursion and writing the number in terms of its complete quotient. The ratio of numerators has the same limit as the ratio of denominators. Taking a reciprocal or applying $`x\mapsto x/(1+x)`$ preserves these properties. In particular $`p,q,r,s\asymp P`$ and $`h,l\asymp1/P`$ by $`sh+ql=1`$.

A block $`C(a,b)`$ has $`a`$ horizontal and $`b`$ vertical steps. Its $`k`$-th vertical step is immediately after a total of $`\lfloor ak/b\rfloor`$ horizontal steps within the block, for $`1\le k\le b`$. Our word after the origin is the concatenation of blocks $`C(p,q)`$ and $`C(r,s)`$, choosing the former at step $`t\ge0`$ precisely if

```math
\lfloor(t+1)\xi\rfloor-\lfloor t\xi\rfloor=1. \tag{1}
```

To see this, write the current endpoint as $`(x,y)`$ and $`z=\theta y-x`$. Choose the upper block if $`z\ge h`$ and the lower otherwise. The new residual is respectively $`z-h`$ or $`z+l`$, giving rotation by $`l`$ on $`[0,h+l)`$ starting at zero. We check the floors inside each block. For the upper block, $`z-hk/q\ge0`$. If $`m`$ is the least positive residue of $`-pk`$ modulo $`q`$ in $`1,\ldots,q`$, then $`q-k\le ms`$ by $`ps\equiv1\bmod q`$. Thus

```math
z-hk/q\lt l+hms/q\le m/q.
```

For the lower block take $`m`$ the least positive residue of $`-rk`$ modulo $`s`$. Then $`k\le mq`$ and $`0\le z+lk/s\lt h+lmq/s\le m/s`$. This proves the claim including the endpoints.

For each fixed $`M`$ the first $`M`$ choices stabilize to (1) at $`\xi_0`$. Constants in the argument below may depend on the limiting digit bound and the slope. We take $`M`$ sufficiently large **first**, then $`n`$ sufficiently large for that $`M`$. In particular, any fixed range of scales between $`cP`$ and $`C M P`$ is covered by convergent denominators with successive ratios bounded in terms of $`A_0`$, once $`n`$ is large. Here $`c,C>0`$ can be fixed arbitrarily.

## 2. A small set of states

Let $`\omega=\exp(2\pi\mathrm i/3)`$ and write

```math
f(k)=\omega^{-\lfloor(1+\theta)k\rfloor},
\qquad S(y)=\sum_{k=1}^y f(k).
```

At a block start $`(x,y)`$ record $`x,y`$ modulo three, $`S(y)`$, the current and previous block types and an initial marker at $`(0,0)`$. The following assertions concern the first $`M`$ blocks.

1. There are $`O((1+\log M)^4)`$ distinct states, uniformly in $`n`$.
2. Partition the positive $`i`$ by the block containing $`H_i`$ and the positive $`j`$ by the block containing $`V_j`$. Include $`i=0`$ in the first horizontal block. On any product of a horizontal and vertical block the array $`e_\theta`$ in local coordinates depends only on their two states, for that $`n`$.

For the first claim, traversing a block adds to $`S`$ a fixed block sum multiplied by $`\omega^{-x-y}`$. In fact $`f(k)`$ is $`\omega`$ to the negative of the step number of $`V_k`$. Thus the two sums of starting phases, one per block type up to a given position, determine $`S`$ for fixed $`n`$. Each sum is an Eisenstein integer of size $`O(1+\log M)`$. To prove the bound we may fix the residues of the convergents along a subsequence. In the limiting word a phase at position $`t`$ has the form

```math
\omega^{a t+b\lfloor t\xi_0\rfloor},\qquad
a=-(r+s),\quad b=(r+s)-(p+q)\pmod3 .
```

These coefficients cannot both vanish by the determinant. Split $`t`$ modulo three. On each progression the fractional parts of $`t\xi_0/3`$ advance by $`\xi_0`$. Phase times the indicator of either block type is a step function on this circle with boundedly many intervals. If $`b\ne0`$ its integral is zero by cancellation over the three thirds. If $`b=0`$ the integrals cancel on summing the three progressions.

For clarity, sums of such functions over $`N`$ steps differ from $`N`$ times the integral by $`O(1+\log N)`$, uniformly in the starting point. For a convergent denominator $`Q`$ of $`\xi_0`$, the first $`Q`$ orbit points are within $`1/Q`$ of the points of a translated uniform grid by the convergent error estimate. Each interval count is thus correct to $`O(1)`$. Greedily decompose $`N`$ into blocks of convergent lengths. Bounded digits and at least Fibonacci growth give $`O(1+\log N)`$ blocks. This proves the asserted phase bound, hence the state count by counting lattice points.

For the second claim, consider the counts just before event $`(i,j)`$. In ordinary row $`j+k`$ the preceding length is

```math
i-\lfloor\theta k\rfloor,\qquad -j\le k\le H=\lfloor i/\theta\rfloor.
```

The sum of $`\omega^{a-b}`$ over earlier ordinary events $`(a,b)`$ is therefore

```math
\frac{1}{1-\omega}
\left(
\frac{1-\omega^{-j-H-1}}{1-\omega^{-1}}
-\omega^{i-j}\big(1+S(H)+\omega\overline{S(j)}\big)
\right). \tag{2}
```

Indeed $`f(-k)=\omega\overline{f(k)}`$ for $`k>0`$. Each of the two sums in (2) is obtained by continuing the corresponding state within its block, using the prefix through $`H_i`$ or $`V_j`$. The same steps give all required residues. The character sum determines counts modulo equal additions to all three entries.

Include the initial $`(1,0,0)`$ and apply the fixed label changes in rows $`0,1,3`$. Their lengths are $`\max(0,i-\lfloor\theta(k-j)\rfloor)`$ for these row numbers $`k`$. For $`j>3`$ their residues use just $`i`$ and $`\lfloor\theta(j-k)\rfloor`$ modulo three, available from $`V_j`$ and the preceding three vertical steps. The previous block type suffices if a boundary intervenes, as the block lengths tend to infinity. For $`j\le3`$ small values are identifiable by the initial marker, and $`i\ge5`$ ensures the unclipped lengths are nonnegative. Each change depends only on the row length modulo three, up to equal additions. The jump is determined by the resulting counts modulo equal additions and the labels at $`(i,j)`$. This proves the second claim.

## 3. What algebraicity would force

Use four variables $`U=(X,Z,Y,W)`$ with specialization

```math
U_n=(2^{-p},2^{-r},3^{-q},3^{-s}).
```

For an exponent $`(a,b,c,d)`$ its horizontal and vertical weights are

```math
u=a+\beta b,\qquad v=(\alpha/\theta)(c+\beta d).
```

Thus the three weights of the [width lemma](width.md) at infinity, 2 and 3 are $`u+v,-u,-v`$. They have no common nonzero integer zero by irrationality of $`\beta`$.

Pass to a further subsequence to fix the equality pattern of the states among the first $`M`$ blocks. Let $`C_n`$ consist of 1 and the block sums for the pairs of states. A horizontal block starting at $`(x,y)`$ and a vertical block starting at $`(x',y')`$ give the entry

```math
\sum_{i,j\ {\rm in\ the\ two\ blocks}} e_\theta(i,j)2^{-(i-x)}3^{-(j-y')}.
```

All entries are bounded by one. Their common denominator divides $`2^{\max(p,r)}3^{\max(q,s)}`$. Thus the lemma applies with $`B=(1+\alpha/\theta)\max(1,\beta)`$ and $`m=O((1+\log M)^8)`$ entries.

Write $`D_t=X^{a_t}Z^{b_t}`$ and $`E_t=Y^{a_t}W^{b_t}`$ for the numbers $`a_t,b_t`$ of upper and lower blocks strictly before position $`t`$. Let $`e(t,j)`$ denote the unit column selecting the block sum for positions $`t,j`$, and $`e_*`$ the one selecting 1. Suppose $`T(\theta)`$ is algebraic. Use the polynomial column

```math
F=\sum_{0\le t,j\lt M}D_t E_j e(t,j)-T(\theta)e_*.
```

Then $`\lvert F(U_n)^{\mathsf T}C_n\rvert\le 2^{-cMP+o(P)}`$ for a constant $`c>0`$ independent of $`M`$, by the geometric tails in both coordinates. The width lemma supplies $`\Delta,A,I`$. Multiplying $`\Delta,A`$ by one common monomial we may put the minima of $`u`$ and $`v`$ separately at zero, since they use disjoint variables. Hence

```math
\begin{aligned}
0\le u,v\le R&\quad\text{on the supports of }\Delta,A,
\\ u+v\ge cM-R&\quad\text{on the support of }AF,
\qquad R=m B.
\end{aligned} \tag{3}
```

In particular $`R=o(M^{1/4})`$.

Here is the consequence we will use. Take two positions $`t_+,t_-\asymp M^{1/2}`$, at which the preceding $`J=\lfloor M^{1/4}\rfloor`$ states agree in order (the states at the two positions need not agree). The positions and matches are fixed along our subsequence. Define

```math
G_\pm=\sum_{t_\pm\le t\lt M,\ 0\le j\lt M}
   (D_t/D_{t_\pm}) E_j e(t,j).
```

Every term of $`A(G_+-G_-)`$ has weight $`u+v\ge M^{1/3}`$. Indeed in $`AF/D_{t_\pm}`$ all terms of smaller weight vanish by (3). The constant part of $`F`$ and the horizontal blocks more than $`J`$ positions before the cut have strictly negative horizontal weight even after multiplication by $`A`$, since each block has horizontal weight at least $`\min(1,\beta)`$. The preceding $`J`$ positions give identical polynomials in the two expressions after division, by the state and type matches. The tails have only nonnegative horizontal weights. Comparing all terms of nonnegative horizontal weight and total weight below $`M^{1/3}`$ proves the assertion.

Let $`x_\pm`$ be the actual horizontal coordinates at the starts of blocks $`t_\pm`$. By (2) of the [width lemma](width.md), $`\lvert\Delta(U_n)\rvert\ge 2^{-2RP+o(P)}`$. Using $`A(U_n)^{\mathsf T} C_{n,I}=\Delta(U_n)C_n`$ and restoring the exponentially small omitted tails therefore gives

```math
\left\lvert
\sum_{a\ge1,\ j\ge1}2^{-a}3^{-j}
  \big(e_\theta(x_++a,j)-e_\theta(x_-+a,j)\big)
\right\rvert \le 2^{-2P}. \tag{4}
```

Here $`M`$ is sufficiently large that $`M^{1/3}-2R>3`$, then $`n`$ is sufficiently large. Only fixed polynomials remain when $`n`$ tends to infinity.

## 4. Producing the two positions

We give details because matching the entire preceding count state is stronger than matching a word of steps. For a near return $`(u,v)`$ in this section write

```math
\delta=\theta v-u,\qquad B(v)=S(v-1).
```

The letters $`u,v`$ here denote integers, distinct from the weights of Section 3. If $`u+v\equiv0\bmod3`$ and $`0\lt\lvert\delta\rvert\lt1`$, then $`f(v)`$ is $`g_+=1`$ for positive sign and $`g_-=\omega`$ for negative sign.

Put $`K=M^{1/2}`$. We first find four successive choices $`(u_i,v_i)`$, in increasing size with $`v_i\asymp KP`$, such that

* $`u_i/v_i`$ is a reduced endpoint in the mediant search for $`\theta`$ and $`3\mid u_i+v_i`$,
* the four signs of $`\theta v_i-u_i`$ agree, say $`\epsilon`$, and $`v_i\bmod3`$ is the same, say $`\sigma\in\{1,2\}`$,
* the successive sizes grow by a sufficiently large constant factor, independent of $`M,n`$.

In the mediant search one keeps adjacent fractions bracketing $`\theta`$, replacing one endpoint by the mediant at each step. The consecutive convergents appear in this process, with intermediate fractions obtained by repeatedly adding the vector of the fixed endpoint. This follows from the continued fraction recursion, since the next complete quotient specifies how many additions keep the moving endpoint on its side. In the bounded runs the number of consecutive steps retaining an endpoint and the ratios of adjacent denominators are bounded in terms of $`A_0`$. Among adjacent endpoints whose numerator-plus-denominator residues are both nonzero, opposite residues give a zero residue at the next mediant, and equal ones do so one step later. Thus zero residues recur within bounded gaps. At a zero residue, reduction forces $`\sigma\ne0`$. Starting just above $`KP`$, take thirteen such endpoints spaced by at least the desired factor. Bounded growth and bounded gaps put them all below a fixed multiple of $`KP`$, using only a bounded additional number of digits. Four have the same sign and residue.

For each chosen endpoint there is no rational of denominator smaller than $`v_i`$ between it and $`\theta`$, by adjacency with the other endpoint. Hence all floors $`\lfloor\theta k\rfloor`$ for $`1\le k\lt v_i`$ agree with those of $`u_i/v_i`$. Multiplication by $`(u_i+v_i)/3`$ permutes residues modulo $`v_i`$, so

```math
B(v_i)=\sum_{k=1}^{v_i-1}\omega^{-\lfloor3k/v_i\rfloor}
=\begin{cases}
0 & \sigma=1,
\\ \omega^2 & \sigma=2.
\end{cases} \tag{5}
```

Call this common value $`b`$. It satisfies $`b=\omega\overline b`$.

We spell out the separation needed for adding these vectors. At the scales in question $`\lvert\theta v_i-u_i\rvert`$ lies between fixed positive multiples of $`1/v_i`$, and $`\|\theta k\|_{\mathbb R/\mathbb Z}\gg1/v_i`$ for $`1\le k\le v_i`$. The upper bound follows from the other endpoint of the bracket. For the lower bounds use a convergent with denominator $`Q`$ just above $`2v_i`$, hence $`Q=O(v_i)`$. Its grid distances for these $`k`$ are at least $`1/Q`$ and the perturbation is less than $`1/(2Q)`$. Thus the spacing factor can be chosen so the sum of the absolute errors of all larger selected vectors is less than half each of these lower bounds.

Start with vector 4 and subtract vector 3, obtaining $`L`$. Also form $`L'=L-(u_2,v_2)+(u_1,v_1)`$. Both coordinates of each of $`L,L'`$ are multiples of three. Both second coordinates are of order $`KP`$. Their errors have opposite signs, respectively $`-\epsilon`$ and $`\epsilon`$, and size $`O(1/(KP))`$. **Their $`B`$ values are equal.** Indeed if a current sum has second coordinate $`y`$ and uses only larger vectors, then for $`1\le k\le v_i`$ we have $`f(y+k)=f(k)`$ and $`f(y-k)=\omega\overline{f(k)}`$ by separation and the residue of the sum. Consequently subtracting vector $`i`$ changes $`B(y)`$ by $`-b-g_{-\epsilon}`$. Adding vector $`i`$ changes it by $`f(y)+b`$. Starting at $`b`$ gives $`-g_{-\epsilon}`$ at $`L`$. After the next subtraction the sign is still $`-\epsilon`$, so adding vector 1 restores $`-g_{-\epsilon}`$ at $`L'`$.

Write $`(u_\pm,v_\pm)`$ for these two vectors indexed by the sign of their errors. For each, the point

```math
(x_\pm,y_\pm)=(u_\pm-p,v_\pm-q)
```

is a block start. Indeed its residual is $`h+\delta_\pm\in[0,h+l)`$. Its integer expansion in the unimodular basis $`(p,q),(r,s)`$ has nonnegative coefficients, since its size is of order $`KP`$, $`h,l\asymp1/P`$ and the residual is $`O(1/P)`$. More explicitly for $`(x,y)`$ they are $`xs-yr=yl-sz`$ and $`yp-xq=yh+qz`$. If they sum to $`t`$, the residual condition forces the first coefficient to be $`\lfloor t\xi\rfloor`$, as in (1). This gives $`t_\pm\asymp K`$. Pass to a further subsequence to hold the positions fixed.

The preceding $`J+1`$ block types agree. In units of $`h+l`$ the two residuals are $`1-\xi+O(1/K)`$. Going backwards $`a`$ steps places them at $`1-(a+1)\xi+O(1/K)`$ modulo one. For $`a=1,\ldots,J+1`$ the unperturbed points are at distance $`\gg1/J`$ from both endpoints of the coding intervals, zero and $`1-\xi`$, by bounded type of $`\xi_0`$ and convergence for fixed $`M`$. The grid argument above applied to $`\xi_0`$ gives this bound. Thus all the choices agree for sufficiently large $`M,n`$.

At corresponding earlier starts the residues of both coordinates agree. To compare $`S`$ at these points, subtract from $`B(v_\pm)`$ the contributions going back to the starts. These use $`f(v_\pm-k)`$ with $`1\le k=O(JP)`$. They coincide because $`\|\theta k\|_{\mathbb R/\mathbb Z}\gg1/(JP)`$ by the same grid argument, whereas $`\lvert\delta_\pm\rvert=O(1/(KP))`$. So the preceding $`J`$ states indeed agree. This is exactly the hypothesis for (4).

## 5. Separating the sums

For all $`1-p\le i\le 10`$ and $`j\ge1`$, compare the events $`(u_\pm+i,j)`$. The ordinary rows indexed $`j+k`$ with $`k\lt0`$ have lengths congruent modulo three. In the middle range $`0\le k\lt v_\pm`$ the lengths are $`u_\pm+i-\lfloor\theta k\rfloor`$. Even for negative $`i`$ this formula with no clipping represents the actual counts modulo equal additions **only after correcting any negative lengths**. For clarity we handle the two ranges separately.

* For $`1-p\le i\lt0`$, use the character formula (2) at $`(u_\pm+i,j)`$. The last index $`\lfloor(u_\pm+i)/\theta\rfloor`$ is $`v_\pm+\lfloor(i-\delta_\pm)/\theta\rfloor`$. The second term is the same negative integer for both signs, by separation from the grid for $`k=O(P)`$. Thus the prefix sums from $`B(v_\pm)`$ agree after removing the same final contributions as in Section 4. The row corrections agree too, since $`u_\pm+i`$ are large and congruent. So **the jumps agree** throughout this range.
* For $`0\le i\le10`$, all the middle lengths are nonnegative. Their ordinary character sum, by (5) and the computed $`B(v_\pm)`$, is
```math
-\omega^{i-j}\frac{1-g_{-\epsilon}}{1-\omega}
=-\eta\omega^{i-j},
\qquad \eta\in\{0,1\}.
```
  Indeed the starting terms sum to zero since $`v_\pm`$ is divisible by three. The remaining rows $`j+v_\pm+k`$ for $`k\ge1`$ have lengths $`\max(0,i-\lfloor\theta k\rfloor)`$ by the small errors. The row $`j+v_\pm`$ has length $`i`$ for positive error and $`i+1`$ for negative error. The fixed changes to rows $`0,1,3`$ use the same lengths modulo three on both boards. Thus at positive error the preceding counts, up to adding a constant triple, are $`W`$ described below. At negative error there is one additional label of colour $`i-j`$.

Explicitly, to get $`W`$ start with $`(1,0,0)`$. Count ordinary colours in rows $`k=0,\ldots,j-1`$ of lengths $`i-\lfloor\theta(k-j)\rfloor`$ and in rows $`j+k`$, $`k\ge0`$, of lengths $`\max(0,i-\lfloor\theta k\rfloor)`$. Subtract $`\eta`$ from colour $`i-j`$. Finally apply the fixed label changes for the actual rows $`k=0,1,3`$ with lengths $`i-\lfloor\theta(k-j)\rfloor`$ reduced modulo three, even when the displayed representative is negative. These adjustments correspond to the large original lengths before discarding the middle rows.

Write $`A`$ for the added labels at $`(i,j)`$, $`D`$ for a unit of colour $`i-j`$ and $`m(W)`$ for the least entry. The negative-error jump minus the positive-error jump is

```math
H=m(W+A+D)-m(W+A)-m(W+D)+m(W).
```

The following [exact calculation](check_bounded_runs.py) uses only $`2^i3^j\le1024`$. All necessary nonzero floor arguments have multiplier of absolute value at most six, so $`27/17`$ gives the same floors throughout our interval, whose endpoints are Farey neighbours.

| $`\eta`$ | Sum of $`H/(2^i3^j)`$ through 1024 |
| --- | --- |
| 0 | $`187/1458`$ |
| 1 | $`-2015/31104`$ |

The total omitted weight for $`i\ge0,j\ge1`$ is less than $`1/100`$, by subtracting the included weights from one. Each jump difference has absolute value at most one. Since $`x_\pm=u_\pm-p`$, the left side of (4) is therefore at least $`2^{-p}/20`$. This contradicts (4) for large $`P=p`$. The theorem follows.

## Checks and limits

Run `python3 check_bounded_runs.py` in this directory. It recomputes the finite table and checks the constructions on finite grids. The general proof uses the [width argument](width.md) and the p-adic Subspace Theorem. The finite check cannot establish an infinite continued fraction condition on $`\alpha`$. See the [source notes](SOURCES.md) for the underlying optimization results.
