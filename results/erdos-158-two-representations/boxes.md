# Rectangles at different scales in sets with bounded sum multiplicities

**Partial theorem toward [Erdős 158](https://www.erdosproblems.com/158).** [General question](README.md) · [Issue 1136](https://github.com/1337isnot1337/solved-conjectures/issues/1136) · [Finite checks](check_boxes.py)

Call $A$ a $`B_2[g]`$ set if each integer has at most $g$ unordered representations as a sum of two elements of $A$, with equal elements allowed. The [question of Erdős, Sárközy and Sós, Problem 9, pp. 346–347](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) asks whether every infinite $`B_2[2]`$ set in the positive integers has zero lower density on the square-root scale.

A product of two Sidon sets in separate digit positions can have just two representations and still repeat short differences very often. We prove that a hypothetical counterexample must **depart from product structure** quantitatively on almost all scales. We allow incomplete products, a different cut of the digits at each scale and arbitrary dense subsets of a prefix.

## The restriction on a counterexample

Fix $`0<\epsilon<1/2`$ and a set $`\mathcal D`$ of positive integers totally ordered by divisibility. Examples include the powers of any one base and the place values in a fixed mixed radix. For a cut $`M\in\mathcal D`$ write an integer, after any translation $t$, as

```math
 n+t=X+MY,\qquad 0\le X\lt M.
```

Take a finite nonempty set $S$ and choose $n$ uniformly from it. Use bits for entropy, so $`H(X)=-\sum_x\Pr(X=x)\log_2\Pr(X=x)`$ with zero terms omitted. The mutual information of the two parts is

```math
 I_{M,t}(S)=H(X)+H(Y)-\log_2 |S|.
```

**Theorem 1.** If $`A\subseteq\mathbb N`$ is $`B_2[2]`$ or even $`B_2[3]`$, then for each positive integer $J$,

```math
 \sum_{j=J}^{2J}
 \sup_{S,M,t}\ \frac{|S|^2}{2^j}\,2^{-2I_{M,t}(S)}
 \ll_\epsilon 1 .
 \tag{1}
```

Here $`\varnothing\ne S\subseteq A\cap[0,2^j)`$, the translation is an integer and $`2^{\epsilon j}\le M\le2^{(1-\epsilon)j}`$ with $`M\in\mathcal D`$. An empty supremum contributes zero. The implied constant is uniform in the divisibility chain.

In particular fix $c>0$ and $u\ge0$. At most $`O_\epsilon(c^{-2}J\,2^{-2u})`$ indices in this range admit **any** such choice for which

```math
 |S|\ge c\,2^{j/2},\qquad
 I_{M,t}(S)\le \tfrac12\log_2 J-u .
```

Indeed each would contribute at least $`c^2 2^{2u}/J`$ in (1). Thus in a counterexample to Problem 9, on all but $o(J)$ scales in this range, the two parts of a uniform element of the prefix must share at least $`(1/2-o(1))\log_2 j`$ bits of information at every allowed cut. One may take $`u=\log_2\log_2 J`$ when $J$ is large.

If a set of $m$ points lies in the product of two coordinate sets of sizes $r,s$, then $`I\le\log_2(rs/m)`$ by the entropy bound for finite support. Thus for fixed $c,\delta>0$ there are only $`O_\epsilon(c^{-2}\delta^{-2})`$ scales in the range at which some such product is at least a fraction $`\delta`$ occupied by $`m\ge c\,2^{j/2}`$ points. The coordinate sets need not be Sidon. This excludes using such blocks of fixed positive relative density at regularly spaced logarithmic scales. It does not exclude arbitrary blocks satisfying the extension condition in the [original research note](https://github.com/1337isnot1337/solved-conjectures/blob/77cf5b27f28162dedc0564ca996cd3e7a450b223/research/erdos-158-b22-liminf/README.md).

## Why the number of representations matters

In a $`B_2[2]`$ set, any shape $`P=\{0,d,e,d+e\}`$ with four distinct points occurs by translation **at most once**. Given occurrences at $z$ and $w$, the four pairs

```math
 (z+p,\ w+d+e-p),\qquad p\in P,
```

have the same sum. If they give at most two unordered pairs, both orientations of two nondiagonal pairs must occur. The sets of first and second entries then coincide. This forces $`z+P=w+P`$ and hence $z=w$. The argument allows overlapping copies.

We will make the horizontal and vertical steps comparable across many different scales. The cost of doing so in a count of rectangles is at most the same factor as the reduction in the number of possible step pairs. A higher-dimensional version gives a threshold at powers of two for the method.

## A general box estimate

Let $k,g$ be positive integers with $`2^k>g`$, and fix $C\ge1$ and $`\epsilon>0`$. For each $`J\le j\le2J`$ take a set of occupied cells

```math
 E_j\subseteq\prod_{i=1}^k\{0,\ldots,L_{ji}-1\},\qquad
 L_{ji}\ge 2^{\epsilon j},\qquad
 V_j=\prod_i L_{ji}\le C2^j .
```

Allow empty sets. Suppose the maps

```math
 \Phi_j(x)=b_j+\sum_{i=1}^k q_{ji} x_i,\qquad
 1\le q_{ji}\le 2^{Cj},
```

have integer parameters, are injective on the occupied cells and send them to **disjoint** subsets of one $`B_2[g]`$ set. For each $i$, the steps $`q_{ji}`$ as $j$ varies belong to a divisibility chain. Different coordinates may use different chains.

Let $B(E)$ count ordered pairs of opposite corners $`(x,y)\in E^2`$ for which every vector with coordinate $i$ chosen from $`x_i,y_i`$ lies in $E$. This includes degenerate boxes. For a nonempty $E$ let $m=|E|$ and let $`I(E)=\sum_i H(X_i)-\log_2 m`$ for the coordinates of a uniform point.

**Theorem 2.** With $`m_j=|E_j|`$, the following bounds hold, using zero for empty terms.

```math
 \sum_{j=J}^{2J}\frac{m_j^2}{2^j}
      2^{-(2^k-2)I(E_j)}
 \ \le\ \sum_{j=J}^{2J}\frac{B(E_j)}{2^j}
 \ \ll_{C,k,g,\epsilon} 1 .
 \tag{2}
```

For $k=1$ this gives the usual short-difference bound for Sidon sets on disjoint blocks. For $k=2$ each box is a rectangle. The condition $`2^k>g`$ will be used only in comparing different occurrences of the same shape.

### From entropy to boxes

For independent coordinates with laws $`\mu_i`$ and a nonnegative function $f$, choose two independent values in each coordinate. The expected product of $f$ over the $`2^k`$ labelled corners is at least $`(\mathbb E f)^{2^k}`$. Indeed start with one random point. Duplicate coordinates one at a time. At each step the new expectation is the mean square of the previous product's conditional mean given the other coordinate values.

Take the laws to be the marginal laws of the uniform point of $E$, restricting each coordinate to its support. Set

```math
 f(x)=\mathbf{1}_{E}(x)\prod_i\mu_i(x_i)^{-1/2^{k-1}} .
```

Each sampled coordinate enters exactly $`2^{k-1}`$ corner factors, so all probability weights cancel, giving $B(E)$ for the expected product. By the arithmetic-geometric mean inequality on $E$,

```math
 \mathbb E f
 =\sum_{x\in E}\prod_i\mu_i(x_i)^{1-2^{1-k}}
 \ge m\,2^{-(1-2^{1-k})\sum_i H(X_i)} .
```

Raising to the power $`2^k`$ proves the first inequality of (2).

### Three counting facts

**Shape multiplicity.** For a nondegenerate box define $`d_i=q_{ji}|x_i-y_i|`$. Its images are one translate of

```math
 P=\left\{\sum_{i\in I}d_i:I\subseteq\{1,\ldots,k\}\right\}.
```

These $`2^k`$ points are distinct by injectivity. Two disjoint translates would give $`2^k`$ distinct unordered pairs of a common sum by reflecting one in the other as above. Thus all translates occurring for a fixed step vector meet any one of them. Their offsets differ from its offset by elements of $P-P$, of size at most $`3^k`$. For each translate there is at most one scale, and its minimum and maximum determine the unique lower and upper corners by injectivity and positivity of the steps. There are at most $`2^k`$ choices for the ordered opposite corners. A fixed vector therefore occurs at most $`6^k`$ times in total.

**Degeneracies.** At scale $j$ the sums of occupied cells have at most $`2^k V_j`$ possible integer images by counting coordinate sums. Hence $`m_j\ll_{k,g}\sqrt{V_j}`$. A slice at one fixed value of coordinate $i$ similarly has size $`O_{k,g}(\sqrt{V_j/L_{ji}})`$. Count degenerate boxes by their opposite corners, fixing one of them and then one coordinate in which they agree. Their number $D_j$ satisfies

```math
 D_j\ll_{k,g} V_j 2^{-\epsilon j/2}.
 \tag{3}
```

**Restricting pairs of coordinates.** Partition the values on axis $i$ into $r_i$ classes and require the two opposite corners to use the same class on that axis. Imposing this on all axes leaves at least $`B(E)/\prod_i r_i`$ boxes. Indeed impose one axis at a time. Fix the two choices on every other axis, respecting any restrictions already imposed. If $s$ values on this axis complete all required corners, they give $s^2$ choices before restriction and at least $`s^2/r_i`$ afterwards by Cauchy–Schwarz.

### Putting the step sizes on common lists

Put $`\delta=\epsilon/(16k)`$. Partition the indices into groups by placing all $`2k`$ numbers $`\log_2 L_{ji},\log_2 q_{ji}`$ in intervals of length $`\delta J`$ starting from zero. There are boundedly many groups in terms of the fixed parameters. Work within one nonempty group.

On axis $i$ let $`q_i^*=\max_j q_{ji}`$ and $`s_{ji}=q_i^*/q_{ji}`$, a positive integer at most $`2^{\delta J}`$. Use

```math
 H_i=\min_j\left\lfloor L_{ji}/s_{ji}\right\rfloor,
 \qquad W=\prod_i H_i .
```

The lengths on one axis differ by factors at most $`2^{\delta J}`$, so $`H_i\ge 2^{-1-2\delta J} L_{ji}`$ for every $j$ in the group. Indeed the ratio inside the floor exceeds one, and the floor loses at most a factor two. Consequently $`W\ge2^{-k-2k\delta J}V_j`$.

At scale $j$ partition each axis first by residues modulo $`s_{ji}`$, then within each residue into consecutive groups of at most $H_i$ values, taking full groups until the last. The number of classes on this axis is at most

```math
 L_{ji}/H_i+s_{ji}\le 2 L_{ji}/H_i .
```

Write $`B'_j`$ for the count after all restrictions. The third counting fact gives $`B'_j\ge 2^{-k} W B(E_j)/V_j`$. In a nondegenerate surviving box each actual step $d_i$ is a positive multiple of $`q_i^*`$ with multiplier less than $H_i$. This allows at most $W$ step vectors across the entire group. By the first two counting facts,

```math
 \sum_j B'_j\le 6^k W+\sum_j D_j
 \ll W\left(1+(J+1)2^{2k\delta J-\epsilon J/2}\right)
 \ll W .
```

These sums are over the group. Using $`V_j\le C2^j`$ gives the second inequality of (2) after summing the bounded number of group estimates.

## Returning to overlapping prefixes

For two coordinates use the rectangle count even when a set is specified as a matrix on a larger ambient grid, with zeros elsewhere. Its fourth root obeys the triangle inequality for nonnegative matrices. To see this write $`B(F)=\sum_{x,x'}(\sum_y F(x,y)F(x',y))^2`$. In the product with four different matrices on the four corners, first apply Cauchy–Schwarz in $`(x,x')`$ to the two row inner products. For each resulting sum of squares of mixed inner products, expand and apply Cauchy–Schwarz in $`(y,y')`$ to the two column inner products. The result is at most the product of the four fourth roots. Expanding $`B(F+G)`$ proves the triangle inequality.

For $i\ge1$ let $w_i$ be the maximum rectangle count divided by $`2^i`$ for $`A\cap[2^{i-1},2^i)`$, over translations and cuts

```math
 M\in\mathcal D,\qquad 2^{\epsilon i/2}\le M\le 2^{(1-\epsilon/2)i}.
```

Set the maximum to zero if the range is empty. It suffices to use $`0\le t<M`$, since other choices just shift the high part. The two coordinate lengths can be taken to be $M$ and $`\lceil 2^i/M\rceil+1`$, and the steps are $1,M$. The volume is at most $`3\cdot2^i`$. We can maximize separately in each disjoint block, so (2) gives $`\sum_{i=J}^{2J} w_i\ll_\epsilon 1`$. Indices without a cut may simply be omitted in that argument.

For a cut allowed in (1), set $`i_0=\lceil(1-\epsilon/2)j\rceil`$. It is allowed in the definition of $w_i$ whenever $`i_0\le i\le j`$, since $`(1-\epsilon/2)^2\ge1-\epsilon`$. The initial part below the first of those blocks has $`O(2^{i_0/2})`$ elements by the sum bound, hence at most $`O(2^{i_0})`$ ordered rectangles. If $R_j$ denotes the maximum rectangle count on the full prefix over the original permitted cuts and translations, the triangle inequality gives

```math
 (R_j/2^j)^{1/4}
 \ll 2^{-\epsilon j/8}+
 \sum_{i=i_0}^{j}2^{(i-j)/4} w_i^{1/4}.
```

The fourth-power sum over $`J\le j\le2J`$ is bounded by the triangle inequality in $`\ell^4`$, since the geometric weights are summable and $`\sum_{J/2\le i\le2J} w_i`$ is bounded by a constant number of applications of (2). Every subset of the prefix has at most $R_j$ rectangles in an allowed chart. The entropy lower bound therefore proves (1).

[Source comparison, scope and verification](boxes-review.md)
