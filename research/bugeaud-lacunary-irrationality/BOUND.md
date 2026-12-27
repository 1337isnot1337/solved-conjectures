# A computable bound for the size of the window test

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3209)

Use the score $`T_H(m)`$ of the [general formula](https://github.com/1337isnot1337/solved-conjectures/blob/cfe64d3aa03e011ea8cd4eadc0c5a0e4810b5792/research/bugeaud-lacunary-irrationality/README.md) and put

```math
 L_H=\max\left\{2,\limsup_{m\to\infty}T_H(m)/m\right\}.
```

**Theorem C.** Given rationals $`a>1`$, $`R>2`$ and $`0\lt \varepsilon\lt 1`$, one can compute an integer $`H_0`$ such that for **every** increasing sequence of positive integers with $`n_{j+1}\ge a n_j`$ eventually, and **every** fixed $`H\ge H_0`$,

```math
 0\le \min\{\mu(\xi),R\}-\min\{L_H,R\}\le\varepsilon,
 \qquad \xi=\sum_{j\ge1}2^{-n_j}.
 \tag{1}
```

One may take the limit superior over any prescribed increasing sequence of scales with consecutive ratios tending to one.

This bounds the parameter of the finite test, independently of the sequence. It gives no bound on the scale at which a high score will occur. The proof will only need qualitative applications of the Subspace Theorem. The issue is that relations obtained from it may have arbitrarily large coefficients. We use bounded-degree independence to control the supports, then replace these coefficients by determinants and turn their powers of two into extra shifts.

## 1. Parameters and a finite tree of changes of coordinates

Write $`u=\min\{\mu(\xi),R\}`$. The lower inequality in (1) follows from Section 2 of the general formula. If $`u\le2+\varepsilon`$ the upper inequality is automatic. Otherwise set

```math
 t=u-\varepsilon/4,\qquad
 \delta=\frac{\varepsilon}{20R},\qquad h=1+\delta,\qquad
 B=R+1,\qquad t_0=2+3\varepsilon/4 .
```

Thus $`t>t_0>2h`$. Take approximations as in Section 5 of the general formula, with $`N=\lfloor\log_2 q\rfloor\to\infty`$. Subtract positions up to $`\delta N`$ and drop the tail past $`BN`$. The middle positions form a vector $`n=n(N)`$ of length $`l`$, for which

```math
 \max(|p_N|,q_N)\le 2^{hN+o(N)},\qquad
 \left|\sum_{i=1}^l 2^{-n_i(N)}-p_N/q_N\right|\le 2^{-tN+o(N)} .
 \tag{2}
```

Here $`q_N>0`$ and the subscript $`i`$ on $`n_i(N)`$ denotes a local index. The length is eventually at most any positive integer $`l_*`$ with $`a^{l_*}>B/\delta`$. Pass to a subsequence with constant length. An empty middle window needs only shift zero and will be covered in Section 4.

For each $`1\le l\le l_*`$ build the following finite tree. A node has integer matrices $`U,W`$ of sizes $`d\times l`$ and $`l\times d`$. The initial node has $`U=W=I_l`$. Along a path used in the proof the matrices give

```math
 v_N=U n,\qquad n=Wv_N+c,\qquad c=(I_l-WU)n
 \tag{3}
```

with $`c`$ constant on the subsequence. Its value need not be known in building the tree. We only use nodes with $`d\ge1`$. Write $`\|A\|_{\mathrm{row}}`$ for the maximum of the sums of absolute values in the rows of a matrix. At the node set

```math
 C=B\|U\|_{\mathrm{row}},\qquad K=\max(1,\|W\|_{\mathrm{row}}).
```

Compute integers $`D,e,E,F`$ as follows.

**First,** choose $`D\ge2`$ so large that

```math
 (h-t_0)D^d+h(D+2K)^d\lt 0,\qquad e=d(D+2K).
```
**Second,** write $`M_b=\binom{b+d}{d}`$. Choose $`E\ge 2e`$ so large that

```math
 r_*=M_{E-e}\ge2,\qquad
 k_*=M_E-2M_{E-e}+M_{E-2e},\qquad
 2 k_* E C\lt \delta r_*/2 .
 \tag{4}
```

This is possible by the second difference estimate in Section 3 of the general formula.
**Third,** set $`F=4(E+e+K+1)`$. For each primitive integer row $`b`$ of length $`d`$ with $`0\lt \|b\|_1\le F`$, complete $`b`$ to the last row of a unimodular integer matrix $`J`$. This can be done by the Euclidean algorithm. If $`d>1`$, create one child for this row. Its matrices are $`JU`$ without the last row and $`WJ^{-1}`$ without the last column.

All branching is finite, and the dimension drops at each step. The tree is computable from $`a,R,\varepsilon`$.

To choose a node for (2), start at the root. If $`|b v_N|`$ fails to tend to infinity for any such row, pass to a subsequence on which $`b v_N`$ is constant and take its child. Equation (3) persists since the last component of $`Jv_N`$ is now fixed. At $`d=1`$ such a step would make all middle positions fixed, impossible as $`n_i(N)>\delta N`$. Thus we reach a node with

```math
  |b v_N|\to\infty\qquad(0\lt \|b\|_1\le F,\ b\in\mathbb Z^d).
 \tag{5}
```

Dividing out the common divisor of the entries gives the assertion for nonprimitive rows too. Pass to a subsequence with $`v_N/N\to\lambda`$. Then $`\|\lambda\|_\infty\le C`$.

## 2. Height with bounded independence

Use the notation $`X_N=(2^{-v_{1,N}},\ldots,2^{-v_{d,N}})`$, $`w(b)=b\lambda`$, and denote the rows of $`W`$ by $`\alpha_i`$. Put

```math
 S(X)=\sum_{i=1}^l2^{-c_i}X^{\alpha_i}.
```

By (5) the real and 2-adic estimates (6) of the general formula hold for any fixed rational Laurent polynomial for which the pairwise differences of the exponents have 1-norm at most $`F`$. Only those differences enter the dominance argument.

Apply the proof of the quotient lemma to (2), taking $`A=\{0,\ldots,D-1\}^d`$. The second box, the union of $`A`$ and its translates by $`\alpha_i`$, has size at most $`(D+2K)^d`$. Our choice of $`D`$ gives the necessary strict inequality. The Subspace Theorem gives a relation representing $`p_N/q_N`$ on a subsequence by a fixed Laurent quotient supported in $`[-K,D-1+K]^d`$. The denominator is nonzero by (5), since differences within the box have 1-norm at most $`e`$. Multiply both polynomials by $`\prod_{j=1}^d X_j^K`$ and cancel common factors to get coprime ordinary polynomials $`P,Q`$ of degrees at most $`e`$. Nonzero factors before cancellation evaluate to nonzero values eventually, again by (5).

We claim their combined weight span is at most $`h+\delta`$. This is immediate if $`P=0`$, taking $`Q=1`$. Otherwise repeat the height calculation of the general formula with degree cutoff $`E`$. Here are the precise bounds to check the use of (5). With $`p,q`$ the degrees of the two polynomials, the space of multiples has dimension and codimension

```math
 r=M_{E-p}+M_{E-q}-M_{E-p-q}\ge r_*,
 \qquad k=M_E-r\le k_* .
```

The last bound follows since the mixed difference increases with each step size $`p,q`$, by the nondecreasing first differences of $`M_b`$. The two echelon bases therefore bound the logarithm to base two of the product of local linear forms by $`(2k_*EC+o(1))N`$. If the odd common divisor after clearing powers of two were at least $`2^{\delta N}`$ infinitely often, division by it would subtract at least $`r\delta N`$. By (4) the Subspace Theorem would give a nonzero polynomial of degree at most $`E`$ vanishing on infinitely many $`X_N`$. This contradicts (5), since differences have 1-norm at most $`2E`$. Thus the odd divisor is eventually below $`2^{\delta N}`$. The height identity and (2) prove the claim.

Normalize by the monomial of $`Q`$ with least actual exponent on a further subsequence. With the same letters for the normalized polynomials, $`Q`$ has a constant term, every other term has actual exponent tending to positive infinity, and all weights in $`P,Q`$ are at most $`h+\delta`$. All exponent vectors now have 1-norm at most $`2e`$. The differences in $`QS-P`$ have 1-norm at most $`4e+2K\le F`$. By (2) and real dominance, every term of $`QS-P`$ has weight at least $`t`$. In particular, the coefficients of $`QS`$ vanish throughout the open weight interval

```math
 (h+\delta,t).
 \tag{6}
```

## 3. Replacing large coefficients by bounded lists of shifts

Keep the support of the normalized $`Q`$ as a set of allowed exponents $`z`$. It contains zero and has size at most $`M_e`$. Regard the coefficients as unknowns $`d_z`$. Equation (6) is a homogeneous linear system with columns indexed by $`z`$, whose entries in row $`y`$ are

```math
 \sum_{i:z+\alpha_i=y}2^{-c_i}.
```

It has a solution with $`d_0\ne0`$. Hence column zero is a linear combination of a linearly independent selection of other columns. Choose an invertible square minor on these columns, solve on those rows and clear by its determinant. The solution works for all rows because the combination exists and is unique on the selected columns. For a zero column at zero, just take $`d_0=1`$ and all other coefficients zero.

In this way each $`d_z`$ is a signed determinant of size at most $`M_e`$ or zero. Expanding all determinants shows that

```math
 \sum_z d_z\,2^{-zv_N}
 =\sum_{\nu=1}^{J_*}\epsilon_\nu 2^{-s_\nu},
 \quad
 s_\nu=zv_N+c_{i_1}+\cdots+c_{i_j},\quad
 \epsilon_\nu=\pm1,\quad j\le M_e,
```

where the total number $`J_*`$ of summands satisfies

```math
 J_*\le J_0=M_e\,(M_e!)\,l^{M_e}.
```

The index $`z`$ can vary with $`\nu`$. By (3) each $`s_\nu`$ is a signed sum of at most

```math
 A_0=2e\|U\|_{\mathrm{row}}+M_e\|I_l-WU\|_{\mathrm{row}}
```

middle positions, counting repetitions. These bounds are independent of the values of the constants $`c_i`$.

Discard entire lists for which $`d_z=0`$. For each remaining $`z`$, sort its list by position and discard the longest initial part whose signed dyadic sum is zero, allowing the empty initial part. This depends only on the fixed offsets within the list and leaves no nonempty zero prefix. The first retained position over all lists, say $`s_*`$, comes from $`z=0`$ for all sufficiently large $`N`$ because all other $`zv_N`$ tend to positive infinity. Thus $`s_*`$ is fixed. Replace all retained positions by $`s_\nu-s_*`$. They start at zero, are at most $`(h+\delta)N+o(N)`$ and are signed sums of at most $`2A_0`$ middle positions.

Multiply the signs by $`2^{J_0}`$ and combine identical shifts, deleting any zero totals. The coefficient at shift zero is nonzero. The sum of absolute values of the coefficients is at most $`C_0=2^{J_0}J_0`$. We check the leading-part test. For any ordered list of signed powers of two starting at exponent zero in the notation $`2^{-s}`$, with nondecreasing nonnegative integer positions and no nonempty zero prefix, the absolute value of its sum after $`k`$ terms is at least $`2^{1-k}`$. Indeed this holds at one. If the next position is at most $`k`$, the new nonzero sum is a multiple of $`2^{-k}`$. Otherwise the new term changes the sum by at most $`2^{-k}`$. This gives the induction. Apply this to the retained list for $`z=0`$ after shifting, before multiplying by $`2^{J_0}`$. Its scaled sum has absolute value at least two. The scaled contributions of all other lists tend to zero. For $`H\ge C_0+8`$ the shifts beyond $`H`$ have total absolute contribution at most $`C_0 2^{-H}`$. This proves Step 2 of the score for large $`N`$.

## 4. The bound and the score

For $`H_0`$ take the ceiling of the maximum of

```math
 8,\quad B+1,\quad (1+5\delta)/\delta,\quad
 2A_0,\quad (l+1)C_0+8
```

over all constructed nodes for all lengths. This is a finite calculation, though the resulting bound is large.

Fix $`H\ge H_0`$ and let $`m=\lceil(1+4\delta)N\rceil`$, rounded up to the next prescribed scale if needed. Then $`m=(1+4\delta)N+o(N)`$. For large $`N`$ the middle positions are in the window and the shifts meet Step 1, since $`m/H\lt \delta N`$ and $`(h+\delta)N+o(N)\lt m-m/H`$. There are at most $`J_0`$ shifts, each coefficient has magnitude at most $`C_0`$, and Section 3 gives the remaining test.

In Step 3 keep track of each signed contribution separately, even when several have been combined at one shift. Different surviving lists for distinct $`z`$ have no coincident positions eventually, by (5). For a fixed vector $`y=z+\alpha_i`$, the contributions from those lists times the corresponding middle terms have total

```math
 2^{J_0+s_*}2^{-yv_N}\sum_{z,i:z+\alpha_i=y}d_z\,2^{-c_i}.
```

Their positions are all $`yv_N+O(1)`$. The sum vanishes if $`w(y)`$ lies in (6). Here the constants in the bounded errors could greatly exceed $`H`$. Nevertheless, any zero total for $`y`$ vanishes separately in **each** group of Step 3. Indeed, at a gap greater than $`H`$ after a position $`p`$, the part to the left is an integer multiple of $`2^{-p}`$ while the part to the right has absolute value at most $`l C_0 2^{-p-H}\lt 2^{-p}`$. Both must be zero. Apply this at each boundary. Terms combined to zero at one position may be dropped first, since for large $`N`$ they come from the same $`z`$ and hence give zero for each corresponding $`y`$.

All products involving early positions up to $`\delta N`$, and all those with $`w(y)\le h+\delta`$, occur below $`m`$. Products involving late positions past $`BN`$ are beyond $`tN`$. Every remaining nonzero contribution outside the groups starting at or below $`m`$ can therefore be accounted for by positions at least $`tN-o(N)`$. The group diameters are bounded for fixed $`H`$, and $`Hm>BN`$. Thus the score is at least $`tN-o(N)`$. In the empty middle case the same conclusion follows at once by taking just shift zero with coefficient one.

This proves

```math
 L_H\ge t/(1+4\delta)\ge u-\varepsilon/4-4R\delta>u-\varepsilon,
```

as required. ∎

## 5. An application to decidable sets of positions

Suppose that, in addition to a rational lower ratio bound $`a>1`$ valid eventually, one is given a decision procedure for first-order sentences about the nonnegative integers with addition, order and a predicate for membership in $`\{n_j:j\ge1\}`$. Then $`\min\{\mu(\xi),R\}`$ can be computed to any prescribed accuracy for each rational $`R>2`$.

Indeed, for fixed $`H`$ and rational $`x`$ it is decidable whether

```math
 \text{for every }k\text{ there exists }m>k\text{ with }T_H(m)\ge xm.
```

To express the score for large $`m`$, the window has at most $`l'`$ elements for any fixed $`l'`$ satisfying $`a^{l'}>H^2`$. Quantify an ordered list of at most this size and require that it contains exactly the members in the window. Allow no witness when the bound fails, which only affects finitely many scales. There are finitely many patterns of signed sums, choices of coefficients and orderings of the resulting positions. Positions and thresholds are compared by integer linear inequalities after clearing denominators. The leading check needs only the values of shifts at most $`H`$, and the group check needs only the offsets from the last position, bounded by $`H^2 l'`$. Thus both checks use finite tables. Taking a disjunction over choices expresses the predicate.

Use Theorem C with half the desired error and test rational thresholds on a grid from two to $`R`$ of mesh at most half the desired error. Take the maximum of two and the thresholds with a positive answer. A threshold equal to a limit superior might be missed, so this grid estimate loses at most one mesh in addition to the error in (1).

For example, the decision hypothesis holds when a finite automaton recognizes the positions written in some integer base. One can read all integers in parallel, least significant digit first with zero padding. Addition uses finite carry states. Order, the position predicate and Boolean operations are handled by finite automata. Existential quantification projects away a track, allowing extra columns of zero padding on the remaining tracks to accommodate a longer witness. Such padding is handled by marking the states from which an accepting state can be reached with only those padding columns. This gives a decision procedure by induction on the formula. The conclusion concerns approximation with a prescribed cap and tolerance. In particular it does not give a test for exact equality with two.
