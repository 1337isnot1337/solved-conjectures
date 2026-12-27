# Local covering and packing dimensions

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3257)

The estimates for [Theorem 2](https://github.com/1337isnot1337/solved-conjectures/blob/700f1678166ff366a0934e76d13080c47d60524b/research/bugeaud-digit-frequencies/LAW.md) and [Theorems 3–4](https://github.com/1337isnot1337/solved-conjectures/blob/5932d0484813ad17fd006d8200d5deb4b9ea2296/research/bugeaud-digit-frequencies/DIMENSIONS.md) control covers well inside a cylinder. This gives the same asymptotic dimension loss for two more notions of size. Here $`\dim_A`$ is Assouad dimension, the infimum of the exponents $`t`$ for which one can cover the part of a set inside any ball of radius $`R`$ by at most $`C_t(R/r)^t`$ balls of radius $`r`$, uniformly over $`0\lt r\lt R\le1`$. All sets considered here are bounded. We use the usual inequalities from Hausdorff to packing to upper box to Assouad dimension, in that order, and the countable stability of packing dimension.

**Corollary 5.** Let $`K`$ and $`s`$ be as in Theorem 2. For any fixed norm $`\|\,\cdot\,\|`$ on $`\mathbb R^d`$ write $`V_0`$ for the volume of its unit ball and use this norm in the definition of $`B_d(c)`$. Then

```math
 \dim_A(K\cap B_d(c))
 =s-\frac{V_0 d}{(d+1)\zeta(d+1)}c+O(c^{1+\eta}) .
```

The same formula holds for Hausdorff and packing dimensions, and for these two dimensions one may replace $`B_d(c)`$ by $`B_d^\infty(c)`$. In the digit and word results (10) and (11) of Theorems 3–4, one may replace Hausdorff dimension by packing dimension. In (10), with uniform count control, one may use Assouad dimension as well.

For the ambient cube the packing conclusion gives the coefficient discussed in [Koivusalo and Ward, Theorem 1.1 and Remark 1.2](https://arxiv.org/pdf/2611.00257#page=2), with their $`\varepsilon^d=c`$. Their theorem gives comparability and the remark points out that the earlier Hausdorff argument of [Simmons](https://arxiv.org/pdf/1509.03885#page=3) might already give the asymptotic for packing dimension. Here it follows also on self-similar sets, with a power saving in the error.

## Fractal covers

First, the proof of the block estimate works with any fixed norm in the avoidance condition. In its notation the window now has $`\|U\|\lt c^{1/d}V^{-1/d}`$. The volume is $`V_0c\log B_0`$ by integration in $`V`$. The changed leading coefficient follows upon division by $`\zeta(d+1)`$. Perturbing the horizontal radius by $`O(c^4)`$ still costs $`O(c^2)`$ by homogeneity of volume. The norm is Lipschitz in Euclidean coordinates by the triangle inequality and equivalence of norms. This suffices for convolution, displacement estimates and rounding to cylinders. Independent-pair counting uses just the volumes, and the determinant, short-vector, hyperplane and endpoint bounds each use only comparisons up to fixed factors. In particular the lower bound on shortest length at an admissible parent is still a fixed multiple of $`c^{1/(d+1)}`$, which suffices. This proves the norm extension of both Hausdorff estimates.

Fix $`c`$ and use the block length $`L`$ and upper probability bound $`p_+`$ of section 5 of Theorem 2, with the adjusted coefficient. For any stopping cylinder at depth $`N`$, consider its depth-$`N+jL`$ descendants that contain a point of $`B_d(c)`$. At each long step the original conditional mass of the retained children is at most $`p_+`$, by the witness in the parent. Each final descendant has conditional mass comparable to $`b^{-sjL}`$, with constants independent of $`N,j`$, by taking the ratio of the two stopping cylinder masses. Thus their number is

```math
 O\big(b^{sjL}p_+^j\big). \tag{14}
```

Take $`N=\lfloor\log_b(1/R)\rfloor`$. A test ball of radius $`R`$ meets only a bounded number of depth-$`N`$ cylinders by the open set condition. Take the least $`j\ge0`$ with $`b^{-(N+jL)}\le r`$. Each final cylinder needs a bounded number of radius-$`r`$ balls, and $`b^{jL}\ll_{b,L}R/r`$. Hence (14) gives Assouad dimension at most $`s+\log p_+/(L\log b)`$. The Hausdorff lower bound gives the claimed expansion for every intervening dimension.

For $`B_d^\infty(c)`$ use exactly the countable decomposition by threshold and short-denominator distances at the end of Theorem 2. Each piece has the same upper box estimate, since (14) applies after a fixed initial depth on that piece, and consecutive scales have fixed ratio. Take the countable union for packing dimension.

This last restriction matters. For $`K=[0,1]`$ and the usual absolute value the numbers with continued fractions eventually all ones are dense, and all belong to $`B_1^\infty(c)`$ for $`0\lt c\lt1/3`$. Indeed, for a sufficiently late convergent $`p_n/q_n`$ the reciprocal of $`q_n|q_n x-p_n|`$ is the golden ratio plus $`q_{n-1}/q_n`$, hence less than three. A reduced fraction violating the bound must be a convergent by Legendre’s criterion. There are only finitely many violating multiples of any fixed reduced pair since the approximation expression grows quadratically with the multiplier. The eventual-avoidance set therefore has upper box and Assouad dimensions one in this example.

## Digit covers

For (10), use the notation of sections 5–6 of Theorems 3–4 with $`C`$ fixed and sufficiently large for the chosen $`T,\kappa`$. Let $`p_+=2A e^{-\Lambda T}`$ and use the stated block length $`L`$. Start at any prefix at depth $`N`$ that extends to a point of the set. Among a further $`j`$ blocks of length $`L`$ at most $`M=\lfloor b^m C\rfloor`$ blocks can contain any zero-weight word, since each such word occurs at most $`C`$ times in the entire expansion.

Fix the indices of $`k\le M`$ such blocks. Give their choices weight one each. At every other block use the Markov product of the edges in it, retaining only children that extend to the set. The upper bound of section 5 applies at every such start, even after intervening exceptional blocks, because the current count offsets satisfy the bound and the full prefix has a witness. If the state does not belong to the positive graph there is no positive continuation of length $`L`$. When $`\kappa=0`$ the ordinary count constraint gives the same bound by section 6. Successive summation over children shows that the total weight is at most $`p_+^{j-k}b^{kL}`$.

For every retained extension the product over **all** its positive edges is $`\exp(-jLh+O_p(C))`$ since each count over the suffix differs from its target by at most $`2C`$. Skipping factors inside exceptional blocks can only increase the weight. Summing over the possible index sets, the number of retained extensions is at most

```math
 C_0 (j+1)^M e^{jLh}p_+^j
```

with $`C_0`$ independent of $`N,j`$. For every $`\delta>0`$ the polynomial factor is bounded by a constant times $`b^{\delta jL}`$. Use the same $`N,j`$ as in the fractal covers. The initial grid intervals have length $`b^{-(N+m-1)}`$, so the test ball meets $`O_b(b^{m-1})`$ of them. The result is an Assouad upper bound $`(h+L^{-1}\log p_+)/\log b+\delta`$. Send $`\delta`$ to zero first. The same limits in $`C`$ and then $`T`$ as in section 6 give (10), with the lower bound inherited from Hausdorff dimension.

For (11), fix the accuracy $`\epsilon`$ used in section 7 of Theorems 3–4. Split the limiting set by the index beyond which the empirical frequency test holds at every block endpoint. The counting bound in that section at each sufficiently late endpoint bounds the upper box dimension of each piece, since the scale ratio $`b^L`$ is fixed. Countable stability gives the same packing bound on their union. Let $`\epsilon`$ decrease to zero, then $`c`$ decrease to zero, exactly as there. The Hausdorff lower bound finishes the proof. All digit estimates remain valid when zero-weight words are forbidden entirely.
