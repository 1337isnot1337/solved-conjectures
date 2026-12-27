# An algebraic proof of the two-alphabet formula

The [cyclic resolution](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/cyclic-quotient.md) also gives a way to prove the Schur positivity input of the [width calculations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/six.md). The theorem is due to Tang, as cited in [Mıhcı, Section 5](https://github.com/firatmihci/quantum-positivity-skew-symmetrizable/blob/3247dc3c6a3d7c11e96824ac4cf9e92187aebdbc/main.tex). Here we give an alternative proof. It works directly with polynomial rings, so the geometric identification with intersection cohomology and the assumed stack decomposition of that note are unnecessary for this formula.

We use $`k>0`$ integral, $`t=v^{-1}`$ and two independent infinite alphabets $`x,y`$. In this note $`x,y`$ as alphabets are distinct from the vertex variables of the polynomial rings. Use the quantum torus with
```math
 Z_{a,b}Z_{a',b'}=v^{k(ab'-ba')}Z_{a+a',b+b'} .
```
Write $`\psi_l`$ for substitution of $`l`$-th powers for every letter and the parameter, and define
```math
 E_\epsilon(F;a,b)=\exp\left(
 \sum_{l\ge1}\frac{(-1)^{(l-1)\epsilon}\psi_l(F)Z_{la,lb}}
                   {l(v^l-v^{-l})}\right).
```
All products and comparisons are taken in the completion by total charge.

With $`p_1`$ denoting the first power sum, we prove
```math
\begin{aligned}
 & E_\epsilon(p_1(x);1,0) E_{\epsilon'}(p_1(y);0,1)
 \\ &\quad =
 E_{\epsilon'}(p_1(y);0,1)
 \left(\prod_{a,b\ge1}^{\nearrow a/b}
 E_{kab+a\epsilon+b\epsilon'}(F_{a,b};a,b)\right)
 E_\epsilon(p_1(x);1,0).
\end{aligned}                                                   \tag{1}
```
The product orders slopes from smallest to largest left to right. For $`\epsilon=\epsilon'=0`$, let $`H^0_{a,b}`$ be the quotient (2) of the cyclic resolution with the common translation variable removed. Put
```math
 F_{a,b}=\sum_{r\ge0} t^{2r-(kab-a-b+1)}
          \mathop{\mathrm{ch}}(H^0_{a,b})_r .                     \tag{2}
```
Here and below $`\mathop{\mathrm{ch}}`$ denotes Frobenius characteristic in the two alphabets, with each irreducible contributing the corresponding pair of Schur functions. For other types twist each side by the sign representation if its type is one. The resolution proves that the quotient after normalization is supported at the origin as a module over the polynomial ring on the differences. Thus it is finite-dimensional. In particular (2) is a Laurent polynomial with nonnegative integral Schur coefficients.

## The equal-slope expansion from the resolution

Keep the common translation variable, writing $`H_U`$ for the quotient before removing it. Regard (1) and (2) of the cyclic resolution simply as definitions of $`S_U,H_U`$ on any nonempty set of vertices. For a single side with no vertices on the other side set $`S_U`$ equal to the entire polynomial ring. On that ray use $`H_U=S_U`$ for a singleton and zero otherwise.

For a fixed positive slope put $`c=ka_0b_0`$ with primitive counts $`(a_0,b_0)`$ as in the cyclic resolution. We claim the following identity of graded characters of the product of symmetric groups.
```math
 S_V=\bigoplus_{\mathcal P}
 \left(\bigotimes_{E\in\mathcal P} H_E\right)
 \left[\sum_{\{E,F\}\subseteq\mathcal P} c\,d(E)d(F)\right].
                                                                    \tag{3}
```
The brackets shift grading up. The partitions are into balanced blocks. Interchanging two tensor factors of sizes $`d,e`$ in comparing orderings carries the sign $`(-1)^{cde}`$. In particular this prescribes the sign on all actual permutations stabilizing the partition. The two degenerate slopes also satisfy (3) with zero shifts and signs positive, by their singleton definitions.

To prove (3) use induction on the number of vertices. The resolution of $`H_V`$ through the exactness argument uses no geometric identification. Its zeroth chain term is $`S_V`$. In all higher chain terms substitute (3) on the smaller blocks by induction. For the zeroth term write the same right hand side as in (3) with the one-block summand left as the unknown virtual difference between $`S_V`$ and the known multiblock terms.

Now apply precisely the grouping calculation of the Euler characteristic in the cyclic resolution. For each fixed fine partition with at least two blocks, the shifts agree across all groupings, the tensor-ordering signs turn the twist into the inverse primitive-root power, and the grouping complex has zero alternating character by the cyclic chain lemma for commuting square-zero variables. This calculation works in the representation ring, including under the stabilizer of the partition. Only the unknown one-block difference remains. The Euler characteristic of the resolution is the actual $`H_V`$, proving the identity. This is a triangular argument, so there is no use of (3) on the full set as a hypothesis.

## The decreasing-slope filtration

Use $`R_V`$ for the full polynomial ring on the vertex variables. The slope of a nonempty block of counts $`a_i,b_i`$ is $`a_i/(a_i+b_i)`$. We also have the identity
```math
 R_V=\bigoplus_{(U_1,\ldots,U_s)}
 \left(\bigotimes_{i=1}^s S_{U_i}\right)
 \left[k\sum_{i\lt j} a_i b_j\right]                           \tag{4}
```
of graded characters of the product of symmetric groups, over ordered partitions with strictly decreasing slopes. We give the filtration argument.

For a partition $`\pi`$ as in (4), take the product $`D_\pi=\prod_{i\lt j}P_{U_i U_j}`$ of the arrow products defined in the cyclic resolution. Order the numerical types lexicographically by the consecutive pairs (slope, number of vertices), larger first. Filter by the ideals generated cumulatively by all $`D_\pi`$ in that order, adjoining a full numerical type in each step. The last product, for the single block, is one.

In each new summand, multiplication of $`D_\pi`$ by an internal forbidden product of a block lands in the earlier ideal. Indeed split the block into the forbidden subset followed by its complement. Their slopes are respectively larger and smaller than the original one. The new product is exactly the old product times the forbidden product. Combine consecutive blocks of nondecreasing slopes until slopes strictly decrease. Every combination removes factors, so the resulting product divides the new product. For the order comparison, one may merge the higher piece backwards into earlier blocks while needed, and the lower piece forwards into later blocks. All blocks to the left of the split have slope above the original slope and all those to its right have slope below it. If a merge is needed on the left, the earliest affected block gains slope or keeps its slope and grows. Otherwise the first split piece already has higher slope. Thus the resulting type is earlier. This proves that the new graded piece is a quotient of the indicated sum in (4).

For the converse reduce to the tensor of the rings $`S_{U_i}`$ for one chosen partition. Every product for an earlier type or another partition of the same type vanishes there. To see this, remove any common first blocks. The first remaining block of the competing partition has slope at least that of the chosen first remaining block and, at equal slope, at least its size. Some intersection of the competing block with a chosen block must have strictly higher slope than the latter. Otherwise the competing slope is at most the largest remaining chosen slope, and equality forces the competing block to lie entirely in that chosen block. Size then forces coincidence, contrary to the removal of common blocks. The arrows from the offending intersection to the rest of its chosen block give an internal forbidden product dividing the competing product.

The product $`D_\pi`$ itself is a non-zero-divisor after this reduction. Each block has a free translation variable, and each factor crossing between blocks is monic up to sign in one of the corresponding translation variables. Thus the projection detects the entire indicated summand. This proves (4), equivariantly since the filtration uses full numerical types.

## Conversion to the quantum torus

For a graded module $`M`$ on counts $`a,b`$ use the series
```math
 N(M)=t^{a+b-kab}\sum_r t^{2r}\mathop{\mathrm{ch}} M_r .
```
The series $`1+\sum N(R_V)Z_{a,b}`$, taking one labeled set for each nonzero count pair, equals the left hand side of (1) for both types zero. Indeed the graded trace on the polynomial ring for a permutation cycle of length $`l`$ is $`1/(1-t^{2l})`$, and $`t^l/(1-t^{2l})=1/(v^l-v^{-l})`$. The power-sum formula for Frobenius characteristic gives the two exponentials, and the cross factor $`t^{-kab}`$ comes from multiplying the two rays.

Equation (4) changes this expression into the product of the semistable series $`1+\sum N(S_V)Z_{a,b}`$ for each slope separately, taken in increasing slope. Indeed the induction of representations from label choices is multiplication of characteristics. For decreasing indices in (4), the extra power of $`t`$ after normalization is $`k\sum_{i\lt j}(a_i b_j-a_j b_i)`$, precisely the exponent contributed by multiplying the torus monomials in reverse order.

On one slope the torus monomials commute. Formula (3) gives the product of the $`E_{kab}(F_{a,b};a,b)`$ on that slope. For detail, the grading shift cancels all cross terms in $`a+b-kab`$, leaving the individual normalizations. A cycle of $`l`$ blocks of the same counts $`a,b`$ contributes the block sign $`(-1)^{kab(l-1)}`$. Its trace on the tensor factors is that of the return permutation on one block with grading parameter raised to the $`l`$-th power. Each cycle of that return permutation also has its length multiplied by $`l`$ on the full label set, giving the Adams operation on the power sums. The common polynomial variable in each block contributes $`1/(1-t^{2l})`$. Together with the normalization this gives
```math
 \frac{(-1)^{kab(l-1)}\psi_l(F_{a,b})Z_{la,lb}}{v^l-v^{-l}} .
```
As usual in the cycle index, unordered collections of such cycles exponentiate their contributions divided by $`l`$. Indeed for $`m_l`$ cycles of length $`l`$ the symmetries contribute $`l^{m_l}m_l!`$, and averaging over the internal permutations gives the ordinary return-permutation average. This is the asserted exponential. The two axis terms are the individual inputs in reversed order.

Finally apply the symmetric function involution $`\omega(p_l)=(-1)^{l-1}p_l`$ to either alphabet of type one. This twists the representations on that side by sign. For a homogeneous function of degree $`a`$ on that side, $`\omega\psi_l=(-1)^{(l-1)a}\psi_l\omega`$, as can be checked on power-sum monomials. Hence the output type is $`kab+a\epsilon+b\epsilon'`$ modulo two. This proves (1).
