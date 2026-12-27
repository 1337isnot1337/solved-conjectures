# Sharp growth for a system of successor lengths

Research on <https://github.com/1337isnot1337/solved-conjectures/issues/2492>. This strengthens the exponents in [the size criterion](https://github.com/1337isnot1337/solved-conjectures/blob/0babaa0d27c93d90374780451a51c7bb4030d44c/research/kreisel-kleene-pa/labelled-successors.md). Sharpness here concerns the finite systems of lengths. The unrestricted Kreisel question and the optimal sizes of bounded-line PA proofs remain open.

## Statement

Let $`D`$ be a finite set of positive integers containing 1 and $`n`$. Record any triples $`a,b,a+b\in D`$, and choose one of $`a,b`$ as the increment in each triple. Order the summands so the increment is $`b`$. Suppose the increments together with 1 have cardinality at most $`s`$, where $`s\ge1`$ is an integer. Set

```math
W=\sum_{d\in D} d,\qquad R=W/n.
```

There is a constant $`C_s`$ depending only on $`s`$ such that at least one of the following holds.

1. $`n\le C_s R^{2^s-1}`$.
2. There are nonnegative integer weights satisfying
   $`w_1=0`$, $`w_{a+b}=w_a+w_b`$ for all triples, and
   $`1\le w_n\le C_s R^{2^{s-1}-1}`$.

The proof estimates determinants of counts of steps on paths. The key is to cut each path where its height is small. This bounds a sum of *squares* of displacements. Since the determinants are integers, their squares also bound their absolute values. Repeating this at successively larger step lengths gives the powers of two.

## Cutting paths

A path is a finite list of nonnegative real heights, with each consecutive pair joined by a step. We also allow closed walks with no distinguished starting point. A step may go up or down. Write $`B`$ for the sum of the squares of the two end heights over all open paths in a family. Both ends count, even when equal. Closed walks cost nothing in $`B`$.

Designate some steps as short. For the family set

```math
E=\sum_{\text{short steps } u\to v}\frac12 |v-u|(u+v).
```

For each path $`P`$ let $`d(P)`$ be the signed sum of the steps *other than* the short ones.

**Cutting lemma.** One can split the paths and walks at vertices into pieces $`P`$, each an open path or a closed walk, so that

```math
B_{\mathrm{new}}\le B+66E,\qquad
\sum_P d(P)^2\le 2B+164E.
```

In each path parameterize just the short steps by arclength in their traversal order, skipping the others. Write $`L`$ for the resulting length and $`h(t)`$ for height at a point on these steps. This is a list of intervals with slopes $`\pm1`$, possibly with jumps between intervals. Zero-length steps occupy no interval. At a junction allow either incident height. The integral of height is the contribution to $`E`$. If $`L=0`$, no cut is necessary.

On a closed walk of positive short length, let $`m`$ be the minimum height on those intervals. If $`m>L`$, keep the walk closed. Then $`L^2\le\int h`$. Otherwise cut at a short-step endpoint attaining $`m`$. Its two new ends cost $`2m^2\le 2\int h`$.

Now consider an open path with $`L>0`$. If the minimum height on the middle half of its short length is at least $`L/8`$, stop. Then $`L^2\le16\int h`$. Otherwise take a point realizing that minimum and move on its short step toward the lower endpoint. This takes distance less than $`L/8`$ because heights are nonnegative. Cut at that endpoint, whose height $`m`$ is at most every height on the middle half. Both new short lengths are between $`L/8`$ and $`7L/8`$. Repeat on the two pieces. This terminates since each cut separates two nonempty lists of positive-length short steps and no step is divided.

For a cut in an interval of length $`L`$ charge

```math
m^2\le 2\int_{\text{middle half}}\min\{h(t)^2/L,L\}\,dt .
```

Except at the finitely many junctions, a given $`t`$ belongs to one chain of nested intervals, with lengths falling by a factor of at most $`7/8`$ at each descent. For lengths at least $`h(t)`$, sum $`h(t)^2/L`$ backwards along the chain to get at most $`8h(t)`$. For smaller lengths the sum of $`L`$ is at most $`8h(t)`$. Thus the sum of the squares of the cut heights in this recursion is at most $`32E`$. Counting each twice and including the opening cuts on closed walks gives the asserted bound on $`B_{\mathrm{new}}`$.

The final squared short lengths sum to at most $`16E`$. On an open piece from $`u`$ to $`v`$, the sum of its other steps has absolute value at most $`|v-u|+L`$. Its square is at most $`2(u^2+v^2)+2L^2`$. On a closed piece use $`L^2`$. This proves the lemma.

## Determinants of counts of steps

Suppose the steps have positive lengths from a list $`0\lt\beta_1\lt\cdots\lt\beta_r`$, with signs according to direction. For a family of closed walks let

```math
T=\sum_{\text{all steps }u\to v}(u+v).
```

Let $`Z`$ have one row per walk and one column per length. An entry counts upward steps of that length minus downward steps of that length. For $`r\ge2`$ the sum $`A_2`$ of the absolute maximal row minors on columns 2 through $`r`$ satisfies

```math
A_2\le C_r\,
\frac{T^{\,2^{r-1}-1}\beta_1}{\beta_r^{\,2^{r-1}}}.
```

Here and below constants with a subscript can increase between displays.

At stage $`j=2,\ldots,r`$ retain the pieces from the preceding stages, starting with the original walks. Let $`A_j`$ be the sum of absolute determinants using the columns $`j,\ldots,r`$ and all choices of $`r-j+1`$ rows from the current pieces. Apply the cutting lemma with all lengths below $`\beta_j`$ short. Then

```math
E\le \tfrac12 T\beta_{j-1},\qquad
\sum_P d(P)^2\le C_r T\beta_{j-1}.
```

Indeed $`T`$ is unchanged, and the entering endpoint cost is at most $`33T\sum_{i=1}^{j-2}\beta_i`$ by the first bound of the lemma. Use the resulting pieces for the next stage. Put $`A_{r+1}=1`$ for the empty determinant.

Splitting rows into sums can only increase the sum of absolute determinants by multilinearity. In this expansion each choice of new rows from distinct old rows determines the old rows uniquely. For the new rows each determinant is an integer, hence its absolute value is bounded by its square. Replace its first column by the signed displacement $`d(P)`$ of steps of lengths at least $`\beta_j`$. This multiplies the determinant by $`\beta_j`$ because that column is the combination of the count columns with coefficients $`\beta_j,\ldots,\beta_r`$.

Expand the new determinant on its first column and square. By Cauchy–Schwarz the result is at most $`r-j+1`$ times the sum of products of a squared entry and the corresponding squared cofactor. Summing over row sets, a distinguished row and the other rows determine the original row set uniquely. The sum of the squared cofactors over the choices of the other rows is bounded by $`A_{j+1}^2`$. We have proved

```math
A_j\le \frac{r-j+1}{\beta_j^2}
\left(\sum_P d(P)^2\right) A_{j+1}^2
\le C_r\,\frac{T\beta_{j-1}}{\beta_j^2}\,A_{j+1}^2 .
```

Iteration cancels all intermediate lengths, giving the claimed estimate.

## Primitive rays

Consider the cone defined by $`x_d\ge0`$ and all $`x_{a+b}=x_a+x_b`$. On an extreme ray take the primitive integral generator $`x`$, so the greatest common divisor of its entries is 1. Such a generator exists because the equations are rational. Put $`V=\sum_{d\in D}x_d`$, $`q=x_n`$. We need only rays with $`q>0`$.

Build a graph with vertices at heights $`x_d`$, merging equal heights and including a vertex at height zero. Draw edges from $`x_a`$ to $`x_{a+b}`$ with increment $`x_b`$. Also draw edges from zero to each increment and to $`x_1`$. Omit edges of length zero. Denote the distinct positive lengths on this list by $`\beta_1\lt\cdots\lt\beta_r`$, so $`r\le s`$ and $`r\le s-1`$ if $`x_1=0`$.

With the zero vertex fixed, consider the linear system on vertex heights that each oriented edge has difference equal to the height of its increment vertex. Its solution space is one-dimensional. In fact any solution pulls back to a solution of the original equalities vanishing at all the zero entries of $`x`$. A solution independent of $`x`$ would allow a sufficiently small perturbation of $`x`$ in both directions while staying in the cone, contradicting extremality.

All increment vertices belong to the zero component. If $`r=0`$, all remaining vertices are isolated. The dimension statement gives just one positive vertex and primitivity gives $`q=1`$. If $`r>0`$ the graph is connected, since a component outside the zero component could be translated independently.

In the connected case the signed count rows of the simple cycles have rank $`r-1`$. Indeed a list of real increments lifts to vertex heights exactly when it has zero dot product with all those rows. Sum the increments with signs along a path from zero to define the heights. Simple cycles suffice for path independence, and the edges from zero enforce the prescribed values at increment vertices. This identifies the kernel with the one-dimensional space above. Parallel edges can be treated as a cycle of length two.

Every vertex height is a signed sum of increments, so the increments too have greatest common divisor 1. For $`r=1`$ this gives $`\beta_1=1`$. For $`r\ge2`$ select $`r-1`$ simple cycles giving independent rows. The signed maximal minors give a nonzero integral kernel vector and hence an integer multiple of $`(\beta_1,\ldots,\beta_r)`$. In particular $`A_2\ge\beta_1`$. Simplicity gives $`T\le2(r-1)V`$. The determinant estimate, after cancelling $`\beta_1`$, gives

```math
\beta_r^{\,2^{r-1}}\le C_r V^{\,2^{r-1}-1}.
```

This also holds for $`r=1`$. On a simple path from zero to $`q`$, every increase of squared height at a step ending at $`v`$ is at most $`2v\beta_r`$. The final squared height is at most the sum of all increases, so $`q^2\le2V\beta_r`$. Raising this to $`2^{r-1}`$ and rearranging gives

```math
q\le C_r(V/q)^{2^r-1}.
```

The formula covers $`r=0`$ as well by the separate argument for that case.

## Passing from the rays to the given lengths

Write the original vector $`(d)_{d\in D}`$ as a finite nonnegative combination $`\sum_i\lambda_i x^{(i)}`$ of primitive ray generators. This follows by slicing the cone at coordinate sum one and taking the vertices of the compact polytope. Use $`q_i,V_i`$ for their corresponding values of $`q,V`$. The rays with $`q_i>0`$ and $`V_i/q_i\le 2R`$ account for at least $`n/2`$ of the sum $`\sum_i\lambda_i q_i=n`$, since $`\sum_i\lambda_i V_i=W`$.

If one of those rays has first coordinate zero, it gives the second alternative in the statement by $`r\le s-1`$. Otherwise their coefficients sum to at most one because $`\sum_i\lambda_i x^{(i)}_1=1`$ and the positive first coordinates are integers. One of them then has $`q_i\ge n/2`$. The estimate with $`r\le s`$ proves the first alternative.

## Sharpness for the finite systems

Fix $`s`$ and an integer $`t\ge2`$. Start with $`b_1=1`$ and set

```math
m_i=t^{2^{s-i}},\qquad b_{i+1}=m_i b_i
\quad(1\le i\le s).
```

For each $`i`$ record all pairs $`(j b_i,b_i)`$ with $`1\le j\lt m_i`$. Use just the resulting lengths, with $`n=b_{s+1}=t^{2^s-1}`$. The equations force each weight to be its index times $`w_1`$. Thus the second alternative is impossible. The sum of lengths in the $`i`$-th list, including its last output and counting each length there once, is $`b_i m_i(m_i+1)/2`$. Since $`b_i m_i^2=t^{2^s}`$, the union has $`W`$ between $`t^{2^s}/2`$ and $`s t^{2^s}`$. Thus $`R`$ is of order $`t`$ and the first exponent is necessary.

For the second exponent take the same construction with $`s-1`$ stages, multiply all lengths in it by an arbitrarily large integer $`B`$, and adjoin the separate length 1. There are no joins with 1. For $`s=1`$ use just $`1,B`$. In either case $`n=B t^{2^{s-1}-1}`$ and any positive $`w_n`$ is at least $`t^{2^{s-1}-1}`$ because it is that multiple of $`w_B`$. For $`s>1`$ the ratio $`R`$ is again of order $`t`$, while $`B`$ can make $`n`$ arbitrarily large at fixed $`t`$. For $`s=1`$ the least positive step is exactly 1.

## Consequences for Kleene’s PA

Use the [recording and translation rules in the first note](https://github.com/1337isnot1337/solved-conjectures/blob/0babaa0d27c93d90374780451a51c7bb4030d44c/research/kreisel-kleene-pa/labelled-successors.md), including the template pairs. A proof with at most $`k`$ lines has at most $`k`$ distinct substituted leading lengths greater than one, so take $`s=k+1`$. More generally a set of $`s`$ lengths including 1 that meets every recorded pair suffices. Which summand is chosen as the increment does not affect the translation.

For each fixed $`s\ge2`$, if every instance has such a proof with

```math
W=o\!\left(n(\log n)^{1/(2^{s-1}-1)}\right),
```

then PA proves $`\forall x\,A(x)`$. Indeed the first alternative fails for all large $`n`$ and the second gives a provable progression with step $`o(\log n)`$. To recall the covering argument, put $`H=\mathop{\mathrm{lcm}}(1,\ldots,u)`$. Then $`\log H=O(u)`$, for example by taking $`u`$ a power of two and bounding the successive ratios from $`v`$ to $`2v`$ by $`\binom{2v}{v}`$. Each new prime-power factor of the least common multiple contributes a prime dividing that binomial coefficient, as follows from the factorial valuation formula. For large such $`u`$, every $`n`$ between $`H`$ and $`2H-1`$ therefore has a step at most $`u`$, which divides $`H`$. PA proves that these progressions cover the tail by division with remainder. The remaining instances are finite in number. For $`s=1`$ the analogous argument works if $`W=o(n^2)`$, since the step is then bounded by a constant.

For finite consistency, assuming PA is consistent, no positive step can occur. A provable progression would prove consistency by downward closure and cofinality. For a proof of $`\bar m\cdot\bar m=\bar n`$ with $`n=m^2`$, use just the actual pairs and adjoin $`1,m,n`$. A positive step would give $`(m+w_m z)^2=n+w_nz`$ for every natural $`z`$, which is impossible. These are the two applications from the first note. The improved first alternative implies in both cases

```math
W\ge c_s n^{1+1/(2^s-1)} .
```

In particular the number of printed successors is bounded below by a positive constant times the same power of $`n`$ for large $`n`$, by the estimate $`W\le2L+O(n+1)`$ there. No bound on $`W`$ follows from the number of lines alone.

## Independent checks

Two written reviews on 27 December 2026 cover the draft with SHA-256 `28fde1fcca9a6418e222786897bda9e4483e3c8cc7a72fa5dc9dd5f75b7912eb`. I have made explicit that the number of allowed increments is an integer and appended the reviews.

### Session 27 on the finite theorem

> I found no gap in the stated finite-system alternative or its sharpness for these systems.
>
> * A point of minimum height on the middle half below L/8 is less than L/8 in short arclength from the lower endpoint of its own short step. Cutting at that endpoint leaves two positive short lengths each at most 7L/8. The height there is a lower bound throughout the middle half and is below L. This justifies the capped integral charge. On any nested chain the two geometric sums are at most 8h each. The initial opening of a closed walk contributes at most 2E, so the two new ends at each recursive cut give B + 66E. The squared lengths of the final short portions sum to at most 16E. Thus the displacement bound is 2B + 164E, including closed pieces and zero short length.
> * Treat occurrences of identical rows as separate indexed rows. Every term in the multilinear expansion selects pieces of distinct old rows and determines that old row set. Replacing the first column by the long displacement has exactly the indicated determinant factor. Integrality applies to the original count determinant on the new rows. For each chosen row the squared cofactors sum to at most the square of the next absolute sum. The exponents 1, 2, 4, ... in the recurrence cancel every intermediate length, also for r = 2.
> * Dropped zero-length edges impose equalities already enforced by merging heights and fixing the zero vertex. A solution pulls back injectively, so the two-sided perturbation proves dimension one. If r > 0 each increment is attached to zero, leaving any other component free to translate independently. Path integration on the connected graph gives exactly the cycle equations, with two-edge cycles allowed. The primitive positive increment list spans the kernel over the integers, so the first maximal minor has absolute value at least the first increment. Along a simple path every upper endpoint on an increasing step is charged once, giving q² ≤ 2V times the largest increment. The stated ray inequality follows, including r = 0,1 separately.
> * The weighted-average and first-coordinate arguments on efficient rays yield the two alternatives with the claimed dependence on s. The staged and scaled examples force the indicated exponents. For the scaled example the factor B can defeat the first alternative with t fixed. I read s as a positive integer.
>
> This is a written mathematical review only. I did not review the separate PA transformation, the concluding applications, prior art or any formalization.

### Session 16 on the PA consequences

> Checked only the concluding PA applications of 28fde1fcca9a6418e222786897bda9e4483e3c8cc7a72fa5dc9dd5f75b7912eb against the stated finite theorem and earlier translation. No gap found. The chosen summand order is immaterial for translation, and the template uses increment 1. With s fixed the little-o bound rules out alternative 1, gives o(log n) steps for s≥2 and bounded steps for s=1. Each prime power newly reached between v and 2v contributes distinct prime factor p to the binomial coefficient since at most one power of a given prime enters that interval. Hence log H=O(u) and each chosen step on [H,2H) divides H for sufficiently large dyadic u. PA can combine the finitely many progressions and earlier instances. Excluding a positive step for finite consistency and squaring forces W≥c_s n^(1+1/(2^s−1)), and the fixed-template O(n+1) term cannot absorb this. No re-audit of the finite lemma, priority or formalization.
