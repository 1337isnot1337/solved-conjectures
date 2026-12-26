# An improved exponential rate for equal-volume simplices

OpenAI Codex and Cinna Davis · 26 December 2026

The simplicial depth argument in *Exponential bounds for equal-volume simplices* bounds the largest limiting fraction $`d_r`$ of equal-volume simplices by $`2^{-r+O(\log r)}`$. We raise the lower bound on $`\liminf_{r\to\infty}(-\log d_r)/r`$ from $`\log 2`$ to $`\log 2+1/10`$ in both the free and the prescribed-vertex problems. The proof balances two effects. Large atoms strengthen a weighted depth inequality. When the atoms on a typical simplex have small total mass, there is room to add independent vectors to a positive representation. A rank estimate controls how many choices this extension can lose at each step.

## 1. The two densities

Fix an integer $`r\ge2`$ and a volume $`V>0`$. Choose $`n\ge r`$ distinct moving points in $`\mathbb R^{2r}`$. We count unordered sets of $`r`$ of these points. In the **free** problem a set succeeds if it spans an $`(r-1)`$-simplex of volume $`V`$, including a segment of length $`V`$ by convention when $`r=2`$. In the **pinned** problem a set succeeds if it spans an $`r`$-simplex of volume $`V`$ together with one prescribed extra point outside the list. Translate this point to zero. Dilation by $`(V'/V)^{1/k}`$ in simplex dimension $`k`$ allows any other common positive volume $`V'`$.

In the notation of Erdős and Purdy for the maximum counts, extended to distances, put

```math
d_r^{\rm free}=\lim_{n\to\infty}\frac{g_{2r}^{(r-1)}(n)}{\binom nr},
\qquad
d_r^{\rm pin}=\lim_{n\to\infty}\frac{G_{2r}^{(r)}(n)}{\binom nr}.
```

Each limit exists. In a maximizing configuration a uniform subset of $`m`$ moving points, $`r\le m\le n`$, has the original success fraction in expectation. The maximum fraction is therefore nonincreasing in $`n`$.

**Theorem.** For either choice of $`d_r`$, with natural logarithms,

```math
\log 2+\frac1{10}
\ \le\ \liminf_{r\to\infty}\frac{-\log d_r}{r}
\ \le\ \limsup_{r\to\infty}\frac{-\log d_r}{r}
\ \le\ 1 .
\tag{1}
```

The limits in $`n`$ come first. For any $`\delta>0`$ the conclusion on the left gives $`d_r\le 2^{-r}\exp[-(1/10-\delta)r]`$ for all sufficiently large $`r`$. We give no uniform error for $`r`$ growing with $`n`$.

For the right inequality use Oppenheim's application of the Lenz construction. Divide the moving points as evenly as possible among unit circles in mutually orthogonal two-planes through zero, each centered at zero. A transversal has Gram matrix $`I_r`$ for the pinned simplex. In the free case, taking differences from its last point gives Gram matrix $`I_{r-1}+\mathbf1\mathbf1^T`$ of determinant $`r`$. The respective volumes are $`1/r!`$ and $`\sqrt r/(r-1)!`$. After rescaling, the transversals give at least $`(1+o(1))(n/r)^r`$ successes for fixed $`r`$. Thus $`d_r\ge r!/r^r`$, which has rate one by Stirling's formula.

For simplex dimension $`k\ge2`$, the conjecture for $`g_{2k+2}^{(k)}`$ predicts $`d_{k+1}^{\rm free}=(k+1)!/(k+1)^{k+1}`$. The prescribed-vertex count is a companion problem. The general leading coefficient remains open. We also leave open whether the rate is one. For the definitions, construction and conjecture see Erdős and Purdy, *Some extremal problems in geometry*, pp. 247–248, <https://doi.org/10.1016/0097-3165(71)90028-8>, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3>. In the balanced free construction, $`(k+1)n`$ moving points give $`n^{k+1}`$ transversals. See Erdős, *Combinatorial problems in geometry and number theory*, p. 158, <https://users.renyi.hu/~p_erdos/1979-04.pdf#page=10>.

## 2. The geometric reduction and the maximizing law

We use §3 and Appendices A and B of *Exponential bounds for equal-volume simplices*, hereafter **Depth**, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/DEPTH.md>. The finite reduction is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/DEPTH.md#appendix-a-passing-from-finite-sets-to-patterns>. We describe the transfer to the probability needed here and state the geometric input in full.

### From finite configurations to arcs

A pattern is a finite simple $`r`$-uniform hypergraph $`H`$ with one nonconstant real analytic arc on a connected open interval in $`\mathbb R^{2r}`$ per label. On each edge the volume is positive and constant under independent variation along its arcs, adjoining zero in the pinned model. Different edges may use different constants. For label probabilities $`p_i`$, write

```math
f(p)=r!\sum_{E\in H}\prod_{i\in E}p_i,\qquad
D_r=\sup_{H,p} f(p)
```

in the model under consideration. The polynomial is the probability that $`r`$ independent draws of law $`p`$ list an edge, in any order. A repeat fails.

We need $`d_r\le D_r`$. To see the normalization in **Depth**, Appendix A, fix $`0<b<d_r`$ and $`m\ge r`$. In a maximizing configuration inject $`m`$ labels uniformly into the moving points and mark the successful $`r`$-sets. The marked fraction has expectation at least $`d_r`$ and is at most one. At least a fraction $`(d_r-b)/(1-b)`$ of injections exceed $`b`$. For each sufficiently large $`n`$ some marking above $`b`$ therefore occurs on at least $`\delta n^m`$ tuples, with $`\delta>0`$ independent of $`n`$, since there are at most $`2^{\binom mr}`$ markings and $`(n)_m/n^m\to1`$. We use $`(N)_j=N(N-1)\cdots(N-j+1)`$.

These tuples contain a product of $`t=3^{2r}+1`$ choices per part for large $`n`$. Indeed a proportion at least $`\delta/2`$ of the prefixes have at least $`\delta n/2`$ extensions. A uniform $`t`$-subset of the last part lies among the extensions of each such prefix with probability bounded below by a positive constant. Some last subset has a positive density of common prefixes, so induction on $`m`$ proves the assertion, starting with a single part. The parts obtained are disjoint by injectivity.

For each part separately, Appendix A gives a nonconstant real analytic arc in the common zero set of all polynomials of degree at most two vanishing on that part. For clarity, in dimension $`D=2r`$ take the sum $`F`$ of squares of a basis of these polynomials. If its zero set were finite, disjoint small closed balls about the zeros would have positive boundary minima. For all sufficiently small $`\epsilon>0`$, comparison with their centers gives at least $`t`$ interior minima of $`F+\epsilon\sum_j x_j^4/4`$. Yet for generic such $`\epsilon`$ the critical equations $`f_j=\partial_j F+\epsilon x_j^3=0`$ have at most $`3^D`$ common real zeros. In the monomial basis through degree $`2D+1`$, replace every monomial $`M`$ containing a cube by $`(M/x_j^3)f_j`$ for one such cube. The change determinant is monic in $`\epsilon`$ since each replaced column has leading term $`\epsilon M`$. On the common zeros the surviving monomials, of degree at most $`2D`$, then span the restrictions through degree $`2D+1`$. Their restricted span is closed under coordinate multiplication and hence contains all polynomial restrictions. Interpolating on any finite subset along a separating linear functional gives the asserted bound. Thus the zero set of $`F`$ is infinite. A positive-dimensional Nash cell gives the arc by varying one coordinate in its parameter box. See Michel Coste, *Real algebraic sets*, Definition 1.2 and Theorem 1.3, p. 3, <https://smf.emath.fr/sites/default/files/2020-01/ilovepdf_merged-PS24__sample.pdf#page=14>.

In the pinned case the equation is $`\|x_1\wedge\cdots\wedge x_r\|^2=(r!V)^2`$. In the free case it is

```math
\|(x_1-x_r)\wedge\cdots\wedge(x_{r-1}-x_r)\|^2
=\big((r-1)!\,V\big)^2 .
```

Both are separately quadratic, since repeated copies of the base point disappear by alternation. Extend each marked equation one variable at a time to the common zero sets. A single arc per label now works for every incident edge, and positive volume prevents collisions on that edge. The uniform law on this pattern gives $`r!|H|/m^r>b(m)_r/m^r`$. Taking $`m\to\infty`$ at fixed $`r`$ and then $`b\uparrow d_r`$ proves the transfer.

### Ellipse matrices

We use Lemma 2 of **Depth**, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/DEPTH.md#L111-L121>, proved for both problems in Appendix B, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/DEPTH.md#appendix-b-ellipses-and-the-order-of-their-centers>. Each incident arc lies on an ellipse $`c_i+A_i(\cos\theta,\sin\theta)^T`$ with $`A_i`$ of rank two. Put $`D_i=A_iA_i^T`$ and $`U_i=\mathop{\mathrm{im}} A_i`$. The center and the shape matrix are intrinsic to the label. Indeed analytic continuation extends the local ellipse equations along the arc. An open subarc determines the affine plane and, in coordinates taking the ellipse to the unit circle, any second ellipse equation vanishes on the whole circle by its trigonometric expansion. The two parametrizing matrices differ only by an orthogonal change in the two parameters.

For each edge $`E`$ there is an order $`\prec_E`$ and there are numbers $`b_i=b_i(E)>0`$ such that, writing

```math
M_i(m)=D_i-(c_i-m)(c_i-m)^T,
```

we have

```math
\sum_{i\in E}b_i M_i(m_E)=I_{2r},\qquad
c_i-m_E\in\sum_{h\prec_E i}U_h .
\tag{2}
```

Here $`m_E=0`$ for a pin and $`m_E=\sum_{i\in E}b_i c_i/\sum_{i\in E} b_i`$ for a free edge. In particular the first center equals $`m_E`$. Fix one such choice per unordered edge. Formula (2) implies $`\sum_{i\in E}b_iD_i\succeq I_{2r}`$, so the $`2r`$ shape columns form a basis and the edge planes sum directly.

The two model hypotheses in that lemma are important. Appendix B takes coefficient space $`\mathbb R^r`$ for the pinned position matrix and $`\mathbf1^\perp`$ for the free one. The pinned column space and the $`r`$ orthonormal normals fill the ambient space. For free vertices one further normal contributes a projection, and the translation in Appendix B.3 followed by the summation in B.4 gives the weighted center. We use the prescribed-origin conclusion directly, without passing to a limit in a height parameter.

**Independence at any center.** For each edge $`G`$, the matrices $`M_i(m)`$ on $`G`$ are independent for every $`m`$. In a nontrivial relation reverse signs if necessary so that $`h>0`$ coefficients $`\alpha_i`$ are positive. Project orthogonally off the sum of the planes with negative coefficients, using projection $`P`$. With $`z_i=c_i-m`$ the relation gives

```math
\sum_{\alpha_i>0}\alpha_i P D_i P
\preceq\sum_{\alpha_i>0}\alpha_i(Pz_i)(Pz_i)^T.
```

The left side has rank $`2h`$ since $`P`$ is injective on the sum of the positive planes. The right side has rank at most $`h`$, contradicting kernel inclusion for positive semidefinite matrices.

### The maximizing law

For a fixed pattern maximize $`f`$ on the compact probability simplex and choose a maximizer of least support. A zero maximum needs no bound. Otherwise restrict the hypergraph and the law to that support. Any two distinct labels now occur together on an edge. If a pair were missing, varying its split of a fixed combined mass would give an affine function, with a maximum at an endpoint of smaller support. In particular

```math
U_i\cap U_j=\{0\}\qquad(i\ne j)
\tag{3}
```

even for pairs from different edges under comparison.

Write $`\mathbb P_*`$ for the law of the unordered edge $`E`$ given success under these independent draws. At the relative interior maximum the first derivatives are equal, hence equal to $`r f(p)`$ by homogeneity. Thus

```math
t_i:=\mathbb P_*(i\in E)=p_i\partial_i f(p)/f(p)=r p_i\le1 .
\tag{4}
```

Let $`A=p(E)=\sum_{i\in E}p_i`$ and $`\mu=\mathbb E_* A=\sum_i p_i t_i`$. For $`\sum_i p_i v_i=0`$ replace each $`p_i`$ by $`p_i(1+\epsilon v_i)`$. Both signs of small $`\epsilon`$ are allowed. Differentiating twice at zero and dividing by $`f(p)>0`$ gives

```math
\mathbb E_*\left[\left(\sum_{i\in E} v_i\right)^2\right]
\le \mathbb E_*\sum_{i\in E}v_i^2=\sum_i t_i v_i^2 .
```

Take $`v_i=(t_i-\mu)/r`$. The sum on the left before squaring is $`A-\mu`$, and $`t_i,\mu\in[0,1]`$. Therefore

```math
\mathop{\mathrm{Var}}_*(A)\le \frac1r\sum_i p_i(t_i-\mu)^2
\le\frac1r .
\tag{5}
```

Call a success **typical** when $`|A-\mu|\le r^{-1/4}`$. By Chebyshev's inequality the unconditional probability of a typical success is at least $`(1-r^{-1/2}) f(p)`$. This is a relative estimate even when success is exponentially rare.

## 3. How much mass can a larger span contain?

Fix an edge $`E`$ of the restricted pattern. In this section take $`m=m_E`$, $`z_i=c_i-m`$ and $`M_i=M_i(m)`$ for **every** label. Write $`V_i=b_i M_i`$ for $`i\in E`$, so $`\sum_E V_i=I_{2r}`$. All matrix spans are in the vector space of real symmetric matrices. The planes $`U_i`$ and offsets $`z_i`$ live in $`\mathbb R^{2r}`$.

**Lemma 1.** If a linear subspace $`W`$ of dimension $`r+j`$ contains all $`V_i`$ on $`E`$, then for every edge $`G`$

```math
\#\{y\in G\setminus E:M_y\in W\}\le 8j,\qquad
\sum_{i:\, M_i\in W}p_i\le A+8j/r .
\tag{6}
```

The comparison edge may have a different mean. The second assertion follows from the first by taking $`G`$ of law $`\mathbb P_*`$ and using (4) on the outside labels. Here we average over all successes, even when $`E`$ itself was selected for typicality.

**Proof of the count.** From the outside labels being counted choose $`J`$ whose matrices form a basis of their images modulo $`\mathop{\mathrm{span}}\{V_i:i\in E\}`$. Write $`t=|J|\le j`$, and let $`Y`$ be the other outside labels, $`\ell=|Y|`$. Then

```math
M_y=\sum_{i\in E} C_{iy}V_i+\sum_{a\in J}B_{ay}M_a
\qquad(y\in Y).
\tag{7}
```

The $`\ell`$ columns of $`C`$ are independent. A dependence would express a nontrivial combination of the $`Y`$ matrices in the span of the $`J`$ matrices, contradicting independence on $`G`$ at the fixed $`m`$.

Start with no rows of $`C`$ covered. While possible choose a column with nonzero entries in at least two uncovered rows, covering all rows in its support. Write $`y_1,\ldots,y_u`$ for the chosen columns in order and $`S_h`$ for the rows newly covered at step $`h`$. Put $`S=\bigcup_h S_h`$ and $`b=|S|`$. Earlier columns vanish on later groups.

### Reverse order bounds the number of groups

The positive index of a symmetric matrix is the number of its positive eigenvalues with multiplicities. This index is subadditive, by intersecting subspaces of nonpositivity of the summands. An upper bound for the index of a multiple of $`M_i`$ or $`V_i`$ is two for a positive multiplier, one for a negative multiplier and zero for a zero multiplier. Indeed the positive part of the displayed shape-minus-offset representation comes from at most two columns or one column, respectively. These bounds hold also for zero offsets.

For a vector $`\lambda`$ supported on the chosen columns, (7) gives

```math
I_{2r}=\sum_{i\in E}\big(1-(C\lambda)_i\big)V_i
+\sum_{y\in Y}\lambda_y M_y-\sum_{a\in J}(B\lambda)_a M_a .
\tag{8}
```

Set $`\lambda_{y_h}`$ in reverse order. When we reach $`S_h`$ the row multipliers there have current values $`w_i`$ from the columns already set, with unset entries taken as zero. Choosing $`v=\lambda_{y_h}`$ changes them to $`w_i-v C_{iy_h}`$. These values are then final.

Measure a row's loss from its original allowance of two by zero, one or two according as its final multiplier is positive, negative or zero. Subtract the index allowance of the new term $`v M_{y_h}`$ from the total loss on $`S_h`$. If the column has $`p_+`$ positive and $`p_-`$ negative entries there, we have two choices.

* On the positive entries, if any current $`w_i`$ is positive, take $`v`$ to be the maximum of $`w_i/C_{iy_h}`$ over those entries of positive $`C_{iy_h}`$. Then $`v>0`$, all $`p_+`$ resulting multipliers there are nonpositive, and at least one is zero. The loss is at least $`p_++1`$ at cost two. If no current value there is positive, take zero for loss at least $`p_+`$ at zero cost.
* On the negative entries, if any current $`w_i`$ is positive, take the minimum ratio over the entries of negative $`C_{iy_h}`$. This gives $`v<0`$, loss at least $`p_-+1`$ and cost one. Otherwise take zero for loss at least $`p_-`$ at zero cost.

Empty sign classes use the zero choice. Rows of the other sign always have nonnegative loss. The better guarantee is at least $`\max(p_+-1,p_-)\ge1`$ because $`|S_h|\ge2`$. The groups already settled remain unchanged. Each pivot in $`J`$ can supply at most two units in (8), whereas the identity has positive index $`2r`$. Consequently $`2r\le2r-u+2t`$, or

```math
u\le2t .
\tag{9}
```

### Forward order bounds the dimension used

Start with $`L=\sum_{a\in J}(U_a+\mathbb R z_a)`$, of dimension at most $`3t`$. In the original selection order enlarge $`L`$ by the planes and offset lines of the rows in $`S_h`$. Just before this enlargement, put $`y=y_h`$ and $`q=|S_h|`$. By (7) the range of

```math
M_y-\sum_{i\in S_h} C_{iy}V_i=F\Lambda F^T
```

is in the current $`L`$, since other participating rows were covered earlier. Here $`F`$ consists of the two shape columns and each **nonzero** offset column of the $`q+1`$ participating labels on the left. The diagonal matrix $`\Lambda`$ is invertible because each displayed row coefficient is nonzero. Write $`N`$ for the column count of $`F`$ and $`P`$ for orthogonal projection to $`L^\perp`$. Symmetry gives $`F\Lambda F^TP=0`$. Hence

```math
\dim(L+\mathop{\mathrm{im}}F)-\dim L
=\mathop{\mathrm{rank}}(PF)=\mathop{\mathrm{rank}}(F^TP)
\le\dim\ker(F\Lambda)=N-\mathop{\mathrm{rank}}F .
\tag{10}
```

Crucially the last rank is taken before projection. The new rows supply $`2q`$ independent shape columns. Take the earliest new row in the order $`\prec_E`$. If its offset vanishes then $`N\le3q+2`$. Otherwise its offset belongs to the sum of strictly earlier planes by (2), so is independent of all $`q`$ new planes by directness, even if it already lies in $`L`$. In this case $`\mathop{\mathrm{rank}}F\ge2q+1`$ and $`N\le3q+3`$. The increase is at most $`q+2`$ either way. The final dimension $`D`$ of $`L`$ thus satisfies

```math
D\le3t+b+2u .
\tag{11}
```

### The remaining rows

Call a row used if it is nonzero somewhere in $`C`$. Each used row $`i`$ outside $`S`$ is the only row outside $`S`$ occurring in some column $`y`$, by the stopping rule. Let $`R_i=\sum_{h\prec_E i} U_h`$. Suppose $`U_i`$ added two dimensions modulo $`L+R_i`$. Then $`A_i^T`$ restricted to $`(L+R_i)^\perp`$ has rank two, by transposing the projected shape matrix $`A_i`$. Imposing $`w\perp z_y`$ can reduce this rank by at most one. We can therefore take $`w\perp L+R_i`$, $`w\perp z_y`$, with $`D_iw\ne0`$. The covered and pivot terms in (7) annihilate $`w`$, and $`z_i\in R_i`$. We get

```math
D_y w=C_{iy}b_i D_i w\ne0 ,
```

contradicting (3). Thus this row adds at most one dimension.

Add the planes of $`E`$ in order starting from the final $`L`$. They span $`\mathbb R^{2r}`$, so the sum of the losses from two dimensions per plane is exactly $`D`$. Each covered row loses two, and each other used row loses at least one. Since $`C`$ has full column rank, (9) and (11) give

```math
\ell\le\#\{\text{used rows}\}\le b+D-2b
\le3t+2u\le7t .
```

Adding the $`t`$ pivots gives $`t+\ell\le8j`$. Empty row groups or empty families of columns require no choices. In particular $`t=0`$ forces $`u=D=\ell=0`$, which includes $`j=0`$. This proves Lemma 1.

## 4. Simplicial depth with weights on the atoms

Write $`g(v)=\sinh(v)/v`$ with $`g(0)=1`$. It is the moment generating function of the uniform law on $`[-1,1]`$, so $`\log g`$ is convex by Hölder's inequality. Also $`g`$ is increasing on the nonnegative axis by its power series.

**Lemma 2.** Take labels of probabilities $`q_i`$ with vectors $`v_i`$ in a finite-dimensional real vector space, and fix a target $`v`$. For a word of $`d\ge1`$ independent draws of this finite law let $`\mathcal C`$ mean that the vectors are independent and represent $`v`$ with all coefficients strictly positive. For $`\beta\ge1`$ and $`\tau=\beta-1-\log\beta`$,

```math
\mathbb E\left[\mathbf1_{\mathcal C}
\prod_{i\text{ in word}}g(\beta d q_i)\right]
\le 2^{1-d}(1+\beta d)e^{d\tau}.
\tag{12}
```

The weights use individual label masses. The vector assignment need not be injective.

**Proof.** Discard null labels. If there are no successes, the bound holds. Otherwise map linearly to $`\mathbb R^d`$ preserving independence on every successful support. Each determinant is a nonzero polynomial in the map, since one can send a given independent list to a basis. Avoid the zero set of their finite product. Keep counting only the original successes.

Use $`N`$ positions with $`N_i`$ copies of label $`i`$ and $`N_i/N\to q_i`$. First give every copy of a label the same height $`c_i`$. For each successful label support $`B`$ solve $`v_i\cdot z_B=c_i`$ for $`i\in B`$. The heights may be chosen so that $`c_j-v_j\cdot z_B\ne0`$ for every absent label $`j`$, since its height is free. Now perturb the heights of the copies separately, preserving all those signs for every choice of representatives. Use $`B`$ also for a successful set of positions and write $`c_j,v_j`$ for data at positions in this argument. We may make all slacks outside $`B`$ nonzero and all objectives $`v\cdot z_B`$ distinct across successful position sets. Each excluded equality is a proper linear equation in the heights. For the objectives this follows because $`v\cdot z_B`$ is the sum of the heights on $`B`$ with strictly positive representation coefficients, hence has support exactly $`B`$.

Let $`P_B`$ count positive slacks outside $`B`$. For any integer $`h\ge0`$ at most $`\binom{d+h}{d}`$ successful sets have $`P_B\le h`$. Indeed for each such $`B`$ form the polynomial

```math
\prod_{j:\ c_j-v_j\cdot z_B>0} (c_j-v_j\cdot z).
```

It is nonzero at $`z_B`$ and zero at every $`z_C`$ of higher objective. To verify this, write $`v=\sum_{i\in C}\gamma_i v_i`$ with $`\gamma_i>0`$. Then

```math
0\lt v\cdot(z_C-z_B)=\sum_{i\in C}\gamma_i(c_i-v_i\cdot z_B).
```

Some factor indexed by $`C`$ occurs in the product. Triangular evaluation proves linear independence, giving the count by the dimension of polynomials of degree at most $`h`$. Reversing the objective order and using negative slacks gives the same count for $`N-d-P_B\le h`$.

Choose a uniform $`d`$-subset of positions. Each successful label support $`B`$ has probability $`\prod_{i\in B}N_i/\binom Nd\to d!\prod_{i\in B}q_i`$, its independent sampling probability. Given that support, the representatives are independent uniform choices in their respective blocks. An absent block has a fixed common sign. In a represented block the number of positive slacks equals the number of heights above the chosen one, uniform from zero to $`N_i-1`$. Thus conditionally

```math
\frac{P_B-(N-d)/2}{N}
\ \Longrightarrow\ Z=z_B^0+\sum_{i\in B}q_i U_i ,
```

where $`z_B^0`$ is the limiting centered contribution of the absent blocks and the $`U_i`$ are independent uniforms on $`[-1/2,1/2]`$. The initial heights are fixed across $`N`$. Each limiting conditional law is atomless.

For $`0\le u\le1/2`$ use the two counts with $`h=\lfloor(N-d)/2-uN\rfloor`$, treating negative $`h`$ as empty. Dividing by $`\binom Nd`$ and passing to the limit at fixed $`d`$ gives

```math
\Pr(\mathcal C,\ |Z|\ge u)\le2(1/2-u)^d .
```

Here the law on successes mixes the preceding conditional limits with the original support probabilities. The law of $`Z`$ on failures is immaterial. At $`u=0`$ the bound follows by the union of the two counts, allowing overlap. Integrating the tail yields

```math
\begin{aligned}
\mathbb E[\mathbf1_{\mathcal C}e^{2\beta d|Z|}]
&\le 2^{1-d}\left(1+2\beta d\int_0^{1/2}
 e^{2\beta d u}(1-2u)^d\,du\right)
\\ &\le 2^{1-d}(1+\beta d)e^{d\tau}.
\end{aligned}
```

Indeed $`2\beta u+\log(1-2u)`$ has maximum $`\tau\ge0`$ at $`u=(1-1/\beta)/2`$. On a successful support the conditional expectation of $`\cosh(2\beta d Z)`$ is $`\cosh(2\beta d z_B^0)\prod_{i\in B}g(\beta d q_i)`$. Bounding the first factor below by one proves (12). The proof allows zero, repeated or antipodal vectors in the population. Dependencies are excluded inside each counted basis.

## 5. Extending a typical success

We return to the maximizing law of §2. The purpose of conditioning is to give each system a single target and a single matrix per label, so we can apply Lemma 2.

* With a pin put $`s=r`$, $`v_i=M_i(0)`$ and $`v=I_{2r}`$. The counted event $`\mathcal B`$ is a typical success.
* With free vertices partition typical successes by the position of the first label in the order chosen in (2). Fix such a position and condition **only** on the value $`i_0`$ drawn there. The other $`s=r-1`$ letters still have independent law $`p`$. In this system count the event $`\mathcal B`$ that the full word is a typical success with $`i_0`$ first in that order. On this event $`m_E=c_{i_0}`$. Use the quotient by $`\mathbb R D_{i_0}`$ and take $`v_i=[M_i(c_{i_0})]`$, $`v=[I_{2r}]`$. Indeed $`M_{i_0}(c_{i_0})=D_{i_0}`$, and $`v\ne0`$ since $`2r>2`$.

In either system the $`s`$ letters, called old letters, give independent vectors representing $`v`$ positively on $`\mathcal B`$, by (2) and the independence in §2. Quotient independence follows by adjoining the removed column to a putative relation. Denote the sum of the old label masses by $`A_0`$. We have $`0\le A-A_0\le1/r`$ by (4). Empty events can be omitted. Coincident centers cause no ambiguity because the order is fixed for each edge. We have made no concentration assertion conditional on a particular first label. In the free problem we will average our bounds with weights $`p_{i_0}`$ and sum over $`r`$ positions.

### The probability of independent extensions

Given an old word in $`\mathcal B`$, append $`k`$ further independent labels of law $`p`$ and write $`\pi_k`$ for the probability that the whole list remains independent. Before the $`j`$-th addition along an independent prefix, the current span, lifted to the matrix space in the quotient case, has dimension $`r+j-1`$ and contains the full edge span. In particular the lift includes the removed column. By (6) the next draw is in this span with probability at most $`A+8(j-1)/r`$. Thus uniformly over all such histories

```math
\pi_k\ge\prod_{j=1}^k(1-A_0-8j/r)_+,\qquad \pi_0=1 ,
\tag{13}
```

where $`t_+=\max(t,0)`$. This follows by conditioning successively, since $`A\le A_0+1/r`$. Outside $`\mathcal B`$ we can set $`\pi_k=0`$.

### Two targets and a tilted law

Let $`1\le k\le s`$, $`d=s+k`$, $`\eta=k/(2d)`$ and $`\beta\ge1`$. For all labels in the restricted support define

```math
G_i=g\big(\beta(s+k/2)p_i\big),\qquad
Q=\sum_i p_i/G_i,\qquad
q_{+,i}=(1-\eta)p_i,\quad q_{-,i}=\frac{\eta p_i}{QG_i}.
\tag{14}
```

The signed labels have vectors $`v_i`$ and $`-v_i`$. We have $`0<Q\le1`$, and the two sign classes have total masses $`1-\eta`$ and $`\eta`$. Their combined marginal on labels generally differs from $`p`$. We claim that for $`\tau=\beta-1-\log\beta`$

```math
\begin{aligned}
&\binom dk(1-\eta)^{s+k/2}\eta^{k/2}Q^{-k/2}
\mathbb E_{p^{\otimes s}}\left[
\mathbf1_{\mathcal B}\pi_k\prod_{\rm old}G_i\right]
\\ &\hspace{25mm}\le 2^{1-d}(1+\beta d)e^{d\tau}.
\end{aligned}
\tag{15}
```

If there are no independent extended words to count, the claim is immediate. Otherwise choose one linear map to $`\mathbb R^d`$ preserving independence for all of them by the determinant argument in Lemma 2. Use the same notation for the images. In every extended basis the unique representation of $`v`$ has positive old coefficients and zero new ones. Each new coordinate in each such basis vanishes on a proper hyperplane. Choose $`w\in\mathbb R^d`$ outside their finite union. Take a common $`\epsilon>0`$ small enough that every old coefficient stays positive for both $`v+\epsilon w`$ and $`v-\epsilon w`$. All new coefficients are nonzero and have opposite signs for the two targets.

Place the old letters in any $`s`$ positions of the $`d`$-word, retaining the order within the old and new lists. For either target there is a unique sign at each position making its coefficient positive. For a fixed target these signed words count disjointly over the choices of positions. Indeed stripping the signs recovers the unsigned basis, in which the support of the unperturbed $`v`$ recovers exactly the old positions. Reading each group in increasing position order then recovers the two input lists.

Apply Lemma 2 separately to the two targets with the law (14) and average the resulting sums. Pair contributions of the two signed versions of each extended word. The arithmetic mean of their two **whole word weights** dominates their geometric mean, which factors over the positions. An old label $`i`$ contributes

```math
q_{+,i}\,g(\beta d q_{+,i})=(1-\eta)p_iG_i
```

in both words, since $`d(1-\eta)=s+k/2`$. A new label uses opposite signs, contributing to the geometric mean

```math
\sqrt{q_{+,i} G_i\,q_{-,i}g(\beta d q_{-,i})}
=p_i\sqrt{\frac{\eta(1-\eta)}{Q}}\sqrt{g(\beta d q_{-,i})}
\ \ge\ p_i\sqrt{\frac{\eta(1-\eta)}{Q}} .
```

This cancellation explains the negative tilt. Summing the lower bound over allowed new lists now gives exactly the original extension probability $`\pi_k`$ times the common sign and normalization factors. Summing over old lists and the $`\binom dk`$ placements proves (15). It works for odd $`k`$ as well. Disjointness between the two targets is unnecessary, and no step treats a draw from the tilted marginal as a draw from $`p`$.

## 6. The gain in the exponential rate

Consider any sequence of growing orders and corresponding finite patterns with positive maxima, equipped with the laws of §2. Pass to a subsequence on which $`\mu\to a\in[0,1]`$. Then uniformly on the counted events of §5,

```math
|A_0-a|\le |\mu-a|+r^{-1/4}+1/r=o(1).
\tag{16}
```

This estimate is independent of the number of labels and the conditional system. We bound $`\Pr_{p^{\otimes s}}(\mathcal B)`$ in each system. If the bounds are at most $`\exp[-r(\log 2+L-o(1))]`$ uniformly, the same rate holds for $`f(p)`$. Indeed the position split costs at most a factor $`r`$ after averaging over labels. By exchangeability, in the free problem the probability of a typical success equals $`r\sum_i p_i\Pr_{p^{\otimes(r-1)}}(\mathcal B_i)`$, where $`\mathcal B_i`$ is the system event of Section 5 with the first sample position fixed to $`i`$. Recovering all successes from typical ones costs at most $`(1-r^{-1/2})^{-1}`$ by (5). Both factors have logarithm $`o(r)`$.

### Large mass

For $`a\ge4/5`$ apply (12) to the old letters alone, with $`d=s`$, $`q=p`$ and $`\beta=1`$. By convexity of $`\log g`$,

```math
\prod_{\rm old}g(s p_i)\ge g(A_0)^s .
```

Since $`s/r\to1`$, (16) gives a gain $`L=\log g(a)\ge\log g(4/5)>1/10`$, with the last inequality proved in §7. This includes $`a=1`$.

### Smaller mass

For $`0\le a<4/5`$ choose

```math
z=1-a,\quad x=z/11,\quad k=\lfloor rx\rfloor,\quad
d=s+k,\quad \beta=107/100,\qquad \eta=k/(2d).
```

Here $`1\le k\le s`$ for all sufficiently large orders. Put

```math
w_r=\beta(s+k/2)/r,\qquad w=\beta(1+x/2),\qquad y=wa.
```

We evaluate (15) using four estimates.

1. **Old letters.** Convexity gives

```math
\frac1r\log\prod_{\rm old}G_i
\ge\frac{s}{r}\log g\big(w_r(r/s)A_0\big)=\log g(y)+o(1).
```

The error is uniform by (16) and continuity on a bounded interval.

2. **Normalization.** Since $`g(v)\ge1+v^2/6`$, put $`c=w_r^2/6`$ and $`h(t)=(1+ct^2)^{-1}`$. For $`0\le t\le1`$,

```math
h''(t)=\frac{2c(3ct^2-1)}{(1+ct^2)^3}\le0
```

because $`w_r\le(107/100)(1+1/22)<1.2`$. Using (4) and Jensen's inequality,

```math
Q\le\sum_i p_i h(t_i)\le h(\mu)\longrightarrow (1+y^2/6)^{-1}.
```

Thus $`-k\log Q/(2r)\ge(x/2)\log(1+y^2/6)+o(1)`$. This sign is positive for $`a>0`$.

3. **Extension probability.** In (13) the limiting lower endpoint of the log arguments is $`z-8x=3z/11\ge3/55`$. For large orders the arguments stay above $`3/110`$, so their logarithms change by at most $`(110/3)|A_0-a|`$ when replacing $`A_0`$ by $`a`$. The derivative of $`\log(z-8u)`$ is uniformly bounded for $`0\le u\le x`$. The right sum with mesh $`1/r`$ and the omitted final interval of length at most $`1/r`$ therefore contribute an error $`O(1/r)`$ after division by $`r`$. It follows that

```math
\frac1r\log\pi_k
\ge\int_0^x\log(z-8u)\,du+o(1)
=x\log z-x+\frac{3x}{8}\log(11/3)+o(1).
\tag{17}
```

4. **Positions and signs.** Extract $`2^{-s}`$ from the right side of (15), moving $`2^k`$ to the left. Write $`\sigma=s/r`$, $`\xi=k/r`$. Stirling's formula gives $`r^{-1}\log\binom dk=(\sigma+\xi)\log(\sigma+\xi)-\sigma\log\sigma-\xi\log\xi+O(\log r/r)`$. Substituting $`1-\eta=(\sigma+\xi/2)/(\sigma+\xi)`$ gives

```math
\begin{aligned}
&\frac1r\log\left[2^k\binom dk(1-\eta)^{s+k/2}\eta^{k/2}\right]
\\ &=(\sigma+\xi/2)\log(\sigma+\xi/2)-\sigma\log\sigma
 +(\xi/2)\log(2/\xi)+O(\log r/r)
\\ &\longrightarrow S(x)=(1+x/2)\log(1+x/2)+(x/2)\log(2/x).
\end{aligned}
```

The two possible values of $`s`$ differ by one, and $`|\xi-x|\le1/r`$. The arguments here stay bounded away from zero. The remaining factor $`2(1+\beta d)`$ costs $`O(\log r/r)`$ in the normalized logarithm, while $`d\tau/r\to(1+x)\tau`$.

All lower estimates inside the expectation in (15) hold for each old word counted there. Multiplying them and isolating its event probability gives the gain

```math
\begin{aligned}
L(a)={}&S(x)+\int_0^x\log(z-8u)\,du+\log g(y)
\\ &-(1+x)\tau+\frac x2\log(1+y^2/6).
\end{aligned}
\tag{18}
```

At $`a=0`$ the two terms depending on $`y`$ vanish. No division by a limiting atom mass is needed.

## 7. A rational certificate for the constant

All finite decimals below denote exact rationals. For $`v\ge0`$ set

```math
P(v)=v^2/6-v^4/180,\qquad R(v)=v^2/6-v^4/72 .
```

We have $`\log g(v)\ge P(v)`$ and $`\log(1+v^2/6)\ge R(v)`$. For the first bound multiply the difference of derivatives by $`\sinh v`$ for $`v>0`$. In

```math
\cosh v-(1/v+v/3-v^3/45)\sinh v
```

the constant term vanishes, and for $`m\ge1`$ the coefficient of $`v^{2m}`$ is

```math
\frac{2m}{(2m+1)!}
\left(1-\frac{2m+1}{3}
+\frac{(2m+1)(2m-1)(2m-2)}{45}\right).
```

It is zero for $`m=1,2`$ and positive thereafter since $`(2m-1)(2m-2)\ge20`$ for $`m\ge3`$. Both functions vanish at zero. In particular $`P(4/5)>0.104`$, as required in the large mass case. The second bound follows from $`\log(1+t)\ge t-t^2/2`$ for $`t\ge0`$, obtained by differentiating the difference. Integrating the same inequality gives $`(1+t)\log(1+t)\ge t+t^2/2-t^3/6`$.

Apply the latter bound at $`t=x/2`$ in $`S(x)`$ and use (17) and $`x=z/11`$. On $`0\le a\le4/5`$ the expression in (18) is at least

```math
\begin{aligned}
F(a)&=x(B+\tfrac12\log z)+x^2/8-x^3/48
+P(y)-(1+x)\tau+\tfrac x2 R(y),
\\ B&=\tfrac12(\log22-1)+\tfrac38\log(11/3),\qquad
y=\frac{1.07\,a(23-a)}{22}.
\end{aligned}
\tag{19}
```

We first bound the curvature. The displayed quadratic gives $`0\le y\le1`$, $`1\le y'\le1.12`$, $`-0.1<y''<0`$. On this interval $`P''(y)\ge4/15`$, $`R''(y)\ge0`$, and $`0\le P'(y),R'(y)\le1/3`$. The first term of $`F`$ has second derivative $`1/(22z)`$. The next two together have second derivative $`(1/4-x/8)/121>0`$. The second derivative of $`xR(y)/2`$ is

```math
x'R'(y)y'+x\big(R''(y)(y')^2+R'(y)y''\big)/2 .
```

Using $`x'=-1/11`$ and $`x\le1/11`$ gives

```math
F''(a)\ge1/22+4/15-1/30-1.12/33-1/660>1/5 .
\tag{20}
```

It remains to bound the value and slope at one point, $`a_0=0.42`$. Here are rational enclosures for every logarithm needed. For $`t=(v-1)/(v+1)`$ use

```math
\left|\log v-2\sum_{j=0}^{5}\frac{t^{2j+1}}{2j+1}\right|
\le\frac{2|t|^{13}}{13(1-t^2)} .
```

Integrating the finite geometric expansion of $`2/(1-u^2)`$ gives the signed remainder

```math
\log v-2\sum_{j=0}^{5}\frac{t^{2j+1}}{2j+1}
=2\int_0^t\frac{u^{12}}{1-u^2}\,du .
```

It has the sign of $`t`$ and the absolute bound above. In particular the six-term sum itself is a lower bound for $`\log 2`$ since $`t=1/3`$ there. Substitution gives the following bounds.

```math
\begin{array}{c|r|r|r}
v&t&\text{lower for }\log v&\text{upper for }\log v\\ \hline
2&1/3& .693147& .693148
\\ 11/8&3/19& .318453& .318454
\\ 11/12&-1/23&-.087012&-.087011
\\ .58&-21/79&-.544728&-.544727
\\ 1.07&7/207&.067658&.067659
\end{array}
```

Use $`\log22=4\log2+\log(11/8)`$ and $`\log(11/3)=2\log2+\log(11/12)`$. From these bounds and the exact formulas at $`a_0`$ we get

```math
\begin{aligned}
1.532&\lt B<1.534, & -.545&<\log z<-.544,
\\ .00233&<\tau<.00235, & .05272&\lt x<.05273,
\\ .4612&\lt y<.4613, &1.0777&\lt y'<1.0779 .
\end{aligned}
```

For example, lower bounds on the first and last terms in (19) are $`.05272(1.532-.545/2)`$ and $`.05272\,R(.4612)/2`$. Using the increasing functions $`x^2/8-x^3/48`$ and $`P`$ on these intervals and bounding the negative term by $`-(1+.05273)\cdot .00235`$ gives

```math
F(a_0)>.06639+.000343+.03519-.002475+.000912=.100360 .
```

For the slope, the six summands in the derivative of (19) lie in the following open intervals, using the same endpoints and monotonicity of $`P',R'`$.

```math
\begin{array}{l|r|r}
\text{term}&\text{lower}&\text{upper}\\ \hline
-(B+\tfrac12\log z+\tfrac12)/11&-.1603&-.1599
\\ -(x/4-x^2/16)/11&-.0013&-.0011
\\ P'(y)y'&.1631&.1636
\\ \tau/11&.0002&.0003
\\ -R(y)/22&-.0017&-.0015
\\ xR'(y)y'/2&.0040&.0044
\end{array}
```

In particular $`|F'(a_0)|<.008`$. By (20), putting $`h=a-a_0`$ and completing the square yields

```math
F(a)\ge F(a_0)+F'(a_0)h+h^2/10
>.100360-\frac{.008^2}{2/5}>1/10 .
```

This proves the required gain on the entire smaller mass interval.

### Conclusion of the proof

At each order choose a finite pattern and law with probability at least $`D_r/2`$, possible since $`D_r\ge d_r>0`$, then maximize on that pattern with least support. Thus $`d_r\le D_r\le2 f(p)`$. Any sequence violating the left inequality in (1) by a fixed amount would admit a subsequence with $`\mu\to a\in[0,1]`$. Sections 5–7 give a gain of at least $`1/10`$ on that subsequence, and the factor two costs only $`(\log2)/r`$ in the rate. This contradiction proves (1) in both models. The argument does not require attainment of the supremum over patterns.

## Sources and scope

OpenAI Codex developed the arguments for the rate bound, including the rank estimate, the weighted polynomial count, and the averaging of opposite perturbations with an extension length chosen according to the edge mass. The proof builds on the positive representation, single-position conditioning and polynomial argument in *Exponential bounds for equal-volume simplices* by OpenAI Codex and Cinna Davis. That companion gives bounds at each fixed order and proves the geometric input used here. The rate proof uses no restrictions on the centers and no sharp counting theorem in a lower dimension.

The finite reduction and ellipse geometry come from earlier work by OpenAI Codex and Cinna Davis. See *Equal-volume eight-simplices in eighteen dimensions*, Appendices A and B, <https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#L359-L531>. For the prescribed-origin frame see <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/dimension.md#L14-L89> and <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/structure.md#L1-L99>. An earlier comparison of coefficients by rank appears at <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/exchange.md#proof-of-the-coefficient-comparison>.

For the classical continuous depth bound see Uli Wagner and Emo Welzl, *A continuous analogue of the upper bound theorem*, Discrete & Computational Geometry **26** (2001), 205–219, <https://people.inf.ethz.ch/emo/PublFiles/ContAnalog_DCG26_01.pdf#page=2> and <https://people.inf.ethz.ch/emo/PublFiles/ContAnalog_DCG26_01.pdf#page=12>. For $`d\ge2`$ their Corollary 3.7, equation (23), gives $`2^{1-d}`$ in dimension $`d-1`$ with $`k=0`$ additional samples under absolute continuity. Section 4 proves the weighted estimate for atomic laws directly, including $`d=1`$.

For sharp fixed-order results through simplex dimension eight free and seven pinned, see <https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/README.md#L1-L36>. Kenneth A. Mendoza gives separate Lean proofs for the free triangle and tetrahedron cases at <https://github.com/MendozaLab/erdos-purdy-simplex-counts/blob/d2f5459ea32101c49261dd07381a2eb559f5ecbc/README.md#L1-L42>. For authorship and the disclosure of AI assistance see <https://github.com/MendozaLab/erdos-purdy-simplex-counts/blob/d2f5459ea32101c49261dd07381a2eb559f5ecbc/formalization.yaml#L10-L48>.

The rate theorem gives partial progress on the higher-dimensional Erdős–Purdy counts. It leaves open whether the two models have the same asymptotic rate and gives no additional sharp fixed-order case. The planar area question at <https://www.erdosproblems.com/1086> is separate. Congruence and regularity restrict the possible shapes, whereas each count here permits all shapes at the chosen volume. For those other problems see Nora Frankl and Andrey Kupavskii, <https://arxiv.org/abs/2112.10245>, and Felix Christian Clemen, Adrian Dumitrescu and Dingyuan Liu, <https://arxiv.org/abs/2507.19841>. This is a written argument without formal verification or external peer review.
