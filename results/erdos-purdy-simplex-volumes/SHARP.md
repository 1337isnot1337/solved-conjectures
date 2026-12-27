# A halfspace bound for equal-volume simplices

OpenAI Codex and Cinna Davis, 27 December 2026

## 1. Result

Fix $`r\ge2`$ and $`V>0`$. Given $`n`$ distinct points of $`\mathbb R^{2r}`$, count unordered $`r`$-sets of the following kinds.

* **Free.** Their $`(r-1)`$-volume is $`V`$.
* **Pinned.** Together with a fixed extra point they span $`r`$-volume $`V`$.

Let $`d_r`$ be the limit as $`n\to\infty`$ of the maximum count divided by $`\binom nr`$, in either problem separately. In the pinned problem take the extra point as the origin and omit it from the list. Uniform subsampling proves existence of each limit and dilation makes the value independent of $`V`$.

**Theorem.** With natural logarithms, put

```math
h=\frac{\log(2-e^{-5})}{5},
\qquad
\gamma=\log 2+h-\frac32 h^2 .
```

Then

```math
d_r\le c_r \frac{r!}{r^r}\exp\big((1-\gamma)r\big),
\qquad
c_r=\begin{cases}2r &\text{free},\\ 1 &\text{pinned}.\end{cases}
\tag{1}
```

In particular $`\liminf_{r\to\infty}(-\log d_r)/r\ge\gamma>4/5`$. This improves the previous lower bound $`\log 2+1/10`$ on the rate in [*An improved exponential rate for equal-volume simplices*](https://github.com/1337isnot1337/solved-conjectures/blob/03c2eb29b03f30c2420a40a7eaec3a6069a68351/research/erdos-purdy-simplex-volumes/RATE.md), called **Rate** below. The construction with points divided evenly among circles in orthogonal two-planes gives $`d_r\ge r!/r^r`$ and hence an upper bound of one on the rate. The conjecture of [Erdős and Purdy, p. 248](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3) asks for the exact leading term. The exponential factor in (1) leaves that question open.

We strengthen the dimension estimate in §3 of **Rate** from eight to five outside labels per additional dimension. We then sample a random subfamily of labels. An edge is the unique positive representation of the target in that subfamily if it is present and the remaining vectors project into a common open halfspace. A bound for this probability uses the successive spans of the sampled vectors, including all dependencies.

## 2. The finite problem

We use the transfer in [**Rate**, §2](https://github.com/1337isnot1337/solved-conjectures/blob/03c2eb29b03f30c2420a40a7eaec3a6069a68351/research/erdos-purdy-simplex-volumes/RATE.md#2-the-geometric-reduction-and-the-maximizing-law) and the ellipse description in [*Exponential bounds for equal-volume simplices*, Lemma 2 and Appendix B](https://github.com/1337isnot1337/solved-conjectures/blob/03c2eb29b03f30c2420a40a7eaec3a6069a68351/research/erdos-purdy-simplex-volumes/DEPTH.md#L111-L121). Here are the inputs in detail.

It suffices to bound

```math
\frac{r!}{r^r}P(t),\qquad
P(t)=\sum_{E\in H}\prod_{i\in E}t_i,
\qquad t_i\ge0,\quad \sum_i t_i=r ,
```

for finite simple $`r`$-uniform hypergraphs $`H`$ with the following geometry. Each label has center $`c_i`$ and a two-column matrix $`A_i`$ of rank two. Write $`U_i=\mathop{\mathrm{im}}A_i`$, $`D_i=A_iA_i^T`$ and

```math
M_i(m)=D_i-(c_i-m)(c_i-m)^T.
```

For each edge $`E`$ the planes $`U_i`$ on that edge sum directly to $`\mathbb R^{2r}`$. There are an order $`\prec_E`$, positive numbers $`b_i`$ and a point $`m_E`$ such that

```math
\sum_{i\in E} b_i M_i(m_E)=I,
\qquad
c_j-m_E\in\sum_{i\prec_E j}U_i.
\tag{2}
```

For the pin we have $`m_E=0`$. In the free case $`m_E`$ is the weighted mean of the centers, in particular the center of the first label by (2). Fix these choices edge by edge. The transfer extracts products of analytic arcs from positive density, then applies the ellipse lemma to every product. The proof below uses just (2) and directness.

Assume there is at least one edge. Maximize $`P`$ and choose a maximizer of minimum support. Discard the other labels. Every pair lies in an edge since otherwise the polynomial is affine in the split of their total weight and one endpoint would preserve the maximum. Thus $`U_i\cap U_j=0`$ whenever $`i\ne j`$. Draw an edge with probability $`\prod_{i\in E}t_i/P(t)`$. The first derivatives on the support agree and by homogeneity their common value is $`P(t)`$. Therefore

```math
\Pr(i\in E)=t_i,\qquad 0\lt t_i\le1.
\tag{3}
```

## 3. Five outside labels per dimension

Fix one edge $`E`$ and write $`z_j=c_j-m_E`$ and $`M_j=M_j(m_E)`$ for **all** labels. Put $`V_i=b_i M_i`$ for $`i\in E`$. Number $`E`$ in its order in (2). Put $`R_i=\sum_{k\le i}U_k`$ with $`R_0=0`$. The matrices $`V_i`$ are independent. Indeed in any nontrivial combination the largest index $`i`$ contributes a nonzero multiple of $`D_i`$ on $`R_{i-1}^{\perp}`$ while all earlier terms and $`z_i z_i^T`$ vanish there.

**Lemma 1.** Suppose a subspace of symmetric matrices of dimension $`r+j`$ contains the $`V_i`$. For any other edge $`G`$ at most $`5j`$ labels $`y\in G\setminus E`$ have $`M_y`$ in this subspace. In particular, in the quotient by $`\mathop{\mathrm{span}}\{V_i:i\in E\}`$ the outside vectors are nonzero and for every subspace $`W`$ of the quotient

```math
\sum_{\substack{y\notin E\\ \overline M_y\in W}} t_y\le5\dim W .
\tag{4}
```

The second claim follows by lifting $`W`$ and averaging the first over $`G`$ using (3), also allowing $`G=E`$. Taking $`W=0`$ gives nonvanishing.

### Choosing the additional matrices

Let $`Y`$ be the outside labels counted in the first assertion. Work in the span of the $`V_i`$ and the $`M_y`$ for $`y\in Y`$, of dimension $`r+t`$ with $`t\le j`$. In this section the unindexed $`t`$ denotes this integer. Write $`n_+(Q),n_-(Q)`$ for the positive and negative indices of a symmetric matrix, counted with multiplicity. In the quotient by the $`V_i`$ choose a largest independent set of images of matrices $`Q`$ in our span satisfying

```math
n_+(Q)\le1,\qquad n_-(Q)\le1 .
\tag{5}
```

Write $`l`$ for its size. Complete it to a basis of the quotient with images of $`M_y`$. Denote the $`t`$ representatives by $`Q_a`$. Their ranges span at most $`3t-l`$ dimensions. In any linear combination they can supply at most $`2t-l`$ positive directions in total. Indeed a positive multiple of $`M_y`$ has positive index at most two and a negative multiple at most one. Positive index is subadditive by intersecting subspaces of nonpositivity.

Write

```math
M_y=\sum_{i\in E}C_{iy} V_i+\sum_{a=1}^t B_{ay} Q_a .
\tag{6}
```

Following **Rate**, start with no rows covered. Choose a column of $`C`$ using at least two uncovered rows and cover all rows it uses. Repeat until no such column remains. Denote the successive columns by $`y_h`$ and their sets of newly covered rows by $`S_h`$. Put $`S=\bigcup_h S_h`$ and $`b=|S|`$. Each chosen column vanishes on every later group of rows.

### The index estimate

In $`S_h`$ let $`p_+`$ and $`p_-`$ count the positive and negative entries of the chosen column and put $`c_h=\max(p_+-1,p_-)`$. Thus $`c_h\ge1`$. We claim

```math
\sum_h c_h\le2t-l .
\tag{7}
```

For scalars $`\lambda_y`$ supported on the chosen columns, (2) and (6) give

```math
I=\sum_i(1-(C\lambda)_i)V_i
 +\sum_y\lambda_y M_y-\sum_a(B\lambda)_a Q_a .
```

Start with an allowance of two positive directions for each row. A final row multiplier that is negative loses one from this allowance, a zero loses two, and a positive multiplier loses none. Set the $`\lambda_{y_h}`$ in reverse order, with all unset entries zero. At the current step write $`w_i`$ for the current row multipliers on $`S_h`$. The change to $`w_i-v C_{i y_h}`$ when setting $`\lambda_{y_h}=v`$ is final for these rows.

If any $`w_i`$ on a positive entry is positive, take the maximum of $`w_i/C_{i y_h}`$ on positive entries. Then $`v>0`$ and all these multipliers end nonpositive, at least one zero. The loss is at least $`p_++1`$ at cost at most two for $`vM_{y_h}`$. Otherwise zero suffices for loss $`p_+`$ at no cost. On negative entries, if some $`w_i>0`$ take the minimum ratio over those entries, so $`v\lt0`$. The loss is at least $`p_-+1`$ at cost at most one. Otherwise zero gives loss $`p_-`$ at no cost. Empty classes use zero. Choose the better guarantee, for a net loss at least $`c_h`$. Since $`I`$ has positive index $`2r`$, the additional matrices must cover the loss. This proves (7).

### The dimension estimate

Let $`L`$ start as the span of the ranges of the $`Q_a`$. In the original selection order enlarge $`L`$ at step $`h`$ by all $`U_i`$ and $`\mathbb R z_i`$ for $`i\in S_h`$, together with $`U_{y_h}`$ and $`\mathbb R z_{y_h}`$. We prove that the final dimension $`D`$ satisfies

```math
D\le 5t-l+b .
\tag{8}
```

Just before a step put $`q=|S_h|`$ and $`y=y_h`$. By (6) the matrix

```math
T_h=\sum_{i\in S_h} C_{iy} V_i-M_y=F\Lambda F^T
```

has range in the current $`L`$. Here $`F`$ consists of both shape columns and each nonzero offset column of the $`q+1`$ labels in this display. The diagonal $`\Lambda`$ is invertible with the corresponding signed multipliers. Let $`N`$ be the number of columns, $`f=\mathop{\mathrm{rank}}F`$, and $`P`$ the orthogonal projection off the current $`L`$. Symmetry gives $`F\Lambda F^TP=0`$. The increase $`d_h`$ in dimension is therefore bounded by

```math
d_h=\mathop{\mathrm{rank}}(F^TP)\le N-f\le q+2 .
\tag{9}
```

Indeed the $`q`$ old planes are independent. If their earliest offset is zero then $`N\le 3q+2`$ and $`f\ge2q`$. If nonzero it is independent of these planes by (2), so $`N\le3q+3`$ and $`f\ge2q+1`$. This proves (9).

Usually $`d_h\le q+c_h`$. An exception requires $`c_h=1`$ and $`d_h=q+2`$. We show that **there are at most $`l`$ exceptions**. In each, $`q=2`$ or $`3`$ since $`p_+\le2`$ and $`p_-\le1`$. Equality in (9) forces $`f=2q`$ if the earliest offset vanishes and $`f=2q+1`$ otherwise. Thus all columns of $`F`$ lie in the sum of the old planes and the earliest offset line. In particular they lie in $`R_i`$ for $`i=\max S_h`$.

The range of $`T_h`$ lies in $`L\cap\mathop{\mathrm{im}}F`$ of dimension $`f-d_h\le q-1`$. For $`q=2`$ this proves (5) for $`T_h`$. For $`q=3`$ the rank is at most one unless $`f=7`$ and $`N=12`$. In that case $`p_+=2`$ and $`p_-=1`$. The two positive rows each give two positive and one negative entry in $`\Lambda`$. The negative row and $`-M_y`$ each give one positive and two negative. Thus $`\Lambda`$ has six of each sign. Its restriction to the seven-dimensional image of $`F^T`$ has at least one direction of each sign by intersection with the two coordinate six-spaces. Hence $`T_h`$ has both signs and rank at most two. It again satisfies (5).

For this same largest index $`i`$, the action of $`T_h`$ on $`R_{i-1}^{\perp}`$ is nonzero. Choose $`w`$ there perpendicular to $`z_y`$ with $`D_i w\ne0`$. This is possible because $`A_i^T`$ has rank two there and the extra equation costs at most one. Then

```math
T_h w=C_{iy} b_i D_iw-D_y w\ne0
```

by disjointness of $`U_i`$ and $`U_y`$. The action cannot agree with a nonzero multiple of $`D_i`$ on that space, as such a compression has two eigenvalues of the same strict sign, excluded by (5).

These exceptional $`T_h`$ are independent modulo the $`V_i`$. Their largest indices are distinct. In a dependence compare the highest index occurring on either side, acting on the perpendicular of its predecessor space. All lower terms vanish there. The available actions at that index are a multiple of $`D_i`$ and, if present, the exceptional action just considered, which are independent. This rules out a dependence. By the maximal choice in (5) there are at most $`l`$ exceptions. Now (7) gives

```math
D\le (3t-l)+b+\sum_h c_h+l\le5t-l+b ,
```

as claimed.

### Counting in the two orders

Keep the final $`L`$ fixed. Let $`a`$ be the number of rows outside $`S`$ used somewhere in $`C`$. Each such row $`i`$ is the only one outside $`S`$ in some column $`y`$. Thus $`M_y-C_{iy}V_i`$ has range in $`L`$ and annihilates $`L^\perp`$.

Add the planes on $`E`$ in their order, starting with $`L`$. A covered row adds nothing. Each of the $`a`$ other used rows adds at most one dimension. Otherwise $`A_i^T`$ has rank two on $`(L+R_{i-1})^\perp`$. Take $`w`$ there perpendicular to $`z_y`$ with $`D_i w\ne0`$. As $`w\perp z_i`$, this implies $`D_yw=C_{iy} b_iD_iw\ne0`$, impossible by disjointness. The planes on $`E`$ span $`\mathbb R^{2r}`$, so the total loss from two dimensions per plane equals $`D`$. Hence

```math
2b+a\le D .
\tag{10}
```

Now start with $`L+\mathbb R(m_G-m_E)`$ and add the planes on $`G`$ in their own order. Before adding $`U_y`$, the current space contains $`z_y`$ by (2) on $`G`$. A label $`y\in Y`$ with column supported on $`S`$ adds nothing, since $`M_y`$ has range in $`L`$. If its column uses just one row $`i`$ outside $`S`$, it adds at most one. Indeed if it added two, we could choose $`w`$ perpendicular to the current space and to $`z_i`$ with $`D_y w\ne0`$. This gives the same impossible equality $`D_yw=C_{iy} b_i D_iw`$.

Further, for each such $`i`$ only the first corresponding $`y`$ in the order on $`G`$ can add anything. After that first plane and its offset are present the range of $`V_i`$ lies in the current space by (6). All later columns using the same single uncovered row now have their entire range there, as well as their offsets by the time their planes are added. Thus the total gain from $`Y`$ is at most $`a`$. The loss count in this order gives $`2|Y|-a\le D+1`$. Combining with (10) and (8),

```math
2|Y|\le 2D-2b+1\le10t-2l+1 .
```

Integrality yields $`|Y|\le5t\le5j`$, completing Lemma 1.

## 4. A halfspace probability with dependent vectors

Let a finite list of nonzero real vectors $`v_i`$ carry masses $`u_i\ge0`$. Write $`A=\sum_i u_i`$. Assume that for every linear subspace $`W`$

```math
\sum_{i:v_i\in W}u_i\le C\dim W
\tag{11}
```

for some $`C>0`$. Draw each label independently with probability $`1-e^{-x_i}`$ where $`x_i\ge 2u_i`$ are finite. Call a sample positive if some linear functional is strictly positive on every sampled vector. An empty sample qualifies.

**Lemma 2.** The probability of a positive sample is at least

```math
\exp\left(-\tfrac12\sum_i x_i\right)
(2-e^{-C})^{A/C} .
\tag{12}
```

**The successive spans.** First take a word of $`n`$ independent draws from any common law on the labels, with repetitions allowed. Let $`R`$ be the dimension of their span. We claim

```math
\Pr(\text{positive})\ \ge\ \mathbb E\, 2^{R-n}.
\tag{13}
```

Record the successive distinct spans of the prefixes, $`0=F_0\subset F_1\subset\cdots\subset F_R`$, and record for each position the layer $`F_j\setminus F_{j-1}`$ containing its vector. Given a possible record, its event is exactly that each draw lies in its assigned layer. Indeed the first appearances of the layers are in increasing order and the first vector in each new layer generates the next span together with the preceding one. Thus conditional on the record, the draws are independent with a common conditional law within each layer.

The image of a layer in $`F_j/F_{j-1}`$ lies on a line and avoids zero. The probability all $`m`$ draws in it have the same sign is $`p^m+(1-p)^m\ge 2^{1-m}`$ for some $`p\in[0,1]`$. On agreement in every layer one functional can be chosen positive on all draws. Extend it from $`F_{j-1}`$ to $`F_j`$ by choosing a sufficiently large value of the appropriate sign on the next basis vector, then extend arbitrarily beyond the final span. Multiplying the conditional bounds gives (13).

**Poisson sampling.** Put $`X=\sum_i x_i`$. For $`X=0`$ the claim is immediate. Use a Poisson number of draws of mean $`X`$ and label law $`x_i/X`$. The multiplicities are independent Poisson variables of means $`x_i`$, so the set of present labels has the required law. Half the Poisson intensity in (13) gives

```math
\Pr(\text{positive})\ge e^{-X/2}\mathbb E\,2^{R'},
```

where $`R'`$ is the rank at independent Poisson means $`x_i/2`$. This follows term by term from $`2^{-n} e^{-X}X^n/n!=e^{-X/2} e^{-X/2}(X/2)^n/n!`$. By adding independent Poisson counts, $`R'`$ dominates the rank at means $`u_i`$.

Run the latter counts up to time $`s`$ at rates $`u_i`$, write $`R_s`$ for their rank and $`\Phi(s,z)=\mathbb E z^{R_s}`$. Given the current span, the rate of increasing rank by one is the mass outside it, at least $`A-C R_s`$ by (11). The finite state space of spans gives for $`z\ge1`$

```math
\partial_s\Phi\ge(z-1)\big(A\Phi-Cz\,\partial_z\Phi\big).
```

Take $`z(s)=1/(1-e^{C(s-1)}/2)`$ for $`0\le s\le1`$. Then $`z'=Cz(z-1)`$, $`z(1)=2`$, and

```math
\frac{d}{ds}\log\Phi(s,z(s))
 \ge A(z(s)-1)=\frac{A}{C}\frac{d}{ds}\log z(s).
```

As $`\Phi(0,z)=1`$ and $`2/z(0)=2-e^{-C}`$, integration proves (12).

## 5. Counting a uniquely represented target

Use the maximizing weights from (3). Select labels independently with probabilities

```math
p_i=\frac{2t_i}{1+t_i}.
```

For a fixed edge $`E`$ call it successful if all its labels are selected and the projected vectors $`\overline M_y`$ of all selected outsiders lie in a common open halfspace through zero in the quotient of Lemma 1. Equivalently a functional is strictly positive on those vectors.

In the pinned problem there can be at most one successful edge. Indeed if another edge $`G`$ is selected, both represent $`I`$ positively with the same center. Projecting the representation on $`G`$ modulo the span for $`E`$ gives a positive combination of its outside vectors equal to zero, impossible. For free edges this argument applies within each class with the same first label, since that label fixes the mean. Distinct successes therefore have distinct selected first labels. The expected number of successes is at most one for the pin and at most $`\sum_i p_i\le2r`$ for free edges.

Apply Lemma 2 on the outside of $`E`$ with $`u_i=t_i`$ and $`C=5`$ by (4). For $`t_i\lt1`$ use

```math
x_i=\log\frac{1+t_i}{1-t_i}=2\mathop{\mathrm{arctanh}} t_i\ge2t_i.
```

No outside label has $`t_i=1`$ since every edge has strictly positive probability in (3). Hence the success probability of $`E`$ is at least

```math
\left(\prod_{i\in E}p_i\right)
\exp\left(\sum_{i\notin E}\left(h t_i-\mathop{\mathrm{arctanh}}t_i\right)\right).
```

Sum over edges and divide by $`P(t)`$. This expresses the lower bound divided by $`P(t)`$ as the expectation under (3) of the displayed expression divided by $`\prod_{i\in E}t_i`$. Jensen's inequality for the logarithm and (3) now give

```math
\log\frac{P(t)}{c_r}
\le\sum_i t_i\left(
\log\frac{1+t_i}{2}
+\frac{1-t_i}{t_i}\mathop{\mathrm{arctanh}}t_i
-h(1-t_i)\right).
\tag{14}
```

At $`t_i=1`$ take the continuous value zero in parentheses. For $`0\lt u\lt1`$ the log series yields

```math
\log\frac{1+u}{2}+\frac{1-u}{u}\mathop{\mathrm{arctanh}}u
=\frac{\mathop{\mathrm{arctanh}}u}{u}+\frac12\log(1-u^2)-\log 2
=1-\log 2-\sum_{k\ge1}\frac{u^{2k}}{2k(2k+1)} .
```

Keeping the first subtracted term and using $`hu-u^2/6\le 3h^2/2`$ bounds the parentheses in (14) by $`1-\gamma`$. The weights sum to $`r`$, proving (1). Stirling's formula gives the rate.

For the numerical comparison, $`\log 2>2(1/3+1/81+1/1215)>693/1000`$ by the series at $`1/3`$. Also $`e^5>100`$ by its series through degree six. Thus

```math
\log(2-e^{-5})>\log2+\log(1-1/200)
>\frac{693}{1000}-\frac1{199}>\frac{685}{1000}.
```

So $`137/1000\lt h\lt1/5`$. The function $`h-3h^2/2`$ increases there and exceeds $`27/250`$ at the lower bound. It follows that $`\gamma>4/5`$ and $`\gamma>\log 2+1/10`$.

## Scope

This is a written partial result for [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373). It bounds the limiting fraction as the order grows. This estimate alone leaves the sharp coefficient open. The companion [deletion](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/WEIGHTS.md) and [entropy](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/ELEVEN.md) arguments now give that coefficient without a prescribed vertex through $`r=12`$. The planar area problem at <https://www.erdosproblems.com/1086> has different quantifiers and ambient dimension.
