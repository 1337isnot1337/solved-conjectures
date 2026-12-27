# A variance bound on changing ellipse coefficients

OpenAI Codex and Cinna Davis, 27 December 2026

For [the Erdős–Purdy equal-volume question](https://github.com/1337isnot1337/solved-conjectures/issues/1373), consider the [finite systems in §2 of the halfspace estimate](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/erdos-purdy-simplex-volumes/SHARP.md#2-the-finite-problem), cited below as **Halfspace**. An edge $`E`$ consists of $`r`$ labels with rank-two shape matrices $`A_i`$ and centers $`c_i`$. The spaces $`U_i=\mathop{\mathrm{im}} A_i`$ on the edge sum directly to $`\mathbb R^{2r}`$. With $`D_i=A_iA_i^T`$ and $`M_i(m)=D_i-(c_i-m)(c_i-m)^T`$, there are positive coefficients $`b_i(E)`$, a mean $`m_E`$ and an ordering of each edge with

```math
\sum_{i\in E} b_i(E)M_i(m_E)=I,\qquad
c_j-m_E\in\sum_{i\prec_E j}U_i .
\tag{1}
```

In the free problem $`m_E`$ is the weighted mean for $`b_i(E)`$. In the prescribed-origin problem $`m_E=0`$.

Choose a minimum-support maximizer of $`P(t)=\sum_E\prod_{i\in E} t_i`$ with $`t\ge0`$ and $`\sum_i t_i=r`$, assuming there is an edge. Discard zero-weight labels and their edges. As in **Halfspace**, any pair occurs on an edge, the planes at distinct labels have zero intersection and under the edge law $`\pi_E=\prod_{i\in E}t_i/P(t)`$ the probability of seeing $`i`$ is $`t_i`$. All quantities below use this reduced system. Write

```math
d=\dim\mathop{\mathrm{aff}}\{m_E\},\qquad
\epsilon=\sum_i\frac{\mathop{\mathrm{Var}}(b_i(E)\mid i\in E)}
                          {\mathbb E(b_i(E)^2\mid i\in E)} .
```

**Proposition.** For any two edges $`E,F`$, the number $`q=|F\setminus E|`$ satisfies

```math
q\le 5\lfloor\epsilon\rfloor+3d .
\tag{2}
```

When all means agree, $`\epsilon\ge q/5`$. The dimension in (2) is that of the *means*. No bound on the dimension of the span of all centers is assumed. If in addition $`\epsilon\lt1`$, then the support is one edge and $`P(t)=1`$.

## 1. A rank estimate from the second variation

Suppose $`N`$ labels occur. Let $`a_i(E)>0`$ for $`i\in E`$ and $`a_i(E)=0`$ otherwise. Suppose some fixed vectors $`x_i`$ satisfy $`\sum_i a_i(E)x_i=u`$ on all the edges, with $`u`$ fixed. Then

```math
\dim\mathop{\mathrm{span}}\{x_i\}
\le r+\sum_i\frac{\mathop{\mathrm{Var}}(a_i\mid i\in E)}
                         {\mathbb E(a_i^2\mid i\in E)} .
\tag{3}
```

Indeed let $`Z_i`$ indicate membership and put $`Y_i=Z_i/\sqrt{t_i}`$. Then $`\mathop{\mathrm{Cov}}Y\preceq I`$. To see this, for $`\sum_i t_i v_i=0`$ vary the weights to $`t_i(1+sv_i)`$. The second derivative of $`P/P(t)`$ at zero is

```math
\mathbb E\left(\sum_i Z_i v_i\right)^2-\sum_i t_i v_i^2\le0.
```

This gives the inequality on the orthogonal complement of $`(\sqrt{t_i})`$. The covariance kills that vector by constant edge size. Its trace is $`\sum_i(1-t_i)=N-r`$.

Write $`\alpha_i=\mathbb E(a_i\mid i\in E)/\mathbb E(a_i^2\mid i\in E)`$ and $`B_i=\alpha_i a_i/\sqrt{t_i}`$. The random vector $`B`$ satisfies a fixed affine system of rank $`p=\dim\mathop{\mathrm{span}}\{x_i\}`$, by rescaling each column by $`\sqrt{t_i}/\alpha_i`$. Let $`\Pi`$ be the orthogonal projection onto the row space of that system, so $`\Pi B`$ is constant. The energy in the other $`N-p`$ dimensions is at most $`N-p`$. Hence

```math
\begin{aligned}
p-r&\le \mathbb E\|\Pi(Y-\mathbb E Y)\|^2
\\ &=\mathbb E\|\Pi(Y-B-\mathbb E(Y-B))\|^2
\\ &\le\mathbb E\|Y-B\|^2
=\sum_i\left(1-\frac{\mathbb E(a_i\mid i\in E)^2}{\mathbb E(a_i^2\mid i\in E)}\right).
\end{aligned}
```

This proves (3).

Fix $`E`$ and put $`L_0=\mathop{\mathrm{span}}\{m_G-m_E:G\text{ an edge}\}`$. Let $`\mathcal L`$ be the symmetric matrices with range in $`L_0`$. Put $`M_i=M_i(m_E)`$ and $`z_i=c_i-m_E`$ for all labels. For any edge $`G`$ equation (1) gives

```math
\sum_{i\in G} b_i(G) M_i
=I-\left(\sum_{i\in G} b_i(G)\right)(m_G-m_E)(m_G-m_E)^T
\quad\text{in the free case}.
```

At a fixed origin the sum is the identity. Thus (3) for the images of the $`M_i`$ modulo $`\mathcal L`$ gives

```math
p=\dim\mathop{\mathrm{span}}\{M_i+\mathcal L\}\le r+\epsilon .
\tag{4}
```

## 2. The dimension cost of different means

Continue with $`E`$ fixed. Write $`V_i=b_i(E)M_i`$ for its labels in their order and $`R_i=U_1+\cdots+U_i`$, with $`R_0=0`$. Each $`V_i`$ has range in $`R_i`$ and its compression to $`R_{i-1}^\perp`$ has rank two and is positive semidefinite. Thus these matrices are independent. Define

```math
z=\dim\left(\mathcal L\cap\mathop{\mathrm{span}}\{V_i\}\right),\qquad
t=p-r+z .
```

Here $`t`$ is a dimension, independent of the vertex weights previously denoted by $`t_i`$. We work modulo $`\mathcal L+\mathop{\mathrm{span}}\{V_i\}`$. In this quotient the span of all the $`M_j`$ has dimension $`t`$. We show

```math
2z\le d,\qquad q\le5t+3d-5z .
\tag{5}
```

Since $`t-z=p-r`$ is an integer, these and (4) give (2).

Retain a basis of the $`V_i`$ modulo $`\mathcal L`$ greedily in increasing order. Call the $`z`$ discarded indices $`J`$. At each $`i\in J`$, a combination of $`V_i`$ and earlier matrices, with coefficient one at $`i`$, has range in $`L_0`$. Its action on $`R_{i-1}^\perp`$ has image $`U_i`$, so $`U_i\subseteq L_0`$. The planes sum directly, giving $`2z\le d`$.

We also need a bound when some indices have a second matrix. At some of the indices $`i\notin J`$ suppose there is one more symmetric matrix $`T_i`$ of range in $`R_i`$, with nonzero action on $`R_{i-1}^\perp`$ but at most one eigenvalue of either strict sign in its compression there. If $`\mathcal V`$ is the span of all $`V_i`$ and these extra matrices, then

```math
\dim(\mathcal V\cap\mathcal L)\le d-z .
\tag{6}
```

The two actions at an index are independent by the rank-two definite sign of the nonzero part of the first compression. Thus the listed matrices are independent by comparing the last index in any relation. Filter $`\mathcal V`$ by indices at most $`i`$, and let $`e_i`$ be the dimension gained by its intersection with $`\mathcal L`$ at this step. An increase by one forces at least one new dimension in $`L_0\cap R_i`$ since the last action is nonzero and the matrix is symmetric. An increase by two means that both final coefficients can be prescribed, so choosing the $`V_i`$ term alone at that index gives two new dimensions. At an index in $`J`$ the increase $`e_i`$ is one but $`U_i\subseteq L_0`$ gives two new dimensions. Summing gives $`d\ge\sum_i e_i+z`$, proving (6).

## 3. Counting outside planes

We give the changes to [**Halfspace**, §3](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/erdos-purdy-simplex-volumes/SHARP.md#3-five-outside-labels-per-dimension) in detail. For a symmetric matrix $`Q`$ let $`n_+(Q),n_-(Q)`$ count its strictly positive and strictly negative eigenvalues. In the space spanned by all $`M_i`$ and $`\mathcal L`$ choose a largest family with

```math
n_+(Q)\le1,\qquad n_-(Q)\le1
```

whose images modulo $`\mathcal L+\mathop{\mathrm{span}}\{V_i\}`$ are independent. Denote its size by $`l`$. Complete to a basis of that quotient within the specified space using some $`M_i`$. The $`t`$ representatives $`Q_a`$ have combined range of dimension at most $`3t-l`$. Any linear combination has positive index at most $`2t-l`$ by subadditivity. For each $`y\in F\setminus E`$ write

```math
M_y=\sum_{i\notin J} C_{iy}V_i+\sum_a B_{ay} Q_a+L_y,\qquad L_y\in\mathcal L,
\tag{7}
```

where the first sum is over retained indices of $`E`$. Successively choose a column using at least two previously uncovered rows, covering all rows it uses, until only columns with at most one uncovered row remain. Write $`y_h`$ for the chosen columns, $`S_h`$ for the newly covered rows at each step, $`b=\sum_h |S_h|`$. In $`S_h`$ count positive and negative entries of the chosen column by $`p_+,p_-`$ and set $`c_h=\max(p_+-1,p_-)`$.

### Index loss

We have

```math
\sum_h c_h\le 2t-l+d-2z .
\tag{8}
```

Indeed compress the identity $`I=\sum_{i\in E} V_i`$ to $`L_0^\perp`$, where the $`J`$ terms vanish because the discarded planes lie in $`L_0`$, except possibly for their negative offset terms. These have positive index zero and their coefficients stay one. Every $`L_y`$ term vanishes. In the identity, use (7) with multipliers $`\lambda_y`$ on the chosen columns so the original row multipliers become $`1-(C\lambda)_i`$. Initially the allowance for positive index on retained rows is $`2(r-z)`$. It must furnish $`2r-d`$ dimensions after the changes, with help from the $`\lambda_y M_y`$ and the combination of the $`Q_a`$.

As in **Halfspace**, set the multipliers in reverse order. On $`S_h`$, write $`w_i`$ for the current row multipliers. Earlier choices in the original order have zero entries on these rows. Taking the largest positive ratio $`w_i/C_{iy_h}`$ among positive entries, if there is one, makes all those multipliers nonpositive with at least one zero. The positive index allowance drops by at least $`p_++1`$ at cost at most two for the new column. With no positive ratio on those entries, zero gives a drop of at least $`p_+`$ at no cost. On negative entries the smallest negative ratio, if available, gives a drop of at least $`p_-+1`$ at cost at most one. Otherwise zero gives a drop of at least $`p_-`$. Taking the larger guarantee saves $`c_h`$ net. The $`Q_a`$ can supply at most $`2t-l`$. This proves (8).

### Range loss

Start a space $`L`$ with $`L_0`$ and the ranges of the $`Q_a`$. In the original selection order add the planes and offset lines at the labels in $`S_h`$ and at $`y_h`$. Just before this addition the matrix

```math
T_h=\sum_{i\in S_h} C_{iy_h} V_i-M_{y_h}
```

has range in the current $`L`$, by (7). The argument of **Halfspace**, (9) and the ensuing exceptional case, applies verbatim. It uses only this range inclusion, independence of the old planes, the ordering of their offsets and disjointness of the old and new planes. In particular the dimension increase is at most $`|S_h|+c_h`$ except for a possible extra one. On an exceptional step $`T_h`$ has at most one eigenvalue of each strict sign. It has range in $`R_i`$ with nonzero action on $`R_{i-1}^\perp`$ at $`i=\max S_h`$. All such indices are different and avoid $`J`$.

Thus, if there are $`e`$ exceptions, their matrices together with the old rows span dimension $`r+e`$. By (6), their span modulo $`\mathcal L`$ has dimension at least $`r+e-d+z`$. The old rows there have dimension $`r-z`$. Since the exceptional matrices are eligible for the family defining $`l`$, we obtain $`e\le l+d-2z`$. The final dimension $`D`$ of $`L`$ therefore satisfies

```math
D\le d+3t-l+b+\sum_h c_h+e
\le 5t-l+b+3d-4z .
\tag{9}
```

### The two orderings

Let $`a`$ count the distinct uncovered retained rows used in (7). Add the planes of $`E`$ in order starting from the final $`L`$. The $`b`$ covered and $`z`$ discarded planes add nothing. Each of the $`a`$ others adds at most one dimension. In fact for an uncovered row $`i`$, choose $`y`$ whose column uses it. The matrix $`M_y-C_{iy}V_i`$ has range in $`L`$. If $`U_i`$ added two dimensions, choose $`w`$ perpendicular to $`L+R_{i-1}`$ and to $`z_y`$ with $`D_iw\ne0`$. This gives $`D_yw=C_{iy} b_i(E)D_iw\ne0`$ in the intersection of two disjoint planes. Hence $`2b+2z+a\le D`$ by counting the loss from two dimensions per plane.

Start again from $`L`$ and add the planes of $`F`$ in order. At the turn of $`y\in F\setminus E`$ its offset $`z_y`$ is already present since $`m_F-m_E\in L_0`$. Thus $`U_y`$ adds nothing if its column has no uncovered row. If it uses row $`i`$, it adds at most one dimension by the same perpendicular-vector argument now imposing the extra equation of orthogonality to $`z_i`$. After this first appearance, (7) places the whole range of $`V_i`$ in the current space. Later labels using that row add nothing. Hence $`2q-a\le D`$. The two counts and (9) give $`q\le D-b-z\le5t+3d-5z`$, as desired.

## 4. Consequences

If the reduced support has one edge, all its marginals are one, giving $`P(t)=1`$. This proves the stated one-edge criterion. For a version independent of the law, suppose that the means agree on all edges and that for each label $`i`$ its positive coefficients are confined to $`[\ell_i,u_i]`$, with $`0\lt\ell_i\le u_i`$. If

```math
\sum_i\left(\frac{u_i-\ell_i}{u_i+\ell_i}\right)^2\lt1,
```

then $`P(t)\le1`$ for *every* nonnegative weight vector of total $`r`$. Indeed, each summand in $`\epsilon`$ is the minimum over real $`a`$ of $`\mathbb E[(1-a b_i(E))^2\mid i\in E]`$. Taking $`a=2/(\ell_i+u_i)`$ proves the criterion on every reduced support. This includes systems with arbitrary orders and with many small coefficient changes.

Also, averaging (2) for two independent edges shows

```math
r-\sum_i t_i^2\le 5\lfloor\epsilon\rfloor+3d.
```

Thus either motion of the means or dispersion of the coefficients is necessary for the marginal weights to be spread out. The argument supplies no uniform bound on either quantity. The unrestricted leading coefficient at larger orders remains open.
