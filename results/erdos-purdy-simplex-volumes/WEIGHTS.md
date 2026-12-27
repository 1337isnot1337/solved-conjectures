# Repeated deletion for equal-volume simplices

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** Let $`k=9`$ or $`k=10`$ and let $`V>0`$. Among sets of $`n`$ distinct points in $`\mathbb R^{2k+2}`$ the maximum number of unordered $`k`$-simplices of Euclidean $`k`$-volume $`V`$ is

```math
g_{2k+2}^{(k)}(n)=(1+o(1))\left(\frac n{k+1}\right)^{k+1}
\qquad(n\to\infty).
```

Dilation by $`(V'/V)^{1/k}`$ identifies the counts at any two positive volumes, even if the prescribed volume varies with $`n`$. These are the next two cases of the first conjectural display of P. Erdős and G. Purdy, [*Some extremal problems in geometry*, p. 248](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3), J. Combinatorial Theory A **10** (1971), 246–252, <https://doi.org/10.1016/0097-3165(71)90028-8>. The [preceding page](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=2) defines the lowercase function without a prescribed vertex. The general conjecture remains open in this work.

For the lower bound put $`r=k+1`$. As in Oppenheim's use of the Lenz construction, distribute the points as evenly as possible on $`r`$ unit circles centered at zero in mutually orthogonal two-planes. Taking one point from each gives a simplex. The Gram matrix of the differences from its last point is $`I_k+\mathbf 1\mathbf 1^T`$, of determinant $`r`$. All these simplices have volume $`\sqrt r/k!`$. The product of the part sizes is asymptotic to $`(n/r)^r`$.

For the upper bound we prove an entropy inequality in a problem with a positive common height. Its penalty for spreading the marginal weights lets us pass beyond the earlier [order-eight bound at positive height](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#6-closing-the-induction). We need to remove several ellipses in succession. One linear map lifts each protected direction back to its initial plane, so we can still separate the directions after the projections. Section 6 gives a finite rational verification of the scalar inequalities. Section 7 passes to the unpinned problem, where the last three positions in a suitable order all give protected directions.

## 1. Ellipse systems

We use the [finite reduction and ellipse theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#1-two-weighted-problems) for the higher-dimensional [Erdős–Purdy problem](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3). Here is the matrix notation for the positive-height case, including the extra height coordinate. On a real Euclidean space $`V`$ of dimension $`2r+1`$ take a unit vector $`n`$. Each label has a center column $`C_i`$ with $`n^T C_i=h>0`$ and a rank-two matrix $`A_i`$ with columns in $`n^\perp`$. Write $`U_i=\mathop{\mathrm{im}} A_i`$ and $`D_i=A_iA_i^T`$. The labels form the vertex set of a finite simple $`r`$-uniform hypergraph. On every edge $`E`$, the $`U_i`$ sum directly to $`n^\perp`$, and there are positive numbers $`b_i`$ and an order $`\prec`$, allowed to depend on the edge, with the following properties. Set

```math
G=I+\sum_{i\in E}b_i C_i C_i^T,\qquad
\mu=\frac{hGn}{n^TGn}.
```

We require

```math
\sum_{i\in E} b_i D_i=G-\frac{Gn n^T G}{n^TGn},
\qquad
C_j-\mu\in\sum_{i\prec j}U_i.
\tag{1}
```

Indeed on writing $`C_i=(c_i,h)`$ in horizontal and normal coordinates, the horizontal part of $`\mu`$ is the mean $`m`$ of the $`c_i`$ including an extra origin of weight $`h^{-2}`$. The horizontal block of the right hand side of (1) is

```math
T=I+\sum_{i\in E}b_i(c_i-m)(c_i-m)^T+h^{-2}mm^T.
```

The other blocks vanish. Thus (1) is exactly the identity from the ellipse theorem with the auxiliary circle. We use these matrix conditions throughout.

On an edge call a nonzero vector $`v\in U_i`$ protected at $`i`$ if it is orthogonal to all other planes of that edge and to every center column there. A sink has its entire plane protected. Count an incidence if it has at least one protected vector.

Recall the eigenvalue argument. Since the blocks $`\sqrt{b_i}A_i`$ form a square basis in horizontal coordinates,

```math
A_i^TT^{-1}A_j=\delta_{ij}b_i^{-1}I_2.
```

Here and below horizontal block expressions use the horizontal coordinates of $`A_i`$. The kernel of $`T-I`$ is the common perpendicular of the centers. The matrices $`I-T^{-1}`$ and $`T^{-1}(T-I)T^{-1}`$ are positive semidefinite and have that same kernel. Thus $`A_i^T A_i-b_i^{-1}I_2`$ is positive semidefinite and its kernel maps under $`A_i`$ exactly to the protected space, using the displayed duality to infer orthogonality to the other planes. In particular every counted incidence has

```math
b_i=\frac1{\lambda_{\min}(A_i^T A_i)}.
\tag{2}
```

If the two eigenvalues agree, the label is a circle and any counted incidence is a sink. Otherwise its only possible protected direction is the shorter axis.

The rank of the two-by-two difference above is the dimension of the span of the $`A_i^TT^{-1}(c_j-m)`$, since the extra offset $`-m`$ is a linear combination of the listed offsets. Only strict successors $`j`$ can contribute, by the order in (1). Thus in order $`r\ge2`$ there is a sink and there are at least two counted incidences. This uses the same argument as [§2 of the order-eight proof](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#2-incidences-with-a-perpendicular-axis).

## 2. Keeping track of protected directions under deletion

Initially assume the direction planes of any two labels meet only at zero. This holds on a minimum support maximizing the original homogeneous polynomial, by merging an uncovered pair. In subsequent systems we will need only that protected directions at distinct labels are distinct, even when their witnessing edges differ.

One can pass to any subfamily of the edges. To delete a label $`i`$ restrict to any nonempty family containing it on which $`b_i`$ has a fixed value $`d`$. In particular all its counted incidences work together by (2). Let $`P`$ project orthogonally onto $`W=U_i^\perp`$ in the full space, and put

```math
B=I_W+d(PC_i)(PC_i)^T,\qquad L=B^{-1/2}P .
```

Use $`C'_j=LC_j`$ and $`A'_j=LA_j`$ for labels on the retained edges other than $`i`$. The new height normal before normalization is $`n_0=B^{1/2}n`$ since $`n\in W`$. Then $`L^T n_0=n`$, so unit normalization gives $`n'=n_0/\|n_0\|`$ and $`h'=h/\|n_0\|>0`$. The kernel of $`L`$ is $`U_i`$, and hence all remaining planes on each edge still sum directly to the new horizontal space. We have

```math
G'=L G L^T=I_W+\sum_{j\ne i} b_j C'_j(C'_j)^T
```

on this edge. Consequently $`\mu'=L\mu`$ and (1) holds in the inherited order with **the same remaining coefficients**, by applying $`L`$ and $`L^T`$ to that identity.

For a sequence of such operations let $`S`$ be the deleted set, $`d_i`$ its fixed coefficients and $`K`$ the composition of the maps from the initial coordinates to the current ones. All are common to the surviving family. By iteration,

```math
K\left(I+\sum_{i\in S}d_i C_i C_i^T\right)K^T=I,\qquad
K A_i=0\quad(i\in S),
\tag{3}
```

where unprimed data now refer to the initial system. Also $`K^T n'`$ is a positive multiple of the initial normal $`n`$.

**Lifting lemma.** The fixed injective map

```math
v\longmapsto \left(I+\sum_{i\in S}d_i C_i C_i^T\right) K^T v
\tag{4}
```

sends every protected vector at a remaining label $`j`$ into its initial $`U_j`$.

Indeed, let $`v`$ be protected on a surviving edge. For the corresponding initial edge, $`G K^T v`$ is exactly (4), since all surviving centers are perpendicular to $`v`$ in the current coordinates. Also $`n^T G K^T v=0`$, because it is proportional to $`(n')^T K G K^T v=(n')^T v=0`$ by (3). Thus the right hand side of (1) applied to $`K^T v`$ equals (4). On the left, the deleted planes are killed by $`K`$ and all other surviving planes except $`j`$ are perpendicular to $`v`$ in current coordinates. Therefore (4) lies in $`U_j`$. By (3) it maps back to $`v`$ under $`K`$. This proves the lemma.

It follows that a nonzero vector cannot be protected at different labels, even across edges of any current system. This argument does not require the projected planes at unrelated labels to stay disjoint.

## 3. Blockers

Work in any of the systems of §2. Fix a label $`i`$ having a counted incidence. In the circular case test orthogonal projection onto $`U_i`$. In the noncircular case test projection onto its shorter axis. Call a different label a blocker if its plane or its center has nonzero projection. The center of $`i`$ has zero projection. On an edge let $`N`$ be the number of blockers and $`Z_i`$ the indicator that $`i`$ is present. For a circle let $`\mathcal K`$ be the blockers with perpendicular plane, and put $`K_0=|E\cap\mathcal K|`$.

A counted incidence is exactly $`Z_i=1,N=0`$. The bounds from [§4 of the order-eight proof](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#4-a-maximizing-support-and-its-blockers) persist here with the lifting lemma.

* On every other edge $`N\ge2`$.
* For a circle present without a counted incidence, $`N\ge3`$ and $`K_0\ge1`$.
* For an absent circle, $`N\ge2+K_0/2`$.

Here are details of the geometric argument. In any projection the first plane with nonzero projection has center projecting to the projection of the mean $`m`$ by (1). If exactly one center projects nontrivially, the positive weight of the extra origin puts the projected mean strictly between zero and that projection. This is impossible.

In the noncircular case let $`e`$ be a unit vector of the tested line. An edge omitting $`i`$ has a blocker by spanning. If there is just one blocker $`j`$, all centers project to zero as just shown, so $`Te=e`$. If $`i`$ is absent then $`e=b_j D_j e`$, and $`e`$ is protected at $`j`$, contrary to the lifting lemma. If $`i`$ is present, $`D_i e`$ is a multiple of $`e`$, so $`b_jD_j e=e-b_iD_i e`$ belongs to both planes on that same edge. Their intersection is zero. Therefore $`A_j^T e=0`$, contradicting the blocker condition.

At a present nonsink circle, the two-by-two difference in §1 has rank two. The compression of $`T-I`$ has the same rank, so the projected centers span two dimensions. If just two projected nontrivially they would be independent, with the projected mean strictly inside their triangle with zero. The first projecting plane again gives a contradiction. This proves $`N\ge3`$.

Choose the last label $`j`$ with nonzero projected center, and let $`B_j`$ be its block row in the inverse of the horizontal basis matrix formed from the $`A_k`$ on the edge. Then $`j\ne i`$. For $`v\in U_i`$ we have $`B_j v=0`$. Write $`z_k=c_k-m`$, using $`c_0=0,b_0=h^{-2}`$ for the extra origin. Then

```math
b_j A_j^T v=B_j T v
 =\sum_{k\in E\cup\{0\}} b_k B_j z_k\, z_k^T v
 =-m^T v\sum_{k\in E\cup\{0\}} b_k B_j z_k=0 .
\tag{5}
```

The penultimate equality uses $`B_j z_k=0`$ through position $`j`$ and the zero projection of all later centers and the origin. Thus $`j\in\mathcal K`$.

Finally suppose the circle is absent. At least one plane projects by spanning. Two or more projecting planes give $`N\ge2+K_0`$. If only $`U_j`$ projects, its center projects to the projected mean. Should $`K_0\le1`$, there is at most one nonzero center projection apart from this mean. The mean equation, with the positive weight of zero, makes all projected centers collinear with zero. Some nonzero $`e\in U_i`$ is perpendicular to every center. Then $`Te=e=b_jD_j e`$. The vector is protected at $`j`$ and was protected at $`i`$ on its counted incidence, contrary to §2. Thus $`K_0\ge2`$, which gives $`N=1+K_0\ge 2+K_0/2`$.

## 4. A penalty for dispersed weights

For any probability law $`\pi`$ on the edges write $`Z_j`$ for the incidence indicators, $`t_j=\mathbb E Z_j`$, $`Q=\sum_j t_j^2`$ and

```math
\mathcal F_a(\pi)=H(\pi)+\sum_j t_j\log t_j+a(r-Q),
\qquad H(\pi)=-\sum_E\pi_E\log\pi_E ,
\tag{6}
```

with zero contributions at zero. We will prove $`\mathcal F_a\le0`$ for specified nonnegative parameters $`a`$ depending on the order. An upper bound with a positive parameter gives a strict loss when the edge law gives positive probability to distinct edges.

For the induction fix a system of order $`r\ge2`$ as in §2. Suppose $`\mathcal F_a`$ has positive maximum and choose a maximizing law. Restrict the family to its support and omit unused labels. Subfamilies are allowed in §2. Use $`0\le a\le 1/10`$ and $`a(r+2)\le1`$. The derivatives of (6) on the edge simplex give

```math
\pi_E=Z^{-1}\prod_{j\in E}t_j e^{-2at_j},
\qquad \log Z=\mathcal F_a(\pi)-a(r+Q)>-a(r+Q).
\tag{7}
```

Indeed $`\log\pi_E-\sum_{j\in E}(\log t_j-2at_j)`$ is constant, and taking its expectation identifies the normalizing constant.

For a label $`i`$ put $`t=t_i`$ and let $`x`$ be the conditional probability of a counted incidence given its membership. Work with $`x>0`$. In this section write $`m=\mathbb E N`$ for the total blocker weight. Given a counted incidence, delete $`i`$ and let $`\lambda_j`$ be the remaining marginals. Their sum is $`s=r-1`$. Only the labels in the set $`J`$ outside $`i`$ and its blockers can occur. Write $`U=t+m`$, so $`\sum_{j\in J}t_j=r-U`$.

Assume $`\mathcal F_b\le0`$ in the reduced system for some $`b\ge a`$. By (7) the law on the reduced edges is proportional to the product of the remaining factors in (7), with normalization $`Z x e^{2at}`$. Taking log expectations in this law gives

```math
\log x\lt a(r+Q-2t)-bs+
 \sum_{j\in J}\left(
 \lambda_j\log\frac{t_j}{\lambda_j}-2at_j\lambda_j+b\lambda_j^2
 \right).
\tag{8}
```

The inequality also holds with $`b`$ replaced by $`a`$ since $`\sum\lambda_j^2\le s`$.

For $`0\lt u\le1`$ and $`0\le v\le1`$ we have $`v\log(u/v)\le u-v-(v-u)^2/2`$ by concavity with second derivative $`-1/v`$ and continuity. Use this in (8) with $`b`$ replaced by $`a`$. Completing the square and discarding a nonpositive sum gives

```math
\log x\lt1-t-m+a\left((1-t)^2+\sum_{j\text{ blocker}} t_j^2\right)
\le 1-t+a(1-t)^2-(1-a)m.
\tag{9}
```

Section 3 gives $`m\ge2(1-tx)`$. If $`1/2\le x\le1`$ the last upper bound is at most

```math
-(1-3a)(1-t)-2(1-a)t(1-x)\le\log x .
```

For the latter inequality, $`1-3a\ge7/10>\log2`$ and $`2(1-a)\ge9/5>2\log 2`$. Use the chord of the logarithm between one half and one. Hence every label satisfies $`x\lt1/2`$. This closes the induction in orders two through four, since the expected count $`\sum_i t_i x_i`$ is then strictly below two.

### A second moment for a circle

The Hessian of (6) gives a version of the blocker estimate that includes the penalty. Put

```math
d_j=\frac{1}{1-2at_j},\quad
w_j=t_jd_j,\quad W=\sum_j w_j,\qquad
D=\mathop{\mathrm{diag}}(w_j),\quad \Sigma=\mathop{\mathrm{Cov}}(Z_j).
```

For any real vector $`v`$, multiply the edge probabilities by $`1+\epsilon\sum_jv_j(Z_j-t_j)`$. This preserves the total mass and is allowed for small $`\epsilon`$ of either sign. The derivative of the marginal vector is $`\Sigma v`$. The nonpositive second derivative says $`\Sigma D^{-1}\Sigma\preceq\Sigma`$. Thus $`D^{-1/2}\Sigma D^{-1/2}`$ has spectrum in $`[0,1]`$ and kills $`D^{1/2}\mathbf1`$, giving

```math
\Sigma\preceq D-\frac{ww^T}{W}.
\tag{10}
```

The slack in (10) is a Gram matrix of vectors $`v_j`$. Set

```math
H_0=1+2a-\frac{1-2a}{r},\qquad p=\frac1{2H_0}.
```

Since $`W\le r/(1-2a)`$, we have $`aW\le1`$. For $`d\ge1`$ this gives $`1+2ad-d^2/W\le H_0`$ by monotonicity. In particular $`\|v_j\|^2=(1+2ad_j-d_j^2/W)t_j^2\le H_0 t_j^2`$.

For a circle with $`x>0`$ write $`k=\mathbb E K_0`$, $`u=\mathbb E[K_0\mid Z_i=1]`$ and $`v_{\mathcal K}=\sum_{j\in\mathcal K}v_j`$. We have $`u\ge1-x>0`$, hence $`k>0`$. With $`d=\sum_{j\in\mathcal K}w_j/k\ge1`$ the same Gram identity yields

```math
\begin{aligned}
u&=k(1-d_i d/W)-v_i^Tv_{\mathcal K}/t
 \le H_0 k+\sqrt{H_0}\|v_{\mathcal K}\|,
\\ \mathbb E[K_0(K_0-1)]
 &=k^2-\frac{k^2d^2}W+\sum_{j\in\mathcal K}2a t_j^2d_j
       -\|v_{\mathcal K}\|^2
\\ &\le H_0 k^2-\|v_{\mathcal K}\|^2,
\end{aligned}
```

using $`\sum_{j\in\mathcal K} t_j^2d_j\le k^2d`$. Therefore $`k\ge p u`$. If $`u\ge H_0 k`$ we also have

```math
\mathbb E\binom{K_0}{2}\le ku-pu^2.
\tag{11}
```

Write $`D_0=\mathbb E[(1-Z_i)(N-2)]`$. On omitted edges $`N-2`$ is an integer at least $`K_0/2`$, hence at least $`K_0-\binom{K_0}{2}`$. Thus

```math
2D_0\ge k-tu,\qquad
D_0\ge k-tu-\mathbb E\binom{K_0}{2}.
```

If $`u\lt H_0 k`$ the first inequality gives $`D_0\ge(p-t/2)u`$. Otherwise (11) gives $`D_0\ge k(1-u)-tu+pu^2`$. For $`u\le1`$ this is at least $`(p-t)u`$. For $`u>1`$ add $`u-1`$ times the first inequality to obtain $`(2u-1)D_0\ge(p-t)u^2`$. Using $`D_0\ge0`$ and $`u^2\ge2u-1`$ proves in all cases that $`D_0\ge\max(p-t,0)(1-x)`$.

A present uncounted circle has at least three blockers by §3. Combining this fact with the estimate for $`D_0`$, and using the original two-blocker inequality for noncircles, gives

```math
U=t+m\ge 2+(1-2x)t+
\begin{cases}
\max(p,t)(1-x)&\text{for a circle},
\\ 0&\text{otherwise}.
\end{cases}
\tag{12}
```

## 5. A scalar upper bound

To retain the gain from the stronger induction hypothesis, take any $`2b\lt \nu\le1`$ and put

```math
G_\nu=\frac{b/2-a\nu(1-a)}{\nu(\nu/2-b)},\qquad
Q_J=\sum_{j\in J}t_j^2.
```

We claim

```math
\log x\lt s\log\nu+\frac{r-U}{\nu}-s+a(r+Q-2t)-bs+G_\nu Q_J .
\tag{13}
```

For $`j\in J`$ put $`u=t_j/\nu`$ and $`v=\lambda_j`$. Both are in $`[0,1/\nu]`$ and $`u>0`$. The same concavity bound as in (9) gives

```math
v\log(t_j/v)\le v\log\nu+u-v-\frac{\nu}{2}(v-u)^2 .
```

The quadratic part after adding $`-2at_j v+bv^2`$ is

```math
(b-2a\nu)u^2+2(b-a\nu)u(v-u)-(\nu/2-b)(v-u)^2
\le \left(b-2a\nu+\frac{(b-a\nu)^2}{\nu/2-b}\right)u^2=G_\nu t_j^2.
```

Summing in (8) gives (13). We will use

```math
\max(0,Q-U+t-t^2)\le Q_J\le\min(Q-t^2,r-U).
\tag{14}
```

Indeed the blocker squares sum to at most their mass $`U-t`$, and similarly for $`J`$.

## 6. The induction at positive height

We prove (6) is nonpositive in every system allowed by §2 for $`1\le r\le10`$. Take $`a=75/1000`$ for orders one through four. For each later order use the row of this table, with $`b`$ equal to the preceding value of $`a`$.

| $`r`$ | $`1000a`$ | $`10000w`$ | $`10000z`$ |
|---|---|---|---|
| 5 | 75 | 5389 | 982 |
| 6 | 75 | 5846 | 1286 |
| 7 | 75 | 5954 | 1564 |
| 8 | 55 | 6084 | 1056 |
| 9 | 30 | 5981 | 893 |
| 10 | 0 | 5726 | 978 |

In order one the sole plane on each edge is the entire horizontal space. Its center equals the mean, hence is horizontally zero by the extra origin of positive weight. Every vector of this plane is protected, so by §2 at most one label is used. The functional vanishes. For higher orders assume the preceding inequality and suppose we have a positive maximum. Section 4 already rules this out in orders two through four.

For each row we use the following strict bound on the conditional probability at each label, with $`\alpha=1`$ on circles and $`\alpha=w`$ on noncircles.

```math
r\alpha x\lt 1+w+z(Q-rt).
\tag{15}
```

Here $`0\lt w\le1`$, $`z\ge0`$, and $`rz\lt 1+w`$. In particular (15) holds for $`x=0`$. We give the verification below. Multiplying by $`t`$ and summing, using $`\sum_i t_i=r`$ and $`\sum_i t_i^2=Q`$, gives

```math
S+wR\lt 1+w,
```

where $`S`$ is the expected number of sinks and $`R`$ the expected number of counted noncircular incidences. But $`S\ge1`$ and $`S+R\ge2`$ by §1, so $`S+wR=(1-w)S+w(S+R)\ge1+w`$. This closes the induction.

### Exact check of (15)

Here is the interval argument implemented in `check_weights.py`. Only rational arithmetic is used. Take a rectangle

```math
t\in[l,L],\quad Q\in[q,Q^+]
```

inside $`[0,1]\times[0,r]`$. Omit it if $`l^2>Q^+`$. A violation of (15) requires

```math
x\in[x_0,1/2),\qquad x_0=\frac{1+w+z(q-rL)}{r\alpha}>0 .
```

Omit the rectangle if $`x_0\ge1/2`$. Otherwise, by (12) we may use

```math
M(x)=2+(1-2x)l+c(1-x)\le U,\qquad
c=\begin{cases}\max(p,l)&\text{on circles},\\0&\text{otherwise}.\end{cases}
```

We rule out an interval $`[A,B]\subset[x_0,1/2]`$ as follows. The right hand side of (9) is at most

```math
1+a(1-l)^2-al-(1-a)M(x).
```

We can instead bound the right hand side of (13). Put $`\nu=\max(1/2,(r-M(A))/s)`$ and $`g=G_\nu`$. The program checks $`2b\lt \nu\le1`$ and $`g+1/\nu\ge0`$. Use either of the two values $`Y`$ in the appropriate row.

```math
\begin{array}{c|cc}
g\ge0 & Q^+-l^2 & r-M(x)
\\ g\lt 0 & 0 & q-M(x)+l(1-L)
\end{array}
```

Then an upper bound is

```math
s\log\nu+(r-M(x))/\nu-s+a(r+Q^+-2l)-bs+gY.
```

To check this, first apply (14) with the actual $`U`$. For $`g\lt 0`$ use $`t-t^2\ge l(1-L)`$. The resulting expression is nonincreasing in $`U`$ for each choice of $`Y`$, so we may replace $`U`$ by $`M(x)`$ throughout.

Each upper bound is affine in $`x`$. If one of them is at most $`\log x`$ at both endpoints then the same holds throughout by concavity, contradicting the strict inequality (9) or (13). For (13) move $`s\log\nu`$ to the left. For $`y=x`$ or $`y=x/\nu^s`$ the test uses

```math
\log y\ge 2\left(v+\frac{v^3}3+\frac{v^5}5+\frac{v^7}7
-\frac{\max(-v,0)^9}{9(1-v^2)}\right),
\qquad v=\frac{y-1}{y+1}.
```

Indeed $`|v|\lt 1`$ and the tail of the odd-power series is positive for $`v>0`$, with absolute value at most the displayed geometric remainder for $`v\lt 0`$.

The program tries the full interval and then its two halves, allowing a separate bound on each half. If this does not suffice it bisects the rectangle, alternating the $`t`$ and $`Q`$ coordinates starting with $`t`$. An unresolved rectangle at depth sixteen raises an error. Running `python3 check_weights.py` from the directory containing this note gives the counts below. The columns count rectangles certified by the logarithm bounds, omitting those discarded initially.

```text
5 [2, 3]
6 [13, 13]
7 [429, 277]
8 [87, 72]
9 [113, 133]
10 [246, 150]
```

The two counts on each line are for noncircles and circles in that order.

## 7. Removing the height condition

For a finite simple $`r`$-uniform hypergraph with label weights $`t_i\ge0`$ summing to $`r`$, write

```math
P_H(t)=\sum_{E\in H}\prod_{i\in E}t_i.
```

First consider a positive-height system satisfying §1 with no initial assumption about plane intersections outside an edge. We claim $`P_H\le1`$ for $`1\le r\le10`$. Assume $`H`$ is nonempty. At a maximum with the fewest positive weights, discard labels of zero weight and edges containing them. Every pair left lies together on an edge. Otherwise transferring the weight between the pair is an affine variation, and some endpoint achieves at least the same value on smaller support. Thus all distinct remaining planes intersect only at zero. At this maximum all first partial derivatives are equal to $`P_H`$ by homogeneity. Under the edge law

```math
\pi_E=P_H^{-1}\prod_{i\in E}t_i
```

the marginals are therefore $`t_i`$. In particular $`t_i\le1`$, and $`\log P_H=\mathcal F_0(\pi)\le\mathcal F_a(\pi)\le0`$ by §6. By scaling, at total weight $`w_0`$ the bound is $`(w_0/r)^r`$.

Take now $`r=10`$ or $`11`$. We prove $`P_H\le1`$ for an unpinned pattern of order $`r`$ as in [Lemma 1 of the preceding work](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#1-two-weighted-problems). Each label carries a nonconstant real analytic arc in $`\mathbb R^{2r}`$. On every edge the $`r`$ points, moving independently on their arcs, span a simplex of constant positive volume. The ellipse theorem there gives the following unpinned version of (1), with no extra origin.

```math
m=\frac{\sum_{i\in E} b_i c_i}{\sum_{i\in E} b_i},\qquad
T=\sum_{i\in E}b_i D_i=I+\sum_{i\in E}b_i(c_i-m)(c_i-m)^T,
\quad c_j-m\in\sum_{i\prec j}U_i .
\tag{16}
```

The planes on each edge form a direct sum. Work at a minimum support maximum as above, so the planes at distinct labels intersect only at zero. Count all incidences with a protected direction, where perpendicularity to the center columns is now replaced by perpendicularity to all differences of centers on the edge. The eigenvalue and rank argument of §1 applies with the offsets $`c_j-m`$ in (16). For each $`i`$ only strict successors can contribute to the span of $`A_i^T T^{-1}(c_j-m)`$, and there is the additional relation that the $`b_j`$-weighted sum is zero. Thus the last two labels have rank zero and the third from last has rank at most one. Each edge has at least two sinks and at least three counted incidences.

**The link of every counted label.** At a counted label $`i`$, (2) fixes $`b_i=d`$. Translate by $`-c_i`$ and project by $`P`$ onto $`U_i^\perp`$. Use the remaining planes and centers given by $`PA_j`$ and $`P(c_j-c_i)`$. The deleted center is now the origin of weight $`d`$. Projecting (16) gives exactly the horizontal identity of §1 with this extra center, hence a system with common height $`d^{-1/2}`$. The projected mean is $`P(m-c_i)`$. The planes form a direct sum on every reduced edge and the order condition is inherited. This works also for a noncircular counted label. No assumption about unrelated projected planes is needed by the first paragraph of this section.

**Blockers in the unpinned problem.** For each label $`i`$ considered, use the definition in §3 after translating all centers by $`-c_i`$. The three bounds there still hold. For clarity, the mean cannot equal zero or the sole nonzero projection when just one center projects nontrivially, since at least one other label has zero projection. In the argument for a present nonsink circle, the zero projection of $`i`$ gives the positive weight at zero needed for the triangle, and the last projecting center argument just omits the extra origin from the sums. On an edge omitting $`i`$ with only one projecting plane $`U_j`$ and $`K_0\le1`$, the projected center of $`j`$ equals the projected mean, which is also the weighted mean of the remaining projected centers. Thus all projections lie on a line through zero. A common protected vector at distinct labels is impossible by the initial pair condition. These are all the changes in §3.

**Conclusion.** Suppose now that $`P_H>1`$. Use the product law at the maximum as above. The weight in the link of counted incidences at $`i`$ uses only labels in $`J`$. By the positive-height result with $`s=r-1`$ we obtain

```math
x=\frac{\sum_{E\ni i\ {\rm counted}}\prod_{j\in E\setminus\{i\}}t_j}{P_H}
\lt\left(\frac{r-U}{s}\right)^s
\qquad(x>0).
\tag{17}
```

Here $`U=t+\mathbb E N`$ as in §4. Since $`U\ge2+(1-2x)t`$, any $`x\ge1/2`$ would give $`x\lt \exp(2x-2)\le x`$ by (17) and $`t\le1`$, a contradiction.

The Hessian estimate (10) holds with $`a=0`$. Indeed for any real vector $`y`$ with $`\sum t_j y_j=0`$, vary the weights to $`t_j(1+\epsilon y_j)`$. The nonpositive second derivative says $`\mathbb E(\sum_j y_j Z_j)^2\le\sum_j t_j y_j^2`$. Subtracting the weighted mean from an arbitrary vector gives (10). The remainder of the circle estimate in §4 therefore gives (12) with $`p=r/(2s)`$. By (17), for every circle with $`x>0`$,

```math
f_r(x)=s x^{1/s}-(s-1)+\frac{r}{2s}(1-x)\lt0 .
```

This function is strictly increasing on $`(0,1]`$ for these orders. By AM–GM, $`s x^{1/s}+1\ge (s+1)x^{1/(s+1)}`$, hence $`f_{10}\ge f_{11}`$ there. Since $`(43/50)^{10}\lt 2/9`$,

```math
f_{11}(2/9)>10(43/50)-9+\frac{11}{20}\frac79=\frac1{36}>0 .
```

Thus $`x\lt 2/9`$ for circles and $`x\lt 1/2`$ for noncircles. With $`S,R`$ defined as in §6, summing these strict inequalities at all labels with positive weight gives

```math
r>\frac92 S+2R=\frac52 S+2(S+R)\ge 5+6=11 .
```

This contradicts $`r\le11`$. We have proved the required polynomial bound. The [finite reduction](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#appendix-a-from-finite-sets-to-products-of-arcs) gives a limsup of at most $`r^{-r}`$ after dividing the maximum number of simplices by $`n^r`$. The construction at the start proves equality.
