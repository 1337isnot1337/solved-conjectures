# A rank obstruction for four-dimensional boxes

[Overview](README.md) · [Last step in dimension seven](seven.md) · [Sources](sources.md) · [Checks](REVIEW.md)

Let $k$ be a finite field of order $q$, let $U,V$ be dual $d$-dimensional spaces with pairing $\langle\ ,\ \rangle$, and set $n=q^d$. For $i=1,2,3,4$ the vertices in part $i$ are pairs $(x_i,w_i)$ with $x_i$ in a set $X_i$ of size $n$ and $w_i\in k$. Put $P=X_1\times X_2$ and $Q=X_3\times X_4$.

**Theorem.** For $d\ge6$ and arbitrary maps $A:P\to U$, $B:Q\to V$, $E:P\to k$, $F:Q\to k$, the set
```math
 \langle A(x_1,x_2), B(x_3,x_4)\rangle
   +E(x_1,x_2)+F(x_3,x_4)+w_1+w_2+w_3+w_4=0 \tag{P}
```
contains a box. In other words, one can choose two distinct vertices in each part so that all sixteen resulting quadruples satisfy (P).

This is a restriction on the rank of an arbitrary table $M:P\times Q\to k$ in a construction $M+\sum_iw_i=0$. Fix any $p_0\in P$ and $z_0\in Q$. The matrix
```math
 M(p,z)-M(p,z_0)-M(p_0,z)+M(p_0,z_0)
```
must have rank at least $d+1$ for the construction to be box-free. Otherwise factor this matrix through a space of dimension $d$ and absorb the subtracted terms into $E,F$. This applies to each of the three ways of pairing the inputs.

Each part has size $N=q^{d+1}$ and the number of quadruples is $N^{4-1/(d+1)}$, since three scalar choices determine the fourth. [Menezes, equation (3.1)](https://arxiv.org/pdf/2611.17378v1#page=3) achieves $19/5$ with $d=4$ in characteristic two. The theorem excludes the whole family (P) at $27/7$ and at the target $31/8$ for [Erdős #1158](https://www.erdosproblems.com/1158). It leaves $d=5$, which would give $23/6$, and the unrestricted exponent open.

## 1. Rectangles and bipartite graphs

Suppose (P) has no box. In the left pair take a rectangle, with two distinct indices in each of $X_1,X_2$. Index its corners by $`i,j\in\{0,1\}`$. Use $\Delta A=A_{00}-A_{01}-A_{10}+A_{11}$ and the same convention for $E$. Let
```math
 L=\mathop{\mathrm{span}}_k\{A_{ij}-A_{00}\},\qquad r=\dim L,\qquad
 Y=\{y\in V:\langle\Delta A,y\rangle=-\Delta E\}.
```
Call $Y$ the compatible set. It is a union of cosets of the annihilator $L^\perp$.

For **each** coset $C=y+L^\perp$ contained in $Y$, choose left scalars $\alpha_i,\beta_j$ satisfying
```math
 \alpha_i+\beta_j=-\langle A_{ij},y\rangle-E_{ij}.
```
They exist by the zero alternating sum. Make a bipartite graph between the $N$ vertices in part three and the $N$ in part four by requiring all four left corners with those scalars to work. Subtraction of the corner equations shows that an edge is equivalent to
```math
 B(x_3,x_4)\in C,\qquad
 w_3+w_4=-F(x_3,x_4)-\langle A_{00}, B(x_3,x_4)-y\rangle .
```
This graph has $q|B^{-1}(C)|$ edges and no four-cycle. A four-cycle would give the desired box.

Two consequences will be used.

* The number of edges is at most $K=N^{3/2}+N/2$. Indeed, if the degrees on one side are $d_z$, then $\sum_z d_z(d_z-1)\le N(N-1)$. Cauchy–Schwarz gives the bound.
* For any two distinct row indices in $X_3$, at most $q$ column indices in $X_4$ have both symbols in $C$. Otherwise two of the columns would give the same difference of the two right-hand sides in the last displayed equation. Choose $w_3$ in the two rows with that difference, then choose $w_4$ in both columns. This gives a four-cycle.

The same statements apply with left and right exchanged.

## 2. Forcing uniformity before using it

For $q\ge2$ and $d\ge6$,
```math
 \frac{qK}{n^2}=q^{(5-d)/2}+\frac12 q^{2-d}
 \le\frac1{\sqrt2}+\frac1{32}\lt\frac{37}{50}. \tag{11}
```
If $r\le2$ and $Y=V$, summing over its $q^r$ cosets gives $n^2\le q^{r-1}K\le qK$, a contradiction. In particular for any two rows the pair of row differences in $(A,E)$ never repeats in two columns. A repeat would have $\Delta A=0$ and $\Delta E=0$, hence $r\le2$ and $Y=V$. Thus a given vector difference occurs in at most $q$ columns. The same holds for the other array and for columns instead of rows.

If $r\le2$ and $\Delta A\ne0$, the hyperplane $Y$ has $q^{r-1}$ cosets of $L^\perp$, so
```math
 |B^{-1}(Y)|\le q^{r-2}K\le K. \tag{12}
```
We cannot yet assume that $B$ is uniform. We show that too few hyperplanes can satisfy (12) to permit any repeated entry within a column of $A$.

Let $p_y$ be the proportion of entries of $B$ equal to $y$. The sum of squares of the average of the column distributions is at most their average sum of squares. In the latter expression we count ordered pairs of rows equal in a column. Equal row indices contribute $n^2$ in total and each of the $n(n-1)$ distinct pairs contributes at most $q$. Therefore
```math
 \sum_y p_y^2\le \frac{n^2+n(n-1)q}{n^3}.
```
For each one-dimensional subspace $D$ of $U$ choose a nonzero representative $a_D$. Write $p_{D,t}$ for the mass on $\langle a_D,y\rangle=t$. Then
```math
 \sum_{D,t}(p_{D,t}-1/q)^2=\frac{n\sum_y p_y^2-1}{q}\lt1. \tag{13}
```
Indeed, in the sum of the uncentered squares, an equal pair of symbols is counted $(n-1)/(q-1)$ times. A distinct pair is counted $(n/q-1)/(q-1)$ times. Subtract $(n-1)/(q(q-1))$ to center the sum.

By (11) a hyperplane in (12) has mass less than $37/(50q)$. By (13) there are fewer than $(50q/13)^2\lt15q^2$ such hyperplanes.

Now suppose two rows of $A$ agree in one column. At least $n-q$ other columns have nonzero vector difference. Each forms a rectangle of rank at most two with the first column because at most three symbols occur. Each therefore gives a hyperplane as in (12). The pairs $(\Delta A,\Delta E)$ for these columns are distinct by the no-repeat property. At most $q-1$ nonzero scalar multiples describe the same hyperplane. This is impossible since
```math
 n-q\ge q^6-q>15q^2(q-1).
```
For the last inequality divide by $q^2(q-1)$ and use $q^3+q^2+q+1+1/q>15$.

Thus each column of $A$ is bijective. The argument applies to both arrays in both directions, so $A,B$ are Latin squares. Every hyperplane now has mass $1/q$, contradicting (12) whenever it occurs. We have proved for both pairs the plane condition
```math
 r\le2\quad\Longrightarrow\quad \Delta A=0,\quad\Delta E\ne0. \tag{14}
```

## 3. What the plane condition implies

The [reflection argument](README.md) uses only the plane condition (3), which is (14). Hence odd characteristic is impossible. In even characteristic there is an elementary abelian two-group $H$ of order $n$ and a bijection $f:U\to H$ with $f(0)=0$ such that, after relabeling the rows and columns by $H$,
```math
 f(A(u,v))=u+v .
```
The same applies on the right with an independent group and bijection.

**The case $q=2$.** On any four-dimensional binary subspace $J$ of $H$, for each $g\in J$ form a real signed permutation matrix
```math
 P_g e_x=(-1)^{E(x,x+g)} e_{x+g}\qquad(x\in J).
```
For $g\ne h$ the product $P_g^T P_h$ is skew-symmetric. Its permutation pairs $x$ with $x+g+h$, and the two signs in each pair are opposite by (14) on the rectangle of those rows and columns $x+g,x+h$. Only the symbols $f^{-1}(g), f^{-1}(h)$ occur.

Consequently $P_0^T P_g$ for nonzero $g$ are skew-symmetric orthogonal matrices which square to $-I$ and anticommute in pairs. For the last assertion use $(P_0^T P_g)^T(P_0^T P_h)=P_g^T P_h$. Choose ten of these matrices. Their $2^{10}$ ordered subset products are pairwise orthogonal for the real matrix inner product $\mathop{\mathrm{tr}}(X^TY)$. Indeed each nonempty product has trace zero. For even length conjugate by a factor in the product, and for odd length by a factor outside it, to negate the product. Two distinct products give up to sign a nonempty product under $X^TY$. This is impossible in dimension $16^2$. This is the signed-permutation argument from the Hurwitz–Radon method.

**Now $q>2$.** Steps 1 and 2 of the [classification proof](classification.md) use only (14) and $q>2$ in arbitrary dimension. Thus
```math
 P_f(a,b)=f(a+b)+f(a)+f(b)
```
is biadditive, alternating and satisfies
```math
 P_f(ta,b)=P_f(a,tb),\qquad
 \ker P_f(a,\cdot)=ka\quad(a\ne0). \tag{15}
```
In particular $P_f$ need not come with a prescribed $k$-structure on its **output**.

For each binary linear functional $\eta:H\to\mathbb F_2$ there is a unique alternating $k$-bilinear form $b_\eta$ with
```math
 \eta(P_f(a,b))=\mathop{\mathrm{Tr}}_{k/\mathbb F_2} b_\eta(a,b).
```
To see this, represent the additive functional $t\mapsto\eta(P_f(ta,b))$ by the nondegenerate field trace pairing. The representing element is $b_\eta(a,b)$. Equation (15) moves scalars between the two inputs and gives alternation. The radical of this form is also the radical of its trace, by the same pairing.

For $\eta\ne0$ the character sum $\sum_x(-1)^{\eta(f(x))}$ is zero by bijectivity. Squaring and grouping pairs by their difference $a$ gives
```math
 0=n\sum_{a\in\mathop{\mathrm{rad}} b_\eta}(-1)^{\eta(f(a))}.
```
In particular every such radical has at least $q$ elements. For fixed $a\ne0$ the image of $P_f(a,\cdot)$ has size $n/q$. Thus exactly $q-1$ nonzero $\eta$ have $a$ in their radical. Counting pairs $(a,\eta)$ with both nonzero gives
```math
 \sum_{\eta\ne0}\bigl(|\mathop{\mathrm{rad}} b_\eta|-1\bigr)=(n-1)(q-1).
```
Equality forces **every nonzero character to have a one-dimensional radical**. Since an alternating form has even rank, $d$ must be odd.

## 4. Only dimension seven remains

If $d\ge8$, uniformity gives $|B^{-1}(C)|=n^2/q^r$ for each compatible coset. Even for $r=3$ the graph above has at least $n^2/q^2$ edges, more than $K$ since $q^2K/n^2=q^{(7-d)/2}+q^{3-d}/2\lt1$. Thus every rectangle has empty compatible set. This would force $\Delta A=0$ for every rectangle, contradicting the bound of $q$ occurrences of any row difference.

For $d=7$ the edge bound for $r=3$ is just too weak. The [last step](seven.md) uses the common-column bound instead, with the rank-six forms forced by (15). It yields a contradiction and completes the theorem.
