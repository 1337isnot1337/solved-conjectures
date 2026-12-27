# Antipodal pairs in a sphere with no zero-sum triple

OpenAI Codex and Cinna Davis · 27 December 2026 · [Bukh's Problem 9](https://www.borisbukh.org/problems.html) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3448)

Let $`m_d`$ be the supremum of the normalized surface measures of measurable $`A\subset S^{d-1}\subset\mathbb R^d`$ containing no $`x,y,z`$ with $`x+y+z=0`$. Bukh asks whether $`m_d=1/2`$ for every $`d\ge3`$. The open hemisphere gives the lower bound. We prove the following partial result.

**Theorem.** The entries of the second row are strict upper bounds for $`m_d`$ in the indicated dimensions.
```math
\begin{array}{c|ccccccccc}
 d&3&5&6&8&10&12&14&16&24\\ \hline
 \text{bound}&5/8&23/40&14/25&6/11&8/15&10/19&25/48&14/27&31/60
\end{array}
```

Each bound applies also to all larger dimensions. Indeed, on averaging over rotations, the expected relative measure of the intersection with a fixed lower-dimensional great sphere is the original measure. One may work with compact subsets by inner regularity.

[Ge and Xu, Theorem 1.1](https://arxiv.org/pdf/2607.05099v2#page=2) and [Ghosal and Tsarev, Theorem 1.4](https://arxiv.org/pdf/2607.07991#page=2) give $`m_d\le\lfloor(d+1)^2/2\rfloor/(d(d+1))`$. [Dúcz, Theorem 1.2](https://arxiv.org/pdf/2607.05083#page=1) obtains $`\lfloor d^2/2\rfloor/(d(d-1))`$ using $`d`$ vertices in the directed graph in place of $`d+1`$. Ge and Xu also credit Tran and improve their bound in dimensions four and five to $`71/120`$. The theorem above improves these estimates at $`d=3`$ and $`5\le d\le29`$. The exact question remains open.

## 1. Counting pairs twice or not at all

Work with compact $`A`$ and normalized surface measure $`\mu`$. Split the sphere according to membership of the two points of an antipodal pair. Write
```math
 D=A\cap(-A),\quad E=S^{d-1}\setminus(A\cup(-A)),\quad
 p=\mu(D),\quad h=1_D-1_E,\quad \beta=\int h\,d\mu=2\mu(A)-1.
```
We need only consider $`\beta>0`$, so $`p\ge\beta>0`$.

Let $`Tf(x)`$ be the mean of $`f`$ on the sphere $`x\cdot y=1/2`$ in $`S^{d-1}`$, with its uniform probability measure. For $`x\in D`$ the involution $`y\mapsto x-y`$ of that sphere preserves measure. At most one of $`y,x-y`$ belongs to $`A`$ since $`-x\in A`$. At most one belongs to $`-A`$ since $`x\in A`$. As $`h=1_A+1_{-A}-1`$, we have
```math
 Th\le0\ \text{on }D,\qquad \langle 1_D,Th\rangle\le0.
 \tag{1}
```
Both functions $`1_D,h`$ are even. This removes the degree-one spherical harmonics from the estimate.

**Spectral inequality.** Suppose $`-a,b`$ bound the spectrum of $`T`$ from below and above on even, mean-zero functions, with $`a,b\ge0`$ and $`a+b>0`$. Then
```math
 \frac{2\beta+(b-a)(1-\beta)}{a+b}
 \le\sqrt2-\sqrt{\beta(1+\beta)} .
 \tag{2}
```

The operator is self-adjoint by the symmetry of a uniform ordered pair with inner product $`1/2`$. It fixes constants. Put $`u=1_D-p`$, $`v=h-\beta`$. Then
```math
 \langle u,v\rangle=p(1-\beta),\qquad
 \|u\|_2^2=p(1-p),\qquad
 \|v\|_2^2=2p-\beta-\beta^2.
```
On the even, mean-zero subspace, $`T-(b-a)I/2`$ has norm at most $`(a+b)/2`$. Hence (1) gives
```math
 p\beta+\tfrac12(b-a)p(1-\beta)
 \le\tfrac12(a+b)\sqrt{p(1-p)(2p-\beta-\beta^2)}.
```
Divide by $`p(a+b)/2`$. With $`c=\beta(1+\beta)`$, the square of the resulting right side is
```math
 (1-p)(2-c/p)=2+c-2p-c/p\le(\sqrt2-\sqrt c)^2
```
by the arithmetic-geometric mean inequality. Since $`c\le2`$, this proves (2).

## 2. Bounding the spectrum

Here are details to make the estimates reproducible. Put $`t=1/2`$. For a homogeneous harmonic polynomial $`H`$ of degree $`j`$, its restriction to the sphere satisfies $`TH=q_j H`$, where
```math
 q_j=\mathbb E\left(t+i\sqrt{1-t^2}\,U\right)^j
```
and $`U`$ is the first coordinate of a uniform point on $`S^{d-2}`$. Indeed, average $`H(tx+\sqrt{1-t^2}\,Y)`$ with $`Y`$ uniform on the unit sphere in $`x^\perp`$. In the Taylor expansion odd moments vanish, and
```math
 \mathbb E(Y\cdot\nabla)^{2k}=
 \mathbb E(U^{2k})\big(\Delta-(x\cdot\nabla)^2\big)^k
```
by rotational invariance, treating $`x`$ as fixed in these constant-coefficient operators. On $`H`$ the last power reduces to $`(-1)^k(x\cdot\nabla)^{2k}`$. Evaluating at $`tx`$ and using homogeneity gives the formula.

These modes suffice. On homogeneous polynomials use the inner product making monomials orthogonal with $`\|x^\alpha\|^2=\alpha!`$. Multiplication by $`|x|^2`$ is adjoint to $`\Delta`$. Hence each homogeneous polynomial splits as a harmonic polynomial and $`|x|^2`$ times a polynomial of degree two less. On the sphere one can iterate this decomposition. Polynomials are dense by Stone–Weierstrass, and even functions can be approximated by even polynomials. Harmonics of positive degree have mean zero by the mean value property. Since $`T`$ is a contraction on $`L^2`$ by Jensen's inequality and eigenfunctions of distinct eigenvalues are orthogonal, it suffices to bound $`q_2,q_4,\ldots`$.

Starting with $`q_0=1`$, $`q_1=1/2`$, use
```math
 (j+d-2)q_{j+1}=(2j+d-2)tq_j-jq_{j-1}.
 \tag{3}
```
Indeed $`U`$ has density proportional to $`(1-u^2)^{(d-4)/2}`$ on $`(-1,1)`$. Integration by parts gives $`(d-2)\mathbb E[U F(U)]=\mathbb E[(1-U^2)F'(U)]`$. Apply this with $`F(u)=(t+i\sqrt{1-t^2}\,u)^j`$ and expand to obtain (3).

Put $`H_j=q_j^2-q_j q_{j-1}+q_{j-1}^2`$. Then
```math
 H_{j+1}=\tfrac34 q_j^2+
 \left(\frac{j}{j+d-2}\right)^2(tq_j-q_{j-1})^2\le H_j.
```
Thus for all $`l\ge j`$ we have $`|q_l|\le\sqrt{4H_j/3}`$ by completing the square.

## 3. Rational checks

The first two nonconstant even modes are
```math
 q_2=\frac{d-4}{4(d-1)},\qquad q_4=\frac{d^2-18d+8}{16(d^2-1)} .
```
For each row the indicated $`a,b`$ bound the early even modes in $`[-a,b]`$. The next two columns after $`j`$ give the values from (3) for checking $`4H_j\le3\min(a,b)^2`$.
```math
\begin{array}{c|cc|r|rr|c}
d&a&b&j&q_{j-1}&q_j&\beta_0\\ \hline
3 &37/128&331/1024&9&-2413/32768&-17557/65536&1/4
\\ 5 &19/128&7/64&6&-7/256&289/4096&3/20
\\ 6 &4/35&1/10&6&-1/28&1/28&3/25
\\ 8 &1/14&1/7&6&-1/28&1/154&1/11
\\ 10&1/22&1/6&6&-1/33&-1/286&1/15
\\ 12&4/143&2/11&6&-7/286&-1/143&1/19
\\ 14&1/65&5/26&7&-7/884&1/884&1/24
\\ 16&1/100&1/5&7&-5/646&-1/1615&1/27
\\ 24&1/230&5/23&6&-1/460&-1/230&1/30
\end{array}
```
In the first row $`q_6=331/1024`$. All other even modes before the tail are in the displays above.

In each row (2) fails at $`\beta_0`$. For a rational check, let $`r`$ be the left side of (2) at $`\beta_0`$. In order the values are
```math
 \frac{2153}{2508},\quad \frac{683}{660},\quad \frac{398}{375},\quad
 \frac{38}{33},\quad \frac{244}{210},\quad\frac{682}{570},\quad
 \frac{789}{648},\quad\frac{694}{567},\quad\frac{1881}{1530}.
```
For $`c_0=\beta_0(1+\beta_0)`$, direct multiplication gives $`(2-r^2-c_0)^2\lt4r^2c_0`$ in each case, hence $`r+\sqrt{c_0}>\sqrt2`$. The left side of (2) is increasing and the right side decreasing. By continuity the failure persists on an interval immediately to the left of $`\beta_0`$. Consequently even the supremum $`m_d`$ is strictly below $`(1+\beta_0)/2`$. ∎
