# A local operator bound for Green's ten-vertex ladder

**Partial result for [Green, Problem 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9).**
Let $A$ be a nonempty subset of a finite abelian group $G$, of sizes
$m$ and $N$ respectively. Put $p=m/N$. Write $L(A)$ for the number of
labelled tuples with $x_i+y_j\in A$ for $j=i,i+1,i+2$ modulo five.
Repetitions are allowed. Define

```math
 r(h)=|A\cap (A+h)|,\quad E_j=\sum_{h\in G} r(h)^j,\qquad
 e=\frac{NE_2}{m^4},\quad M=\frac{N^2 E_3}{m^6}.
```

Green asks whether $L(A)\ge m^{15}/N^5$. Consider the linear map

```math
 (Uf)(h)=\sum_{a\in A}1_A(h+a)f(a)
```

from functions on $A$ to functions on $G$. Both spaces have **counting**
norms. We prove

```math
 L(A)\ \ge\ N\|U\|_{12/7\to3}^{12}
 \ \ge\ \frac{NE_3^4}{m^7}
 \ \ge\ \frac{m^{15}}{N^5}\,p^2 e^8.
```

In particular **Green's inequality holds when $pM^2\ge1$**, including
the range $e\ge p^{-1/4}$. It also holds if
$|A-A|\le Np^{1/4}$, by the ordinary energy lower bound.
The operator test can succeed when every indicator test fails.
The [audit and examples](MOMENT-AUDIT.md) compare this with the
previous energy test and give exact arithmetic checks. The unrestricted
question remains open.

## 1. A link in an arbitrary bipartite host

Let $H$ be the bipartite graph on five rows and five columns in
Green's question. Choose one distinguished row. For any finite bipartite
host with adjacency matrix $W$, fix the image $z$ of that row.
Let $U_z$ be the submatrix of $W$ with all rows and just the columns
neighboring $z$. Let $L_z$ be the number of homomorphisms respecting
the two sides and this fixed image. We claim

```math
 L_z\ \ge\ \|U_z\|_{12/7\to3}^{12}.
```

We first use the graph $F$ obtained by deleting the distinguished
row, retaining all five columns. With a suitable ordering $a,b,c,d$
of its rows, the column neighborhoods are

```math
 abc,\quad bcd,\quad ab,\quad cd,\quad ad .
```

These can be read off by taking the deleted row just before $a$ in
cyclic order. The estimate needed for $F$ belongs to the setting of
[Sidorenko's small-side inequalities](https://www.mathnet.ru/eng/dm804).
We give the details to establish the precise rectangular and weighted
form used here.

**Four-row estimate.** For a nonnegative matrix $V$ on two finite
probability spaces, let $d(x)$ be its row mean. Write $t(F,V)$ for the
expected product of the twelve entries along the edges of $F$ under
independent sampling of all vertices on their respective sides. Then

```math
 t(F,V)\ \ge\ \left(\mathbb E_x d(x)^3\right)^4 .
```

Indeed, put $D=\mathbb E_x d(x)^3$. The case $D=0$ is immediate.
Change the row probability by the factor $d(x)^3/D$ and divide row
$x$ of the matrix by $d(x)$ on the resulting support. These operations
divide $t(F,V)$ by $D^4$ because all four row degrees are three.
It suffices to prove the bound one for a matrix $V$ of row means one.

Under this normalization let $l(y)=\mathbb E_x V(x,y)$ and define

```math
\begin{aligned}
 P(a,b)&=\mathbb E_y V(a,y)V(b,y),
 \\ Q(a,b,c)&=\mathbb E_y V(a,y)V(b,y)V(c,y),
 \\ R(a,b,c)&=\mathbb E_y
 \frac{1_{l(y)\ge1/2}}{l(y)}V(a,y)V(b,y)V(c,y),
\end{aligned}
```

taking the summand in $R$ to be zero at $l(y)=0$.
Then $Q\ge R/2$, and $\mathbb E_c R(a,b,c)\le P(a,b)$.
Also $\mathbb E R\ge1/4$, since on $l\ge1/2$ the first moment
of $l$ is at least $1/2$ and $\mathbb E R$ is the second moment
there, both with the original denominators.

Let $S(a,b,c)$ equal $R(a,b,c)$ when both $P(a,b)$ and $P(a,c)$
are at least $1/16$, and zero otherwise. The two discarded parts
each have mass at most $1/16$ by the two-variable marginals of $R$.
Thus $\mathbb E S\ge1/8$. Integrating out all columns gives

```math
\begin{aligned}
 t(F,V)
 &=\mathbb E Q(a,b,c)Q(d,b,c)P(a,b)P(c,d)P(a,d)
 \\ &\ge 2^{-10}\,\mathbb E S(a,b,c)S(d,b,c)P(a,d)
 \\ &\ge 2^{-10}\,\mathbb E_{b,c}
       \left(\mathbb E_a S(a,b,c)\right)^2
 \ \ge\ 2^{-16}.
\end{aligned}
```

For the penultimate step, condition on $b,c$, insert the definition
of $P$, and apply Jensen in $y$ to the square of
$\mathbb E_a S(a,b,c)V(a,y)$. This uses row means one. Applying
the same constant bound to every tensor power gives $t(F,V)\ge1$,
since the density multiplies and the row means remain one. This
proves the four-row estimate.

## 2. From subsets to all column weights

Fix a nonempty subset $B$ of the columns neighboring $z$. Restrict
**all five** column labels to $B$. The three edges incident with the
distinguished row are now automatic. If the host has $n$ rows, the
four-row estimate for the matrix restricted to $B$ with uniform
measures gives

```math
 L_z\ \ge
 n^4|B|^5
 \left(\frac1n\sum_x
 \left(\frac{(U_z1_B)(x)}{|B|}\right)^3\right)^4
 =\frac{\|U_z1_B\|_3^{12}}{|B|^7}.
```

This already proves the link claim on indicators. The claim is
trivial when $z$ has no neighbors. Otherwise let $q=12/7$ and take
any nonnegative $f$ on its $k$ neighbors. In the $s$-fold tensor
power of the host, rooted at the constant tuple $z$, the link
matrix is $U_z^{\otimes s}$ and the rooted count is $L_z^s$.
Partition the column tuples by their multiplicities of the $k$
symbols. On each class $B$ the function $f^{\otimes s}$ is a
constant $c_B$. There are at most $(s+1)^k$ classes.
The indicator bound, triangle inequality and multiplicativity give

```math
 \|U_z f\|_3^s
 \le L_z^{s/12}\sum_B c_B |B|^{1/q}
 \le L_z^{s/12}(s+1)^k\|f\|_q^s.
```

Take $s$-th roots and let $s$ tend to infinity. It is enough to
test nonnegative $f$ because $U_z$ has nonnegative entries.
This proves the claim for each root separately. Summing gives the
lower bound $`\sum_z\|U_z\|_{12/7\to3}^{12}`$ for the entire host.

## 3. Returning to the group

Take $W(x,y)=1_A(x+y)$. Translating a column by $z$ and a row by
$-z$ identifies every $U_z$ with $U$. Testing the constant one
function gives $U1=r$ because $r$ is even. This gives the first
two inequalities. The moment bound divided by Green's target is
$p^2M^4$. Since $\sum_h r(h)=m^2$, Cauchy gives $E_2^2\le m^2 E_3$
and hence $M\ge e^2$. This proves the last inequality. Finally
$E_2\ge m^4/|A-A|$ gives the stated difference-set criterion.
