# Exact rank bounds for plateaued spectra and affine families of bent functions

## 1. A bound in terms of the Fourier denominator

Let $`V`$ be a finite vector space over $`\mathbb F_2`$, let $`G=V^*`$, and write $`\chi_x(v)=(-1)^{x(v)}`$. Let $`f:V\to\{-1,1\}`$ be a Boolean sign. We use normalized Fourier coefficients, so

```math
\widehat f(x)=\frac1{|V|}\sum_{v\in V}f(v)\chi_x(v),
\qquad
f=\sum_{x\in G}\widehat f(x)\chi_x.
```

Write $`S`$ for the set of nonzero coefficients' indices, including the origin if its coefficient is nonzero. Its affine rank is the dimension of its affine span.

**Theorem.** Suppose $`Q`$ is a power of two and $`a_x=Q\widehat f(x)`$ are all integers. With $`M=\max_x |a_x|`$,

```math
\boxed{\dim\mathrm{aff}(S)+M\le 2Q-1.}
```

In particular the linear span has dimension at most $`2Q-1`$, since $`M\ge 1`$ and taking the linear span increases affine dimension by at most one.

For a plateaued sign with $`4^m`$ nonzero coefficients, all of them have magnitude $`2^{-m}`$. The theorem gives affine rank at most $`2^{m+1}-2`$. Section 7 proves sharpness and deduces that the largest dimension of an affine family of bent functions on $`2m`$ variables is $`2^{m+1}-1`$.

### A construction used in the induction

For any power of two $`P`$ there is a sign $`g_P`$ with $`P^2`$ Fourier coefficients of magnitude $`1/P`$ and all others zero. Its support spans a space of dimension $`2P-1`$ and lies in a hyperplane on which some linear functional is one.

Start with a nonconstant character on one bit when $`P=1`$. From two copies on disjoint inputs and one new bit $`z`$ form

```math
g_{2P}(z,u,v)
=\frac{1+(-1)^z}{2}g_P(u)
 +\frac{1-(-1)^z}{2}g_P(v).
```

Each old frequency in each copy occurs with both choices of the new bit in the dual. There are no collisions, since neither old support contains zero. The span gains the new coordinate and contains both old spans, giving $`1+2(2P-1)=4P-1`$. The sum of the two old functionals has value one on the new support. This proves the claims and gives affine dimension $`2P-2`$. This is the recursive selector construction. The extremal lower bound is known.

## 2. Periods forced by restriction

Induct first on $`Q`$ and, for fixed $`Q`$, on the affine rank $`k`$. When $`Q=1`$, Parseval gives a single frequency. When $`k=0`$, there is also a single frequency and $`M=Q\le 2Q-1`$.

Multiply $`f`$ by a character and possibly by $`-1`$ so that $`a_0=M`$. This translates the Fourier support and preserves its affine dimension. Factor out the common kernel of the support from the input space. Indeed all the characters descend to that quotient with the same coefficients. We now have $`\dim V=k`$, $`0\in S`$ and $`S`$ spans $`G`$. Throughout the proof we use

```math
Q f(v)=M+\sum_{x\in S\setminus\{0\}}a_x\chi_x(v).
```

For each $`x\in S\setminus\{0\}`$ put $`\epsilon_x=-\mathrm{sign}(a_x)`$ and restrict the input to the affine hyperplane $`\chi_x=-\epsilon_x`$. On this hyperplane the terms at $`0,x`$ add to $`M+|a_x|`$. In the restriction, regarded as a function on a translate of $`\ker x`$, the other terms are grouped in pairs $`y,y+x`$ with combined coefficients $`a_y-\epsilon_x a_{y+x}`$ up to sign, still integers on the scale $`Q`$.

If the restriction has no nonzero translation period in $`\ker x`$, its support spans the dual of that kernel. This follows since the periods are exactly the common kernel of the nonzero Fourier terms. Its constant coefficient is nonzero, so the affine rank is $`k-1`$. Induction gives

```math
k-1+M+|a_x|\le 2Q-1,
```

which suffices because $`|a_x|\ge1`$.

Thus we may assume that the following vector space of periods is nonzero for **every** $`x\in S\setminus\{0\}`$.

```math
U_x=\{u\in\ker x:
 a_{y+x}=\epsilon_x a_y
 \text{ for all }y\in G\text{ with }y(u)=1\}.
\qquad (1)
```

Here $`a_y=0`$ off the support. Formula (1) is exactly the restriction condition, because $`y`$ and $`y+x`$ agree on $`u`$.

## 3. A directed graph of the periods

Use the nonzero members of $`S`$ as vertices. Draw $`x\to y`$ if some $`u\in U_x`$ has $`y(u)=1`$. Every vertex has an outgoing edge since $`U_x\ne0`$ and $`S`$ spans. There are no loops. For such an edge,

```math
x+y\in S\setminus\{0\},\qquad a_{x+y}=\epsilon_x a_y,
\qquad \epsilon_{x+y}=\epsilon_x\epsilon_y .
\qquad (2)
```

Also $`x\to x+y`$ by the same witness $`u`$.

**Period comparison.** If $`x\to y`$, then

```math
U_y\cap\ker x\ \subseteq\ U_x.
\qquad (3)
```

Indeed fix a witness $`u\in U_x`$ and $`v\in U_y\cap\ker x`$. For any $`w`$ with $`w(v)=1`$ we need $`a_{w+x}=\epsilon_x a_w`$. This holds directly when $`w(u)=1`$. Otherwise $`(w+y)(u)=1`$, so by (1),

```math
\epsilon_y a_{w+x}=a_{w+x+y}
=\epsilon_x a_{w+y}
=\epsilon_x\epsilon_y a_w.
```

The two equalities using $`v`$ are valid since $`x(v)=0`$. This proves (3).

On a one-way edge, $`U_y\subseteq\ker x`$, so $`U_y`$ is a proper subspace of $`U_x`$ since $`y`$ vanishes on $`U_y`$ and takes value one on $`u`$. On a mutual edge, applying (3) both ways gives

```math
U_y\cap\ker x=U_y\cap U_x=U_x\cap\ker y.
\qquad (4)
```

This intersection has codimension one in both period spaces. In particular the dimensions agree.

Call a strongly connected component **terminal** if no edge leaves it. Every vertex reaches at least one terminal component since the graph is finite. An edge in a directed cycle must be mutual by the dimension comparison. Thus a terminal component $`C`$ is connected by mutual edges and every vertex of $`C`$ has an incoming edge from $`C`$.

## 4. Frequencies in a terminal component

Fix such a $`C`$. Define $`L_C=\sum_{x\in C} U_x\subseteq V`$ and let $`\pi_C:G\to L_C^*`$ be restriction. Exactly the members of $`C`$ among the support have nonzero image. Indeed, all other members vanish on each $`U_x`$ with $`x\in C`$ by terminality, and every member of $`C`$ has an incoming edge there.

### Equal images give equal period spaces

Suppose $`y,y'\in C`$ with $`\pi_C(y)=\pi_C(y')`$. They have the same neighbours in $`C`$. All the period spaces in $`C`$ have some common dimension $`r\ge1`$.

If $`r=1`$, the nonzero vectors of $`U_y`$ and $`U_{y'}`$ take identical evaluations under every element of $`S`$, by equality of the outgoing neighbour sets. Hence they are equal. For $`r\ge2`$, every neighbour $`x`$ of $`y`$ gives, by (4),

```math
U_y\cap\ker x=U_x\cap\ker y
=U_x\cap\ker y'=U_{y'}\cap\ker x.
```

The restrictions of these neighbours span $`U_y^*`$, since $`S`$ spans $`G`$ and all other elements of $`S`$ vanish on $`U_y`$. Thus at least two of the displayed hyperplanes of $`U_y`$ are distinct. They span $`U_y`$ and both lie in $`U_{y'}`$. This proves $`U_y=U_{y'}`$ in all cases.

### The fibres are cosets with character signs

Write $`t=y+y'`$. For any neighbour $`w`$ of $`y`$, the same $`u\in U_y=U_{y'}`$ witnesses both $`y\to w`$ and $`y'\to w+y`$, since $`y(u)=0`$. By (2),

```math
w+t\in C,\qquad a_{w+t}=\epsilon_y\epsilon_{y'}a_w .
```

The two frequencies $`w,w+t`$ again have the same image under $`\pi_C`$, and $`\epsilon_w\epsilon_{w+t}=\epsilon_y\epsilon_{y'}`$. Propagate along paths from $`y`$. All coefficients in $`C`$ have the same absolute value $`l_C`$, since for any mutual edge the two applications of (2) give the same absolute value as at the sum. Thus the sign rule holds also at $`y`$ itself. We obtain

```math
C+t=C,\qquad a_{x+t}=\epsilon_y\epsilon_{y'}a_x
\quad(x\in C).
```

It follows that

```math
T_C=\{y+y':y,y'\in C,\ \pi_C(y)=\pi_C(y')\}
```

is a subspace of $`\ker\pi_C`$. Indeed every such difference translates all of $`C`$ into itself, and every sum of two of these translations again gives a difference of two elements of the same fibre. The sign multiplier is a character $`\lambda_C:T_C\to\{-1,1\}`$ by composition. Each fibre in $`C`$ is a whole coset of $`T_C`$, and

```math
a_{x+t}=\lambda_C(t)a_x\qquad(x\in C,\ t\in T_C).
\qquad (5)
```

### All other frequencies

If $`z\notin C`$ has an edge to $`y\in C`$, then $`\pi_C(z)=0`$ and $`z+y`$ is in the support with the same nonzero image as $`y`$. Hence $`z+y\in C`$ and $`z\in T_C`$. If $`z`$ has an edge to any vertex in $`T_C`$, it has an edge into $`C`$, since an element of $`T_C`$ is the sum of two elements of $`C`$ and the witness evaluates to one on at least one of them. Applying these facts backwards along a path into $`C`$ shows that every vertex outside the terminal components lies in some $`T_C`$.

Set $`T=\sum_C T_C`$, where here and below the sums over $`C`$ run over terminal components. Let $`n_C=|C|/|T_C|`$ and $`h_C=\dim(\langle C\rangle/T_C)`$. In particular

```math
k\le \dim T+\sum_C h_C.
\qquad (6)
```

This counts the full rank in the quotient by $`T_C`$. We have not assumed that restriction to $`L_C`$ is injective on the whole quotient.

## 5. Two bounds for a terminal component

### Counting tensor squares

We claim

```math
n_C\ \ge\ \frac{h_C(h_C+1)}2.
\qquad (7)
```

Work over $`\mathbb F_2`$ in $`W=\langle C\rangle/T_C`$, writing $`\bar y`$ for the image of $`y`$. Let $`B\subseteq W\otimes W`$ be the linear span of the $`n_C`$ tensor squares $`\bar y\otimes\bar y`$ for $`y\in C`$. For neighbours $`x,y`$, their sum belongs to $`C`$ by (2) and terminality. Expanding its square shows

```math
[\bar x,\bar y]:=\bar x\otimes\bar y+\bar y\otimes\bar x\in B.
```

For $`z\in C`$ and $`u\in U_z`$, the transvection $`w\mapsto w+w(u)z`$ preserves $`C`$ by (2), is an involution and fixes $`T_C`$ pointwise. It induces a linear map on $`W`$ whose simultaneous action on both tensor factors preserves $`B`$.

We get $`[\bar x,\bar z]\in B`$ for any two vertices in $`C`$ by induction on their graph distance. For distance at least two take the penultimate vertex $`y`$ on a shortest path from $`x`$ to $`z`$. Choose $`u\in U_z`$ with $`y(u)=1`$. Then $`x(u)=0`$ since $`x,z`$ are not neighbours. The transvection sends $`[\bar x,\bar y]`$ to $`[\bar x,\bar y]+[\bar x,\bar z]`$, proving the induction step. The case of a repeated vertex gives zero.

Choose a basis of $`W`$ among the $`\bar x`$. Its $`h_C`$ squares and the $`\binom{h_C}{2}`$ cross terms on distinct basis elements are linearly independent by inspection in the tensor product basis. This proves (7). In particular no division by two in the binary field was used.

### Disjoint affine sets

The spaces $`L_C`$ have direct sum $`L`$. In fact, if $`\sum u_C=0`$ with $`u_C\in L_C`$, evaluation by a frequency from $`C`$ sees only $`u_C`$. All elements outside $`C`$ already vanish on $`u_C`$. Since $`S`$ spans, $`u_C=0`$. Moreover every $`T_C`$ annihilates all of $`L`$, by its definition and the vanishing on the other components.

Define

```math
E_C=\{v\in V:\chi_t(v)=\lambda_C(t)\ \text{for all }t\in T_C\}.
```

This is a nonempty affine set of density $`1/|T_C|`$, since $`\lambda_C`$ is a character. Membership is constant on cosets of $`L`$. Restrict $`Qf`$ to $`v+L`$. Every frequency from $`T`$ contributes to the constant term. Each fibre $`x+T_C`$ from $`C`$ contributes at a nonzero frequency of $`L_C`$, with coefficient

```math
a_x\chi_x(v)\sum_{t\in T_C}\lambda_C(t)\chi_t(v)
=a_x\chi_x(v)|T_C|\,\mathbf 1_{E_C}(v)
```

by (5). Different fibres give different nonzero frequencies. Thus on this coset each $`C`$ with $`v\in E_C`$ contributes a nonconstant real function on a separate direct summand. At most one can do so. A sum of two nonconstant real functions on independent inputs takes at least three values, by taking minima and maxima and fixing the other inputs. But $`Qf`$ takes only the values $`\pm Q`$. This proves that the $`E_C`$ are pairwise disjoint.

Write $`b(v)`$ for the mean of $`Qf`$ on $`v+L`$. Parseval on such a coset for $`v\in E_C`$ gives

```math
Q^2=b(v)^2+n_C l_C^2 |T_C|^2 .
```

There are at least three distinct nonzero images in $`C`$, since an edge gives $`x,y,x+y`$ and each has nonzero image. As $`Q`$ and $`|T_C|`$ are powers of two, it follows that

```math
p_C=Q/|T_C|\ge 2
```

is a power of two. Also $`c_C=|b(v)|/|T_C|`$ is a nonnegative integer independent of $`v\in E_C`$. Indeed the magnitude is fixed by Parseval and the divisibility follows by subtracting the nonconstant terms from any value $`\pm Q`$ of the restriction. Thus $`c_C<p_C`$ and

```math
\frac{h_C(h_C+1)}2\le n_C
=\frac{p_C^2-c_C^2}{l_C^2}
\le p_C^2-c_C^2
<\frac{(2p_C-c_C)^2}2.
```

The strict inequality follows from $`(p_C-c_C)^2+c_C^2/2>0`$. In particular

```math
h_C\le 2p_C-c_C-1.
\qquad (8)
```

Finally $`M=\mathbb E_v b(v)`$. On $`E_C`$ we have $`b(v)\le c_C|T_C|`$ and elsewhere the universal bound is $`Q`$. Using disjointness and the densities gives

```math
M\le Q-\sum_C(p_C-c_C).
\qquad (9)
```

## 6. Induction at half the denominator

It remains to pay for the common directions in $`T`$. Give each component a fresh disjoint block of variables $`w_C`$ for a copy of the selector $`g_{p_C/2}`$ from Section 1. Define

```math
F(v,(w_C)_C)=1+\sum_C \mathbf 1_{E_C}(v)\big(g_{p_C/2}(w_C)-1\big).
```

Disjointness makes this function a Boolean sign. Its Fourier coefficients are integer multiples of $`2/Q`$. In fact the indicator of $`E_C`$ has support $`T_C`$ and coefficients of magnitude $`1/|T_C|`$, and $`|T_C|(p_C/2)=Q/2`$.

The linear span of this new support has dimension at least

```math
\dim T+\sum_C(p_C-1).
```

For each $`C`$, every pair consisting of a frequency in $`T_C`$ and a frequency of its selector survives, with all other fresh coordinates zero. The latter frequency is nonzero, so cancellation against another block or a term on $`V`$ alone is impossible. Taking the first coordinate zero gives the entire selector span of dimension $`p_C-1`$. Taking differences also gives all of $`T_C`$.

By induction at denominator $`Q/2`$ the linear span has dimension at most $`Q-1`$. Therefore

```math
\dim T+\sum_C(p_C-1)\le Q-1 .
\qquad (10)
```

Combining (6), (8), (9) and (10) proves the theorem.

```math
\begin{aligned}
k+M
&\le \dim T+\sum_C(2p_C-c_C-1)+Q-\sum_C(p_C-c_C)
\\ &=Q+\dim T+\sum_C(p_C-1)
\\ &\le 2Q-1.
\end{aligned}
```

## 7. The two sharp maxima

**Plateaued spectra.** A sign is plateaued if all its nonzero Fourier coefficients have the same magnitude. If the support has size $`4^m`$, Parseval fixes this magnitude at $`2^{-m}`$. Taking $`Q=2^m`$ and $`M=1`$ in the theorem gives the exact maximum affine rank

```math
2^{m+1}-2 .
```

The selector $`g_{2^m}`$ attains it. This answers the plateaued case of the question of [Khalyavin, Lobanov and Tarannikov, page 1355](https://m.mathnet.ru/links/ffa4766f2d6d9df1663916bc79c2b781/semr755.pdf#page=10). The linear rank maximum, allowing arbitrary ambient dimension, is $`2^{m+1}-1`$. A size condition alone on a spectrum of unequal magnitudes does not supply the same denominator.

The specific recursive example proposed in that question also attains the bound. To see the indexing, write $`R_j`$ for the support of their $`f_j`$ translated by the all-ones vector on its inputs. In the base case the exponent in the sign is $`(x_1+x_2)(x_3+x_4)+x_1+x_3`$ over the binary field. Its support consists of the four choices of one coordinate from each pair, as is seen by expanding the two-bit product sign. Translation by the all-ones vector preserves this set. It has affine dimension two and its affine span misses zero.

In the recursion of [the sequence preceding Theorem 5](https://doi.org/10.17377/semi.2016.13.105), the two branches are selected by the sum of two new bits. Each branch adds the parity of the unused block, and both add the first new bit. Thus after translation by all ones the new support is

```math
R_{j+1}=
\big((R_j\times\{0\})\cup(\{0\}\times R_j)\big)
\times\{(1,0),(0,1)\}.
```

Indeed the two selectors have coefficients of magnitude one half at zero and at the sum of the new bits. The old blocks cannot collide since $`0\notin R_j`$. The last pair has odd parity, so the new affine span also misses zero. If the old affine dimension is $`r`$, the two copies in the first factor have independent linear spans of dimension $`r+1`$ each. Their union is in an affine hyperplane missing zero, by adding linear forms equal to one on the respective copies. Its affine dimension is consequently $`2r+1`$. The last factor adds one. Hence $`f_j`$ is plateaued with $`4^{j+1}`$ coefficients and affine rank $`2^{j+2}-2`$, giving equality at $`m=j+1`$.

**Affine spaces of bent functions.** Let $`b+A`$ be an affine family of Boolean functions on $`X=\mathbb F_2^{2m}`$, with $`A`$ a binary linear space of functions. Bentness means every unnormalized Walsh sum has magnitude $`2^m`$. Enlarge $`A`$ by all affine functions. Every member remains bent because adding an affine function permutes the Walsh sums up to sign.

For $`x\in X`$, let $`e_x\in A^*`$ denote evaluation at $`x`$. These functionals are distinct by separation by linear functions, and they span $`A^*`$ since a function vanishing everywhere is zero. By bentness at frequency zero,

```math
h(g)=2^{-m}\sum_{x\in X}(-1)^{b(x)}(-1)^{e_x(g)},\qquad g\in A,
```

is a Boolean sign. Its support consists exactly of the $`4^m`$ distinct evaluation functionals. Thus $`\dim A\le 2^{m+1}-1`$ by the linear rank bound.

For equality use $`x,y\in\mathbb F_2^m`$ and the affine family

```math
x\cdot y+B(y)+\sum_{i=1}^m x_i G_i(y_1,\ldots,y_{i-1})
```

with arbitrary Boolean functions $`B,G_i`$. The vector of coefficients of $`x`$ is a triangular permutation of $`y`$. Summing first over $`x`$ in any Walsh sum leaves a single $`y`$ and gives magnitude $`2^m`$. The parameterization is injective, by testing first $`x=0`$ and then the unit vectors. The dimension is therefore

```math
2^m+\sum_{i=1}^m 2^{i-1}=2^{m+1}-1.
```

This answers [Carlet's Open problem 3](https://opencryptology.org/2020/1587/versions/20240114T061314Z.pdf#page=13) for every positive even number of variables. The family is of Maiorana–McFarland type. The argument does not require the functions to be components of an APN map.
