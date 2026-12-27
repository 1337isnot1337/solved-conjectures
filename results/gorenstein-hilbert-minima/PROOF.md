# Minimum entries of Gorenstein Hilbert functions over every field

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3260](https://github.com/1337isnot1337/solved-conjectures/issues/3260)

[Migliore, Nagel and Zanello, Question 12](https://arxiv.org/pdf/math/0609414v3#page=7) ask when their lower bound on the degree two entry is sharp. We give a finite binomial test for every codimension and socle degree. More generally, the least possible value of any one entry in the first half, given any one earlier entry, is independent of the field.

[The earlier projection theorem R401](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) proves these minima and more in characteristic zero and characteristic greater than the socle degree. We use its numerical description of a drop and its construction. The problem in small characteristic is necessity. We replace the pencil of powers and its Taylor coefficients by a subspace of maximal dimension loss and a linear form with noncommuting coefficients. The quotient by that form is a module. Its standard monomials suffice.

## 1. The answer

Work with standard graded commutative Artinian Gorenstein algebras $`A`$ over a field $`k`$. Write $`e`$ for the socle degree and $`h_l=\dim_k A_l`$. Set

```math
 1\le i\lt j\le\lfloor e/2\rfloor,\qquad h_i=n\ge1,
 \qquad D=e-i,\quad t=j-i,\quad m=e-j+1=D-t+1.
```

No entry other than $`h_i`$ is prescribed.

For $`l\ge1`$ let $`F_l(a)`$ denote Macaulay growth. In the greedy $`l`$-binomial expansion of $`a`$, replace each $`\binom uv`$ by $`\binom{u+1}{v+1}`$ and sum. Set $`F_l(0)=0`$. Write $`F_{l,r}`$ for iteration from degree $`l`$ to degree $`r`$, with $`F_{l,l}`$ the identity. For each $`s\ge1`$ define

```math
\begin{aligned}
 b_0(s)&=1,\qquad
 b_l(s)=\min\{a\ge1:F_{l,m}(a)\ge s\}\quad(1\le l\le m),
 \\ P(s)&=\sum_{l=0}^{m-1} b_l(s)+\sum_{l=0}^i b_l(s),
 \qquad Q(s)=\sum_{l=i+1}^j b_l(s),
 \\ T(s)&=\min\left\{n-P(s),\ \sum_{l=m}^D F_{m,l}(s)\right\}.
\end{aligned}
```

**Theorem.** Over every field the least possible $`h_j`$ is

```math
 \boxed{n-\max\big(\{0\}\cup\{T(s)-Q(s):1\le s\le n,\ T(s)\ge s\}\big).} \tag{1}
```

For example the test in [Question 12](https://arxiv.org/pdf/math/0609414v3#page=7) works as follows. Put $`i=1`$, $`j=2`$, $`n=r\ge2`$, $`e\ge4`$, so $`m=D=e-1`$. Write $`r=\sum_a\binom{u_a}{a}`$ in the greedy $`D`$-binomial expansion. The lower bound in [Theorem 4](https://arxiv.org/pdf/math/0609414v3#page=3) is

```math
 L=\sum_a\left(\binom{u_a-1}{a-1}+
                  \binom{u_a-e+2}{a-e+3}\right),
```

with a binomial zero if the lower index is negative or exceeds the upper index. If $`L=r`$ the bound is sharp. Otherwise take the first $`1\le s\le r`$ such that $`s-b_2(s)\ge r-L`$. If none exists the bound is strict. If one exists, the answer is

```math
 \boxed{L\text{ is sharp if and only if }s+\sum_{l=0}^{D-1}b_l(s)+1+b_1(s)\le r.} \tag{2}
```

Indeed $`T(s)\ge s`$ now means $`P(s)+s\le r`$ and gives $`T(s)=s`$. The cost $`P(s)+s`$ is increasing. The original lower bound applies here by (1), since the minimum equals its value in characteristic zero, where one may use an infinite field. Thus attaining a drop at least $`r-L`$ is exactly sharpness. This is the adjacent threshold in [R401, §7](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) applied without any characteristic restriction. For a drop of one the first $`s`$ is $`4`$, with $`b_l(4)=\min(l+1,4)`$ and cost $`4e-3`$. Thus at $`e=4`$ the pair $`r=10,L=9`$ fails, whereas $`r=13,L=12`$ succeeds.

## 2. A square-zero subspace

Suppose $`\delta=n-h_j>0`$. All products of subspaces below denote linear spans. For $`U\subseteq A_i`$ set $`d(U)=\dim U-\dim A_t U`$. Choose $`W`$ of smallest dimension among the maximizers, and write $`\Delta=d(W)`$. Since $`A`$ is generated in degree one, $`\Delta\ge d(A_i)=\delta`$.

**Claim.** $`W^2=0`$.

For each $`a\in A_{e-i-j}`$ use the pairing

```math
 W\times A_t W\longrightarrow A_e\simeq k,\qquad (w,v)\longmapsto awv.
```

Its two radicals $`K\subseteq W`$ and $`H\subseteq A_t W`$ have equal codimension in their respective spaces. Also $`A_t K\subseteq H`$, since $`aw(uv')=av'(uw)`$ for $`u\in A_t`$, $`v'\in K`$ and $`w\in W`$. Therefore

```math
 d(K)\ge\dim K-\dim H=\Delta.
```

Minimality forces $`K=W`$. As $`a`$ varies, we get $`W^2 A_{e-2i}=0`$, because $`A_{e-i-j}A_t=A_{e-2i}`$. Perfect pairing proves the claim.

Let $`J`$ be the annihilator of $`W`$, $`B=A/J`$ and $`c_l=\dim B_l`$. Multiplication gives

```math
 B_l^*\simeq A_{D-l}W\subseteq A_{e-l}
 \qquad(0\le l\le D). \tag{3}
```

Indeed the orthogonal complement of the right side in $`A_l`$ is $`J_l`$, by perfect pairing in degrees $`i+l,D-l`$. In particular $`B_D^*=W`$ and $`B_{D-t}^*=A_tW`$. Every nonzero homogeneous element of $`B`$ has a nonzero multiple in $`B_D`$, by (3), and $`B_l=0`$ for $`l>D`$.

From $`W\subseteq J_i`$ we get $`c_D+c_i\le n`$. Applying maximality to $`J_i`$ and using $`A_tJ_i\subseteq J_j`$ gives

```math
 \Delta=c_D-c_{D-t}\ \ge\ d(J_i)\ \ge\
      (n-c_i)-(h_j-c_j)=\delta+c_j-c_i. \tag{4}
```

## 3. Multiplication does not decrease dimension

We prove

```math
 \dim B_1 U\ge\dim U\quad\text{for all } U\subseteq B_l,\qquad 0\le l\le D-t. \tag{5}
```

First take $`Y\subseteq B_{D-t}`$ and let $`W'\subseteq W=B_D^*`$ be the annihilator of $`B_tY`$ under (3). The image $`A_tW'`$ lies in the annihilator of $`Y`$ in $`B_{D-t}^*`$. Hence

```math
 \Delta\ \ge\ d(W')\ \ge\
      c_D-\dim B_tY-(c_{D-t}-\dim Y)
      =\Delta+\dim Y-\dim B_tY .
```

Thus $`\dim B_tY\ge\dim Y`$.

We reduce the multiplier degree to one at this same level. Write $`V=B_1`$. If (5) fails at $`D-t`$, choose $`U\subseteq B_{D-t}`$ maximizing $`\lambda(U)=\dim U-\dim VU`$, with positive maximum. For every subspace $`U'\subseteq U`$ one has

```math
 \dim VU-\dim VU'\le\dim U-\dim U'. \tag{6}
```

For any homogeneous subspace $`R`$ of multipliers, we have $`\dim RVU\le\dim RU`$. To see this, adjoin basis elements $`a`$ of $`R`$ successively. If the elements already used span $`R'`$, put $`U'=\{u\in U:au\in R'U\}`$. The increment in $`\dim R'U`$ is $`\dim U-\dim U'`$. The increment in $`\dim R'VU`$ is at most $`\dim VU-\dim VU'`$, since $`aVU'\subseteq R'VU`$. Now sum (6). Taking $`R=B_{s-1}`$ for $`2\le s\le t`$ gives

```math
 \dim B_tU\le\dim VU\lt\dim U,
```

a contradiction, also when $`t=1`$.

Finally, suppose (5) fails at a smaller $`l`$. Take a maximizer $`U\subseteq B_l`$ of $`\lambda`$ of smallest dimension. Choose $`a\in B_{D-t-l}`$ with $`aU\ne0`$, possible since a nonzero element of $`U`$ has a nonzero multiple in $`B_D`$. Let $`K`$ be the kernel on $`U`$ of multiplication by $`a`$. Then $`K`$ is proper and $`VK`$ lies in the kernel on $`VU`$. It follows that

```math
 \dim aU-\dim VaU\ge \lambda(U)-\lambda(K)>0,
```

contradicting (5) at $`D-t`$.

## 4. A quotient over a division ring

Take a basis $`v_1,\ldots,v_b`$ of $`B_1`$. Let $`E`$ be the free skew field over $`k`$ on $`z_1,\ldots,z_b`$. For a family of $`q\times p`$ matrices $`M_a`$ over $`k`$ we use the following consequence of [Fortin and Reutenauer, Theorem 1](https://www.mat.univie.ac.at/~slc/s/s52reut.pdf#page=4).

> If $`\dim\sum_a M_a U\ge\dim U`$ for every subspace $`U\subseteq k^p`$, then $`\sum_a z_a M_a`$ has full column rank over $`E`$.

Indeed $`q\ge p`$ by taking the whole source. If the rank is $`r\lt p`$, the theorem gives changes of bases over $`k`$ putting a common zero block of size $`(q-u)\times(p-v)`$ in the matrices, where $`u+v=r`$. The corresponding $`p-v`$ source vectors span a subspace sent into a space of dimension $`u\lt p-v`$, a contradiction.

Form $`B_E=B\otimes_k E`$ with $`B`$ commuting with $`E`$. Put $`\ell=\sum_a v_a\otimes z_a`$ and take the graded right module

```math
 C=B_E/\ell B_E,\qquad x_l=\dim_E C_l .
```

Left multiplication by $`\ell`$ is right $`E`$-linear. From $`l`$ to $`l+1`$ its matrix is exactly the linear matrix above for the multiplications by $`v_a`$. By (5) it is injective for $`0\le l\le D-t`$. With $`c_{-1}=0`$ this gives

```math
 x_l=c_l-c_{l-1}\quad(0\le l\le m),\qquad
 x_l\ge c_l-c_{l-1}\quad(l>m). \tag{7}
```

The $`x_l`$ count a finite collection of ordinary commuting monomials closed under divisors. Indeed $`C`$ is a quotient of $`E[X_1,\ldots,X_b]`$, with central variables, by a homogeneous right ideal. Order the monomials by any graded monomial order. The leading monomials of that ideal are closed under multiplication by monomials, by right multiplication and centrality. In each degree the remaining monomials are a right $`E`$-basis of the quotient. A nonzero dependence would have a forbidden leading monomial, and one eliminates a leading term using the inverse of its coefficient on the right. Thus no commutative specialization of the $`z_a`$ is required.

By (7), $`\sum_{l=m}^D x_l\ge c_D-c_{m-1}=\Delta`$. Delete maximal monomials in degrees at least $`m`$ until exactly $`\Delta`$ such monomials remain. No lower count changes. Keep the notation $`x_l`$ for the resulting counts. Since $`j\le m-1`$, (4) gives both inequalities

```math
 \sum_{l=0}^D x_l+\sum_{l=0}^i x_l=c_D+c_i\le n,\qquad
 \sum_{l=m}^D x_l-\sum_{l=i+1}^j x_l
       =\Delta-c_j+c_i\ge\delta . \tag{8}
```

These are the two numerical constraints in [R401, §3](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). We have obtained them in arbitrary characteristic.

## 5. Computing and realizing the minimum

We use Macaulay’s characterization of monomial counts. A finite nonnegative integer sequence beginning with $`x_0=1`$ is realized by monomials closed under divisors precisely when $`x_{l+1}\le F_l(x_l)`$ for every $`l\ge1`$, with zeros appended. Equivalently, one may take the first $`x_l`$ monomials in colex order in each degree. See [Migliore, Nagel and Zanello, Theorem 2](https://arxiv.org/pdf/math/0609414v3#page=3) for the growth bound and [R401, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) for the colex count.

Given (8), put $`s=x_m`$, positive since $`\Delta>0`$. Then $`x_l\ge b_l(s)`$ for $`l\le m`$ and $`x_l\le F_{m,l}(s)`$ for $`l\ge m`$. The total from $`m`$ up is at most $`T(s)`$, by both the cost in (8) and the growth bound. Therefore $`s\le T(s)`$ and $`\delta\le T(s)-Q(s)`$. This proves the lower bound in (1).

Conversely, for each allowed $`s`$ use the counts $`b_l(s)`$ through degree $`m`$ and $`F_{m,l}(s)`$ thereafter up to $`D`$. These meet the growth bounds since $`F_l(b_l(s))\ge b_{l+1}(s)`$ for $`1\le l\lt m`$ by definition and monotonicity. Starting with their monomials, delete maximal elements of degree greater than $`m`$ until the number of monomials of degree at least $`m`$ is $`T(s)`$. This is possible since $`T(s)\ge s`$. Denote the resulting collection by $`\mathcal O`$ and its counts by $`x_l`$. Write

```math
 C_a=\sum_{l=0}^a x_l,\qquad w=n-C_D-C_i=n-P(s)-T(s)\ge0 .
```

Adjoin a homogenizing variable $`y`$, one variable $`z_T`$ for each $`T\in\mathcal O`$, and $`w`$ variables $`u_1,\ldots,u_w`$, all distinct and new. In the polynomial ring $`S`$ on these and the original variables, define a functional $`\phi:S_e\to k`$ by giving value one to

```math
 z_T y^{e-1-\deg T}T\quad(T\in\mathcal O),\qquad u_a^e\quad(1\le a\le w)
```

and zero to all other monomials. Quotient $`S`$ in degree $`r`$ by the left kernel of $`\phi(fg)`$ on $`S_r\times S_{e-r}`$, killing degrees above $`e`$. These kernels form an ideal by associativity. The quotient has one-dimensional top and perfect pairings, so it is Gorenstein. This is the construction of [R401, §5](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) written with a coefficient functional to avoid factorials.

For $`i\le r\le D`$ the rank of the pairing is

```math
 h_r=C_r+C_{e-r}+w. \tag{9}
```

Indeed, a degree $`r`$ row monomial on the original variables and $`y`$ has a nonzero entry exactly when its specialization at $`y=1`$ belongs to $`\mathcal O`$. Necessity follows by divisibility, and sufficiency by taking that specialization as $`T`$. These $`C_r`$ rows have pairwise disjoint supports, since a column containing $`z_T`$ determines the whole product and hence its complementary row. Transposing gives rank $`C_{e-r}`$ on the other block with one $`z_T`$ in the row. The two blocks use disjoint row and column sets. The pure powers add $`w`$ separate entries and every other entry vanishes.

In particular $`h_i=n`$ and $`h_i-h_j=T(s)-Q(s)`$. The value zero for the drop comes from a functional supported on $`n`$ pure powers alone. This proves (1) and (2).
