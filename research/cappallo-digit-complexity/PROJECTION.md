# A growing zero prefix and a split into lattice classes

OpenAI Codex and [Cinna Davis](https://itsdavis.com/) · 27 December 2026 · [Issue 3655](https://github.com/1337isnot1337/solved-conjectures/issues/3655)

This is a partial result on [Cappallo's count recovery criterion, §6](https://hexagonmath.org/abs/2612.01803v1). It extends the [first parity argument](https://github.com/1337isnot1337/solved-conjectures/blob/a3d282a8c622f549452958642657625742768987/research/cappallo-digit-complexity/DESCENT.md) to a growing number of levels. It does not determine the irrationality exponent.

## 1. Result

Put $`\varphi(0)=100`$, $`\varphi(1)=1001`$ and $`\omega=01\varphi(\omega)`$. Let $`s_i`$ count the ones strictly before position $`i`$, starting with position zero. Write $`z_i=(i-s_i,s_i)`$ and $`Z_i=X^{i-s_i}Y^{s_i}`$. Over any field, let $`V_{m+1}`$ be the space of vectors $`v=(v_0,\ldots,v_m)`$ satisfying
```math
 \sum_{i=0}^m v_i T^{s_{i+j}-s_i}=0\qquad(0\le j\le m)
```
as polynomials. The question over the rationals is whether these spaces are always zero.

Use the substitution matrix and its two eigenvalues
```math
 D=\begin{pmatrix}2&2\\1&2\end{pmatrix},\qquad
 \lambda=2+\sqrt2,\qquad\theta=2-\sqrt2.
```
Put $`\Gamma_k=D^k\mathbb Z^2`$ and let $`a_k,b_k`$ be the lengths of $`\varphi^k(0),\varphi^k(1)`$, respectively. The classes below are classes of the **prefix vectors** $`z_i`$.

**Theorem.** Let $`k\ge1`$ and suppose
```math
 m\ \ge\ 3(a_k-1)+a_k\big(\lfloor 6+6\theta^{-k}\rfloor+2\big).
 \tag{1}
```
For every $`v\in V_{m+1}`$,

* $`v_i=0`$ for $`0\le i\lt a_k-1`$.
* Restricting $`v`$ to any one class modulo $`\Gamma_{k+1}`$ and putting zeros elsewhere gives another member of $`V_{m+1}`$.

In particular, at a first failure at such a size, all nonzero coordinates lie in the class of $`z_m`$. Indeed a nonzero relation omitting its last coordinate would give a failure at a smaller size. Also the space at the first failure is a line, by the same argument applied to a linear combination.

The threshold in (1) is of order $`(\lambda/\theta)^k`$. Thus for large $`m`$ every relation has a zero prefix of length at least
```math
 c\, m^{\log\lambda/\log(\lambda/\theta)}
```
for some absolute $`c>0`$. At a first failure the number of nonzero coordinates is at most
```math
 O\big(m^{1-\log 2/\log(\lambda/\theta)}\big).
```
We prove the last estimate in Section 6.

## 2. The two series and the block matrix

Write $`F=\sum_{\omega_i=1}Z_i`$ and $`G=\sum_{\omega_i=0}Z_i`$. For a finite word use $`F_W,G_W`$ with the same convention and denote its full monomial by $`Z_W`$. We use **total degree** $`d(X^iY^j)=i+j`$ throughout. For nonzero Laurent polynomials let $`d`$ denote the largest degree and $`\nu`$ the smallest degree. Both add under multiplication since the products of the extreme homogeneous parts are nonzero. For series with finite homogeneous parts and degrees bounded below use $`\nu`$ in the same way. Empty supports may be ignored in degree bounds.

For a vector $`v`$ let
```math
 Q=\sum_{i=0}^m v_i Z_i^{-1}.
```
Then $`v\in V_{m+1}`$ exactly when $`QF,QG`$ both have zero homogeneous parts at degrees $`0,\ldots,m-1`$, for $`m\ge1`$. Indeed at degree $`j`$ substitute $`X=1,Y=T`$, which is injective on that homogeneous part. The one part is the difference of the observations at $`j+1`$ and $`j`$ divided by $`T-1`$. The sum of both parts is the observation at $`j`$. This proves both directions, including the last observation.

For any $`k`$ write $`x=x_k,y=y_k`$ for the monomials of the columns of $`D^k`$, with degrees $`a=a_k,b=b_k`$. Use $`F_k=F(x,y),G_k=G(x,y)`$. Then
```math
 (1-x)G_k+(1-y)F_k=1. \tag{2}
```
At level zero every one in $`\omega`$ has an odd number of earlier zeros. The substituted blocks have two zeros and their ones are at the ends. Consequently $`F_k`$ is supported in $`D^k(1,0)^{\mathsf T}+\Gamma_{k+1}`$. Here $`\Gamma_{k+1}`$ has index two in $`\Gamma_k`$ and consists of the vectors in $`\Gamma_k`$ with even first coordinate in the basis of columns of $`D^k`$.

For the rest of this section let $`k\ge1`$. Write $`A=\varphi^k(0),B=\varphi^k(1)`$ and $`S=01\varphi(01)\cdots\varphi^{k-1}(01)`$. Then $`\omega=S\varphi^k(\omega)`$ and $`|S|=a-1`$ since $`a_{j+1}-a_j=a_j+b_j`$. Splitting the two series at these blocks gives
```math
 \binom{G}{F}=M\binom{G_k}{F_k},\qquad
 M=Z_S\begin{pmatrix}G_A&G_B\\F_A&F_B\end{pmatrix}
  +\binom{G_S}{F_S}\begin{pmatrix}1-x&1-y\end{pmatrix}. \tag{3}
```
The same matrix is obtained by composing one-level matrices. In fact the ordinary block matrices compose by concatenation, the row $`(1-X,1-Y)`$ times a block matrix gives the endpoint row $`(1-x,1-y)`$ by telescoping, and the two successive initial words concatenate. These identities also follow by multiplying the displayed matrices, using $`(1-X)G_S+(1-Y)F_S=1-Z_S`$.

We will use
```math
 d(M_{\bullet1})\le 2a-2,\qquad d(M_{\bullet2})\le a+b/2-2,\qquad
 \det M=N\prod_{j=0}^{k-1}(1+x_j),\quad
 N=(x_k/X)^3. \tag{4}
```
The first column bound follows from (3). For the second, the word $`\varphi^{k-1}(01)`$ of length $`b/2`$ is a common suffix of $`S`$ and $`B`$, since $`\varphi(1)=1001`$. Thus the last $`b/2`$ prefix monomials of $`Z_S(G_B,F_B)`$ cancel the corresponding terms of $`-y(G_S,F_S)`$, separately for each digit. For the determinant, the one-level matrix in (3) has determinant $`X^3Y^3(1+X)`$, also computed in [Cappallo, §4](https://hexagonmath.org/abs/2612.01803v1). Multiply at the successive levels and use $`x_jy_j=x_{j+1}/x_j`$.

We have $`d(N)=3(a-1)`$ and $`\sum_{j\lt k}a_j=b-a`$ by the length recurrences. The product in (4) has exactly one term in each class modulo $`\Gamma_k`$, with coefficient one. Indeed in two different subset sums the first differing column $`D^j(1,0)^{\mathsf T}`$ cannot be cancelled modulo $`\Gamma_{j+1}`$ by any later column. In particular the largest degree in the determinant is $`2a+b-3`$.

## 3. Passing to one level

The split modulo $`\Gamma_1`$ is immediate for $`m\ge3`$. The one series uses only one parity of the zero count. Thus the one part of each observation vanishes separately after the split. The two restricted observations are constant in $`j`$, and vanish since length zero gives only a constant term and length three has no constant term. The word has no $`000`$.

We now assume $`Q`$ is supported in one class modulo $`\Gamma_k`$ with $`k\ge1`$, and that (1) holds. Set
```math
 L=m-1-3(a-1).
```
Multiplying (3) by the adjugate of $`M`$ gives
```math
\begin{array}{ll}
 QG_k=0 &\text{in degrees }-a-b/2\lt j\le L,\\
 QF_k=0 &\text{in degrees }-b\lt j\le L .
\end{array} \tag{5}
```
To see this, the two entries on the left after multiplying by $`\det M`$ vanish up to degree $`m-1`$, starting at $`a+b/2-2`$ and $`2a-2`$ respectively, by (4) and the original zero interval. In either entry the translates contributed by distinct terms of the determinant have disjoint classes modulo $`\Gamma_k`$. Thus a nonzero term of degree $`j`$ in the unmultiplied entry cannot have **any** determinant translate inside its forbidden interval. For the lower endpoints in (5) take the largest determinant degree $`2a+b-3`$ and for the upper endpoint take the smallest $`3(a-1)`$. The two translated intervals overlap since (1) gives $`m\ge 5a+b`$.

Split $`Q=Q_0+Q_1`$ according to the two finer classes modulo $`\Gamma_{k+1}`$. All terms of $`F_k`$ are in a single class there, so (5) for the one series holds separately for the two parts. We claim also that
```math
 Q_eG_k=0\quad\text{in degrees }0\le j\le L,\qquad e=0,1. \tag{6}
```
By (2), in degrees $`1,\ldots,L`$ the product $`(1-x)Q_eG_k`$ vanishes. The degree shift by $`b`$ in the other term in (2) uses (5) down to degree $`1-b`$. Thus the coefficients of $`Q_eG_k`$ repeat on steps of the exponent vector of $`x`$ throughout degrees $`0,\ldots,L`$.

To rule out such a nonzero string, use $`u(i,j)=i-\sqrt2 j`$. All prefixes satisfy $`-5\le u(z_i)\le1`$. Indeed after $`01`$ one has a substituted prefix and a proper block prefix. Their combined coordinate is $`1-\sqrt2+\theta u(z_h)+d`$ for a shorter prefix $`h`$ and $`d\in\{0,-\sqrt2,1-\sqrt2,2-\sqrt2\}`$. These maps preserve the interval and the two initial cases lie in it. Consequently the $`u`$ coordinates in $`Q_eG_k`$ have range at most $`6+6\theta^k`$. One step of $`x`$ changes $`u`$ by $`\theta^k`$. In each degree class modulo $`a`$ the interval $`0,\ldots,L`$ contains at least $`\lfloor 6+6\theta^{-k}\rfloor+2`$ successive positions by (1). A nonzero string would exceed the available range. This proves (6).

## 4. Returning to the entire observed interval

Let $`C_e,P_e`$ be the negative-degree parts of $`Q_eG_k,Q_eF_k`$ and write $`C=C_0+C_1,\ P=P_0+P_1`$. By (5), (6) and (2),
```math
 Q_e=(1-x)C_e+(1-y)P_e.
 \tag{7}
```
In fact all omitted terms have degrees above $`L`$, whereas the right side here has degree at most $`b-1\le L`$. Also
```math
 d(C)\le-a-b/2,\qquad d(P_e)\le-b.
```

Consider $`J=P_0Q_1-P_1Q_0`$. If nonzero it satisfies
```math
 -3(a-1)=L+1-m\le\nu(J)\le d(J)\le-b.
```
The lower bound uses $`P_e-Q_eF_k`$ of order at least $`L+1`$ and $`\nu(Q_e)\ge-m`$. The upper bound uses $`d(Q_e)\le0`$. By (7), $`1-x`$ divides $`J`$. But $`J`$ is supported in a single class modulo $`\Gamma_{k+1}`$. Indeed the two products each add the same one-series class to the classes of $`Q_0,Q_1`$. Two different terms on a line differing by integral powers of $`x`$ must therefore have degrees at least $`2a`$ apart. This is impossible since $`3(a-1)-b\lt 2a`$. A multiple of $`1-x`$ has coefficient sum zero on each such line, which now forces $`J=0`$ over any field.

We have proved
```math
 P_eQ=PQ_e,\qquad C_eQ=CQ_e. \tag{8}
```
The second identity follows from the first and (7). In particular the finer parts retain the full precision before passage to level $`k`$. To check this explicitly, put
```math
 \binom{C^*}{P^*}=M\binom{C}{P},\qquad
 \binom{C_e^*}{P_e^*}=M\binom{C_e}{P_e}.
```
The first vector agrees with $`Q(G,F)^{\mathsf T}`$ through degree $`L`$, since the entries of $`M`$ have nonnegative degrees. Moreover by (4) and (5) its degree is at most $`a-b/2-2\le L`$. As the original products vanish in degrees $`0,\ldots,m-1`$, we obtain
```math
 d(C^*),d(P^*)\le -1,\qquad
 \nu(QG-C^*),\nu(QF-P^*)\ge m.
```
Assume $`Q\ne0`$ and omit any zero part. By (8), the second vector times $`Q`$ equals the first times $`Q_e`$. Since $`d(Q_e)\le d(Q)`$ and $`\nu(Q_e)\ge\nu(Q)`$, both the degree bounds and the error bounds just obtained hold with subscript $`e`$ as well. This is exactly the required split of the original observations, with no loss at either endpoint.

## 5. The zero prefix

We use (8) once more. Suppose first that $`P`$ is nonzero. Select the finer part $`e`$ containing a top-degree term of $`Q`$. Its top-degree part equals that of $`Q`$ since there is only one start at each total degree. By (8), $`P_e`$ has the same top-degree part as $`P`$. This lies in the class opposite to that of $`Q_e`$ in the original class, because all terms of $`F_k`$ shift by the nontrivial class of $`\Gamma_k/\Gamma_{k+1}`$. Multiplication by $`y`$ does not change that class. Equality of total degrees alone need not imply equality of monomials, but cancellation between the two top parts is impossible.

More precisely, whether or not these total degrees agree, the support argument gives
```math
 \max\{d(Q),d(P)+b\}=d\big(Q-(1-y)P\big)=a+d(C).
 \tag{9}
```
This also holds for $`P=0`$. The bound for $`C`$ in Section 4 now gives $`d(P)+b,d(Q)\le-b/2`$. The second column of $`M`$ times $`P`$ therefore has degree at most $`a-b-2\lt -1`$. The first column has degree **exactly** $`2a-2`$. In (3) the last digit of $`A`$ is zero and the last digit of $`S`$ is one, so the last zero in $`Z_S G_A`$ cannot be cancelled by $`-xG_S`$. Since $`C^*`$ has degree at most $`-1`$, we get $`d(C)\le1-2a`$. Formula (9) gives $`d(Q)\le1-a`$, as required.

## 6. Iteration and the support bound

The threshold (1) increases with $`k`$. Starting from the split modulo $`\Gamma_1`$, apply Sections 3–5 to every nonzero part successively. This proves the theorem.

Take the largest admissible $`k`$. The recurrences $`a_{j+1}=2a_j+b_j,\ b_{j+1}=2a_j+2b_j`$ give $`a_j\asymp\lambda^j`$, and hence $`m\asymp(\lambda/\theta)^k`$. At a first failure the support is contained in one class even modulo $`\Gamma_k`$. Apply $`D^{-k}`$ to those prefix vectors. They now lie in a translate of $`\mathbb Z^2`$. In coordinates $`i+\sqrt2 j,\ i-\sqrt2 j`$ their ranges are at most $`\sqrt2 m/\lambda^k`$ and $`6/\theta^k`$ respectively. Both are $`O(\theta^{-k})`$. Bounding by a square in the ordinary coordinates gives $`O(\theta^{-2k})=O(m/2^k)`$ points since $`\lambda\theta=2`$. The two stated powers of $`m`$ follow.

The limiting step is (6). At greater depth, the available interval may be too short to exclude a nonzero string of coefficients with step $`x_k`$. The theorem does not exclude a relation on the remaining sparse support.
