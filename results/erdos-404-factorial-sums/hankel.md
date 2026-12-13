# Short consecutive products cover every residue

This is the main estimate for [factorial subsums](fixed-start.md). All logarithms are natural unless a base is shown. Put $`R_0(X)=1`$ and

```math
 R_j(X)=X(X+1)\cdots(X+j-1)\qquad(j\ge1).
```

**Theorem.** There is an absolute constant $`C`$ with the following property. Let $`q\ge3`$ and let $`u_0,\ldots,u_{N-1}`$ be units modulo $`q`$ satisfying

```math
 u_{j+1}\equiv (a+j)u_j\pmod q\qquad(0\le j\lt N-1)
```

for some integer $`a`$. If

```math
 N\ge\exp\big(C\sqrt{\log q\,\log\log q}\big),
```

the subset sums of these $`N`$ terms cover $`\mathbb Z/q\mathbb Z`$. The length bound is $`q^{o(1)}`$. The number of summands is allowed to vary.

The same estimate holds for any consecutive segment, by changing $`a`$ and the initial unit. The proof first rules out long strings of very small representatives. It then applies this to each nonzero Fourier frequency.

## 1. A bound on runs of small representatives

Fix an integer $`d\ge1`$ and set

```math
 B=(3d)^{3d},\qquad
 \rho=\frac{q^{-1/(d+1)}}{2(d+1)B},\qquad
 L=3d+d(4d+1)(1+\log_2 q).
```

**Lemma.** Suppose nonzero integers $`y_0,\ldots,y_{H-1}`$ satisfy $`y_{j+1}\equiv(a+j)y_j\bmod q`$ and $`|y_j|\le\rho q`$ for all indices. Then $`H\le L`$. There is no coprimality requirement in this lemma.

### Small minors vanish

Assume $`H>3d`$. For each $`i`$ with $`0\le i<H-3d`$ define a rational linear functional on polynomials of degree at most $`3d`$ by

```math
 \ell_i(R_j)=y_{i+j},\qquad 0\le j\le3d .
```

This is possible because the rising factorials are a monic basis. The moments $`m_{i,k}=\ell_i(X^k)`$ are integers satisfying

```math
 m_{i,k}\equiv y_i(a+i)^k\pmod q,\qquad
 |m_{i,k}|\le B\rho q.
```

Indeed $`y_{i+j}\equiv y_iR_j(a+i)\bmod q`$. Also $`X R_j=R_{j+1}-jR_j`$, so each multiplication by $`X`$ up to degree $`3d`$ increases the sum of absolute coefficients in this basis by at most $`3d`$.

Consider the matrix $`(m_{i,h+j})_{0\le h\le 2d,\,0\le j\le d}`$. Every maximal minor is divisible by $`q^d`$. Subtract $`(a+i)^j`$ times the first column from column $`j`$ for each $`j>0`$. All entries of these $`d`$ columns are then divisible by $`q`$. On the other hand the absolute value of the original minor is at most

```math
 (d+1)!(B\rho q)^{d+1}
   =\frac{(d+1)!}{(2(d+1))^{d+1}}q^d\lt q^d .
```

Every maximal minor therefore vanishes over the integers.

### The local recurrences agree on overlaps

The matrix has a nonzero rational null vector. Normalize its last nonzero coordinate to one and write $`Q`$ for the corresponding monic polynomial, of degree $`r\le d`$. We have $`\ell_i(X^h Q)=0`$ for $`0\le h\le 2d`$. Also $`r\ge1`$ since $`\ell_i(1)=y_i\ne0`$.

Use the monic recurrence defined by $`Q`$ to extend the first $`r`$ moments indefinitely, obtaining a linear functional $`\Lambda_i`$ on $`\mathbb Q[X]`$ with $`\Lambda_i(QP)=0`$ for every polynomial $`P`$. It agrees with $`\ell_i`$ at least through degree $`2d`$, by the null-vector equations.

Two such infinite moment sequences, each satisfying a monic recurrence of order at most $`d`$, agree everywhere if they agree in their first $`2d`$ terms. Their difference satisfies the recurrence given by the product of the two polynomials, of order at most $`2d`$. In particular the extension is unique in this class.

For consecutive valid starts, we have the exact identity

```math
 \Lambda_{i+1}(P)=\Lambda_i\big(XP(X+1)\big)
 \quad(P\in\mathbb Q[X]).
```

Indeed, the right side as a functional of $`P`$ is annihilated by $`Q(X-1)`$, in the sense that it vanishes on multiples of this polynomial. On $`R_0,\ldots,R_{2d-1}`$ it agrees with the left side by $`XR_j(X+1)=R_{j+1}(X)`$. Apply uniqueness. This step only uses the initial moments where agreement with the finite data was proved.

### Growth of the determinants

Let $`Q_i`$ be the least-degree monic annihilating polynomial of $`\Lambda_i`$ and $`r_i`$ its degree. Such a polynomial is unique by subtraction and $`1\le r_i\le d`$. By the shift identity the degrees never increase, and if $`r_i=r_{i+1}`$ then $`Q_{i+1}(X)=Q_i(X-1)`$.

On a consecutive stretch of constant degree $`r`$ consider

```math
 D_i=\det\big(\Lambda_i(X^{h+j})\big)_{0\le h,j\lt r}.
```

This determinant is nonzero. A dependence between columns would give a nonzero polynomial $`A`$ of degree less than $`r`$ with $`\Lambda_i(X^h A)=0`$ for $`0\le h<r`$. Those first $`r`$ zeros force all subsequent ones by the recurrence $`Q_i`$. This contradicts minimality. Using the same column operations and size bound as before, now on the first $`r`$ rows and columns, gives

```math
 q^{r-1}\le |D_i|\le r!(B\rho q)^r\le q^r .
```

These entries are actual integer moments since their degrees are at most $`2d-2`$.

For each transition inside the stretch,

```math
 D_{i+1}=(-1)^r Q_i(0)D_i .
```

To see this, the shift identity gives the pairing $`(P,S)\mapsto\Lambda_i(X P S)`$ in the basis $`1,X+1,\ldots,(X+1)^{r-1}`$. The change of basis has determinant one. In the ordinary monomial basis its matrix is the old pairing matrix multiplied on the right by the matrix of multiplication by $`X`$ modulo $`Q_i`$. This last matrix is the companion matrix with determinant $`(-1)^r Q_i(0)`$.

If the stretch starts at $`i_0`$, the absolute multipliers are $`|Q_{i_0}(-j)|`$ in transition number $`j=0,1,\ldots`$. Each of its $`r`$ complex roots is at distance less than two from at most four of the integers $`-j`$. Outside at most $`4r`$ exceptional transitions, every factor of the monic polynomial has modulus at least two. In any consecutive run of such transitions the determinant grows by a factor at least two per step. The bounds on $`D_i`$ give at most $`\log_2 q`$ consecutive steps. Including the exceptional transitions and the first start, the stretch has length at most $`(4r+1)(1+\log_2 q)`$.

There are at most $`d`$ stretches. Counting the $`H-3d`$ valid starts proves the lemma.

## 2. Subset sums by Fourier inversion

Let $`S=\sum_j\epsilon_j u_j`$ for independent fair bits. At a frequency $`t\not\equiv0\bmod q`$ all $`tu_j`$ are nonzero modulo $`q`$, since the $`u_j`$ are units. In every block of $`l=\lfloor L\rfloor+1`$ consecutive terms some representative has distance from zero modulo $`q`$ greater than $`\rho q`$, by the lemma. Thus

```math
 \left|\mathbb E e^{2\pi i t S/q}\right|
 =\prod_j|\cos(\pi t u_j/q)|
 \le\exp\left(-2\rho^2\lfloor N/l\rfloor\right).
```

Here $`|\cos(\pi x)|\le\exp(-2\|x\|^2)`$ with $`\|x\|`$ distance to the nearest integer, by the sine bound on the half interval. For every residue $`b`$, inversion gives

```math
 \left|q\Pr(S=b)-1\right|
 \le(q-1)\exp\left(-2\rho^2\lfloor N/l\rfloor\right).
```

It suffices that $`N\ge l\lceil \rho^{-2}\log q\rceil`$. Choose $`d=\lceil\sqrt{\log q/\log\log q}\rceil`$. Then

```math
 \log(\rho^{-1})
 =\frac{\log q}{d+1}+\log(2(d+1))+3d\log(3d)
 =O\big(\sqrt{\log q\,\log\log q}\big),
```

while $`\log l=O(\log\log q)`$ as $`q\to\infty`$. Increasing the absolute constant to cover bounded moduli proves the theorem.
