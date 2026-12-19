# The vertical count as a twisted third moment

**Partial result for [Kaleyski, Conjecture 21](https://github.com/1337isnot1337/solved-conjectures/issues/1906).** The [power theorem](ALL-POWERS.md) proves positivity on the exceptional vertical cube orbit. The stronger question asks for the **exact** value on this orbit. The conjecture is [attributed to Kaleyski](https://doi.org/10.1007/s12095-019-00366-6) and [restated after Mihaila–Thornburgh, Proposition 5.3](https://arxiv.org/pdf/2509.02280#page=22). We obtain an equivalence for every APN power in even binary dimension. For the Dobbertin family the [transfer and evaluation](TRANSFER.md) prove the required identity in all even dimensions of the family.

## The moment criterion

Let $`L`$ have square order $`Q=2^{2l}`$. Write $`\psi_L`$ for its canonical additive character. Fix either character $`\eta`$ of order three on $`L^\times`$, extended by zero. Let $`F(x)=x^d`$ be APN and put

```math
 W(a,b)=\sum_{x\in L}\psi_L(a F(x)+b x),
 \qquad W(a)=W(a,1),\qquad
 G=(-1)^{l+1}2^l .
```

Then $`G`$ is the Gauss sum for both cubic characters. The sums are equal by squaring and real by conjugation. The usual Gauss sum magnitude is $`\sqrt Q`$ and the sign follows from $`G\equiv-1\bmod 3`$ by grouping nonzero elements by cubic class.

**Theorem.** For the unordered distinct-triple count of the graph of $`F`$,

```math
 m_F(0,1)=\frac{Q-2+2G}{6}
 \quad\Longleftrightarrow\quad
 \sum_{a\ne0}\eta(a)\big(W(a)^3-3QW(a)\big)=Q^2 .
```

The left side is precisely equality with the Gold cube. For the cube $`1+F(x)+F(x+1)=x(x+1)`$. Its sum under either cubic character equals $`G`$, by summing over the nonzero elements of absolute trace zero, each with two preimages.

**Proof.** As in [the axis count](ALL-POWERS.md#3-the-axes), every nonzero cube occurs three times among the values of $`F`$ and nothing else occurs apart from zero. For $`f(x)=1+F(x)+F(x+1)`$, the only zeros are zero and one. Exactly $`2m_F(0,1)`$ arguments give a nonzero cube. The two noncube classes have equal counts by squaring. Thus

```math
 S=\sum_x\overline\eta(f(x))=3m_F(0,1)-(Q-2)/2 .
```

Expand $`\sum_{a\ne0,b}\eta(a)W(a,b)^3`$ and sum over $`b`$. The inputs now have sum zero. A zero input gives zero after summation over $`a`$. For first input $`u\ne0`$, write the other two as $`ux,u(x+1)`$. The cubic character ignores the factor $`u^d`$. The result is $`Q(Q-1)GS`$.

For $`b=0`$, $`W(a,0)=G(\eta(a)+\overline\eta(a))`$ and the contribution is $`3(Q-1)G^3`$. For each $`b\ne0`$, replacing $`x`$ by $`x/b`$ gives the same weighted sum as for $`b=1`$. Also $`\sum_{a\ne0}\eta(a)W(a)=-G`$ by summing first over $`a`$. Dividing by $`Q-1`$ and using $`G^2=Q`$ gives

```math
 \sum_{a\ne0}\eta(a)\big(W(a)^3-3QW(a)\big)= QGS .
```

The required value of $`S`$ is $`G`$, proving the criterion.

## Comparison with the other classical families

If every nonzero component of the APN power is plateaued, the criterion follows at once. For fixed $`a\ne0`$ every nonzero Walsh value has the same modulus as $`W(a,0)`$, which is nonzero. Thus $`W(a)^3-3QW(a)`$ equals $`QW(a)`$ on cubes and $`-2QW(a)`$ on noncubes. The sums of $`W(a)`$ on the two noncube classes agree by squaring. As $`\eta`$ takes conjugate cube-root values there, the weighted sum in the criterion is $`Q\sum_{a\ne0}W(a)=Q^2`$, by orthogonality.

This covers the Gold powers by quadraticity and the Kasami powers by [Yoshiara's plateaudness theorem](https://doi.org/10.1016/j.ffa.2017.05.004). Combined with the [Dobbertin calculation](TRANSFER.md) and the known odd-dimensional case, the equality holds for the six classical families in [Kölsch, Table 1](https://arxiv.org/pdf/2611.18907v1#page=2). We refer to the power representatives in that table. A general affine equivalence of graphs need not preserve a specified vertical point.

## Removing a fifth-degree extension

Now put $`q=2^m`$ with $`m`$ even, $`K=\mathbb F_q`$, $`L=\mathbb F_{q^5}`$, $`Q=q^5`$ and $`d=q^4+q^3+q^2+q-1`$. Write $`N,\mathrm{Tr}`$ for norm and trace to $`K`$, and $`e_i`$ for the elementary symmetric functions of the five conjugates. Use the canonical additive character $`\psi`$ on $`K`$, its cubic character $`\chi`$, and $`\eta=\chi\circ N`$.

Define the Kloosterman sum and its cubic polynomial by

```math
 K_1(z)=\sum_{x\in K^\times}\psi(x+z/x),
 \qquad K_3(z)=K_1(z)^3-3qK_1(z).
```

We use [Kölsch, Theorem 2.3 and Proposition 8.3](https://arxiv.org/pdf/2611.18907v1#page=3). The coefficient of the nonlinear term is $`a`$, the coefficient of the linear term is one. The value at $`a=1`$ is $`-q^2(q+1)`$. Its contribution to the moment after division by $`q^6`$ is $`-q^3-1`$.

**The trace-zero part vanishes.** First $`\sum_{\mathrm{Tr}(a)=0} W(a)=0`$. Orthogonality on this hyperplane gives $`q^4\sum_{F(x)\in K}\psi_L(x)`$, and $`F(x)=N(x)/x^2`$ away from zero, so the sum is over $`K`$. The restriction of $`\psi_L`$ to $`K`$ is nontrivial. Also $`W(0)=0`$.

For nonzero $`a`$ of trace zero, $`W(a)/q^2`$ is the cubic sum with cubic coefficient $`1/N(a)`$ in Kölsch's theorem. It is zero or has squared magnitude $`4q`$ for a cube and $`q`$ for a noncube. Indeed the radical of the polar form consists of the solutions of $`z^4+N(a)z=0`$, with respectively four or one solutions. Squaring the sum and differencing gives either zero or $`q`$ times the radical size. Consequently $`W(a)^3-3QW(a)`$ equals $`QW(a)`$ on cubes and $`-2QW(a)`$ on noncubes. If the three unweighted class sums of $`W(a)`$ in this hyperplane are $`A,B,C`$, then $`A+B+C=0`$ and $`B=C`$ by squaring. The weighted sum of the cubics is therefore $`Q(A+2B)=0`$.

**Nonzero trace.** For $`s=\mathrm{Tr}(a)\ne0`$, set

```math
 T=N(a)/s^3,\qquad v=a/s+T .
```

Then $`1+\mathrm{Tr}(v)=T`$. This change is bijective onto the elements $`v`$ with $`T\ne0`$. Indeed $`v+T\ne0`$, since the trace of a scalar is itself. Recover $`s`$ from $`s^2=T/N(v+T)`$ and put $`a=s(v+T)`$. The exceptional $`a=1`$ corresponds precisely to $`v=0`$.

One has $`\eta(a)=\chi(T)`$ and $`e_2(v)=e_2(a)/s^2`$ since adding the same scalar to five entries does not change their second elementary symmetric function in characteristic two. The Kloosterman parameter in Kölsch's theorem is

```math
 \frac{N(s^2+N(a)/a)}{s^{12}}
 =\frac{N(a/s+T)}{T}.
```

Thus $`W(a)=q^2\psi(e_2(v)+T)K_1(N(v)/T)`$ outside the two cases already treated. The vertical count is equivalent to

```math
 \sum_{\substack{v\in L^\times\\ T=1+\mathrm{Tr}(v)\ne0}}
 \chi(T)\psi(e_2(v)+T)K_3\big(N(v)/T\big)=q^4+q^3+1 .
```

The constant term includes the exceptional coefficient. No value of the Kloosterman polynomial at zero has been used.

## A calculation entirely over the base field

Use the commutative algebra with basis $`[s,b]`$, $`s\in K`$, $`b\in K^\times`$, and product

```math
 [s,b][u,c]=\psi(su)[s+u,bc].
```

The twist represents the cross term in the second coefficient of a product of monic polynomials. Define

```math
 B=\sum_{x\in K^\times}[x,x],\qquad
 C=\sum_{s\in K,\,b\in K^\times}\psi(b)[s,b],
 \qquad D=B^5-5B^3C+5BC^2 .
```

Write $`D(s,b)`$ for the coefficient of $`[s,b]`$. Then

```math
 D(s,b)=\sum_{\substack{v\in L^\times\\\mathrm{Tr}(v)=s,\,N(v)=b}}\psi(e_2(v)).
```

Indeed give each monic polynomial of nonzero constant term $`b`$ the weight $`\psi(c_2)[c_1,b]`$, where $`c_i`$ is the coefficient $`i`$ places below the leading term, zero if absent. This is multiplicative. Its generating series by degree is $`1+Bz+Cz^2`$, since from degree three on the free second coefficient sums to zero. Apply $`z`$ times the logarithmic derivative to the Euler product. Its fifth coefficient counts irreducible quintics five times and fifth powers of monic linear polynomials once. These are exactly the characteristic polynomials of the nonzero elements of $`L`$, with multiplicities. On the series side that coefficient is $`D`$.

The remaining identity, with no extension-field arithmetic, is

```math
 \boxed{\sum_{T,b\in K^\times}
 \chi(T)\psi(T)D(1+T,b)K_3(b/T)=q^4+q^3+1.}
```

The calculation uses $`q(q-1)`$ coefficients. The ordinary untwisted convolution also suffices after rescaling. For $`x\in K`$ let $`t(x)`$ be its absolute trace and $`h(x)`$ the second symmetric function of its $`m`$ binary conjugates. Put $`\gamma(x)=i^{t(x)}(-1)^{h(x)}`$. Then

```math
 h(x+y)=h(x)+h(y)+t(x)t(y)+t(xy),\qquad
 \gamma(x)\gamma(y)=\psi(xy)\gamma(x+y).
```

Hence multiplying the coefficient at $`[s,b]`$ by $`\gamma(s)`$ converts our algebra to the ordinary group algebra of the additive and multiplicative groups.

## Exact checks

The [integer computation](moment_check.py) checks the boxed identity for $`q=4,16,64,256,1024`$. These correspond to binary dimensions 10, 20, 30, 40 and 50. They serve as finite cross-checks on the [written proof](TRANSFER.md).

```sh
python3 -I -B moment_check.py
```

The program finds a binary field polynomial by verifying that successive powers of the residue of the variable exhaust all nonzero bit strings. It keeps real and imaginary parts as integers. A Hadamard transform diagonalizes the additive convolution. Along the multiplicative exponents we pack signed coefficients in radix $`R`$ modulo $`R^{q-1}-1`$. After the forward additive transform each coefficient of $`B`$ has magnitude one and those of $`C`$ have magnitude at most $`q`$. Thus the three products have coefficients of magnitude at most $`q^4`$ each, before the integer multipliers. After the inverse unnormalized transform each real or imaginary digit is at most $`11q^5`$ in absolute value. We use $`R/2>11q^5`$, add $`R/2`$ in each position, take the least residue and unpack without carries. The unused imaginary part must vanish and division by $`q`$ is exact. Frobenius makes the two nontrivial class totals equal. Subtracting either one from the cube-class total evaluates the cubic character sum exactly.

The second column is the same calculation with $`K_1`$ in place of $`K_3`$. Its first-moment value follows below.

```text
q first third_adams
4 -27 321
16 1041 69633
64 -32703 17039361
256 1048833 4311744513
1024 -33553407 1100585369601
```

### The first moment

Let $`g=(-1)^{m/2+1}\sqrt q`$, so $`G=q^2g`$. The sum with $`K_1`$ equals $`q+1-gq^2`$. To see this, compute the weighted trace-zero first moment by inserting an additive character for the trace condition. It is

```math
 \frac{G}{q}\sum_{x\in L,\,u\in K}
 \psi_L(x)\overline\eta(F(x)+u).
```

The $`x=0`$ terms sum to zero. For $`x\ne0`$ factor out $`F(x)`$, invisible to $`\eta`$, and replace $`u`$ by $`N(x)y^2`$. The character becomes $`\eta(1+yx)`$. The term $`y=0`$ contributes $`-1`$ to the double sum. For $`y\ne0`$ put $`z=yx`$ and sum over $`y`$ to get

```math
 -1+\sum_{z\ne0}\eta(1+z)\big(q\,\mathbf1_{\mathrm{Tr}(z)=0}-1\big)
 = q\left(\sum_{\mathrm{Tr}(w)=1}\eta(w)-1\right).
```

The last character sum is $`Gg/q=q^2`$, again by additive orthogonality and the two cubic Gauss sums. Thus the trace-zero part is $`G(q^2-1)`$. Removing it and the exceptional term $`-q^2(q+1)`$ from the full first moment $`-G`$ and dividing by $`q^2`$ gives the stated check.

## Status

The [source and verification record](AXIS-AUDIT.md) distinguishes the result for the classical power families from the unrestricted even-dimensional question. The latter remains open here.
