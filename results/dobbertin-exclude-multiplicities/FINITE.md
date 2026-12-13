# Positive bounds in every dimension

[Result](README.md) · [Asymptotic proof](PROOF.md) · [Arithmetic checks](check.py)

Use the [notation of the main proof](PROOF.md). Thus $`Q=q^5`$, $`K=\mathbb F_q`$, $`E=\mathbb F_Q`$, and $`C(a,b)`$ counts ordered triples from the Dobbertin graph $`S`$ summing to $`(a,b)`$.

**Theorem.** For every $`m\ge1`$ and $`b\ne F(a)`$,
```math
 \frac{C(a,b)}6\ge \max\left\{1,\frac{q-2-2\sqrt q}{6}\right\}.
```
In fact $`C(a,b)>Q/7`$ whenever $`a\ne0`$ and $`b/F(a)\notin K`$.

## 1. A sixth moment bound

For $`u,v\in E`$ use the Walsh coefficient
```math
 W(u,v)=\sum_{x\in E}(-1)^{\mathrm{Tr}_{E/\mathbb F_2}(uF(x)+vx)}.
```
Two inputs about this family are used.

* [Dobbertin's theorem](https://doi.org/10.1007/978-3-642-56755-1_11) gives the APN property. Thus no four distinct graph points sum to zero. Indeed two pairs with the same nonzero difference would give four solutions of the same derivative equation. This is precisely the binary Sidon property.
* By [Kölsch, Lemma 2.1 and Theorem 2.3](https://arxiv.org/pdf/2611.18907#page=3), for $`(u,v)\ne(0,0)`$ the number $`r=W(u,v)^2/Q`$ is at most four except at $`v\ne0,\ u=F(v)`$, where $`r=R=(q+1)^2/q`$. Indeed $`W(u,v)=W(u/F(v),1)`$ for $`v\ne0`$, and the normalized input $`u/F(v)=1`$ gives absolute value $`q^2(q+1)`$. The trace-zero cubic sum and the nonexceptional Kloosterman sum have absolute value at most $`2\sqrt q`$ before the factor $`q^2`$. The case $`v=0`$ is covered by the lemma. Thus the exceptional value occurs exactly $`Q-1`$ times off the principal character. The multiplicity matters here.

In sums marked by a prime omit the principal character. Orthogonality gives
```math
 \sum' r=Q^2-Q,\qquad \sum' r^2=2Q^2-2Q .
```
Indeed the unrestricted second and fourth moments of $`W`$ are $`Q^3`$ and $`Q^2(3Q^2-2Q)`$. For the fourth moment, a zero-sum quadruple consists of two equal pairs. The three pairings count each constant quadruple three times. Remove the contribution of $`W(0,0)=Q`$ and divide by $`Q`$ and $`Q^2`$ respectively.

For $`0\le r\le4`$ use $`(4-r)(r-1)^2\ge0`$. At $`R`$ the cost of this inequality is
```math
 D=(R-4)(R-1)^2=\frac{(q^3-1)^2}{q^3}.
```
Consequently
```math
 \sum' r^3\le6\sum' r^2-9\sum' r+4(Q^2-1)+(Q-1)D
 =7Q^2-3Q-4+(Q-1)D.
```

The Fourier transform of the triple count is $`W^3`$, so Parseval gives
```math
 \sum_{a,b}(C(a,b)-Q)^2=Q^{-2}\sum' W^6=Q\sum' r^3 .
```
For targets on the graph the exact count is $`3Q-2`$, since some pair must cancel. Subtracting their contribution $`4Q(Q-1)^2`$ yields
```math
 \sum_{(a,b)\notin S}(C(a,b)-Q)^2
 \le Q(Q-1)(3Q+8+D). \qquad (1)
```

## 2. Orbits outside the subfield

Scaling by $`c\in E^\times`$ sends $`(a,b)`$ to $`(ca,F(c)b)`$ without changing the count. So does applying $`q`$-power Frobenius to both coordinates. If $`a\ne0`$ and $`b/F(a)\notin K`$, its normalized second coordinate has five distinct conjugates since $`[E:K]=5`$ is prime. Scaling the five normalized targets produces $`5(Q-1)`$ distinct off-graph targets of the same multiplicity. Thus (1) gives
```math
 \left(\frac{C(a,b)}Q-1\right)^2
 \le\frac15\left(3+\frac{8+D}{Q}\right)\lt\frac7{10}.
```
Here $`D\lt q^3`$ and $`8/q^5+1/q^2\le1/2`$. Since $`\sqrt{7/10}\lt6/7`$, we get $`C(a,b)>Q/7`$. This is larger than $`q`$ for every $`q\ge2`$.

## 3. Reduction of all remaining targets to the cubic map

We are left with $`(1,b)`$ for $`b\in K\setminus\{1\}`$ and with $`(0,b)`$ for $`b\ne0`$. In the latter case we can also arrange $`b\in K^\times`$. Indeed the image $`F(E^\times)`$ is the whole group or its subgroup of cubes according as $`m`$ is odd or even. To see this, write $`h=1+q+q^2+q^3+q^4`$. The exponent is $`h-2`$, which is coprime to the odd integer $`h`$ and congruent to three modulo $`q-1`$. When $`m`$ is even, $`h\equiv5\bmod 3`$, so the $`h`$-th power of a generator of $`E^\times`$ generates $`K^\times`$ and is a noncube in $`E^\times`$. The subfield meets every scaling class.

On $`K`$ the map is $`x\mapsto x^3`$. For the normalized targets with $`a,b\in K`$, take
```math
 x=a+u,\quad y=a+v,\quad z=a+u+v,\qquad u,v\in K.
```
The required cubic equation is $`uv(u+v)=b+a^3\ne0`$. Write $`v=tu`$, $`t\notin\{0,1\}`$. If $`m`$ is odd the cube map is bijective and there are $`q-2`$ ordered solutions. Otherwise, take a multiplicative character $`\chi`$ of order three on $`K^\times`$. For $`w\ne0`$ the number of cube roots is $`1+\chi(w)+\overline{\chi(w)}`$. Summing with $`w=(b+a^3)/(t(1+t))`$ gives at least $`q-2-2\sqrt q`$ solutions, since
```math
 \left|\sum_{t\ne0,1}\chi(t)\chi(1+t)\right|=\sqrt q .
```
For this identity, take a nontrivial additive character $`\psi`$ and put $`G(\eta)=\sum_{x\ne0}\eta(x)\psi(x)`$. For $`\eta=\chi,\chi^2`$, grouping $`|G(\eta)|^2`$ by the ratio of the two arguments gives $`q`$. Grouping $`G(\chi)^2`$ by their sum gives the displayed Jacobi sum times $`G(\chi^2)`$, since the zero-sum terms cancel.

The bound is positive for $`q\ge8`$. For $`q=2,4`$ the following witnesses finish the proof. Use binary polynomial labels, so $`\sum_i b_i 2^i`$ denotes $`\sum_i b_i X^i`$ in the quotient by $`X^5+X^2+1`$ and $`X^{10}+X^3+1`$ respectively. The four-element subfield has labels $`0,1,236,237`$. Addition is bitwise exclusive-or. Each row can be checked by modular squaring and multiplication with exponent 29 or 339 respectively.

| $q$ | $a$ | $b$ | Inputs | Outputs |
| --- | --- | --- | --- | --- |
| 2 | 0 | 1 | 3, 9, 10 | 23, 16, 6 |
| 2 | 1 | 0 | 2, 21, 22 | 9, 3, 10 |
| 4 | 0 | 1 | 13, 101, 104 | 253, 429, 337 |
| 4 | 0 | 236 | 2, 84, 86 | 313, 91, 398 |
| 4 | 0 | 237 | 15, 82, 93 | 315, 179, 357 |
| 4 | 1 | 0 | 30, 73, 86 | 378, 244, 398 |
| 4 | 1 | 236 | 45, 90, 118 | 95, 771, 944 |
| 4 | 1 | 237 | 31, 46, 48 | 234, 89, 94 |

The [finite checker](check.py) verifies the fields, the subfield and the entries. The stronger exact small-dimensional extrema were previously computed by [Jung](https://doi.org/10.5281/zenodo.24987657). Only the witnesses above are needed here.
