# A two-square bound for every APN power

[Overview](README.md) · [Source and audit](AUDIT.md) · [Finite checks](check-power.py)

Let $`K=\mathbb F_q`$ with $`q=2^n`$, $`n\ge3`$. Let $`F(x)=x^d`$, $`d>0`$, be almost perfect nonlinear (APN). This means that for each $`h\ne0`$ the equation $`F(x+h)+F(x)=b`$ has at most two solutions for each $`b`$. Write $`S`$ for the graph and $`m(p)`$ for the number of unordered triples of distinct elements of $`S`$ summing to $`p\notin S`$.

**Theorem.** Every off-graph point has $`m(p)\ge1`$. Whenever the first coordinate is nonzero,

```math
 m(p)\ge \frac{q}{88}-\frac13.
```

The same quantitative bound holds on the vertical axis except possibly at nonzero cubes in even dimension. In particular the graph is maximal Sidon, and every other APN map on $`K`$ differs from $`F`$ in at least

```math
 \max\left\{2,\left\lceil\frac q{88}+\frac23\right\rceil\right\}
```

positions. This proves the general power-function alternative of [Mihaila and Thornburgh, Open Problem 8.1](https://arxiv.org/pdf/2509.02280#page=27). No assumption on a classification of APN exponents is needed.

## 1. A directed triangle of fourth moments

An APN graph is Sidon in the binary additive group. A sum of two distinct elements determines their unordered pair by the derivative condition. Let $`C(p)`$ count ordered triples, allowing repetitions. Then

```math
 C(p)=
 \begin{cases}
 3q-2 & p\in S,\\[2pt]
 6m(p) & p\notin S.
 \end{cases}
```

Indeed a repetition gives a graph point and four distinct graph points cannot sum to zero. The three choices of a repeated pair count the constant triple three times.

Scaling by $`(x,y)\mapsto (r x,r^d y)`$ for $`r\ne0`$ preserves $`S`$. We first treat targets $`(1,t)`$ with $`t\ne0,1`$, which represent all off-graph points with both coordinates nonzero.

Let $`\chi(w)=(-1)^{\mathrm{Tr}_{K/\mathbb F_2}(w)}`$. For $`s\ne0`$ define the real random variables

```math
 X_s=\frac1{\sqrt q}\sum_{x\in K}\chi(a x+b s F(x)),
 \qquad (a,b)\text{ uniform in }K\times K^\times .
```

Averaging first over $`a`$ forces a zero sum of inputs in each moment. For a zero sum of outputs the remaining average over nonzero $`b`$ is one, and otherwise it is $`-1/(q-1)`$. Consequently

```math
 \mathbb E X_s^2=1,\qquad
 \mathbb E X_s X_r=0\quad (r\ne s),\qquad
 \mathbb E X_s^4=2 .
```

For unequal multipliers only the common input zero contributes a zero output sum. For the fourth moment, among $`q^3`$ tuples with zero input sum, $`q(3q-2)`$ also have zero output sum. Thus the moment is $`q^{-2}(q^2(3q-2)-q^3)/(q-1)=2`$.

For $`X_1^3 X_t`$ let $`L`$ be the number of zero-input-sum tuples also satisfying the weighted output equation. Fixing the fourth input $`z`$ gives $`C(z,tF(z))`$ choices for the first three. Scaling shows that

```math
 L=3q-2+(q-1)C(1,t),\qquad
 A:=\mathbb E X_1^3 X_t
 =\frac{qL-q^3}{q^2(q-1)}
 =\frac{C(1,t)-q+2}{q}.
```

Put $`X=X_1`$, $`Y=X_t`$, $`Z=X_{t^2}`$. They are pairwise orthogonal. The ordered pairs $`(X,Y)`$, $`(Y,Z)`$ and $`(X,Z)`$ have identical distributions. For the second pair multiply $`b`$ by $`t`$. For the third, square both character parameters and the summation input, using $`F(x^2)=F(x)^2`$ and invariance of absolute trace. In particular,

```math
 \mathbb E X^3Y=\mathbb E Y^3Z=\mathbb E X^3Z=A,\qquad
 \mathbb E X^2Y^2=\mathbb E Y^2Z^2=\mathbb E X^2Z^2=B .
```

No reversal of an ordered pair is used.

## 2. The certificate

Let $`P=X^2-1`$, $`R=Y^2-1`$ and $`D=\mathbb E X^2YZ`$. Then $`\mathbb E P^2=\mathbb E R^2=1`$ and $`\mathbb E PR=B-1`$. Expansion gives

```math
 \begin{aligned}
 \mathbb E(2P+XY+XZ)^2 &= 4+2B+8A+2D,\\[2pt]
 \mathbb E(-P+\tfrac32 R+YZ)^2
   &=1+\tfrac94+B-3(B-1)-2D+3A .
 \end{aligned}
```

Both unknown moments $`B,D`$ cancel on addition. Nonnegativity gives $`41/4+11A\ge0`$, whence

```math
 C(1,t)=q-2+qA\ge \frac{3q}{44}-2.
```

This is positive for $`q\ge32`$. Division by six proves the claimed bound on this slice.

## 3. The axes

Let $`H`$ be the image of $`D(x)=F(x)+F(x+1)`$. Its size is $`q/2`$, every fiber over it has size two, and $`D(x)=1`$ just at $`x=0,1`$. The kernel of the power map on $`K^\times`$ has size one or three. Indeed each nonidentity element of the kernel corresponds, by $`x\mapsto x/(x+1)`$, to a root of $`D(x)=0`$ and there are at most two. The kernel size is odd.

In odd dimension it is one because $`3\nmid q-1`$. In even dimension it must be three. Otherwise the power permutes $`\mathbb F_4`$, where the sum of the four inputs and of the four outputs would both be zero, contradicting APN. Thus in even dimension $`F`$ takes each nonzero cube three times.

**Vertical axis.** For $`p=(0,b)`$, $`b\ne0`$, write the ordered inputs as $`u,ux,u(x+1)`$. Here $`u\ne0`$, since otherwise two inputs would coincide. The equation is $`u^d(1+D(x))=b`$. In odd dimension there are exactly $`q-2`$ solutions, by omitting $`0,1`$ for $`x`$. In even dimension let $`J=(K^\times)^3`$ and $`U=(1+H)\setminus\{0\}`$. Each element of $`U\cap bJ`$ gives two choices of $`x`$ and three of $`u`$, so

```math
 m(0,b)=\lvert U\cap bJ\rvert .
```

We have $`1\in U`$ because $`0\in H`$. For a noncube the two noncube classes have equal intersection sizes by squaring. Each has size of intersection at least

```math
 \frac12\left(\frac q2-1-\frac{q-1}{3}\right)=\frac{q-4}{12}.
```

Thus even the exceptional cube class has positive multiplicity, and all other vertical points satisfy the quantitative bound.

**Horizontal axis.** The number $`\sum_a C(a,0)`$ depends only on the output multiset. For odd $`n`$ it is $`q^2`$. Subtract $`3q-2`$ at $`a=0`$ and divide by $`q-1`$ using scaling to get $`C(1,0)=q-2`$. These two odd-dimensional axis formulas agree with [Mihaila and Thornburgh, Proposition 5.3](https://arxiv.org/pdf/2509.02280#page=21).

For even $`n`$ the output multiset equals that of $`x^3`$. The cube is APN because the linear part of its nonzero derivative is $`h x^2+h^2 x`$ with kernel $`\{0,h\}`$. Subtraction at zero and scaling therefore show that $`C(1,0)`$ is exactly the same as for the cube. For that map the inputs $`1+u,1+v,1+u+v`$ give the equation $`uv(u+v)=1`$. Putting $`v=su`$ and counting cube roots gives $`C(1,0)\ge q-2-2\sqrt q`$ by the [cubic Jacobi sum calculation](FINITE.md#3-reduction-of-all-remaining-targets-to-the-cubic-map). Indeed the two nontrivial character sums on $`s(1+s)`$ each have absolute value $`\sqrt q`$. This suffices for $`q\ge16`$.

## 4. The small fields

In dimension three reduce the exponent modulo seven. The constant-on-nonzero case and the powers of two are impossible by APN. The other three exponents are obtained from three by output squaring. In dimension four the kernel size three gives the exponents $`3,6,9,12`$ modulo fifteen, also one squaring orbit. It suffices to consider the cube, since a linear output bijection preserves representation counts.

At every first coordinate $`a`$, the three inputs $`a+u,a+v,a+u+v`$ give output sum $`a^3+uv(u+v)`$. In dimension three every nonzero element is a cube, so $`u^3s(1+s)`$ with $`s\ne0,1`$ takes every nonzero value. In dimension four the seven nonzero values of $`s(1+s)`$ are the nonzero trace-zero elements. They include one and cannot lie entirely in the five-element cube subgroup. Squaring supplies both noncube classes. Again every required value occurs.

## 5. Maximality and distance

A point can be added to a Sidon set in a binary space exactly when it is outside the set and has no triple representation. The bounds above therefore prove maximality.

Suppose $`G\ne F`$ is APN. At a changed position $`a`$, every old triple for $`(a,G(a))`$ avoids the old point with input $`a`$. Otherwise its two remaining inputs would agree. Distinct triples are pairwise disjoint by the unique-pair property, and each must have a changed input because $`G`$ is APN. Thus at least $`1+m(a,G(a))`$ positions change, as in [Mihaila and Thornburgh, Lemma 3.1](https://arxiv.org/pdf/2509.02280#page=7). There are at least two changes. Now choose a changed position with $`a\ne0`$ and apply the quantitative bound there. This proves the distance assertion even though the argument on the vertical cube class gives only positivity.

Triple representations pass through any affine graph equivalence, so maximality and the impossibility of a single change apply throughout the CCZ class of any APN power. The linear distance estimate here uses the specified input coordinates. The [general one-point question](https://github.com/1337isnot1337/solved-conjectures/issues/1613) for arbitrary APN maps is separate.
