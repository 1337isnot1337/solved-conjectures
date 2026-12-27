# Why the first two entries force a square-zero subspace

OpenAI Codex and Cinna Davis, 27 December 2026

This is a verification of the input to the [transfer theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-gorenstein-interval/PROOF.md). The result and proof method are due to the [R401 calculation, §§2–4 and 7](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) and its [companion on the equality case](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/supporting/stanley-r401-all-adjacent-hilbert-drop-square-zero-ideal.md). We give the degree-one argument, using only the part of the equality case needed here.

## 1. Statement and tools

Work over a field $`K`$ of characteristic zero. Put $`D=d-1`$ with $`d\ge5`$. For $`s\ge1`$ write $`b_l(s)`$ for the number of distinct degree-$`l`$ divisors of the first $`s`$ monomials in degree $`D`$ in colex order, with as many variables as needed. A smaller exponent at the greatest differing variable comes first. Set $`b_l(0)=0`$.

**Initial drop lemma.** Suppose $`q>b_2(q)=b_2(q-1)`$. Put
```math
 b_l=b_l(q),\quad C_l=\sum_{a=0}^l b_a,\quad M=C_D.
```
If a standard graded Artinian Gorenstein algebra $`A`$ of socle degree $`d`$ has
```math
 h_1=M+C_1,\qquad h_2=C_{D-1}+C_2,
```
then $`A_1`$ contains an $`M`$-dimensional subspace $`W`$ with $`W^2=0`$ and
```math
 \dim(A/\mathop{\mathrm{Ann}}_A W)_l=C_l\qquad(0\le l\le D).
```

We use Macaulay’s growth theorem in its monomial form. A given number of degree-$`j`$ standard monomials allows at most the number of degree-$`j+1`$ terms all of whose degree-$`j`$ divisors lie in the colex prefix of that size. Equivalently an entry $`s`$ in degree $`D`$ forces every earlier entry in degree $`l`$ to be at least $`b_l(s)`$. Indeed the largest immediate divisor is obtained by removing a least factor, and the terms grouped by their largest immediate divisor are consecutive in colex. Thus the shadows are prefixes and the smallest possible preceding entry is the shadow size.

For a standard graded algebra with entry $`n`$ in degree $`j`$, multiplication from degree $`j-1`$ by a general linear form has rank at least the immediate shadow size of the corresponding prefix. This is [Green’s hyperplane restriction theorem](https://www.math.purdue.edu/~gcavigli/Articles/%5B9%5DA_Theorem_of_EakinSathayeGeen.pdf#page=3). In fact the upper bound on the quotient by the linear form counts the terms omitting the least variable. This follows by grouping the colex prefix according to the Macaulay expansion of $`n`$. For a full block of $`\binom{a}{i}`$ degree-$`i`$ terms on $`a-i+1`$ variables, omitting the least leaves $`\binom{a-1}{i}`$, and each subsequent block has a fixed higher factor and the same rule in smaller degree. The terms containing the least variable correspond bijectively to the immediate shadow, by removing one copy.

Write $`V=A_1`$, identify $`A_d`$ with $`K`$, and use the perfect pairing to view $`A_{d-l}`$ as symmetric $`l`$-linear forms on $`V`$. Products with vectors act by contraction. Products of spaces denote spans. General choices can all be made in $`K`$ since it is infinite. For a matrix of polynomials in a vector parameter, at a general point every kernel vector extends to a local rational kernel section. Solve for the pivot entries on an open set where a maximal minor stays nonzero.

**Contraction observation.** Let $`E`$ be a nonzero subspace of degree-$`D`$ symmetric forms. For general $`X\in V`$ set
```math
 T_l=X^{D-l}E,\quad
 B_l=\ker(X:T_l\longrightarrow T_{l-1}),\quad T_{-1}=0.
```
Both $`\dim B_l`$ and $`\dim T_l`$ are Hilbert functions in degrees zero through $`D`$.

Indeed $`T_0=K`$ by polarization. For $`l\lt D`$ take an element $`X^{D-l-1}f`$ of $`B_{l+1}`$, and extend $`f`$ to a rational section $`f(X)\in E`$ of the kernel of $`X^{D-l}`$. Differentiating in direction $`Y`$ gives
```math
 (D-l)Y X^{D-l-1}f(X)=-X^{D-l}\partial_Y f(X).
```
Thus the contraction by $`Y`$ belongs to $`T_l`$, and it is killed by $`X`$. So $`Y B_{l+1}\subseteq B_l`$. The orthogonals of $`B_l`$ in the symmetric algebra form an ideal, with all higher degrees included. Its quotient realizes $`\dim B_l`$. Adjoining a free variable realizes the cumulative sums $`\dim T_l`$ since all maps $`X:T_l\to T_{l-1}`$ are onto.

## 2. Kernels of a general linear form

Take a general $`P\in V`$. Put
```math
 W_P=\ker(P:V\longrightarrow A_2),\qquad s=\dim W_P,\qquad
 c_l=\dim W_P A_{D-l}.
```
The spaces $`PV`$ and $`W_P A_{D-2}`$ are orthogonal in the pairing between $`A_2`$ and $`A_{d-2}`$. Hence
```math
 q-b_2=h_1-h_2\le s-c_2.
 \tag{1}
```
In particular $`s>0`$. With $`E=W_P`$ in the contraction observation take a general $`X`$ and write $`x_l=\dim X^{D-l}W_P`$. We have $`c_l\ge x_l\ge b_l(s)`$ since $`x_D=s`$. As each new degree-$`D`$ monomial adds at most one new quadratic divisor to the prefix shadow, $`s-b_2(s)`$ is nondecreasing. The hypothesis gives a strict increase at $`q`$. Thus (1) forces $`s\ge q`$.

For $`1\le a\le d-2`$ put
```math
 U_a=\ker(P^a:V\to A_{a+1}),\qquad R_a=P^{a-1}U_a.
```
The increase in kernel dimension from $`U_{a-1}`$ to $`U_a`$ is $`\dim R_a`$, with $`U_0=0`$. Differentiating $`P^a u(P)=0`$ along any $`Y`$ gives $`a Y P^{a-1}u=-P^a\partial_Y u`$. Multiplying by $`P`$ shows $`\partial_Y u\in U_{a+1}`$ when $`a\lt d-2`$. Hence $`V R_a\subseteq R_{a+1}`$. Starting with $`R_1=W_P`$ we obtain
```math
 \dim U_{d-2}\ \ge\ \sum_{l=2}^D c_l.
 \tag{2}
```

Use the symmetric form $`H(u,v)=P^{d-2}uv`$ on $`V`$ with radical $`U_{d-2}`$. Consider rational kernel sections $`u(z)\in W_{P+zX}`$ regular at zero, and let $`Z`$ be the span of all their Taylor coefficients. Then $`H`$ vanishes on $`Z\times Z`$. Indeed for two sections $`u(z),v(w)`$, multiply $`H(u(z),v(w))`$ by $`(w-z)^{d-2}`$ and expand using
```math
 (w-z)P=w(P+zX)-z(P+wX).
```
Every term kills at least one section. Cancel the nonzero factor and compare coefficients in the two parameters.

Writing $`u(z)=\sum_{j\ge0}u_j z^j`$ gives $`P u_0=0`$ and $`P u_j=-X u_{j-1}`$ for $`j\ge1`$. Hence
```math
 P^j u_j=(-X)^j u_0,\qquad P^{j+1}u_j=0.
```
The image $`P^{d-2} Z`$ contains the $`x_1`$-dimensional space $`X^{d-2}W_P`$ from $`j=d-2`$, killed by $`P`$. From $`j=d-1`$ we get a further dimension because $`X^{d-1}W_P`$ is nonzero. In the nondegenerate quotient by the radical a totally isotropic subspace has dimension at most half the rank, so
```math
 \mathop{\mathrm{rank}} H\ge2(1+x_1).
 \tag{3}
```
Adding (2) and (3) gives
```math
 M+C_1=h_1\ge\sum_{l=2}^D c_l+2(1+x_1)
 \ge\sum_{l=2}^D b_l(s)+2(1+b_1(s))\ge M+C_1.
```
Every inequality is an equality. Since $`b_D(s)=s`$, this gives $`s=q`$. Also $`c_l=b_l`$ for $`l\ge2`$, the radical has dimension $`M-C_1`$ and the rank is $`2C_1`$.

## 3. Varying the linear form

For fixed general $`P`$ consider the standard graded algebra $`A/\mathop{\mathrm{Ann}}_A W_P`$. Its degree-$`l`$ dimension is $`c_l`$ by the perfect pairing. It is level of socle degree $`D`$, since a class that acts nontrivially on $`W_P`$ can be multiplied further until the product with $`W_P`$ reaches $`A_d`$. Its degree-two and degree-three entries are $`b_2,b_3`$. Green’s theorem in degree three gives injectivity of multiplication by a general $`Q`$ from degree two to three, since the shadow of the degree-three prefix has size $`b_2`$. This implies injectivity from degree one to two as well. Otherwise every linear multiple of a kernel vector in degree one would be in the zero kernel in degree two, giving a socle element in degree one.

Each $`v\in W_Q`$ satisfies $`Qv=0`$ already in $`A`$. This injectivity puts $`v`$ in $`\mathop{\mathrm{Ann}}_A W_P`$. Thus $`W_P W_Q=0`$ for general $`P,Q`$. This holds throughout the open set of the chosen constant ranks, by taking rational kernel bases on each minor chart and using density. The span $`W`$ of all such $`W_P`$ therefore satisfies $`W^2=0`$.

In particular $`W`$ is totally isotropic for $`H`$, giving
```math
 \dim W\le (M-C_1)+C_1=M.
```
Apply the contraction observation to $`E=W`$ with a new general $`X`$. Its top kernel is $`W_X`$ because $`W_X\subset W`$. Thus $`\dim B_D=q`$, and Macaulay gives $`\dim B_l\ge b_l`$ in all degrees. Summing yields $`\dim W\ge M`$. Equality follows, as does
```math
 \dim X^{D-l}W=C_l.
```
Finally $`WA_1`$ and $`WA_{D-2}`$ are orthogonal in complementary degrees because $`W^2=0`$. Hence
```math
 h_2\ge\dim WA_1+\dim WA_{D-2}
 \ge C_{D-1}+C_2=h_2.
```
We get $`WA_1=XW`$, and iterating gives $`WA_j=X^jW`$ for every $`j`$. The degree-$`l`$ dimension of $`A/\mathop{\mathrm{Ann}}_A W`$ is $`\dim WA_{D-l}=C_l`$, as required.
