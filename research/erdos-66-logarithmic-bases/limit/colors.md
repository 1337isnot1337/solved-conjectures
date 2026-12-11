# Separating quadratic roots by a small coloring

We need [Shi and Dong's layered norm method](https://arxiv.org/pdf/2607.20752#page=4) for symmetric pairs whose spacings have **prescribed squared ratios**, rather than just the spacings in an arithmetic progression. The ratios are rational before reduction modulo a prime. The square roots need not be rational. We give the extension in detail.

## 1. Coloring lemma

Fix a finite set $`\mathcal R`$ of positive rational numbers containing $`1`$, and an integer $`t\ge2`$. For every sufficiently large prime $`p`$ one can color $`\mathbb F_p`$ with at most

```math
 C_{\mathcal R,t}\, p^{1/t^2}
```

colors so that the following is impossible. There are a center $`c`$ and nonzero radii $`h_1,\ldots,h_t`$ in the field such that

- the squares $`h_i^2`$ are distinct,
- each $`h_i^2/h_1^2`$ is the reduction of a member of $`\mathcal R`$,
- for every $`i`$ the endpoints $`c+h_i,c-h_i`$ have the same color as each other.

Different pairs may use different colors. We will only compare endpoints within a pair.

## 2. The norm polynomial

Let $`F`$ be a finite field of odd characteristic. Divide $`t^2`$ coordinates into blocks of odd sizes $`1,3,\ldots,2t-1`$. On a block of length $`b`$ take the norm $`N_b`$ from a degree-$`b`$ field extension to $`F`$, in a fixed basis. It is homogeneous of degree $`b`$ by the determinant formula and vanishes only at zero. Write $`Q`$ for the sum of the norms. Suppose $`v,w\in F^{t^2}`$ and

```math
 Q(v+\lambda_i w)=Q(v-\lambda_i w)
 \quad (1\le i\le t),
```

where the $`2t`$ scalars $`\pm\lambda_i`$ are distinct. Then $`w=0`$. Indeed the odd difference of the polynomials $`Q(v+Tw)`$ and $`Q(v-Tw)`$ has degree at most $`2t-1`$ and has all those roots. If $`b`$ is the largest block size on which $`w`$ is nonzero, the coefficient of $`T^b`$ is twice the norm of that block, a contradiction. This is the polynomial argument in Shi and Dong, Lemma 4.1.

## 3. Lifting the radii

For the prime $`p`$, take just the elements of $`\mathcal R`$ reducing to nonzero squares. Choose positive squarefree integers $`d_1,\ldots,d_b`$ representing a basis of the span of their rational square classes. Each $`d_i`$ is a square modulo $`p`$ once primes dividing the fixed numerators and denominators are excluded. Work in the order

```math
 \mathcal O=\mathbb Z[\sqrt{d_1},\ldots,\sqrt{d_b}]
```

of rank $`m=2^b`$, with basis the squarefree monomials in the roots. For the empty list use $`\mathbb Z`$. For completeness, adjoining successive independent classes doubles the degree. If the next square root were already in the field, changing signs of any of the previous generators would send it to itself or its negative. In the monomial basis the simultaneous eigenvectors of the sign changes lie in the individual rational monomial lines. This would put the new class in the previous span. This induction also gives all the sign changes as automorphisms.

Choosing roots in $`\mathbb F_p`$ gives a surjective ring map $`\mathcal O\to\mathbb F_p`$, with kernel $`I`$ of index $`p`$. For every allowed squared ratio there is a square root $`\lambda`$ in the fraction field of $`\mathcal O`$ given by a rational multiple of a monomial. We can take both signs, so any actual ratio $`h_i/h_1`$ lifts. We need only finitely many orders, lists of roots and denominators over all $`p`$. All constants in the next steps may depend on these finite data and $`t`$.

Identify $`\mathcal O`$ with its integer coordinate vectors. Every nonzero $`a\in I`$ has length at least $`c_0 p^{1/m}`$. The determinant of multiplication by $`a`$ is a nonzero integer divisible by $`p`$ because the image is contained in $`I`$. Its absolute value is at most a constant times $`\|a\|^m`$. Conversely there is a nonzero $`a\in I`$ of length $`O(p^{1/m})`$, by taking differences in a box with more than $`p`$ lattice points. The products of this $`a`$ with the basis elements are $`m`$ independent vectors of $`I`$ of length $`O(p^{1/m})`$. Reduction by their lattice gives a representative of length $`O(p^{1/m})`$ in every class.

Choose the shortest representative in each class, breaking ties by lexicographic order. If two chosen representatives have an integral midpoint then the midpoint is the chosen representative of its class. For every translation by a fixed element of $`I`$, the change in squared length is affine in the starting point. A tie at the midpoint forces ties at both endpoints, and the lexicographic comparison for this translation is the same everywhere.

Color each chosen representative by its parity vector and boxes of side $`\delta p^{1/m}`$, using a small fixed $`\delta>0`$. This costs boundedly many colors. If all the pairs in the assertion have equal endpoint colors, write $`A_i^+,A_i^-`$ for their chosen lifts. By parity and the midpoint property, all the midpoints are the chosen lift of $`c`$. Also we have the **exact** relations

```math
 A_i^+-A_i^-=\lambda_i(A_1^+-A_1^-)
```

with $`\lambda_i`$ a lift of $`h_i/h_1`$. Indeed, after clearing fixed denominators the error is in $`I`$ and has length $`O(\delta p^{1/m})`$. Choose $`\delta`$ small enough for the lower bound on nonzero elements of $`I`$ to force zero.

## 4. Digit colors

Choose an odd prime $`q\asymp p^{1/(m t^2)}`$ by Bertrand's postulate, with the implicit lower constant large. After a common integral translation all the representatives have coordinates in $`[0,q^{t^2})`$. Write each as a string of $`t^2`$ base-$`q`$ digits, each digit a vector with $`m`$ entries in $`[0,q)`$. Color further by the parities of all these entries and bins of width $`\epsilon q`$ for each of them, again at bounded cost.

The digitwise sums of the two endpoints are identical across pairs. At the first digit they agree modulo $`q`$, are even by the colors, and lie in $`[0,2q)`$ in each entry. This forces equality since $`q`$ is odd. Subtract and divide by $`q`$ to continue. The digitwise differences satisfy the exact lifted proportionality relations too. Reduce the cleared relations modulo $`q`$. Every coordinate of the resulting expression on the first digits has absolute value at most $`C\epsilon q`$, by the bins and the fixed multiplication matrices. Take $`C\epsilon\lt1`$, then subtract and divide as before. The common translation does not change the differences or equality of sums.

For all sufficiently large $`q`$ the ring $`\mathcal O/q\mathcal O`$ is a product of finite fields. This follows by adjoining the square roots one at a time, each polynomial being separable over each preceding factor. The denominators used above are units. In every field factor the $`\pm\lambda_i`$ are distinct, since their nonzero rational squares are distinct for distinct indices and the fixed rational differences remain nonzero. In that factor the strings of digits of the pairs therefore have the form $`v\pm\lambda_i w`$ with the same $`v,w`$ for all $`i`$.

Add to the color the value of $`Q`$ on the digit string in each factor. This costs $`q^m`$ colors in all. Part 2 forces $`w=0`$ in every factor. All the corresponding digits of the two endpoints now agree modulo $`q`$ and therefore as ordinary representatives, contradicting nonzero radii. Including the bounded costs proves the lemma.

## 5. Application to one plane

For a fixed positive integer $`\tau`$ and period $`s`$, use the possible denominators $`u=\tau+1,\ldots,\tau+s`$, with $`p`$ sufficiently large. For a fixed integer sum $`S=u+v`$ and a target $`(a,b)`$, consider the equations

```math
 x+x'=a,\qquad x^2/u+(x')^2/v=b.
```

In terms of $`z=x/u`$ these become

```math
 (z-a/S)^2=(v/u)(S b-a^2)/S^2 .
```

Use the coloring with $`\mathcal R`$ containing all ratios $`(v/u)/(v'/u')`$ from the list, and $`t=\lceil s^{3/4}\rceil`$. Among the choices of $`u`$ with this sum, fewer than $`t`$ can have **two distinct solutions** with the same color of $`z`$. Indeed the nonzero squared radii are all distinct since $`v/u=S/u-1`$. Their ratios belong to the specified list. We use the estimate only when $`p`$ is so large that the log of the number of colors is at most $`2(\log p)/t^2`$.
