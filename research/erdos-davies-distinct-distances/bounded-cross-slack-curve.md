# Bounded cross-palette slack forces an exact algebraic curve

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This is an exact obstruction, not an asymptotic shape argument.

**Theorem.** Let A be isosceles-free planar n-point sets, with P,Q disjoint subsets of size at least cn for fixed c>0. Fix nonnegative integers K,B. Suppose there is a set L of squared lengths of size at most |Q|+K such that every pin in P has at most B distances to Q whose squares are outside L. Then A determines ω(n) distinct distances. In particular the exact cross palette of two linear-sized subsets in a hypothetical bounded-palette family must exceed the larger subset size by an unbounded amount. The sets need not be separated geometrically, and an arbitrary bounded number of exceptional labels per pin is allowed.

## 1. The formal quotient records missing labels and outliers

Put m=|Q|. For a variable point x in the plane define the formal series in z
~~~text
F_x(z) = product_(d in L)(1+d z) / product_(q in Q)(1+|x−q|² z)
       = sum_(j≥0) c_j(x) z^j.
~~~
Every coefficient c_j is a polynomial in the two coordinates of x of degree at most 2j. At a pin p in P the squared labels in its row are distinct. Cancel the factors common with L. The resulting numerator has degree at most K+B (missing labels), and the denominator degree at most B (outliers), with constant term one. Let h=K+B+1. For each p in P the matrix
~~~text
M(p) = (c_(h+i+j)(p))_(0≤i,j≤B)
~~~
is singular: if the denominator coefficients are b_0=1,b_1,...,b_B, padded with zeros, the reverse vector (b_B,...,b_0) annihilates every row. This is the coefficient equation in degree h+i+B, beyond the numerator degree. The case B=0 is simply the vanishing of c_h.

It follows that all P lie on the exact plane zero set of det M. Next we show that the polynomial is nonzero with degree bounded in K and B only.

## 2. The highest-degree determinant does not vanish

Writing H=x_1²+x_2², the homogeneous degree-2j part of c_j is
~~~text
(−1)^j binom(m+j−1,j) H^j.
~~~
Indeed if the numerator contributes positive z-degree, the remaining denominator terms give coordinate degree strictly below 2j. In the top part of the denominator expansion, all m squared-distance polynomials can be replaced by H, giving the coefficient of (1+Hz)^(-m).

Every determinant product has the same degree bound 2(B+1)(h+B). Its homogeneous part of that degree is, up to an overall sign, H^((B+1)(h+B)) times the determinant of
~~~text
T_ij = binom(m+h+i+j−1,h+i+j).
~~~
For completeness this last determinant is nonzero if m>B. Put x_i=h+i. Divide row i by binom(m+x_i−1,x_i) and multiply it by the nonzero rising product (x_i+1)...(x_i+B). Column j becomes the evaluation at x_i of the polynomial
~~~text
P_j(x) = (x+m)(x+m+1)...(x+m+j−1)
         times (x+j+1)(x+j+2)...(x+B).
~~~
Empty products are one. These degree-B polynomials form a basis: evaluate them instead at x=−m−k, for k=0,...,B. Then P_j vanishes for j>k and P_k(−m−k) is nonzero, since the second product contains only strictly negative factors when m>B. The evaluation matrix there is triangular with nonzero diagonal. Evaluating this basis at the distinct x_i is also invertible, since no nonzero polynomial of degree at most B can have B+1 distinct roots. Therefore det T is nonzero and the top homogeneous term survives.

## 3. Apply the existing bounded-degree cap

If Δ(A)/n were bounded along a subsequence, the [bounded-degree curve cap](motion-planes.md#1-lines-and-circles-in-the-original-plane) would force every nonzero polynomial of degree at most 2(B+1)(K+2B+1) to contain only o(n) points of A, uniformly in its coefficients. Our polynomial contains P of size at least cn, a contradiction. Uniformity matters since both Q and L change with n.

For an actual cross palette with additive slack bounded above relative to either side, take B=0 and pin from the other side. Since the palette size is at least the larger of |P|,|Q|, bounded slack relative to that larger size is enough. This excludes the bounded-slack regime even in arbitrarily deep two-cluster hierarchies, without trimming. It does not exclude an unbounded slack that is o(n), since the degrees here grow with the allowable errors and the bounded-degree cap gives no uniform version for that regime.

The [checker](verify_cross_slack_quotient.py) verifies polynomial cancellation, the reversed recurrence, and the binomial determinant reduction on exact arithmetic examples.
