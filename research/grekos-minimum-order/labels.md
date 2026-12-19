# Projective labels and the two cubic equations

This proves the label estimates for the [finite extension](extension.md). All constants here are absolute. Let $`q`$ be a prime power of characteristic at least seven. Fix an irreducible binary quintic $`D`$ over $`k=\mathbb F_q`$ and a root $`\theta`$ in an affine chart. Write the cyclic group

```math
G=\mathbb F_{q^5}^{\times}/k^\times,\qquad |G|=q^4+q^3+q^2+q+1
```

additively. Use the projective polynomial construction of higher Sidon sets. For each $`x\in\mathbb P^1(k)`$, let $`[x]`$ denote the class of $`L_x(\theta,1)`$, where $`L_x`$ is a nonzero linear form vanishing at $`x`$.

**Uniqueness.** Two sums of the same length at most four of these labels are equal only when their multisets agree. The two products of linear forms are proportional modulo $`D`$, so are proportional as polynomials by degree. Factor them. This works also over the algebraic closure, interpreting a class as its vector of evaluations at the five roots of $`D`$ modulo a common scalar, and excluding labels at the five roots. Changes of chart multiply all labels by a common factor and preserve equal-length comparisons.

Call differences of two labels, including zero, **short**. For $`g`$ not short consider ordered solutions

```math
[x_1]+[x_2]+[x_3]-[y_1]-[y_2]-[y_3]=g
```

with six distinct labels. Call the first three positions positive and the last three negative.

## Estimates

1. There are $`q^2+O(q^{3/2})`$ ordered solutions. A prescribed label occurs in $`O(q)`$ solutions, and two prescribed distinct labels occur together in $`O(1)`$.
2. For fixed nonshort $`g,g'`$, at most $`O(q)`$ ordered solutions for $`g`$ share at least four labels with a solution for $`g'`$, apart from the following coincidences. With all six labels common, the two sign patterns may agree if $`g'=g`$ or be opposite if $`g'=-g`$.

### The family

Choose a representative for $`g`$ in the extension field. There are nonzero binary quadratics $`F,G_0`$ with $`F(\theta,1)=gG_0(\theta,1)`$ in multiplicative notation. These are five linear conditions on six coefficients, and neither quadratic can vanish alone. A common factor would give a short class, so they are coprime. Cross multiplication shows uniqueness up to common scalar by the degree-four argument.

For cubics $`P,Q`$ representing the two triples, adjust the scale of one so that $`PG_0-QF`$ is divisible by $`D`$. This difference cannot vanish identically since then $`P,Q`$ would share a linear factor. A common rescaling now gives

```math
PG_0-QF=D.
```

There is one particular solution $`P_0,Q_0`$ since the map to quintics has kernel $`(FL,G_0L)`$ for binary linear $`L`$, hence rank six. All solutions are

```math
P=P_0+FL,\qquad Q=Q_0+G_0L.
```

A root of $`P`$ cannot be a root of $`F`$, since $`D`$ has no common root with $`F`$. The same applies to $`Q,G_0`$. Prescribing one root and its sign gives a linear constraint on $`L`$, and prescribing two distinct roots with their signs determines $`L`$. This gives the asserted upper bounds for prescribed labels.

### Geometric irreducibility

Work over an algebraic closure. Choose infinity away from the roots of both quadratics and $`D`$. In the affine chart write $`L(X)=aX+b`$, $`f=-P_0/F`$ and $`g_0=-Q_0/G_0`$. A root of $`P`$ is an intersection of the line $`aX+b`$ with $`f`$, and similarly for $`Q`$ and $`g_0`$. The incidence variety of a line and one such intersection is rational and irreducible, since $`b=f(X)-aX`$. The generic cubic is therefore irreducible. It is separable since the family has degree three and the characteristic exceeds three. The same reasoning applies to both.

For clarity, the discriminant curves of the two cubics are different. The double-root locus for $`P`$ is parametrized by

```math
(a,b)=(f'(X),f(X)-Xf'(X)).
```

At infinity a double root, if present, imposes two independent conditions on the linear form, so contributes no extra component. The second derivative of $`f`$ is nonzero as a rational function by its pole of order one or two and the characteristic assumption. The displayed curve is irreducible, with generic tangent slope $`db/da=-X`$. Hence the curve recovers $`X`$ and $`f(X)=aX+b`$ generically. The other discriminant curve recovers $`g_0`$ in the same way. They cannot agree since $`f-g_0=-D/(FG_0)`$.

At a generic double root the third root is distinct and the discriminant vanishes simply. Indeed varying $`b`$ changes the value at the double root with nonzero derivative $`F(X)`$. After separating the simple root, the residual quadratic has a double root and its constant term in the coordinate centered there changes to first order. Its discriminant thus changes to first order too. This also proves simplicity for the other cubic. Consequently both geometric Galois groups are $`S_3`$ and their quadratic subfields are different by the distinct odd valuations of the discriminants. Any common nontrivial quotient of the splitting groups through an intersection of their fields would give a common quadratic subfield. The joint group is $`S_3\times S_3`$.

It follows that the surface of the two ordered lists of roots is geometrically irreducible over the open set where both cubics are separable of full affine degree, have no common root and avoid the five roots of $`D`$. Indeed the joint group acts transitively on the orderings. The exclusions involving roots of $`D`$ are proper linear conditions, and a common root must be a root of $`D`$. Removing infinity costs $`O(q)`$ solutions by the one-label bound. The [Lang–Weil estimate in bounded complexity, Theorem 2.2.2](https://terrytao.wordpress.com/wp-content/uploads/2013/11/expander-book.pdf#page=189) gives the first estimate, since all degrees, numbers of variables and numbers of equations are bounded. Each ordered solution determines the normalized pair of cubics uniquely.

### Overlap with a second sum

Fix which labels are shared, their positions and their signs in the second sum. The existence of a second solution with exactly those shared labels is a constructible condition of bounded complexity on the first surface. For instance, take the two ordered-root systems with their two linear forms, impose the specified equalities and inequalities and project. The bounds on complexity are uniform by elimination in fixed degrees and dimension. Restrict to the open sets used above. If a second tuple includes infinity, the same argument works in homogeneous coordinates for that tuple. We continue to exclude the roots of $`D`$.

Suppose the condition is dense. It holds at the generic point over an algebraic closure of the first function field. First suppose four or five labels are shared. Among the three positive or among the three negative labels there is a shared one $`u`$ and an unshared one $`v`$. Transpose these two in the first solution. By the joint geometric group, or irreducibility and permutation of the ordered roots, the second solution with the same prescribed positions must exist also for the transposed tuple.

Subtract the two second sums. The shared terms cancel except for $`\pm([u]-[v])`$. At most two other labels were used in each second tuple, all outside the six labels of the first. Moving signs across gives equal positive lists of length at most three on each side. The label $`u`$ on one side cannot be matched on the other, contradicting uniqueness over the algebraic closure.

If all six labels are shared, any two labels in one original sign class must have the same second sign. Otherwise the transposition gives $`2[u]=2[v]`$. Thus the only dense cases are the two coincidences stated in the estimate. For every other pattern the closure has dimension at most one and bounded degree, hence $`O(q)`$ rational points by the elementary degree bound for varieties. There are only constantly many patterns. This proves the second estimate.
