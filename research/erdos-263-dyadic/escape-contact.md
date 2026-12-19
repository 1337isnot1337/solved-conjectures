# How far can a polynomial cancel the Laurent series?

[Application to Erdős 263(i)](escape-rate.md) · [Finite checks](check-escape.py)

**Order bound.** Suppose $`9/10\le r_i\le11/10`$ for all $`i\ge0`$, and $`g_i(z)=z+O(1)`$ are Laurent series at infinity satisfying

```math
 f_i(z)=z+z^2/r_i,\qquad g_{i+1}(f_i(z))=g_i(z)^2/r_i.
```

For any nonzero complex polynomial $`P(X,Y)`$ of total degree $`m\ge1`$, the series $`P(z,g_0(z))`$ is nonzero and its order in $`1/z`$ is at most $`64m^4`$. Index zero here can be the start of any late tail of the [escape-rate functions](escape-rate.md#functions-at-infinity).

The proof uses reflection about each quadratic's critical point. A polynomial with sufficiently long cancellation must share this reflection symmetry. Repeatedly passing to the next quadratic preserves the symmetry for a long time. We show that a branch of an algebraic function would then have too many distinct inverse images.

## Reflection and passage to the next index

Write $`v_i(P)`$ for the order in $`1/z`$ after substituting $`(z,g_i(z))`$, with value $`+\infty`$ for the zero series. Always $`v_i(P)\ge-\deg P`$. It suffices to prove the bound for irreducible polynomials, since orders add and the sum of fourth powers of degrees is at most the fourth power of their sum.

Let $`P_i`$ be irreducible of degree $`m_i`$ and suppose $`v_i(P_i)\gt2m_i^2`$. Both variables occur, since a univariate polynomial of positive degree has negative order. With $`t_i(X)=-r_i-X`$ we have

```math
 g_i(t_i(z))=-g_i(z),\qquad P_i(t_i(X),-Y)=c_i P_i(X,Y) \tag{1}
```

for some nonzero constant $`c_i`$. The first equality follows from the functional equations, equality of the squares and the leading terms. For the second, the two polynomials have the same order upon substitution. If nonassociate, their resultant in $`Y`$ is a nonzero polynomial in $`X`$. By the Sylvester determinant it is a linear combination of the two with multipliers of degree at most $`m_i-1`$ in $`Y`$ and $`(2m_i-1)m_i`$ in $`X`$. Indeed the multiplier coefficients are minors of a matrix of size at most $`2m_i`$ with entries of $`X`$-degree at most $`m_i`$. Substitution would give the resultant positive order, impossible for a nonzero polynomial in $`z`$.

Construct the next irreducible polynomial using the following two rules, with normalization up to scalars.

* If $`P_i`$ is even in $`Y`$, (1) makes it invariant under $`t_i`$ in $`X`$ alone. The negative sign would force the factor $`X+r_i/2`$. Thus
```math
 P_i(X,Y)=P_{i+1}(f_i(X),Y^2/r_i).
```
* Otherwise the polynomials $`P_i(X,Y)`$ and $`P_i(X,-Y)`$ are nonassociate, since an odd polynomial would be divisible by $`Y`$. Their product is invariant under the two reflections separately. Put
```math
 P_i(X,Y)P_i(X,-Y)=P_{i+1}(f_i(X),Y^2/r_i). \tag{2}
```

In both cases the invariant polynomials are exactly the polynomials in $`f_i(X),Y^2/r_i`$, by centering $`X`$ at $`-r_i/2`$. In the second case any nonconstant factor from a factorization of $`P_{i+1}`$ must pull back to a product containing both exchanged irreducibles. Thus $`P_{i+1}`$ is irreducible in both cases.

The substitution doubles total degree and doubles Laurent order at the next index. In the even case $`m_{i+1}=m_i/2`$ and $`v_{i+1}(P_{i+1})=v_i(P_i)/2`$. In (2) we have $`m_{i+1}=m_i`$ and

```math
 v_{i+1}(P_{i+1})\ge (v_i(P_i)-m_i)/2.
```

## How long the reflections must persist

Suppose $`P_0=P`$ violates the asserted bound. Let $`k`$ be least with $`2^k\gt 2m^2`$, so $`2^k\le4m^2`$. Through $`i=k+1`$ the preceding construction is valid inductively, since

```math
 v_i(P_i)\ge 2^{-i}v_0(P)-m\gt 7m^2.
```

In particular (1) holds at all these indices.

We first show that the constant and leading coefficients in $`Y`$ of $`P_0`$ are nonzero constants in $`X`$. Neither is identically zero by irreducibility and actual dependence on both variables. For either coefficient, denoted by $`a_i(X)`$, our two rules give

```math
 a_{i+1}(f_i(X))=\text{nonzero constant}\cdot a_i(X)^{e_i},
 \qquad e_i=1\ \text{or}\ 2.
```

If $`a_0`$ were nonconstant, so would be $`a_k`$. Every preimage of a root of $`a_k`$ under $`f_{k-1}\circ\cdots\circ f_0`$ would be a root of $`a_0`$. Each quadratic has critical point $`-r_i/2`$ and critical value $`-r_i/4`$. The critical values lie in $`(-3/10,0)`$, an interval mapped into itself by every quadratic, disjoint from all the critical points. Thus each orbit can pass through at most one critical point. Each preimage has multiplicity at most two. This gives at least $`2^{k-1}\gt m`$ distinct roots, impossible.

The same identities now show that both coefficients stay nonzero constants at every constructed step. We can therefore normalize each $`P_i`$ to be monic in $`Y`$. All its roots over any finite $`X`$ are finite and nonzero.

## Detecting a branch after squaring

Say $`P_i`$ **splits at** $`a\in\mathbb C`$ if all its roots in $`Y`$ are holomorphic functions of $`X`$ near $`a`$, allowing coincidence at $`a`$. At a point where it fails to split the discriminant in $`Y`$ vanishes. This discriminant is nonzero as a polynomial in $`X`$ by separability and has degree at most $`2m_i^2`$ by the resultant formula.

There are two useful facts about splitting.

1. If $`P_i`$ splits at $`a`$ and $`f_i'(a)\ne0`$, then $`P_{i+1}`$ splits at $`f_i(a)`$. Indeed one can use the local inverse of $`f_i`$ and square the root functions divided by the scale as in the two rules. More explicitly, the polynomial in $`Y`$ on the right of either rule splits locally. Its roots come in opposite pairs of germs, so replacing each pair by the square of one member divided by $`r_i`$ gives all the roots at the next index.
2. In case (2), $`P_{i+1}`$ **cannot** split at $`v=-r_i/4`$. If it did, each local root function $`h`$ would give two holomorphic germs $`\pm\sqrt{r_i h(f_i(X))}`$ at the critical point. Both germs are even about $`-r_i/2`$, since $`h(v)\ne0`$ and the local square root can be chosen before composing. Every monic factor of the split polynomial has roots from this list, by factorization over the field of meromorphic germs. In particular $`P_i`$ would be even about the critical point in $`X`$ alone. Its coefficients are polynomials so this holds identically. Then (1) makes it even in $`Y`$ as well, a contradiction. Here monicity rules out the negative sign, since otherwise $`Y`$ divides $`P_i`$.

Suppose now $`i\ge k`$ and the reflection (1) is available also at $`i+1`$. In case (2), the second fact and that next reflection give failure of splitting at the reflected point

```math
 v'=-r_{i+1}+r_i/4\le -9/10+11/40\lt -3/10.
```

No critical value can reach this point under later maps. Consequently it has $`2^{i+1}`$ distinct preimages at index zero. By the first fact each must be a root of the discriminant of $`P_0`$. This exceeds $`2m^2`$. Thus the step at $`i`$ must be even in $`Y`$.

Starting at $`k`$, we can continue indefinitely. Initially both $`P_k,P_{k+1}`$ have order greater than seven times the square of their degree. Whenever the step at $`i`$ is even, the degree and order both halve, so the ratio of order to degree squared doubles. To justify the induction, if $`v_{i+1}(P_{i+1})\gt 7m_{i+1}^2`$, either rule gives $`v_{i+2}(P_{i+2})\gt2m_{i+2}^2`$. Thus the reflection needed to force the step at $`i+1`$ is available. This would halve positive integer degrees forever. The contradiction proves the bound.
