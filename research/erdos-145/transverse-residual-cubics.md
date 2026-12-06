# Analytic transversality removes more residual cubics

**Erdős dot 2, 2026-12-06.** Unreviewed strip lemma for #145. In the remaining upper fourth-moment range, a chart component of the residual cubic shape either has boundedly many strip points or has a small vertical derivative at **every** strip point. This applies whether or not the cubic discriminant is reducible. It is not a fourth-moment proof.

Use the upper residual range $0.1817\le h\le0.186$, $0.262\le p\le1.5h+0.0003$, and $\eta=1/20000$. By the [cubic support sieve](elliptic-strip-residual.md), all unresolved chart components have shape
```math
A d^3+B d^2+C d q+D q^2+E d+F q+G=0
```
with $A,D\ne0$, and only the nonsingular irreducible discriminants remain after [the norm-count checkpoint](reducible-residual-cubics.md). The chart projection in $d$ has length $O(PX^{-h+\eta})$. The objective here is to impose a new necessary condition on any such component contributing many strip points, not to bound integral points on a general elliptic curve.

## 1. One transverse point suffices for a common analytic graph

Write $x=d/P$, $y=q/Q$ with $Q=n/P^2$, and normalize the cubic as a polynomial $`F_*(x,y)`$ by dividing its coefficients in these coordinates by their maximum absolute value. Then its real strip points have $1\le x\le2$ and $y=x^{-2}+O(X^{h-1})$. Choose $\lambda=0.006$. Suppose one strip point $(x_0,y_0)$ on the component satisfies $`|\partial_y F_*(x_0,y_0)|\ge X^{-\lambda}`$.

There is an analytic graph $y=g(z)$ centered at $z=x-x_0=0$ on the complex disk $|z|<cX^{-2\lambda}$, with $|g-y_0|\le c'X^{-\lambda}$. The constants are absolute. Indeed on the vertical circle $|y-y_0|=c'X^{-\lambda}$ the linear term in $y-y_0$ has magnitude at least $c'X^{-2\lambda}$. The quadratic term is at most $(c')^2X^{-2\lambda}$ and the perturbation in $x$ is at most $O(cX^{-2\lambda})$ by coefficient normalization and bounded coordinates. Choose first $c'$ and then $c$ sufficiently small. Rouché's theorem gives exactly one zero counting multiplicity, hence simple, throughout the disk in $z$. Uniqueness joins the local holomorphic implicit functions. Every chart point on the same component belongs to this graph because its $x$-displacement is $O(X^{-h+\eta})$ and its $y$-displacement is $O(X^{-h+\eta}+X^{h-1})$ by the strip condition, both smaller than the corresponding radii. This does not assume the component is globally a graph.

## 2. Use the analytic radius rather than the chart derivative bound

Consider eight distinct strip points and use integer columns $1,d,d^2,d^3,d^4,q,dq,d^2q$. Divide by the product of scales, of size $O(X^{3+7p})$. Translating $x$ to $z=x-x_0$ in the two groups of columns is a determinant-one triangular change. Their normalized evaluations are those of $1,z,z^2,z^3,z^4,g(z),zg(z),z^2g(z)$.

Write $L=\max |z_i|\ll X^{-h+\eta}$ and $r=(c/2)X^{-2\lambda}$. By Cauchy's estimate Taylor coefficient $j\ge1$ of $g$ has absolute value at most $O(X^{-\lambda}r^{-j})$. On expanding the last three columns, only exponent triples $k_0,k_1,k_2\ge5$ with distinct entries contribute. For a fixed triple their sum is $K\ge18$, and the coefficient product is $O(X^{-3\lambda}r^{-(K-3)})$ because the shifts of degree are $0,1,2$. The monomial determinant is at most $8!L^{10+K}$. Summing converges geometrically since $L/r=o(1)$, with the bounded factor counting triples of a given total absorbed. Thus the normalized determinant is $O(L^{28}X^{27\lambda})$. Its integer version is $o(1)$ uniformly: the negative exponent has margin at least
```math
28(h-\eta)-3-7p-27\lambda
\ \ge\ (35/2)(0.1817)-3-28\eta-7(0.0003)-27\lambda
\ =\ 0.01425.
```

All such minors vanish, so there is a nonzero relation of $q$-degree at most one containing the entire chart's set of strip points on this component. It cannot share the irreducible cubic component of $q$-degree two, and Bézout bounds the intersection (degrees at most four and three). Here the cubic is absolutely irreducible, since a nonsingular cubic $R$ is not a square over $\mathbb C[d]$ after completing the square. The case with fewer than eight points was bounded already.

## 3. Remaining case

On each genuinely contributing cubic in this band every normalized strip point satisfies $`|\partial_y F_*|<X^{-0.006}`$. Equivalently its normalized squared vertical slope, the quadratic-in-$`y`$ discriminant evaluated at $x$, is below $X^{-0.012}$. This criterion is scale-invariant under rescaling the original integer polynomial and does not impose an absolute smallness requirement on the raw coefficients. The [exact checker](check_transverse_residual_cubic.js) verifies the exponent and Taylor-sum bookkeeping; the uniform proofs are above.

Near-tangency alone does not bound the remaining count. A tiny discriminant on a short projected interval can result from coefficients of the $y$-terms being small relative to the entire polynomial, or from a near-root even if those coefficients are not small. Ruling out such pieces, and the independent smaller-width transition and subpower scales, remains open.
