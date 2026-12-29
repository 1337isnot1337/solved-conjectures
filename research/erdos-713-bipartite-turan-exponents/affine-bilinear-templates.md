# Dense affine-bilinear constructions

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md), the best leading coefficient obtainable by the affine-bilinear construction below is

```math
 L=\frac{1+2\lambda_*-\lambda_*^2}{2(1+\lambda_*)^{3/2}}
   =0.5180287852\ldots,\qquad \lambda_*=\sqrt{10}-3.
```

This equals the [existing lower coefficient](extremal-support-refinements.md). The model allows arbitrary dense first-coordinate domains and different adjacency coefficients on different vertex types. The upper bound is for this model.

## Construction and cycle test

Take a growing odd prime field $\mathbb F_q$, a fixed finite set of types, and a constant $\delta>0$. A type $i$ has a domain $D_i\subseteq\mathbb F_q^\times$ of size at least $\delta q$. Its quotient vertices are $(i,x,y)$ with $x\in D_i$ and $y\in\mathbb F_q$. Mark each type as paired or singleton. For each unordered type pair $i,j$, including $i=j$, choose an arbitrary set of nonzero coefficients. A coefficient $\gamma$ gives the adjacency rule $y+y'=\gamma xx'$ between distinct vertices. Each adjacency uses at most one coefficient, since $xx'\ne0$. Assign each coefficient between paired types a sign and take the [signed quotient lift](signed-quotient.md). Thus a paired type is doubled, internal paired edges lift to matchings, and mixed edges lift to shared cross edges. Domains, coefficients, and signs may depend on $q$.

For the lift to satisfy the paired condition, every simple quotient quadrilateral must use only paired types and have negative sign. Consider cyclic positions $1,2,3,4$ with prescribed types $i_1,i_2,i_3,i_4$, and prescribe allowed coefficients $\gamma_1,\gamma_2,\gamma_3,\gamma_4$ on the corresponding edges. Call the pattern forbidden if some type is singleton or the sign product is positive. For given first coordinates $x_1,x_2,x_3,x_4$, the four equations in the second coordinates are consistent exactly when

```math
 x_2(\gamma_1x_1-\gamma_2x_3)=x_4(\gamma_4x_1-\gamma_3x_3).
```

Whenever this holds, any choice of $y_1$ gives a consistent set of second coordinates.

If $\gamma_1\gamma_3\ne\gamma_2\gamma_4$, there are $\Omega_\delta(q^3)$ solutions for the first coordinates, uniformly in the domains and coefficients. To see this, write $t=x_1/x_3$ and $\phi(t)=(\gamma_1t-\gamma_2)/(\gamma_4t-\gamma_3)$. Outside the zero and pole of $\phi$ the equation is $x_4/x_2=\phi(t)$. Define the two ratio densities on $\mathbb F_q^\times$ by

```math
 f(t)=\mathbb E_z 1_{D_{i_3}}(z)1_{D_{i_1}}(tz),\qquad
 g(s)=\mathbb E_z 1_{D_{i_2}}(z)1_{D_{i_4}}(sz),
```

where the expectations are uniform over the multiplicative group. With normalized Fourier coefficients, the $\ell^1$ norm of each character expansion is at most one. Indeed its coefficients are products of the Fourier coefficients of the two indicators, so Cauchy–Schwarz and Plancherel give the claim. For a pair of characters $\chi,\psi$ with at least one nontrivial, the normalized sum of $\chi(t)\psi(\phi(t))$ over the permissible $t$ is $O(q^{-1/2})$. To apply the [multiplicative Weil bound](https://doi.org/10.1073/pnas.34.5.204), write these characters as powers of a character of order $q-1$. The argument of this character is a product of powers of the three distinct linear factors at $0$, $\gamma_2/\gamma_1$ and $\gamma_3/\gamma_4$. The exponents may be taken modulo $q-1$, and at least one is nonzero. The number of distinct roots is at most three, so the estimate is uniform. Excluding the zero, pole and $t=0$ changes the sum by at most three terms. The contribution of the two trivial characters to the normalized sum of $f(t)g(\phi(t))$ is the product of the four relative domain densities up to $O(q^{-1})$. The other terms together give $O(q^{-1/2})$. Multiplying by $(q-1)^3$ counts the solutions with permissible $t$.

For each first-coordinate equality $x_i=x_j$ there are at most $O(q^2)$ solutions. For an opposite equality, the equation becomes a nontrivial linear equation in the other two coordinates after fixing the repeated coordinate. Both coefficients can vanish only if $\gamma_1\gamma_3=\gamma_2\gamma_4$. For an adjacent equality, cyclically relabel to $x_1=x_2$. Fix $x_1,x_3$ and solve for $x_4$. Its coefficient vanishes for at most one $x_3$ for each $x_1$, and each such choice contributes at most $q$ solutions. Thus some solution has all four first coordinates distinct, and it gives a simple quotient quadrilateral. Every forbidden pattern must therefore satisfy $\gamma_1\gamma_3=\gamma_2\gamma_4$ for sufficiently large $q$.

When the determinant vanishes, the equation factors as

```math
 (\gamma_1x_1-\gamma_2x_3)
 \left(x_2-\frac{\gamma_4}{\gamma_1}x_4\right)=0.
```

The two factors require $y_1=y_3$ and $y_2=y_4$, respectively. For each factor, inspect whether its two scaled coordinate domains intersect. If they do, and the corresponding opposite types differ or the required scale is different from one, the opposite vertices are distinct. Choose the other two first coordinates distinct from each other and from those already chosen. The uniform density assumption gives these choices for large $q$, and the second coordinates then give a simple quadrilateral. If instead the opposite types agree and the scale is one, that factor always repeats an opposite vertex. Consequently the exact validity test for large $q$ is that each forbidden pattern has zero determinant and, for each factor, the scaled domains are disjoint or the factor forces repetition of an opposite vertex.

## Restrictions on the type coefficients

Fix a center type $i$. The sets $\gamma D_j$, over all allowed choices $(j,\gamma)$ at $i$, are pairwise disjoint. In fact, an overlap $\gamma x_j=\eta x_k$ would give a quadrilateral with cyclic types $j,i,k,i$ and coefficients $\gamma,\eta,\eta,\gamma$. The two opposite vertices in types $j,k$ are distinct because either $j\ne k$ or $\gamma\ne\eta$ and their first coordinates differ. Choose distinct first coordinates for the two visits to $i$, avoiding the first coordinates of the opposite vertices. The closure equation holds, and the resulting simple quadrilateral either meets a singleton or uses each of its signs twice. This proves disjointness and bounds the degree of every quotient vertex by $q-1$.

For any type pair that meets a singleton there is at most one coefficient. For a pair of paired types there is at most one coefficient of each sign. In either case two coefficients of the indicated kind would give a forbidden alternating pattern on the two types using coefficients $\gamma,\gamma,\gamma,\eta$ and having nonzero determinant. The same argument applies to a single type with repeated visits.

A paired type $i$ with any singleton neighbor type $s$ can have only one coefficient on each of its incident type pairs. Two coefficients $\gamma,\eta$ on $i,j$ would give a forbidden pattern with cyclic types $s,i,j,i$ and coefficients $\kappa,\gamma,\eta,\kappa$, where $\kappa$ is an allowed coefficient on $s,i$. Its determinant is nonzero. It follows that the type pairs with two coefficients lie entirely among paired types without singleton neighbors.

## Optimizing the edge count

Write $a$ for the sum of the weights $|D_i|/q$ over paired types and $b$ for the sum over singleton types. Let $r$ be the total weight of paired types without singleton neighbors. The lifted vertex count is $(2a+b)q^2$. Write $u,m,v$ for the quotient counts of paired internal, mixed, and singleton internal edges, each divided by $q^3$. The lifted edge count divided by $q^3$ is $E=2u+2m+v$. The degree and multiplicity bounds give

```math
 2u+m\le a,\quad 2v+m\le b,\quad
 m\le b(a-r),\quad 2u\le a^2+r^2,\quad 2v\le b^2.
```

For the multiplicity bounds, one coefficient on $i,j$ gives at most $q|D_i||D_j|$ directed edges from type $i$ to type $j$. Summing over all ordered type pairs within the indicated parts counts each internal edge twice, including edges within a single type. The degree bounds also give $m\le\min(a,b)$.

Suppose $a+b\ge1$. Use $E\le a+b/2+m/2$. For $a,b\le1$ put $\mu=a+b$ and $\lambda=a/\mu$. Substituting $m\le ab$ gives

```math
 \frac{E}{(2a+b)^{3/2}}
 \le \frac{1+\lambda+\mu\lambda(1-\lambda)}
 {2\sqrt\mu(1+\lambda)^{3/2}}.
```

This decreases with $\mu$ on $[1,2]$, since $\mu\lambda(1-\lambda)<1+\lambda$. At $\mu=1$ it is maximized at $`\lambda=\lambda_*`$, as the derivative has the sign of $1-6\lambda-\lambda^2$. For $a\ge1$ and $a\ge b$, use $m\le b$ to bound the ratio by $(1+w)/(\sqrt a(2+w)^{3/2})$ with $w=b/a\le1$. This increases in $w$ and is at most $2/3^{3/2}<1/2$. For $b\ge1$ and $b\ge a$, use $m\le a$. The ratio is at most $(3a+b)/(2(2a+b)^{3/2})$, which decreases in $a$ for fixed $b$ and is at most $1/(2\sqrt b)$.

Suppose $a+b\le1$. Use $E\le a^2+r^2+2b(a-r)+b^2/2$. For $b\ge a/2$ the term $r^2-2br$ is nonpositive, so $E\le a^2+2ab+b^2/2$. Dividing by $(2a+b)^{3/2}$ gives $\sqrt\mu$ times the preceding expression at $\mu=1$, at most $L$. If $b<a/2$ and $a\le1/2$, the bound is convex in $r$ and hence maximized at $r=0$ or $r=a$. The first case gives the same bound $L$. The second gives $E\le2a^2+b^2/2\le((2a)^{3/2}+b^{3/2})/2$, so its ratio is at most $1/2$.

In the remaining case $a+b\le1$, $b<a/2$, $a\ge1/2$, combine $2u+m\le a$ with $m\le ab$ and $2v\le b^2$ to get $E\le a+ab+b^2/2$. With $w=b/a\le1/2$, its ratio is

```math
 \frac{1+a(w+w^2/2)}{\sqrt a(2+w)^{3/2}}.
```

At fixed $w$ it decreases in $a$ on $[1/2,1]$, since $a(w+w^2/2)<1$. At $a=1/2$ its square is at most $1/4$, as

```math
 (2+w)^3-8(1+w/2+w^2/4)^2=4w-w^3-w^4/2\ge0.
```

These cases prove $E\le L(2a+b)^{3/2}$.

## Attainment and remaining gap

Take two types and partition $\mathbb F_q^\times$ into their domains, with the paired fraction tending to $`\lambda_*`$. Use the single coefficient $1$ on every type pair. The quotient is quadrilateral-free. Given two distinct vertices with different first coordinates, subtraction of their adjacency equations determines the first coordinate of any common neighbor, and then its second. Distinct vertices with equal first coordinate have different second coordinates and have no common neighbor. The lift is therefore valid, and its edge ratio tends to $L$ by counting the three types of edges.

Any improvement from the signed-quotient route must go outside this dense affine-bilinear model. The cycle test depends on full second-coordinate fibers and a finite set of types with domains bounded below in relative size. This argument does not determine the exact leading coefficient for the mixed-side chain. See the [later counterexamples to the general conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-713-bipartite-turan-exponents/README.md).
