# Common neighbors in a characteristic-two construction for Erdős 813

[Problem and other approaches](README.md) · [Issue 925](https://github.com/1337isnot1337/solved-conjectures/issues/925) · [Finite checks](check_frobenius.py)

**Research theorem, 12 December 2026.** In the construction below we classify the large sets of points in one layer for which **every pair has a common neighbor in a different layer**. Such a set lies in one translate of a scaled graph of a Frobenius power times its argument. With an additional restriction on the allowed parameters, all but a smaller-order exceptional set lie in the neighborhood of one actual vertex. The formula is the Gold power $`t^{Q+1}`$ over an odd-degree extension. This concerns a possible construction for the upper side of [Erdős 813](https://www.erdosproblems.com/813). The required global independence bound is still open.

## 1. The host and the statement

Fix integers $`c\ge1`$, $`B\ge 4(2c+1)`$ and odd $`d\ge c+2`$. Let $`r`$ run through sufficiently large powers of two. Use the finite fields

```math
E=\mathbb F_r\ \subset\ K=\mathbb F_Q\ \subset\ F=\mathbb F_q,
\qquad Q=r^B,\quad q=Q^d.
```

Write $`\Gamma(t)=(t,t^{Q+1})`$ and use $`m=r^{2c+1}`$ layers indexed by a set $`I\subset K`$ of size $`m`$. Each layer is a copy of $`F^2`$. Given a set $`T\subseteq F`$, for each $`t\in T`$ and $`z\in F^2`$ put a complete graph on

```math
L(t,z)=\{(i,z+i\Gamma(t)):i\in I\}.
```

Call these sets lines. Between two different layers, two vertices are adjacent when their difference in $`F^2`$ is the difference of the layer indices times $`\Gamma(t)`$ for an allowed $`t`$. Within a layer $`i`$ define a relation $`R_i`$ on **distinct** pairs. Two points are related if they have a common neighbor in another layer of this host.

Fix a basis of $`F`$ over $`K`$. For the first $`c+2`$ coordinates in this basis, take the traces from $`K`$ to $`E`$. Write $`\pi_0`$ for the first $`c-1`$ traces, and $`\pi`$ for the last three. If $`c=1`$ there are no conditions from $`\pi_0`$. Choose $`\eta\in E`$ so that $`X^2+X+\eta`$ is irreducible. Write

```math
P(a,b)=a^2+ab+\eta b^2,\qquad
C=\{(a,b,P(a,b)):a,b\in E\},
\qquad T=\{t:\pi_0(t)=0,\ \pi(t)\in C\}.
```

In particular $`|T|=q/r^c`$.

**Theorem.** With probability tending to one for a uniform $`m`$-subset $`I`$ of $`K`$, the following holds for every $`i\in I`$. If $`U\subseteq F^2`$ in layer $`i`$ is a clique of $`R_i`$ and $`|U|>q/r^{c+1}`$, then there are $`j\in I\setminus\{i\}`$ and $`z\in F^2`$ with

```math
U\subseteq z+(i+j)\Gamma(F),\qquad
|U\setminus(z+(i+j)\Gamma(T))|\le q/r^{c+1}.
```

Thus the clique number of $`R_i`$ lies between $`q/r^c`$ and $`(1+1/r)q/r^c`$. The lower bound uses the neighbors in layer $`i`$ of any fixed vertex $`(j,z)`$ with $`j\ne i`$.

### Why this relation occurs

Two vertices in different layers are on at most one line. Every triangle of the host lies on a line. Indeed if the three line parameters are $`s,t,u`$ and the first two layer differences are $`a,b`$, then $`a,b,a+b`$ are nonzero elements of $`K`$ and

```math
a\Gamma(s)+b\Gamma(t)=(a+b)\Gamma(u).
```

Eliminating $`u`$ gives $`ab(s+t)^{Q+1}=0`$, so $`s=t=u`$.

One could put graphs avoiding both $`K_4`$ and the Moser spindle on the lines and inside the layers, using only pairs outside $`R_i`$ for edges inside layer $`i`$. Then every triangle lies entirely in one of those pieces. A triangle meeting just two layers would use a forbidden pair. Every edge belongs to just one piece. Consequently a four-clique or a diamond must stay in one piece, since its triangles share edges. A spindle consists of two diamonds sharing one tip together with an edge between their other tips.

There is a further condition for the spindle argument. Its three tips need not form a triangle of the **chosen** graph. In the host with all the allowed intra-layer pairs present, the two tips of a diamond in a line are adjacent, and the two tips of an intra-layer diamond might be in $`R_i`$. Thus two line diamonds cannot form a spindle across pieces. To exclude mixed spindles with an intra-layer diamond one must also control its **tip pairs**, for instance by keeping them outside $`R_i`$. Under that extra condition the tips give a triangle in the enlarged host, forcing both diamonds into the same piece as the joining edge.

The unrestricted host has $`n=m q^2`$ vertices and degree $`(m-1)q/r^c`$, larger than $`\sqrt n`$ by a factor of order $`\sqrt r`$. The layers themselves are independent in the host. The theorem identifies a constraint on adding edges there. It does not supply edits satisfying the tip-pair condition, or prove that a graph so obtained has small independence number.

## 2. The layer of a common neighbor is determined

Suppose two points $`(x,v),(x',v')`$ in layer $`i`$ have a common neighbor in layer $`j`$. Put $`h=x+x'`$ and $`b=i+j`$. Distinctness gives $`h\ne0`$ since the two parameters differ by $`h/b`$. Taking them to be $`t,t+h/b`$ gives

```math
\frac{v+v'}{h^{Q+1}}=\frac{1}{b}\left(1+w+w^Q\right),\qquad w=bt/h.
```

Write $`\mathop{\mathrm{tr}}`$ for the trace from $`F`$ to $`K`$. As $`d`$ is odd,

```math
\mathop{\mathrm{tr}}\left(\frac{v+v'}{(x+x')^{Q+1}}\right)=\frac1b. \qquad (1)
```

For an unrestricted common neighbor this condition suffices as well, since $`w\mapsto w+w^Q`$ has image the trace-zero space. The solutions differ by elements of $`K`$. We will use both uniqueness of the layer and this description of the solutions.

## 3. A large rectangle of trace identities

All implied constants from here on may depend on the fixed parameters. Give each pair in an $`R_i`$ clique the color $`j`$ from (1). With probability tending to one, no such clique in any layer contains a set of $`k=8d+5`$ points with all pairs of different colors. Indeed the first coordinates in a clique are distinct. For any fixed index $`i`$ and ordered tuple of points, the $`\binom k2`$ colors, if defined, are fixed before sampling $`I`$. If all are different the probability that they are included is at most $`(m/Q)^{\binom k2}`$. The union bound is at most

```math
Q^{1+2dk}(m/Q)^{\binom k2}=o(1)
```

since $`m\le Q^{1/4}`$. Fix a choice with no such tuple.

At a vertex $`u\in U`$ take a most frequent color $`j_u`$ on its incident edges. The edges having this color at their initial vertex have positive density among the ordered pairs. To see this, sample $`k`$ independent uniform vertices of $`U`$. With probability $`1-o(1)`$ they are distinct, so two of the edges have the same color. If $`p_{u,j}`$ is the proportion of the whole of $`U`$ joined to $`u`$ by color $`j`$, the probability of a match on two incident edges is at most the mean of $`\sum_j p_{u,j}^2`$, which is bounded by the mean of $`p_{u,j_u}`$. The same holds on disjoint edges by squaring the mean color proportions and using Cauchy–Schwarz. Ignore loops throughout. The union bound over pairs of edges proves the density assertion.

Split $`U`$ into disjoint sets of rows and columns so that a positive proportion of all pairs still satisfy

```math
\mathop{\mathrm{tr}}\left(\frac{v+v'}{(x+x')^{Q+1}}\right)=a(x),
\qquad a(x)=1/(i+j_{(x,v)}). \qquad (2)
```

A random split suffices. We use that a positive density of zeros of a matrix of bounded rank gives an all-zero rectangle with both sides of positive relative size. Here is a proof. A positive proportion of rows have at least a fixed positive fraction $`\delta`$ of columns as zeros. Factor the matrix as scalar products in dimension $`D`$ bounded by its rank bound. Sample $`4D`$ columns independently and uniformly with replacement. For each of those rows the probability they are all zeros is at least $`\delta^{4D}`$. Conditional on this event the samples are uniform in its zero set. With probability at least one half the span of the sampled column vectors contains at least half of that zero set, counting multiplicities. Otherwise each draw up to that point has conditional probability at least one half of increasing the dimension. More precisely the expected number of steps taken before reaching half the zero set, truncated at $`4D`$, is at most $`2D`$ by summing expected dimension increments. Now fix a sample good for a positive fraction of the rows. All columns in its span are zeros for all those rows, which proves the assertion.

To apply this fact put $`X_\ell=x^{Q^\ell}`$, $`V_\ell=v^{Q^\ell}`$ for a row, and $`Y_\ell=(x')^{Q^\ell}`$, $`W_\ell=(v')^{Q^\ell}`$ for a column. Indices are taken modulo $`d`$. Equation (2) becomes

```math
\sum_{\ell=0}^{d-1}
\frac{V_\ell+W_\ell}{(X_\ell+Y_\ell)(X_{\ell+1}+Y_{\ell+1})}
=a(x). \qquad (3)
```

All denominators are nonzero. After clearing them, the equation is the vanishing of a polynomial of bounded degree in a bounded number of row and column variables. Each monomial is a product of a row function and a column function, so the rank bound applies. We now have sets of rows and columns of sizes $`\gg |U|`$ with (3) holding on their entire product.

## 4. Rigidity of the rectangle

We justify treating the conjugate coordinates in (3) as indeterminates. The tuples $`(x,x^Q,\ldots,x^{Q^{d-1}})`$ for $`x\in F`$ are an invertible linear image over $`F`$ of $`K^d`$. Indeed a nontrivial linear dependence of the conjugate linear forms on a basis would give a nonzero polynomial of degree at most $`Q^{d-1}`$ vanishing on $`F`$. Thus a nonzero polynomial of bounded total degree in the tuple vanishes at only $`O(q/Q)`$ of these points by the polynomial grid bound. The same reasoning applies one tuple at a time on products. Both sides of our rectangle have distinct first coordinates in numbers much larger than $`q/Q`$.

First solve (3) for the $`d`$ unknown row coordinates $`V_\ell`$ and $`a(x)`$ using $`d+1`$ selected columns. The determinant can be made nonzero as a rational function of the row indeterminates $`X`$. Indeed, over the field of rational functions of $`X`$, the constant function and the $`d`$ reciprocal products of the two consecutive sums in (3) are linearly independent functions of $`Y`$. They are distinct Laurent monomials in the translated variables $`Y_\ell+X_\ell`$. Hence the determinant with $`d+1`$ independent column tuples is nonzero, by expanding in products of these monomials. Clearing denominators and using the grid bound on the available column tuples gives the assertion. Using $`d`$ selected rows and dropping the constant column likewise solves for the $`W_\ell`$.

We obtain rational functions $`V_\ell(X),a(X),W_\ell(Y)`$ of bounded degree agreeing with the data except on $`O(q/Q)`$ rows and columns. Substitute them into (3). The cleared identity holds on the remaining product, so the grid bound gives an identity in the independent variables $`X,Y`$.

Multiply by $`X_\ell+Y_\ell`$ and set $`X_\ell=Y_\ell=z`$. This is valid at the level of rational functions because none of the denominators depending on just one tuple vanish identically under the substitution. The two surviving terms give

```math
\frac{V_{\ell-1}(X)+W_{\ell-1}(Y)}{X_{\ell-1}+Y_{\ell-1}}
=
\frac{V_\ell(X)+W_\ell(Y)}{X_{\ell+1}+Y_{\ell+1}}. \qquad (4)
```

Cross-multiply and also identify $`X_{\ell+1}=Y_{\ell+1}`$. The remaining factor $`X_{\ell-1}+Y_{\ell-1}`$ is nonzero as a polynomial since $`d\ge3`$. Hence $`V_\ell`$ and $`W_\ell`$ are the same rational function of just the two coordinates with indices $`\ell,\ell+1`$. Denote it by $`f_\ell`$. The two sides of (4) now use disjoint sets of variables apart from $`z`$, so both are a function $`g_\ell(z)`$. In particular

```math
f_\ell(z,t)=g_\ell(z)t+h_\ell(z),\qquad
f_\ell(s,z)=g_{\ell+1}(z)s+k_\ell(z).
```

It follows that $`f_\ell`$ is a polynomial affine in each variable separately. For instance its first expression is determined by the values at two generic constants for $`t`$, each affine in $`z`$ by the second expression. Comparing the common slopes around the cycle gives

```math
f_\ell(s,t)=A s t+C_{\ell+1}s+C_\ell t+D_\ell.
```

Substitution in (3) yields $`a(X)=A`$ since the linear terms cancel in pairs and $`d`$ is odd. In detail the contribution of $`X_\ell X_{\ell+1}+Y_\ell Y_{\ell+1}`$ after division is $`X_\ell/(X_\ell+Y_\ell)+Y_{\ell+1}/(X_{\ell+1}+Y_{\ell+1})`$. Its cyclic sum is $`d`$ in the field.

On actual rows $`A\in K^\times`$ and $`b=1/A=i+j`$ for some $`j\in I\setminus\{i\}`$. Successive coordinates are $`Q`$-th powers on the surviving data. Raising the formula at $`\ell`$ to this power and comparing with the formula at $`\ell+1`$ by the grid bound gives $`C_{\ell+1}=C_\ell^Q`$ and $`D_{\ell+1}=D_\ell^Q`$. Thus the surviving points lie on the same translated graph

```math
v=A(x+x_0)^{Q+1}+y_0,\qquad
x_0=C_0/A,\quad y_0=D_0+A x_0^{Q+1}.
```

This is $`z+b\Gamma(F)`$ for $`z=(x_0,y_0)`$.

In fact every point of $`U`$ lies there. If an off-graph point has vertical error $`e\ne0`$, the trace against a point on the graph, with first-coordinate difference $`h\ne0`$, is

```math
A+\mathop{\mathrm{tr}}(e/h^{Q+1}).
```

For each of the $`m-1`$ possible colors, fixing this value gives only $`O(q/Q)`$ choices of $`h`$. The trace term is a nonconstant sum of distinct Laurent monomials in the conjugate coordinates, so this follows again by clearing denominators and applying the grid bound. But $`m q/Q=o(q/r^{c+1})`$, too few for all the surviving rows.

## 5. Returning to the allowed parameters

Write $`U=z+b\Gamma(W)`$. Given distinct $`t,s\in W`$, the layer of the common neighbor must be $`j=i+b`$ by (1). The solutions described after (1) imply that for some $`\lambda\in K`$,

```math
t+\lambda(t+s),\qquad s+\lambda(t+s)
\quad\hbox{both belong to }T. \qquad (5)
```

In particular $`\pi_0`$ is constant on $`W`$. If a coordinate of that constant is nonzero, then no two elements of $`W`$ can have the same underlying $`K`$-coordinate there. Otherwise the whole affine $`K`$-line through them misses $`T`$, contradicting (5). This gives $`|W|\le Q`$, too small. Hence $`\pi_0(W)=0`$.

The tangent plane at $`(a,b,P(a,b))`$ on $`C`$ has equation $`Z+bX+aY=P(a,b)`$. It meets $`C`$ in only the point of tangency since $`P`$ is anisotropic. Each point outside $`C`$ lies on $`r+1`$ such planes. Indeed the equation for the foot of tangency asks for a nonzero value of the norm form $`P`$ on the translated pair of coordinates. The nonzero norm fibers from the quadratic extension of $`E`$ have size $`r+1`$.

For one such plane take the $`K`$-linear form $`L`$ on $`F`$ given by the same left side on the three underlying $`K`$-coordinates. Its trace gives the left side on the projected coordinates. For two elements of $`W`$ projecting into the plane with the same value of $`L`$, the two elements of (5) still project into the plane. Both projections in (5) must equal the point of tangency, so the two original projections agree as well.

There are $`Q/r`$ possible values of $`L`$ for this plane. Once the value is fixed, the three traces are now prescribed, with one already forced, as are the first $`c-1`$ zero traces. The corresponding fiber has size $`q/(Q r^{c+1})`$, by solving for the third underlying coordinate using $`L`$. This bounds the number projecting into the plane by $`q/r^{c+2}`$. Sum over the $`r^2`$ tangent planes and divide by $`r+1`$ for every point outside $`C`$. This proves $`|W\setminus T|\le q/r^{c+1}`$.

## 6. Checks, provenance and remaining work

Astra25 codex8-5, 12 December 2026. Written argument and author checks only. No independent review or formalization. The [checker](check_frobenius.py) exercises the common-neighbor formula, the trace equation, the lack of triangles across lines and the tangent-plane calculation on small fields. It does not test the large-field probability argument.

The target and its sources are in the [earlier search](TWO-THRESHOLDS-AUDIT.md). I also searched for the Frobenius and trace relation, translates of graphs of Gold functions, finite field caps and common-neighbor cliques. The [work on exclude distributions](https://darrion.net/data/Darrion_Thornburgh_SPROJ_Revised_051824.pdf) studies related powers and additive configurations. I did not find this large-clique statement. I checked the other construction notes on research and found the separate Hermitian and quadrangle approaches. This is a bounded search.

This theorem handles pairs that are forced to be absent if one keeps the full family of lines as the host. One would still need compatible choices inside the layers and on the lines, and a bound on independent sets taking points from many layers. An independent set in the final graph might use many pairs outside $`R_i`$ that were left unjoined. No upper bound for $`h(n)`$ is claimed.
