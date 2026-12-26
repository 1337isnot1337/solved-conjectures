# Transitive substitutions in singleton tournaments

**Partial theorem for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263).** For each vertex of any tournament on at most four vertices, substitute a transitive tournament of arbitrary size. Direct all arcs between parts as in the original tournament. The polynomial counting orders by forward arcs is symmetric unimodal. The same conclusion holds when each strongly connected component separately has this form.

In particular, this treats a cyclic arrangement $`A\to B\to C\to A`$ of three transitive parts of arbitrary sizes. Taking each size at least $`s`$ gives $`s`$ vertex-disjoint directed triangles. Thus the number of vertices needed to make the tournament transitive by deletion is unbounded.

For singleton words each two-letter projection contributes one exactly when its later letter wins. Reversing the order therefore gives the forward-arc enumerator for the [Bressoud–Goulden major index, §3, pp. 215–216](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=14). The [repeated-letter triangle result](triangle.md) studies a different polynomial. The forward pairs across parts give the tournamented **inversion** statistic of the reversed sequence of parts. The argument below only uses the internal orders for its upper bound on the characteristic function. It assumes no unimodality of the inversion polynomial. See [Smara's counterexample](https://doi.org/10.5281/zenodo.24799614) to the unrestricted inversion assertion.

## A quantitative reduction

Fix integers $`m\ge1`$ and $`h\ge0`$. Allow at most $`h`$ arbitrary exceptional vertices, leaving a substitution of transitive tournaments into a tournament on at most $`m`$ vertices. Put
```math
 r=\max(3,m(h+1)+h),\qquad z=r/3.
```
If the singleton assertion fails in this class, a smallest counterexample has
```math
 n<100z^2(1+\log z).
 \tag{1}
```
Here $`\log`$ is natural. The cyclic three-part case uses $`m=3`$, $`h=0`$ and hence $`n<100`$.

The reduction uses [Caleshu's angular sign and variance formula](https://github.com/Caleshu/math-conjectures/blob/72d7d59d546bd1a7238e563f8fdd4f74b6ffd17c/ResearchNotes/SwarmCheckpoints/2026-12-13/BressoudGoulden/AngularSingletons.md) and the [central difference argument](two-exceptions.md#two-bounds-for-the-characteristic-function). The new estimate balances the transitive fragments at each frequency. It requires a bounded number of fragments for a useful cutoff. The all-orientation singleton theorem for [very large orders](all-singletons.md) has no structural hypothesis.

### Central comparison

Suppose a smallest counterexample has $`n\ge100z^2(1+\log z)`$. Write $`D=\binom n2`$, $`X`$ for the forward count in a uniform order, $`F(q)=n!\,\mathbb E q^X`$, and $`\phi(t)=\mathbb E e^{it(X-D/2)}`$. Reversal gives symmetry with center $`D/2`$. Grouping by the first vertex gives $`F=\sum_v q^{p_v}F_{T-v}`$ where $`p_v`$ is its outdegree.

Our class is closed under vertex deletion. The child polynomials are unimodal with center $`(D-n+1)/2`$. Hence for $`1\le j\le D/2`$ the difference $`[q^j]F-[q^{j-1}]F`$ is nonnegative whenever $`2j-1\le D-n+1`$. In the remaining range put $`d=D-2j+1`$, so $`1\le d<n-1`$. By Fourier inversion, with $`\mathop{\mathrm{sinc}}(u)=\sin(u)/u`$ extended continuously at zero, this difference is
```math
 \frac{n!d}{2\pi n^{9/2}}
 \int_0^{\pi n^{3/2}} y^2
 \mathop{\mathrm{sinc}}(t/2)\mathop{\mathrm{sinc}}(dt/2)\phi(t)\,dy,
 \qquad t=y/n^{3/2}.
 \tag{2}
```
Indeed the kernel before rescaling is $`2\sin(t/2)\sin(dt/2)`$.

By the [angular sign](two-exceptions.md#two-bounds-for-the-characteristic-function), $`\phi(t)\ge0`$ through $`2\pi/n`$, and both sinc factors are nonnegative there. The variance identity gives
```math
 \mathop{\mathrm{Var}}(X)=\frac{D+\sum_v(2p_v-n+1)^2}{12}
 \le\frac{n(n-1)(2n+5)}{72}\le\frac{n^3}{32}.
```
For the first inequality, $`\sum_v\binom{p_v}{2}`$ counts transitive triples and is maximized by a transitive tournament. Thus on $`0\le y\le8`$ the characteristic function is at least $`1-y^2/64`$. Both sinc arguments are at most $`4/\sqrt n\le0.4`$, so their product exceeds $`0.94`$ by $`\mathop{\mathrm{sinc}}(u)\ge1-u^2/6`$. The integral through $`y=2\pi\sqrt n`$ therefore contributes at least
```math
 0.94\int_0^8 y^2(1-y^2/64)\,dy>64.
 \tag{3}
```

### Balancing the fragments

Condition on the sequence of parts and the exact positions and identities of the exceptions. Condition also on the sets of vertices from each part in each of the gaps between exceptions, including the two end gaps. Within every such fragment the order is independently uniform. All other contributions are fixed. Indeed edges between different parts only see the sequence of parts, and pairs involving an exception or lying in different gaps of the same part have fixed relative order.

There are at most $`r`$ fragments counting each exception separately. Pad with empty fragments and let their sizes be $`a_1,\ldots,a_r`$. Their sum is $`n`$. For the transitive tournament of size $`a`$, successive insertion of the strongest vertex gives the centered characteristic function
```math
 P_a(t)=\prod_{j=1}^a\frac{\sin(jt/2)}{j\sin(t/2)}.
```
The quotient at zero is defined by continuity. The conditional characteristic function therefore has modulus $`\prod_i |P_{a_i}(t)|`$.

For $`0\le t\le\pi`$ a single factor has modulus at most
```math
 \exp(-u_j(t)),\qquad
 u_j(t)=\min\left(\frac{(j^2-1)t^2}{24},0.9\right).
```
For $`jt\le2\pi`$ this follows from Euler's product for sine. With $`x_k=t^2/(4\pi^2 k^2)`$, each quotient $`(1-j^2x_k)/(1-x_k)`$ is at most $`\exp(-(j^2-1)x_k)`$, and $`\sum x_k=t^2/24`$. If $`jt>2\pi`$ then $`j\ge3`$ and $`j\sin(t/2)\ge j\sin(\pi/j)\ge3\sqrt3/2>e^{0.9}`$, by the decrease of sinc on $`[0,\pi]`$.

For fixed $`t`$, the increments $`u_j(t)`$ are nondecreasing in $`j`$. Consequently the sum $`\sum_i\sum_{j=1}^{a_i}u_j(t)`$ is minimized by sizes differing by at most one. While the largest size exceeds the smallest by at least two, transferring a vertex from a largest part to a smallest part cannot increase the sum. The resulting bound is uniform in the conditioning and hence holds for $`|\phi(t)|`$.

For $`t\le t_0=13z/n`$ every balanced size is at most $`n/r+1`$, and
```math
 \frac{((n/r+1)t_0)^2}{24}
 \le\frac{(13/3+13/100)^2}{24}<0.9.
```
So in the balanced sum the first argument of the minimum always applies. Using $`\sum_{j=1}^a(j^2-1)\ge a^3/3`$ for $`a\ge2`$ and convexity gives
```math
 |\phi(t)|\le \exp\left(-\frac{n^3t^2}{72r^2}\right)
 =e^{-y^2/(648z^2)}\qquad(0\le t\le t_0).
 \tag{4}
```
All balanced sizes are at least two since $`n/r\ge100/3`$. The functions $`u_j(t)`$ are nondecreasing in $`t`$, so from $`t_0`$ through $`\pi`$ the bound at $`t_0`$ remains valid, giving $`|\phi(t)|\le e^{-169n/648}`$.

### Tail estimates

The absolute contribution to the integral in (2) from $`t\ge t_0`$ is at most
```math
 \frac{\pi^3 n^{9/2}}3 e^{-169n/648}<1.
```
This decreases from $`n=100`$, where $`169n/648>26`$ and $`e^{26}>10^{11}`$.

Write $`L=1+\log z`$. On the remaining tail $`2\pi/n\le t\le t_0`$ we have $`y\ge2\pi\sqrt n\ge62z\sqrt L`$. Using (4) and substituting $`v=y/z`$, the absolute contribution is at most
```math
 z^3\int_{62\sqrt L}^\infty v^2 e^{-v^2/648}\,dv
 \le z^3\sqrt L\left(324\cdot62+\frac{324^2}{62}\right)e^{-62^2L/648}
 <61.
```
Integrate by parts once and use $`\int_A^\infty e^{-v^2/648}\,dv\le(324/A)e^{-A^2/648}`$. For the last inequality use $`L\le z`$, $`62^2/648>5.9`$ and $`e^{5.9}>360`$. The exponential comparisons also follow from $`2.718<e<2.75`$ and $`1.1<e^{0.1}<10/9`$. The combined cost is below (3). This proves the reduction.

## The exact finite check and the four-vertex case

For a transitive substitution into a directed triangle, denote the three sizes in cyclic order by $`a,b,c`$ and the forward polynomial by $`F_{a,b,c}`$. Rotations preserve the tournament and reversal of all edges preserves the polynomial by reversing the orders. Thus every permutation of the three sizes gives the same polynomial. The first-vertex formula becomes
```math
 (1-q)F_{a,b,c}=
 q^b(1-q^a)F_{a-1,b,c}
 +q^c(1-q^b)F_{a,b-1,c}
 +q^a(1-q^c)F_{a,b,c-1},
```
omitting a term whenever its part has size zero before subtraction. For instance, the possible outdegrees within the first part are exactly $`0,\ldots,a-1`$. Each such choice contributes $`b`$ additional forward arcs across parts. The empty tournament has polynomial one.

From this directory run `python3 -I -B check_blowups.py` using Python 3.10 or later. The [checker](check_blowups.py) uses exact integers and visits every $`0\le a\le b\le c`$ with $`1\le a+b+c<100`$. It checks that the coefficients of $`(1-q)F`$ through degree $`\lfloor D/2\rfloor`$ are nonnegative, takes cumulative sums and uses symmetry to recover each child when needed. It independently checks the total coefficient sum against $`n!`$ at every step. All 29,902 nonempty triples passed, giving 43,218,349 checked differences. In conjunction with (1) this proves the assertion at all orders for the directed triangle. Empty parts include the transitive case.

A strongly connected tournament on four vertices has a vertex $`x`$ with exactly one out-neighbour $`y`$, since every outdegree is one or two. Write $`u,v`$ for the others with $`u\to v`$. Since $`u`$ already beats both $`v`$ and $`x`$, we have $`y\to u`$. If $`y\to v`$ then $`\{u,v\}`$ forms a transitive part of a cyclic triple with $`x,y`$. If $`v\to y`$ then $`\{v,x\}`$ forms such a part with $`y,u`$. Thus any transitive substitution into this tournament is still a cyclic triple of transitive parts.

Finally the [component argument](two-exceptions.md#components) applies. The strongly connected components of a tournament are linearly ordered, and their interleavings multiply the internal polynomials by a symmetric unimodal Gaussian multinomial. Products of symmetric unimodal polynomials with nonnegative coefficients preserve the property. This handles non-strong quotients and the stated component extension.

## A test on five vertices

The component condition in the theorem can be recognized on induced subtournaments of order five. It is equivalent to requiring that **every strongly connected induced tournament on five vertices** be a directed triangle of transitive parts. We give an elementary verification, using the notion of [local transitivity](https://ir.cwi.nl/pub/6805).

For necessity, a strong induced five-set lies in one component. Its vertices must meet all three cyclic parts, since one or two parts would give a transitive tournament.

Conversely take a nonsingleton strongly connected component. In a cyclic triple of transitive parts, the in-neighbours and out-neighbours of each vertex both induce transitive tournaments. This property must hold throughout our component. Otherwise, reversing all arcs if needed, some vertex $`x`$ dominates a directed triangle $`C`$. A shortest path from $`C`$ to $`x`$, minimized over its starting vertex in $`C`$, has length at least two. Write its first steps as $`c\to u\to v`$. Both new vertices lie outside $`C`$, and $`v`$ dominates $`C`$ by minimality. But $`C`$ together with $`u,v`$ is then a strong five-set in which the out-neighbours of $`v`$ contain a triangle.

Choose a directed triangle $`a\to b\to c\to a`$ in the component. Put $`x`$ in the $`a`$-part when $`c\to x\to b`$, and define the other parts by rotation. The three triangle vertices lie in their namesake parts. Each outside vertex both beats and loses to a triangle vertex, so it belongs to exactly one part. Each part is transitive, since the $`a`$-part, for example, lies in the in-neighbours of $`b`$.

If an arc between parts goes the wrong way, rotate the names so that $`y\to x`$ with $`y`$ in the $`b`$-part and $`x`$ in the $`a`$-part. Necessarily $`x\ne a`$ and $`y\ne b`$. We have $`b\to y`$, since otherwise $`y`$ dominates the directed triangle $`x,b,c`$. Then $`x\to a`$, since otherwise $`a`$ dominates the directed triangle $`x,b,y`$. These five vertices form a strongly connected tournament in which every outdegree is two. This cannot be a cyclic triple of transitive parts, since some part contains at least two vertices and their outdegrees differ. Thus the three parts have the required cyclic orientation.

## Scope

This is a computer-assisted written proof. It leaves arbitrary singleton tournaments and general multiplicity profiles open. It uses the existing repository's angular argument and the first-vertex reduction, and complements [two arbitrary exceptional vertices](two-exceptions.md) with a family whose minimum deletion number can grow without bound. A bounded search of the [issue discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1263), the [Caleshu notes](https://github.com/Caleshu/math-conjectures/tree/72d7d59d546bd1a7238e563f8fdd4f74b6ffd17c/ResearchNotes/BressoudGoulden), GitHub, arXiv, OpenAlex, DataCite, Hexagon, Palomar and aiXiv did not locate an earlier proof for this class. Clear1nsight developed the argument and checker with OpenAI Codex.
