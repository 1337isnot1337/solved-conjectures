# Full stars with a bounded matching number

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3329)

A full star $`J_t`$ has a center and $`t`$ leaves. Its edges are all triples consisting of the center and two leaves. Thus a triple system avoids $`J_t`$ exactly when every vertex link avoids $`K_t`$. Write $`T(m,q)`$ for the balanced complete $`q`$-partite graph on $`m`$ vertices, and $`t(m,q)`$ for its number of edges. We study
```math
 E_{s,q}(m)=\max\big\{|H|:\ |V(H)|=m+s,\ J_{q+1}\not\subseteq H,\ \nu(H)\le s\big\},
```
where $`H`$ is a simple triple system, $`|H|`$ counts its triples, and $`\nu`$ is the maximum number of disjoint triples.

[Chen, Liu, Qi and Yang](https://arxiv.org/pdf/2511.17000v1#page=3) obtained $`s\,t(m,q)+O(m)`$ for fixed parameters. They asked for the [exact value](https://arxiv.org/pdf/2511.17000v1#page=14). Their Construction 4 shows how triples meeting the center set twice can contribute to the linear term. We give an exact formula with a finite calculation depending only on the parameters, and evaluate the linear term by a separate optimization over partitions.

## 1. The finite formula

**Theorem 1.** For each pair of integers $`s\ge1,q\ge2`$ there is a finite procedure, given below, which outputs a list of rational quadratic polynomials, each with an interval and a residue class of admissible integer arguments. For every $`m\ge100s^2`$, $`E_{s,q}(m)`$ is the largest value of the applicable polynomials. Each entry comes with a construction attaining its value. In particular, one can compute a threshold, a positive integer $`p`$ and rational numbers $`\rho,\gamma_0,\ldots,\gamma_{p-1}`$ such that above the threshold
```math
 E_{s,q}(m)=\frac{s(q-1)}{2q}m^2+\rho m+\gamma_{m\bmod p}.
 \tag{1}
```
The procedure is finite even when the threshold or the period is very large. Its cost as a function of $`s,q`$ can be prohibitive. The argument for the common linear coefficient and a period bound is in Section 2.

### A cover

Take $`n=m+s`$ with $`m\ge100s^2`$. Using a fixed set of $`s`$ centers and taking the same $`T(m,q)`$ in every center link gives $`s\,t(m,q)`$ triples. Each link at a noncenter is bipartite and every triple meets the center set.

Let $`H`$ be extremal and let $`A`$ consist of its vertices of degree greater than $`3sn`$. Write $`a=|A|`$ and $`B=V(H)\setminus A`$. We have $`a\le s`$ and $`\nu(H[B])\le s-a`$. Otherwise either choose $`s+1`$ centers in $`A`$, or start with $`s-a+1`$ disjoint edges in $`B`$ and use all $`a`$ centers. In either case we can form a matching of size $`s+1`$ by taking the centers successively, avoiding already used vertices and future centers. At most $`3s`$ vertices must be avoided, ruling out at most $`3sn`$ triples through the current center.

A maximal matching in $`B`$ covers its triples with at most $`3s`$ vertices, so $`|H[B]|\le9s^2 n`$. The pairs in each center link on $`B`$ number at most $`t(n-a,q)`$ by Turán's theorem. If $`a\lt s`$, counting triples meeting $`A`$ at least twice by a pair in $`A`$ gives
```math
 |H|\le a\,t(n-a,q)+\binom a2 n+9s^2 n
 \le a\,t(m,q)+11s^2 n
 \lt s\,t(m,q).
```
Here $`t(n-a,q)-t(m,q)\le sn`$, and $`t(m,q)\ge\lfloor m^2/4\rfloor>11s^2 n`$. Thus $`a=s`$ and $`H[B]`$ is empty. From now on the only matching restriction we need is ensured by the cover $`A`$.

### A bounded number of classes

On $`B`$, vertices are twins if no triple contains both and their links agree. With equality of vertices allowed this is an equivalence relation. Among extremizers with a specified cover $`A`$ of size $`s`$, maximize the sum of the squares of the twin class sizes on $`B`$.

Suppose two distinct classes have representatives not contained together in any triple. Then no triple meets both classes. Replace the entire first class by copies of a vertex of the second class, with no triple containing two copies or a copy and the original. This preserves the cover and cannot introduce $`J_{q+1}`$. Indeed every pair of vertices of a full star lies in a triple of that star, so a new copy of the star would project injectively to one before the replacement. The reverse replacement is also possible. Thus the two representative degrees must agree, or one direction would improve the count. Now either replacement preserves the count and increases the sum of squares, since other classes do not split. This is impossible.

Every pair of different classes therefore has at least one center forming a triple with its representatives. Color the pair by any such center. There is no monochromatic $`K_{q+1}`$, so the number of classes is bounded by a computable multicolor Ramsey bound. For definiteness put
```math
 N_0=1,\qquad N_{i+1}=1+sN_i,\qquad L=N_{sq+1}.
```
Starting with $`L`$ vertices one could choose $`sq+1`$ vertices successively, each sending one color to all later choices, by retaining a largest color neighborhood at each step. Some $`q+1`$ would send the same color, a contradiction.

### The list of quadratic functions

For each $`1\le l\le L`$, take $`s`$ labeled centers $`A`$ and $`l`$ further labeled vertices. Enumerate all triple systems on these vertices in which every triple meets $`A`$ and every link is $`K_{q+1}`$-free. Call each such finite system a template. For one template let

* $`c`$ be the number of triples in $`A`$,
* $`d_i`$ be the number of triples with the single noncenter $`i`$,
* $`M_{ij}=M_{ji}`$ be the number of centers completing the two noncenters $`i,j`$ to a triple, and $`M_{ii}=0`$.

Replace each noncenter $`i`$ by $`x_i`$ twins, where $`x_i\ge0`$ is integral and $`\sum_i x_i=m`$. The same injectivity argument proves avoidance. The number of triples is
```math
 Q(x)=c+d^{\mathsf T}x+\tfrac12 x^{\mathsf T}Mx .
 \tag{2}
```
The preceding argument shows that maximizing these functions over the indicated integer vectors gives exactly $`E_{s,q}(m)`$. We next remove $`m`$ from the size of the search.

### Eliminating the integer variables

Apply the following recursion to (2). At any node some coordinates have been fixed to nonnegative integer constants. Absorb their contributions into $`c,d`$, use the remaining principal submatrix as $`M`$ and let the sum of the free coordinates be $`m-b`$ for the fixed total $`b`$. Ignore $`m\lt b`$. With one free coordinate there is just the assignment $`m-b`$.

If the quadratic form of $`M`$ is not negative definite on the subspace of vectors of sum zero, find a nonzero integral vector $`z`$ of sum zero with $`z^{\mathsf T}Mz\ge0`$. This is effective over the rationals. When a strictly positive direction exists, rational approximation and scaling suffice. Otherwise use the kernel of the rational form restricted to that subspace. One can test definiteness by rational elimination.

At any integer maximum, orient $`z`$ so that $`(Mx+d)^{\mathsf T}z\ge0`$. Moving by whole steps of $`z`$ until the next step would violate nonnegativity cannot decrease the objective. Thus some maximum has a coordinate $`x_i\lt |z_i|`$ with $`z_i\ne0`$. Branch over all these indices and all values $`0,\ldots,|z_i|-1`$, fixing that coordinate and recursing.

In the negative definite case recurse on each boundary face $`x_i=0`$, and also consider strictly positive integer maxima. Number the current coordinates from 1 to $`l`$, and let $`U`$ have columns $`u_i=e_i-e_l`$ for $`i\lt l`$, with $`e_i`$ the coordinate vectors. Compute the unique solution $`x^*(m)`$ of
```math
 \sum_i x_i^*=m-b,\qquad U^{\mathsf T}(Mx^*+d)=0 .
```
It is rational affine in $`m`$ because $`U^{\mathsf T}MU`$ is invertible. For a positive integer maximum $`x`$, the two transfers $`x\pm u_i`$ are feasible, so
```math
 \left|u_i^{\mathsf T}(Mx+d)\right|\le-\tfrac12 u_i^{\mathsf T}Mu_i .
```
Writing $`x-x^*=Uy`$ bounds every coordinate of $`U^{\mathsf T}MUy`$ by these fixed numbers. Multiplying by the inverse bounds every coordinate of $`y`$, independently of $`m`$.

Split $`m`$ into residue classes modulo a common denominator of $`x^*(m)`$. On each, the fractional parts of the coordinates of $`x^*`$ are fixed. Enumerate all $`y`$ within the bounds for which the first $`l-1`$ coordinates of $`x^*+Uy`$ are integers. There are finitely many such constant offsets and the last coordinate is then integral too. Keep each resulting affine assignment on the interval where all its coordinates are positive. The interval endpoints are computable by linear inequalities. Substitute into (2).

Each child of a recursive branch has fewer free coordinates. Every retained assignment gives an actual construction wherever it applies, and for every admissible $`m`$ some assignment realizes a maximum. This gives the stated finite list. Passing to a common modulus, dropping bounded intervals beyond their endpoints and comparing finitely many quadratic polynomials shows that on each residue class a single assignment wins eventually. All breakpoints can be bounded by rational arithmetic. This proves the finite formula and eventual polynomiality on residue classes.

## 2. The linear term

Let $`[q]=\{1,\ldots,q\}`$. On $`A=[s]`$ choose a letter $`b_{ac}\in[q]`$ for every **ordered** pair of distinct centers. For each word $`v\in[q]^s`$ form a graph $`R_v`$ on $`A`$ in which the edge $`ac`$ is present just when
```math
 v_a\ne b_{ac}\qquad\text{and}\qquad v_c\ne b_{ca}.
 \tag{3}
```
Let $`g_v`$ be the largest number of edges in a $`K_q`$-free subgraph of $`R_v`$. These are finite graph problems on $`s`$ vertices. For these letters maximize
```math
 \sum_v p_v g_v
 \quad\text{subject to}\quad
 p_v\ge0,\qquad \sum_{v:v_a=j}p_v=\frac1q
 \quad(a\in A,\ j\in[q]).
 \tag{4}
```
The weights sum to one. Write $`\rho`$ for the largest optimum over all choices of letters. This is a computable rational number, since the feasible sets are nonempty compact rational polytopes and there are finitely many choices of letters.

**Theorem 2.** The linear coefficient in (1) is precisely (4) maximized over the letters. In particular
```math
 \rho\le\min\left\{t(s,q-1),\ \frac{q-1}{q}\binom s2\right\}.
 \tag{5}
```
One may use a period dividing
```math
 q\,\mathrm{lcm}\{1,\ldots,s^{1+s(q-1)}\}.
 \tag{6}
```

*Lower bound.* Use maximizing data in (4). Partition the $`m`$ noncenters by word, with class sizes $`mp_v+O(1)`$, rounding to a total of $`m`$ and keeping zero classes empty. Put in a triple $`axy`$, with $`a`$ its only center, exactly when the words of $`x,y`$ differ at $`a`$. For each word $`v`$ choose a $`K_q`$-free subgraph $`D_v`$ of $`R_v`$ of size $`g_v`$. Put in $`acx`$ for $`x`$ of word $`v`$ just when $`ac\in D_v`$. Add no other triples.

At a noncenter the other noncenters form an independent set in its link, so a $`K_{q+1}`$ would require a $`K_q`$ in $`D_v`$. At a center $`a`$ the other centers form an independent set. The noncenters give a complete $`q`$-partite graph, and each other center $`c`$ misses the entire part with $`v_a=b_{ac}`$. Again there is no $`K_{q+1}`$. Every center has parts of size $`m/q+O(1)`$, so the sum of their squared sizes is $`m^2/q+O(1)`$ for that center. This construction gives at least
```math
 \frac{s(q-1)}{2q}m^2+\rho m-O(1)
 \tag{7}
```
triples for every $`m`$.

*Upper bound.* Take an eventually winning assignment from Section 1 on any one residue class. Discard identically zero coordinates. Write
```math
 x_i=\alpha_i m+\beta_i,\qquad
 \alpha_i\ge0,\quad \sum_i\alpha_i=1,\quad\sum_i\beta_i=0 .
```
Call a type large if $`\alpha_i>0`$, and small otherwise. Each small type has constant positive integer size.

The quadratic coefficient is at most $`s(q-1)/(2q)`$ by Turán's theorem in each center link. Thus (7) forces equality in the quadratic coefficient for **every** link. On the large types the link of each center $`a`$ is a complete $`q`$-partite graph, with total $`\alpha`$-weight $`1/q`$ in each part. Indeed, take a common multiple $`N`$ of $`q`$ and the denominators of the $`\alpha_i`$, and replace each large type by $`N\alpha_i`$ twins. This gives equality in the ordinary Turán theorem at order $`N`$. All the twins of a type lie in the same part. Number these parts separately for each center. Thus each large type $`i`$ has a word $`v(i)`$ listing its parts.

At any type $`i`$, write $`\delta_a(i)`$ for the total $`\alpha`$-weight of its neighbors among the large types in the link at $`a`$. This is $`1-1/q`$ for a large type and at most $`1-1/q`$ for a small type. Indeed a small type meeting all $`q`$ large parts in its neighborhood would give a forbidden clique. The linear coefficient contributed by all triples with just one center is
```math
 \beta^{\mathsf T}M\alpha
 =\sum_{i\ \mathrm{small}}\beta_i
 \sum_{a\in A}\big(\delta_a(i)-(1-1/q)\big)\le0 .
 \tag{8}
```

For each $`a,c`$ the large types forming a triple with $`a,c`$ miss a whole part at $`a`$. Otherwise $`c`$ and one neighbor from each part give $`K_{q+1}`$ in that link. Use such a missing part for $`b_{ac}`$. For a large type $`i`$ let $`D_i`$ be the graph of pairs of centers making a triple with it. It is contained in $`R_{v(i)}`$ and is $`K_q`$-free. To see the latter assertion, suppose $`q`$ centers form a clique in $`D_i`$. For each of them the part containing $`i`$ has weight $`1/q`$. The $`q`$ parts all contain the same type of positive weight, so their union has weight strictly less than one. A type outside their union is adjacent in the link at $`i`$ to every center of the clique. This is impossible.

Consequently the linear coefficient from triples with two centers is at most $`\rho`$. Indeed $`p_v=\sum_{i:v(i)=v}\alpha_i`$ on the large types has the uniform marginals (4), and $`d_i=e(D_i)\le g_{v(i)}`$. Combining with (7) and (8) proves the common linear coefficient in (1).

We record a consequence for later use. Equality in (8) means each small type is adjacent at each center to **all** large types except those in one part. Give it that part as its letter at this center. Two small types assigned to the same part cannot be adjacent there, since a representative from each of the other $`q-1`$ large parts would complete a forbidden clique.

*Period.* In an eventual winning branch of the recursion the large coordinates are all among the final free coordinates. The form on their zero-sum subspace is negative definite, with the one-coordinate case vacuous. On these coordinates form the zero-one matrix $`W`$ with one column for each large type and rows $`(a,j)`$ marking membership in the $`j`$th part at $`a`$. We have
```math
 M_{\mathrm{large}}=s\,\mathbf{1}\mathbf{1}^{\mathsf T}-W^{\mathsf T}W .
```
Any dependence of the columns of $`W`$ has coefficient sum zero by summing the rows of one center. It would contradict negative definiteness. Thus there are at most $`1+s(q-1)`$ large coordinates, since the row sums within each center give the same all-ones vector. The equation $`W\alpha_{\mathrm{large}}=\mathbf{1}/q`$ gives denominators dividing $`q`$ times the absolute determinant of a nonsingular square minor of full column rank. Each column has norm at most $`\sqrt s`$, so Hadamard's inequality bounds this determinant by $`s^{1+s(q-1)}`$.

To conclude, retain one winning affine assignment for each residue of the initial period. The slopes have common denominator dividing (6). Each assignment remains integral and nonnegative for all sufficiently large arguments congruent to any one of its winning arguments modulo (6). Its value has the same quadratic and linear coefficients as the others. On each class modulo (6) take the largest constant among the assignments valid there. These assignments are feasible constructions and include an eventual winner for every argument. This proves (6). Finally (5) follows from Turán's theorem for $`D_v`$ and the probability at most $`1-1/q`$ for each pair to satisfy (3). $`\square`$
