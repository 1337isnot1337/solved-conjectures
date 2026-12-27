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

## 3. An affine plane and the effect of removing one point

Write $`r=q-1\ge2`$. By an affine plane of order $`r`$ we mean $`r^2`$ points with lines of size $`r`$, one line through each pair of points, and a unique parallel through any point off a line. Two lines are parallel if they coincide or are disjoint. The $`r+1`$ parallel classes are called directions. Each partitions the plane into $`r`$ lines. For example, for a prime power $`r`$ take the ordinary affine lines in the two-dimensional space over the field of order $`r`$.

**Theorem 3.** Let $`s=r^2`$ or $`s=r^2-1`$. The two upper bounds in (5) coincide, and
```math
 \rho=U:=\frac{r}{r+1}\binom s2=t(s,r)
 \quad\Longleftrightarrow\quad
 \text{there is an affine plane of order }r.
 \tag{9}
```
If such a plane exists, let $`C`$ be the number of noncollinear triples in the plane or in the plane with one point removed, respectively. Explicitly
```math
 C=\binom s3-
 \begin{cases}
 qr\binom r3 & s=r^2,
 \\ q\big((r-1)\binom r3+\binom{r-1}3\big) & s=r^2-1.
 \end{cases}
```
Write $`m=qk+h`$ with $`0\le h\lt q`$. Then for all sufficiently large $`m`$
```math
 E_{s,q}(m)=s\,t(m,q)+Um+C+
 \begin{cases}
 \dfrac{r-1}{2}\max\{0,q+1-2h\} & s=r^2-1,\ h\ge1,
 \\ 0 & \text{otherwise}.
 \end{cases}
 \tag{10}
```

### Recovering the plane

For these two values of $`s`$, a balanced partition into $`r`$ classes has all sizes $`r`$, or one size $`r-1`$ and the rest $`r`$. Counting pairs across the classes gives $`U`$.

Suppose the optimum in (4) is $`U`$, and for each word of positive weight take a maximizing graph $`D_v`$. Each $`D_v`$ must be a balanced complete $`r`$-partite graph by equality in Turán's theorem. Also each pair $`ac`$ must have absence probability exactly $`1/q`$, since each has absence probability at least $`1/q`$. On the support of the distribution this gives
```math
 ac\notin D_v
 \quad\Longleftrightarrow\quad v_a=b_{ac}
 \quad\Longleftrightarrow\quad v_c=b_{ca}.
 \tag{11}
```
Indeed each letter event forces absence and already has the full probability $`1/q`$.

For each center $`a`$ and letter $`j`$ put
```math
 L_{a,j}=\{a\}\cup\{c\ne a:b_{ac}=j\}.
```
Choose a supported word with $`v_a=j`$. By (11), $`L_{a,j}`$ is the part of $`a`$ in $`D_v`$. In particular it has the allowed part size and equals $`L_{c,v_c}`$ for every $`c`$ in it. Thus any two distinct points lie on exactly one of these lines. At a point the $`q`$ lines partition the other points after removal of that point.

For $`s=r^2-1`$ call lines of size $`r-1`$ short. Exactly one line through each point is short, by counting the $`s-1`$ other points. Hence the short lines partition $`A`$ and there are $`q`$ of them. Add a single new point to every short line. This also works when $`r=2`$, in which case the short lines are singletons.

In both cases we now have $`r^2`$ points, lines of size $`r`$, and a unique line on each pair. Each point is on $`r+1`$ lines by counting pairs. From a point off a given line exactly $`r`$ of its lines meet that line, leaving exactly one parallel. This is the required plane. In particular each line through a center before the possible addition of the extra point can now be labeled by its direction, relabeling the letters separately at each center.

### A construction

Conversely take the points of the plane as $`A`$, deleting a point $`o`$ if $`s=r^2-1`$. Use as $`b_{ac}=b_{ca}`$ the direction of the line through $`a,c`$. Write $`L_{a,j}`$ for the points of $`A`$ on the line of direction $`j`$ through $`a`$. Give each constant word of length $`s`$ probability $`1/q`$. For the word of direction $`j`$ use all pairs between distinct lines of direction $`j`$. This gives the balanced graphs required for (9).

Here is the construction for the first three terms in (10). Distribute the noncenters as evenly as possible among the $`q`$ constant words. Use the triples with one and two centers from the lower bound in Section 2 with the graphs just specified. Add as triples in $`A`$ all the noncollinear triples. The link of a center $`a`$ is $`q`$-partite. Give each other center $`c`$ the direction of $`ac`$ and each noncenter its letter at $`a`$. All link edges go across parts. At a noncenter its graph on the centers is $`K_q`$-free, so the full link avoids $`K_{q+1}`$.

For the punctured plane with $`h\ge1`$ we have a second construction. Take $`k`$ copies of each constant word, one more copy in $`h-1`$ distinct directions, and a single exceptional vertex $`x`$. Its letter at $`a`$ is the direction of $`ao`$. As before, use different letters at $`a`$ to form the triples with only center $`a`$. Take for $`D_x`$ all pairs across the $`q`$ short lines. This still gives $`q`$-partite links at the centers. At $`x`$ the graph $`D_x`$ can have a $`q`$-clique, but each such clique uses one point from each short line. Any other noncenter has a constant word and therefore agrees with $`x`$ at one of those points. It cannot extend the clique in the link of $`x`$. This proves avoidance at every vertex.

The exceptional graph adds $`r(r-1)/2`$ edges over $`U`$. A center whose short direction has an extra constant word has part sizes $`k+2`$, $`h-2`$ copies of $`k+1`$ and the rest $`k`$, losing one edge from $`t(m,q)`$. This happens at $`(r-1)(h-1)`$ centers. All other center partitions are balanced. Taking the better construction gives the lower bound in (10).

### The upper bound, including the constant

Use an eventual winning assignment as in Section 2. Its large types give equality in (4). Every large type with word $`v`$ must use all the pairs in (11), since its own graph is $`K_q`$-free and its contribution is maximal. We obtain the plane as above.

In the link of any center $`a`$, all the noncenters have assigned parts, including the small types by (8). If $`x`$ is a noncenter assigned direction $`j`$ at $`a`$, then $`acx`$ is impossible for $`c\ne a`$ in $`L_{a,j}`$. Otherwise $`c,x`$ and one large representative from every other part give a $`K_{q+1}`$ at $`a`$, by (11) and the complete adjacency of $`x`$ to those large parts. For the same reason no collinear triple $`acd`$ is allowed. At $`a`$ take $`c,d`$ and one large representative from every part other than their common direction. Thus there are at most $`C`$ triples in $`A`$.

For the full plane, at any $`x`$ every center has at most $`s-r`$ neighbors in $`D_x`$, the graph of center pairs making a triple with $`x`$. This gives $`e(D_x)\le s(s-r)/2=U`$, and Turán's theorem on the noncenters gives the desired bound.

For the punctured plane write $`b=r-1`$, so $`s=bq`$ and $`2U=s(s-r)+b`$. At a noncenter $`x`$ let each center choose the line through it in its assigned direction at $`x`$. Let $`k_x`$ count the centers choosing their short line, and let $`P_x`$ count the ordered pairs $`(a,c)`$ for which $`a`$ chooses a line containing $`c`$ but $`c`$ chooses a line missing $`a`$. The ordered exclusions count each forbidden unordered pair twice except these one-sided exclusions. Thus
```math
 2e(D_x)\le s(s-r)+k_x-P_x.
 \tag{12}
```

We can replace $`k_x`$ by either $`b`$ or $`s`$ at an error of at most $`P_x`$. If some full line is chosen by all its points, compare with the constant word of that direction. Every point choosing another direction chooses a line meeting that full line at a point which does not reciprocate. Each such choice contributes at least one to $`P_x`$. The constant word has exactly $`b`$ short choices. If no full line is chosen by all its points, every choice of a full line gives a one-sided exclusion, so $`s-k_x\le P_x`$.

For each center $`a`$ let $`z_{aj}`$ be its noncenter part sizes, and $`z_a`$ the size in its short direction. Put $`K=\sum_a z_a=\sum_x k_x`$ and $`P=\sum_x P_x`$. We have proved that for some integer $`Z\ge0`$
```math
 |K-bm-brZ|\le P .
 \tag{13}
```
Here $`Z`$ counts the replacements by $`s`$ and $`s-b=br`$.

The deficit of each center link on the noncenters from $`t(m,q)`$ is at least
```math
 \tfrac12\sum_j (z_{aj}-k)(z_{aj}-k-1)
```
by counting cross pairs. Each summand is nonnegative by integrality. Writing $`\Delta=E_{s,q}(m)-s\,t(m,q)-Um-C`$, we have from (12)
```math
 2\Delta\le K-bm-P-\sum_{a,j}(z_{aj}-k)(z_{aj}-k-1).
 \tag{14}
```
If $`h=0`$, for each center the sum over $`j`$ is $`\sum_j(z_{aj}-k)^2\ge z_a-k`$, and $`bm=sk`$. Hence $`\Delta\le0`$.

For $`h\ge1`$ keep just the short-direction summands in (14). Completing the square gives
```math
 \begin{aligned}
 2\Delta&\le s-bh-P-\sum_a(z_a-k-1)^2
 \\ &\le b(q-h)-P-|K-s(k+1)|
 \\ &\le b(q-h)-b|q-h-rZ|.
 \end{aligned}
```
The second inequality uses integrality and the last one uses (13). Since $`1\le q-h\le r`$, the distance to a multiple of $`r`$ is at least $`\min(q-h,h-1)`$. This gives precisely the upper bound in (10). $`\square`$

**Other sizes.** When the plane exists, the same constant words determine $`\rho`$ in more cases. For any $`s\le r^2`$ take an arbitrary subset of the points. Each pair is still counted in $`r`$ directions and each graph is $`r`$-partite, so $`\rho=r\binom s2/(r+1)`$. For $`s=dr^2`$ or $`dr^2\pm1`$ with $`d\ge1`$, take $`d`$ copies of each point and add or remove a copy as necessary. Omit all pairs of copies of the same point and give them arbitrary forbidden letters. The direction graphs are balanced complete $`r`$-partite graphs, so $`\rho=t(s,r)`$.

## 4. Three leaves and the two parity constants

Here $`q=2`$, so $`J_3`$ is the complete triple system on four vertices minus one edge. By (5) the linear coefficient vanishes. We give a smaller computation for the remaining term, with an explicit threshold. For $`i=0,1`$ put $`u_i=100s^3+i`$. Take a labeled set $`A`$ of size $`s`$ and $`u_i`$ other vertices. Among the triple systems on this set in which every triple meets $`A`$ and all links are triangle-free, let $`C_{s,i}`$ be the maximum number of triples minus $`s\lfloor u_i^2/4\rfloor`$.

**Theorem 4.** For every $`s\ge1`$ and $`m\ge100s^3`$,
```math
 E_{s,2}(m)=s\lfloor m^2/4\rfloor+C_{s,m\bmod2}.
 \tag{15}
```
In particular the two constants require only triple systems of order at most $`100s^3+s+1`$. They satisfy
```math
 \lfloor s/3\rfloor^3\le C_{s,i}\le 3s^3.
```
This gives a uniform reduction for all $`s`$. For example, [Qi and Ding](https://doi.org/10.1016/j.dam.2026.08.011) evaluated the constants for $`s=3`$ with a smaller threshold. Their formula gives $`C_{3,0}=2`$ and $`C_{3,1}=3`$.

### Where the double triples can occur

Fix an extremizer, with cover $`A`$ and remaining set $`B`$ as in Section 1. For $`a\in A`$ let $`G_a`$ be its link on $`B`$. For each pair $`ac`$ of centers put $`S_{ac}=\{x\in B:acx\in H\}`$. Write
```math
 \epsilon_a=m^2/4-e(G_a),\qquad
 W=\sum_a\epsilon_a,\qquad D=\sum_{ac\in\binom A2}|S_{ac}|.
```
Each $`\epsilon_a`$ is nonnegative by Mantel's theorem. Comparing with $`s\lfloor m^2/4\rfloor`$ gives
```math
 W\le D+\binom s3+s/4.
```

Let $`|S_{ac}|=l`$. This set is independent in both $`G_a`$ and $`G_c`$, since a pair in it would form a link triangle with the other center. At $`x\in S_{ac}`$ the two neighborhoods $`N_a(x),N_c(x)`$ in these graphs are disjoint, since a common neighbor would give a triangle with $`a,c`$ in the link at $`x`$. Applying Mantel's theorem off $`S_{ac}`$ yields
```math
 e(G_a)+e(G_c)\le (m-l)^2/2+l(m-l)=m^2/2-l^2/2 .
```
Thus $`l^2\le2(\epsilon_a+\epsilon_c)`$. Summing and using Cauchy–Schwarz gives
```math
 D^2\le s(s-1)^2 W,\qquad D\le(s^3+W)/2 .
```
Consequently $`W\le s^3+2\binom s3+s/2\le2s^3`$ and $`D\le2s^3`$.

Every $`G_a`$ is bipartite. Indeed, deleting a vertex and using Mantel's theorem gives minimum degree at least $`m/2-1/4-\epsilon_a>2m/5`$. In a triangle-free graph a shortest odd cycle has length $`g\ge5`$ and is induced. Any outside vertex has at most two neighbors on it. Otherwise between consecutive neighbors the arcs have lengths at least two and some arc is odd of length at most $`g-4`$, giving a shorter odd cycle. Counting neighbors on the cycle from all vertices gives at most $`2m`$, contradicting the degree bound.

Fix the two parts of each $`G_a`$. Their sizes are within $`\sqrt{\epsilon_a}`$ of $`m/2`$, and $`G_a`$ lacks at most $`\epsilon_a`$ pairs across the parts. Call $`X`$ the set of vertices in any $`S_{ac}`$ or incident with any missing cross pair in any $`G_a`$. Then $`|X|\le D+2W\le6s^3`$. Call the vertices of $`B\setminus X`$ ordinary.

### Aligning opposite vertices

For $`x\in B`$ let $`w_x`$ count its missing cross pairs, summed over all centers. We have the useful pointwise estimate
```math
 w_x\le4s^2.
 \tag{16}
```
To see this, let $`d_H(x)`$ be its triple degree. For any other $`y\in B`$, replacing $`x`$ by a twin of $`y`$ is allowed by the argument of Section 1. At most $`s`$ triples use both $`x,y`$, so the new vertex belongs to at least $`d_H(y)-s`$ triples. Therefore $`d_H(x)\ge d_H(y)-s`$. Average over $`y\in B`$, including $`y=x`$, and use the sizes of the parts for the opposite inequality. This gives
```math
 sm/2-2W/m-s
 \le d_H(x)
 \le sm/2+\sqrt{sW}-w_x+\binom s2 .
```
The bounds on $`W,m`$ imply (16).

Join centers $`a,c`$ in a graph if $`S_{ac}`$ is nonempty. Take a spanning forest and choose one witness $`x\in S_{ac}`$ for each forest edge. The two disjoint neighborhoods of that witness leave out at most
```math
 m-|N_a(x)|-|N_c(x)|
 \le\sqrt{\epsilon_a}+\sqrt{\epsilon_c}+w_x
 \le7s^2
```
vertices of $`B`$. Ignore these vertices for each forest edge and ignore $`X`$. In all we ignore at most $`13s^3`$ vertices. On the remaining set, the bipartitions along each forest edge agree up to a flip. Indeed for an ordinary vertex, membership in each displayed neighborhood is exactly membership in the part opposite the witness, and it belongs to exactly one of the two neighborhoods. Thus on the remaining set all bipartitions within each component agree up to flips.

In each component we can choose two remaining vertices opposite in all its bipartitions, since each part has size at least $`m/2-\sqrt{2s^3}>13s^3`$. The choice may depend on the component. Apply a permutation of the ordinary vertices simultaneously to all $`G_a`$ in that component so that the chosen two vertices go to a fixed pair $`y,z`$, the same pair for all components. Keep all other triples fixed.

This operation preserves the edge count and all prohibitions. At a center it just relabels its link, fixing $`X`$ and all other centers. At an ordinary vertex the link is bipartite. At a vertex of $`X`$ the graph on the centers is unchanged. A new triangle there would have to use two centers $`a,c`$ and an ordinary vertex. But $`a,c`$ are in the same component since they make a triple with that vertex of $`X`$, so both incidences with the ordinary vertex underwent the same permutation. The triangle would have existed before. The cover still holds.

### Adding and deleting the pair

We have obtained an extremizer in which $`y,z`$ occur in no triple with two centers and have full opposite neighborhoods in every $`G_a`$. Deleting both therefore costs exactly $`s(m-1)`$ triples. Adding a twin of each, with the two new vertices together forming a triple with each center, gains exactly $`s(m+1)`$ triples. This is ordinary cloning, so it preserves avoidance. Using addition at $`m`$ and deletion at $`m+2`$ gives
```math
 E_{s,2}(m+2)=E_{s,2}(m)+s(m+1)
 \qquad(m\ge100s^3).
```
The same difference holds for $`s\lfloor m^2/4\rfloor`$. At the two initial sizes the cover lemma proves that the stated finite problems give the actual constants. This proves (15).

The upper estimate for $`C_{s,i}`$ follows from $`D\le2s^3`$ and at most $`\binom s3`$ triples wholly on the centers. For the lower estimate use balanced bipartite links on $`B`$ at the centers, add no triples meeting $`A`$ twice and take all triples across a balanced three-partition of $`A`$. At any center the two link graphs are bipartite on disjoint sets. At every other vertex the link is bipartite too. $`\square`$

## 5. Polynomial bounds on the exceptional vertices

The Ramsey bound in Section 1 suffices to establish the form of the answer. We can avoid that bound in computing it. Let $`\lambda=1-1/q`$.

**Theorem 5.** For every $`m\ge400s^3q^4`$,
```math
 -s^3q^3\le E_{s,q}(m)-\tfrac12 s\lambda m^2-\rho m\le4s^5q^4 .
 \tag{17}
```
In every extremizer with the cover of Section 1, each center link on $`B`$ is $`q`$-partite. At most $`16s^5q^4`$ cross pairs are missing, counted over all the links together. There exists an extremizer obtained from a template with at most $`36s^5q^4`$ noncenters.

For all $`s,q`$ one can produce a list as in Theorem 1 using $`2^{\mathrm{poly}(sq)}`$ bit operations, now covering all $`m\ge0`$. This bound also holds for a threshold in (1). The list uses separate congruences for different entries. It need not expand them into a table of the common period.

### Degree estimates

Take an extremizer with cover $`A`$ and notation $`G_a,S_{ac},D`$ as in Section 4, now for general $`q`$. Put
```math
 \epsilon_a=\lambda m^2/2-e(G_a),\qquad W=\sum_a\epsilon_a .
```
Each $`\epsilon_a`$ is nonnegative. Since $`t(m,q)\ge\lambda m^2/2-q/8`$, comparison with $`s\,t(m,q)`$ gives
```math
 W\le m\binom s2+\binom s3+sq/8\le s^2m.
```
For $`x\in B`$ write $`d_a(x)=\deg_{G_a}(x)`$. Cloning $`x`$ an additional $`u`$ times in the graph $`G_a`$ preserves $`K_{q+1}`$-freeness. Hence
```math
 e(G_a)+u d_a(x)\le\lambda(m+u)^2/2.
```
Taking $`u=\lceil\sqrt{\epsilon_a+1}\rceil`$ gives $`d_a(x)\le\lambda m+2\sqrt{\epsilon_a+1}`$.

As in (16), replacing $`x`$ by a twin of any $`y\in B`$ costs at most $`s`$ of the triples through $`y`$. Comparing degrees with the average on $`B`$ and allowing $`\binom s2`$ pairs of centers at $`x`$ gives
```math
 \sum_a d_a(x)\ge s\lambda m-2W/m-s-\binom s2
 \ge s\lambda m-3s^2 .
 \tag{18}
```
Subtract the upper estimates for all centers other than $`a`$ and use Cauchy–Schwarz. We obtain
```math
 d_a(x)\ge\lambda m-3s^2-2\sqrt{s(W+s)}
 \ge \lambda m-6s^{3/2}\sqrt m
 > \frac{3q-4}{3q-1}m .
```
The last inequality follows from $`m\ge400s^3q^4`$, since the gap between the two fractions is $`1/(q(3q-1))`$. By the [Andrásfai–Erdős–Sós theorem](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm463.pdf#page=2) each $`G_a`$ is $`q`$-partite.

Write $`P_{aj}`$ for its parts, $`u_{aj}=|P_{aj}|-m/q`$, and $`P_a(x)`$ for the part of $`x`$. If $`F`$ is the total number of missing cross pairs, then
```math
 W=F+\tfrac12\sum_{a,j}u_{aj}^2 .
 \tag{19}
```
Let $`w_x`$ count the missing cross pairs incident to $`x`$, summed over the centers. By (18), (19) and Cauchy–Schwarz,
```math
 w_x=\sum_a(m-|P_a(x)|-d_a(x))\le 3s^2+\sqrt{2sW}=:R .
 \tag{20}
```

### Comparing the doubles with the linear optimization

At $`x\in B`$ let $`v(x)`$ record its part numbers and $`D_x`$ its graph of center pairs. We will delete a bounded number of edges from the graphs $`D_x`$ to obtain graphs allowed in Section 2.

For every ordered pair $`a,c`$ of distinct centers, some part $`P_{aj}`$ has
```math
 |S_{ac}\cap P_{aj}|\le(q-1)R .
```
Otherwise choose successively one vertex of $`S_{ac}`$ in each part, adjacent in $`G_a`$ to all earlier choices. Each earlier choice excludes at most $`R`$ vertices in the new part. The resulting clique together with $`c`$ contradicts avoidance at $`a`$. Set $`b_{ac}=j`$. Over all $`x`$, deleting all pairs that fail (3) costs at most $`s(s-1)qR`$.

Next, for each unordered pair $`ac`$ of centers delete $`ac`$ at every $`x`$ for which
```math
 |P_a(x)\cap P_c(x)|\le 2R .
```
There are $`q^2`$ possible intersections for a fixed pair, so this costs at most $`2\binom s2 q^2R`$ over all $`x`$. Each remaining graph is $`K_q`$-free. Indeed, if there was a clique on a set $`Y`$ of $`q`$ centers in $`D_x`$, then the parts $`P_a(x)`$ for $`a\in Y`$ had to cover all but at most $`w_x`$ vertices of $`B`$. Any uncovered vertex adjacent to $`x`$ in all those links would extend the clique at $`x`$. For any two of its centers we therefore have
```math
 |P_a(x)\cap P_c(x)|\le\sum_{d\in Y}|P_d(x)|-m+w_x
 \le\sqrt{2qW}+R\le 2R,
```
using $`q\le s`$ when such a clique exists. Thus every such clique loses all its edges.

Finally, the mass one at each $`v(x)`$ gives total mass $`m`$, with marginals $`|P_{aj}|`$. Make them all $`m/q`$ by moving fractional masses from surplus to deficit letters at one coordinate at a time. This leaves every other marginal unchanged. The total moved mass is $`\tfrac12\sum_{a,j}|u_{aj}|\le\tfrac12\sqrt{2sqW}`$. The value of $`g_v`$ can change by at most $`\binom s2`$ for each unit moved. Apply (4) after dividing by $`m`$. The two deletions and the marginal adjustment give
```math
 D\le \rho m+s(s-1)qR+2\binom s2 q^2R
       +\tfrac12\binom s2\sqrt{2sqW}
 \le \rho m+2s^2q^2R .
 \tag{21}
```

For the other direction take an optimal extreme point in (4). It has at most $`sq`$ positive coordinates, since any dependence among the corresponding constraint columns would allow perturbations in both directions. Round each $`mp_v`$ up or down to a total of $`m`$ as in (7). This costs at most $`sq\binom s2`$ doubles. Every part size changes from $`m/q`$ by at most $`sq`$, costing at most $`(sq)^3/2`$ in the single-center triples. This proves the lower bound in (17).

Write $`U_0=\tfrac12s\lambda m^2+\rho m`$. By (20)–(21),
```math
 E_{s,q}(m)-U_0\le
 -W+6s^4q^2+2s^2q^2\sqrt{2sW}+\binom s3 .
 \tag{22}
```
Maximizing the terms involving $`\sqrt W`$ gives $`2s^5q^4`$ for their sum, including $`-W`$. Since $`q\ge2`$, this gives the upper bound in (17). Instead using $`2s^2q^2\sqrt{2sW}\le W/2+4s^5q^4`$ and the lower bound in (17) gives $`W\le16s^5q^4`$. In particular $`F`$ satisfies the asserted bound.

### A smaller list with a complexity bound

Mark the endpoints of the missing pairs. By (19) there are at most $`32s^5q^4`$ marked vertices. Keep them as individual vertices with fixed part labels. Every pair of noncenters with at least one unmarked endpoint occurs in precisely those center links where the labels differ.

Treat each unmarked vertex initially as its own type, with its own graph $`D_x`$ and multiplicity one. At fixed part sizes and with the marked vertices unchanged, the number of triples is linear in the multiplicities up to a constant. Indeed all center links on $`B`$ have fixed numbers of edges by (19), and only the doubles can change. Replacing types by any nonnegative numbers of twins preserves avoidance and the cover.

Put $`d=sq`$. For each unmarked type make a column of length $`d`$ recording its membership in the $`q`$ parts at every center. If there are at least $`4d^2`$ positive types, take that many columns. Their $`2^{4d^2}`$ subset sums take at most $`(4d^2+1)^d`$ values, strictly fewer since $`4d^2+1\lt 2^{4d}`$. Subtract two subsets with the same sum. This gives a nonzero integral direction with entries $`0,\pm1`$ that preserves the part sizes, hence also the total multiplicity. Orient it so that the objective does not decrease and take whole steps until some type disappears. This preserves extremality. Repeating proves the claimed bound of $`32s^5q^4+4d^2\le36s^5q^4`$ noncenters in the template.

Here are details of the bit bound. Enumerate all templates with the indicated bounds on marked vertices and unmarked types, and all their part labels. Require the cover and link prohibitions of Section 1, the exact rule for pairs with an unmarked endpoint, and the absence of within-part edges in each $`G_a`$. Use each marked vertex once. The number of choices and the cost of testing them are at most $`2^{\mathrm{poly}(sq)}`$ by direct enumeration. For $`m\lt400s^3q^4`$ use direct enumeration on $`m+s`$ vertices instead, giving entries valid at a single argument.

For the larger arguments fix $`m=qk+h`$, $`0\le h\lt q`$, and enumerate the part sizes $`k+c_{aj}`$, with integer $`|c_{aj}|\le8s^3q^2`$ and $`\sum_j c_{aj}=h`$ for each $`a`$. This suffices by (19) and the bound on $`W`$. The multiplicity vector $`z`$ of the unmarked types must satisfy
```math
 Vz=k\mathbf1+c',
 \qquad z\ge0\text{ integral},
```
where $`V`$ has the columns just described and $`c'`$ subtracts the marked counts from $`c`$. The objective is a fixed quadratic in $`k`$ plus a linear function of $`z`$.

If free columns are dependent, find a nonzero integral dependence with coefficients bounded by $`d!`$ in absolute value. Use a maximal independent set of columns, a nonsingular minor on them and Cramer's rule for one further column. Each column sums to one within the rows of a given center, so the dependence has both signs. Orient it to be nondecreasing for the linear objective. As in Section 1 some optimum has one of the involved coordinates less than the absolute value of its coefficient. Branch over these choices and values, move the fixed contributions to the right-hand side and repeat.

When the remaining columns are independent, solve on a nonsingular minor. This gives a unique rational affine candidate in $`k`$. Check all remaining equations and nonnegativity by linear conditions on $`k`$, and take residues modulo the absolute determinant to enforce integrality. If no columns remain, just check the equations. These steps give exactly the intervals and congruences needed for the candidate, with a quadratic value and an explicit construction.

There are at most $`4d^2`$ recursive steps along a branch, with at most $`4d^2 d!`$ children per step and at most $`d!`$ terminal residues. The fixed counts and minors have polynomial bit length in $`d`$, as do all affine assignments and their quadratic values. Thus the total cost has the stated bound. The finite interval endpoints have polynomial bit length. So do upper bounds on the absolute values of the real roots of all nonzero pairwise polynomial differences, by clearing denominators and applying the elementary polynomial root bound. Above these bounds comparisons depend only on which entries are applicable. On each residue class modulo a common multiple of the entry moduli and (6) a single polynomial therefore wins throughout this range. It equals the polynomial in (1) at infinitely many arguments, hence identically. This proves the threshold assertion without first expanding the period. $`\square`$
