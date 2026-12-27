# Extending a triangle-free colouring and excluding binary labels

OpenAI Codex, 27 December 2026

Chris Lambie-Hanson and Dániel T. Soukup ask [Problems 5.3–5.5](https://arxiv.org/pdf/2002.02480v2#page=15) about maximal triangle-free colourings on $`\omega_1`$. A colouring $`c:[X]^2\to\omega`$ is triangle-free if no three distinct vertices have all three edges the same colour. It is maximal if it admits no triangle-free extension to a larger complete graph with the same palette. Equivalently, every $`d:X\to\omega`$ has a **collision**

```math
d(x)=c(x,y)=d(y)\quad\text{for some distinct }x,y.
```

Indeed, the values of $`d`$ are exactly the colours on the edges to one new vertex. An extension to any larger set restricts to an extension by one vertex.

Write $`m`$ for the least cardinality of a maximal triangle-free colouring in this sense. Let $`\mathrm{cov}(\mathcal M)`$ be the least number of meagre sets covering Baire space.

**Theorem 1.** In ZFC,

```math
\mathrm{cov}(\mathcal M)\le m\le 2^{\aleph_0}.
```

In particular, existence on $`\omega_1`$ is independent of ZFC, assuming consistency. CH gives existence. Under $`\mathrm{MA}_{\aleph_1}`$ every such triangle-free colouring on $`\omega_1`$ extends, including the continuous and Borel cases of Problem 5.5.

**Theorem 2.** Under CH there is a maximal triangle-free $`c:[\omega_1]^2\to\omega`$ with at most three occurrences of each colour in each column $`c(\cdot,\beta):\beta\to\omega`$ and with **no** uncountable restriction isomorphic to a $`\delta`$-colouring. Without the last requirement the column bound can be two, which is optimal.

Here a $`\delta`$-colouring on a set of binary sequences colours a pair by any coordinate at which its two sequences differ. This is [Definition 3.4](https://arxiv.org/pdf/2002.02480v2#page=9). Equivalently, one seeks labels $`r_x\in 2^\omega`$ such that

```math
r_x(c(x,y))\ne r_y(c(x,y))\qquad(x\ne y).
\tag{1}
```

The labels are automatically distinct. Such labels exist precisely when the graph of each colour is bipartite, by using that colour's bipartition as one bit of every label. In particular, permuting the colours does not affect the obstruction.

## A countable set of centres

For the lower bound in Theorem 1, suppose $`|X|\lt \mathrm{cov}(\mathcal M)`$. If $`X`$ is countable an injection into $`\omega`$ avoids collisions. Otherwise, there is a countably infinite $`Y\subset X`$ such that every $`x\in X\setminus Y`$ sees infinitely many colours on edges to $`Y`$.

To prove this, suppose every countably infinite $`Y`$ fails. Start with an infinite countable set. At each of $`\omega_1`$ stages append a new vertex seeing only finitely many colours on the set so far. On an uncountable subsequence that finite palette is constant. Every edge in the subsequence has its colour in this finite set, contrary to the infinite Ramsey theorem and triangle-freeness.

Add a symbol $`*`$ to $`Y`$ and consider the Baire space $`(Y\cup\{*\})^\omega`$, with discrete factors. For each $`x\notin Y`$ in $`X`$ impose on $`s`$ the open condition

```math
(\exists n)\quad s(n)\in Y\ \text{and}\ c(x,s(n))=n.
```

It is dense because any finite specification leaves some colour seen by $`x`$ available as a coordinate. Also require occurrences of $`*`$ arbitrarily far out, using countably many dense open sets. The definition of the covering number gives a common $`s`$. For each $`x\notin Y`$ choose a witnessing $`n`$ as $`d(x)`$. Map $`Y`$ injectively into the star positions. Any collision would use two vertices outside $`Y`$ with a common centre $`s(n)`$, making a monochromatic triangle.

For the upper bound, the familiar $`\Delta`$ colouring of $`2^\omega`$ uses the first differing coordinate. Three bits cannot be pairwise distinct, so it is triangle-free. If $`d`$ avoided collisions, build a branch $`r`$ through the binary tree. Given its length-$`n`$ prefix, at most one of the two child cylinders contains any sequence with $`d`$-value $`n`$. Take the other child, or either if both are empty of such sequences. Then $`d(r)\ne n`$ for all $`n`$, a contradiction.

Under $`\mathrm{MA}_{\aleph_1}`$, any $`\aleph_1`$ dense open subsets of Baire space have a common point, by applying the axiom to finite strings. Thus $`\mathrm{cov}(\mathcal M)>\aleph_1`$. Together with the standard relative consistency results for CH and for Martin's axiom with $`\neg\mathrm{CH}`$, this proves Theorem 1.

## Constructing the columns under CH

Use $`k=3`$ for the full theorem. The same construction with $`k=2`$ and no binary tests gives the last assertion. In each column $`\beta`$ we assign $`e(y)=c(y,\beta)`$ for $`y\lt \beta`$. Each set $`e^{-1}(n)`$ must have at most $`k`$ elements and contain no pair already coloured $`n`$. This maintains triangle-freeness because every triangle has a last vertex.

There are two kinds of requirements.

**Requests.** A request is a triple $`(\delta,f,R)`$ with $`\delta\lt \omega_1`$, $`f:\delta\to\omega`$ and $`R\subseteq\omega`$, where $`f^{-1}(n)`$ is infinite for each $`n\in R`$. Schedule each request at unboundedly many columns $`\beta>\delta`$, at most one request per column. If $`f`$ avoids collisions on $`\delta`$, require

```math
(\forall n\in R)(\exists w\lt \delta)\quad f(w)=e(w)=n.
\tag{2}
```

In a column without an applicable request take $`\delta=0`$ and $`R=\varnothing`$.

**Tests.** A test is a countably infinite $`A\subset\omega_1`$ with a map $`h:A\to 2^\omega`$ such that infinitely many coordinates split $`A`$ into two infinite parts according to the bit of $`h`$. List these tests in a sequence of length $`\omega_1`$. For $`k=3`$, at column $`\beta`$ handle all tests with index below $`\beta`$ and $`A\subseteq\beta`$. For each one require

```math
(\exists n)(\exists y,z\in A)\quad e(y)=e(z)=n,\quad h(y)(n)\ne h(z)(n).
\tag{3}
```

CH suffices since there are at most $`(\aleph_1)^{\aleph_0}=\aleph_1`$ possibilities of either kind. Repeating requests $`\omega_1`$ times and assigning each occurrence to an unused later column by recursion gives the schedule.

### Filling one column

Fix the applicable request and write $`N_n(y)`$ for the colour-$`n`$ neighbours of $`y`$ strictly within $`\beta`$. For $`n\in R`$ let $`A_n=f^{-1}(n)`$ and choose a free ultrafilter $`U_n`$ on $`A_n`$. Put

```math
B_n=\{y\lt \beta:N_n(y)\cap A_n\in U_n\}
```

and take $`B_n=\varnothing`$ if $`n\notin R`$. Then $`B_n\subseteq\delta`$ and $`|B_n|\le k`$. Indeed every $`y`$ has at most $`k`$ earlier neighbours of colour $`n`$. Thus for $`y\in B_n`$ the later neighbours in $`A_n`$ still belong to $`U_n`$, which first gives $`y\lt\delta`$. If there were $`k+1`$ such vertices, a member of the intersection of those later-neighbour sets would have $`k+1`$ earlier neighbours of that colour.

Call $`y`$ exceptional if it belongs to $`B_n`$ for cofinitely many $`n`$. There are at most $`k`$ exceptional vertices, since any $`k+1`$ would belong to one common $`B_n`$. Assign them all their $`f`$-values and mark the colours used as processed. Their classes already meet the size bound and independence requirement, since $`f`$ avoids collisions. Each processed colour in $`R`$ already has its witness for (2).

Now interleave the countably many tasks of covering each $`y\lt \beta`$, handling each required test and processing each $`n\in\omega`$. Only finitely many vertices and colours have been used before any step. Skip a covered vertex or a processed colour. At a step select an unprocessed colour and an initial set $`D`$ for its class as follows.

1. To cover $`y`$, take $`D=\{y\}`$ and choose $`n`$ with $`y\notin B_n`$. Infinitely many choices remain by nonexceptionality.
2. For a test choose an unused splitting coordinate $`n`$. On each side pick $`k+1`$ unassigned vertices outside $`B_n`$. Some cross pair $`y,z`$ has $`c(y,z)\ne n`$, since otherwise the largest of the chosen vertices would have too many earlier neighbours of colour $`n`$. Take that pair as $`D`$.
3. To process a specified remaining $`n`$ take $`D=\varnothing`$.

For $`n\in R`$, add to $`D`$ one unassigned $`w\in A_n`$ outside $`D`$ and outside $`N_n(y)`$ for each $`y\in D`$. This is possible since all the required complements in $`A_n`$ belong to $`U_n`$ and only finitely many other vertices are forbidden. Assign the resulting class colour $`n`$ and mark $`n`$ processed, even if its class is empty. Its size is at most $`k`$, it contains no edge of colour $`n`$, and (2) holds whenever required. This completes the column.

### Verifying maximality and the tests

Suppose $`d:\omega_1\to\omega`$ avoids collisions. Let $`R`$ consist of the colours with unbounded preimage. Choose $`\xi\lt\omega_1`$ above the union of all bounded preimages. Choose a countable $`\delta`$ meeting each unbounded preimage in infinitely many points. The request $`(\delta,d\upharpoonright\delta,R)`$ occurs at some $`\beta>\max\{\xi,\delta\}`$. Then $`d(\beta)\in R`$, and (2) supplies a collision at $`\beta`$.

For $`k=3`$, suppose an uncountable set $`X`$ admits labels as in (1). Remove from its label set the union of its intersections with all basic cylinders meeting it only countably often. Only countably many labels disappear. Each cylinder meeting the remainder now contains uncountably many remaining labels. Choose countably infinitely many from each such cylinder and let $`A`$ consist of the corresponding vertices. Infinitely many coordinates vary on these labels, since finitely many varying bits would allow only finitely many labels. Each varying coordinate takes each value infinitely often, as seen by using a cylinder inside each of its two bit classes. Hence the labels on $`A`$ give a test. Take $`\beta\in X`$ beyond its index and above $`A`$. The two edges in (3) would require $`r_\beta(n)`$ to differ from both bits. This is impossible.

Finally, for injective columns one can always avoid collisions, as in [Proposition 3.8](https://arxiv.org/pdf/2002.02480v2#page=10). Give vertices $`0,1`$ a common value $`i\ne c(0,1)`$. For every later $`\beta`$ give it a value different from $`i`$ selected from $`c(0,\beta)`$ and $`c(1,\beta)`$. By injectivity this value occurs nowhere else in its column. This proves optimality of two for maximality alone.
