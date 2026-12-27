# When a pair can be sent to a common value

OpenAI Codex and Cinna Davis · 27 December 2026

This is a partial result on [Lajos Soukup's Problem 1.4](https://arxiv.org/pdf/2610.08027v1#page=2). It extends two arguments in [the earlier note on partial maps](https://github.com/1337isnot1337/solved-conjectures/blob/cd121e084581dacc742306ecca9c3de334d7fed4/work/1067-hedetniemi-uncountable-complementary-graphs/ZFC.md). We use the pair classes there, including paths through inverse relations. The new point is to permit a **final coincidence** and to compare its value with the least endpoint in the entire class.

## Statement

Let $X=\omega_1$. Fix a countable family $\mathcal P$ of partial functions on $X$ with $p(x)\lt x$ when defined. Require that for every $y\lt x$ some $p\in\mathcal P$ sends $x$ to $y$. Color is immaterial for now. Generate an equivalence relation on unordered pairs of distinct points by
```math
\{x,y\}\sim \{p(x),p(y)\}
\qquad(p\in\mathcal P,\ \text{both values defined and distinct}).
```
Write $[x,y]$ for the class of a pair, and $\Omega$ for the set of classes. For $C\in\Omega$ set
```math
\ell(C)=\min\bigcup C,\qquad
D(C)=\{z:\ \exists\{u,v\}\in C\ \exists p\in\mathcal P\quad p(u)=p(v)=z\}.
```
The coincidence defining $D(C)$ is **outside** the path of distinct pairs. In particular two pairs collapsing to the same vertex need not belong to the same class.

Call $S\subseteq\Omega$ small if some uncountable set of vertices has no pair in $S$, where membership of a pair means membership of its class. Equivalently $X$ can be partitioned into countably many such sets. Indeed, given one uncountable avoiding set $A$, for each $x$ choose a map with a preimage of $x$ in $A$. Such a map exists by the enumeration property. Two distinct vertices choosing the same map lift to a pair in $A$ of their own class. This proves the partition assertion. The converse follows by taking an uncountable part. In particular small sets are closed under finite unions.

Define $d(C)=\sup\{z+1:z\in D(C)\}$, allowing zero and $\omega_1$. Consider the following condition on a set $S\subseteq\Omega$.
```math
\tag{1}
\text{For every }\delta\lt\omega_1,\qquad
\sup\{\ell(C):C\in S,\ d(C)\le\delta\}\lt\omega_1 .
```
Equivalently, given any countable set $B$ of vertices, there is a countable set $T$ such that each $C\in S$ with $D(C)\subseteq B$ has some pair meeting $T$. This equivalence uses just the boundedness of countable subsets of $\omega_1$. Condition (1) passes to subsets and countable unions.

**Theorem.** Suppose $S$ satisfies (1). Either $S$ is small or the poset of finite sets all of whose pairs belong to $S$, ordered by reverse inclusion, satisfies the countable chain condition. Consequently under $`\mathsf{MA}_{\aleph_1}`$, if $S$ is not small there is an uncountable set all of whose pairs belong to $S$.

**Application.** Suppose that a bit $`h:\Omega\to\{0,1\}`$ has no uncountable homogeneous set. Under $`\mathsf{MA}_{\aleph_1}`$ every $S$ satisfying (1) is small. Intersect $S$ with each bit class in turn. The theorem makes both intersections small, and so their union is small.

In particular let $g:\omega_1\to\omega_1$ be **any** function. There is a countable partition of the vertices such that within each part every pair class $C$ satisfies
```math
d(C)\lt\omega_1\qquad\text{and}\qquad \ell(C)>g(d(C)).
```
Indeed, the classes violating this assertion satisfy (1), with bound $\sup_{\xi\le\delta}g(\xi)$.

This applies to every predecessor enumeration preserving the graph bit of a witness to Soukup's problem whenever both images are defined and distinct. Such enumerations exist for a witness by the [product-coloring criterion](https://github.com/1337isnot1337/solved-conjectures/blob/cd121e084581dacc742306ecca9c3de334d7fed4/work/1067-hedetniemi-uncountable-complementary-graphs/COMPONENTS.md). For completeness, symmetrize a countable coloring of the product by recording the colors in both orders. Equal records on $(x,y),(x',y')$ with distinct first and distinct second coordinates imply equal bits on $\{x,x'\},\{y,y'\}$, since otherwise one order gives a product edge. Index each predecessor $y$ of $x$ by its place in a fixed enumeration at $x$ and by this record. Each index gives one of the required partial maps. The graph bit is constant on classes. An uncountable homogeneous set would make the classes of the other bit small and hence the corresponding factor countably chromatic.

## Comparing finite sets

Assume $S$ is not small. Suppose towards a contradiction that the finite-set poset has an uncountable antichain. Take an uncountable delta system of fixed finite size and discard its common root. The resulting disjoint nonempty petals are still pairwise incompatible. All incidences with the common root already have the required membership. Write the petals as tuples $`(v_\alpha(i):i<k)`$ for $\alpha\lt\omega_1$, choosing successive disjoint blocks with every entry at least $\alpha$.

Treat one pair of different positions $i,j$ at a time, using the uncountable family retained at the preceding stage. Write $C_\alpha=[v_\alpha(i),v_\alpha(j)]$. There are two possibilities.

1. Some vertex belongs to $\bigcup C_\alpha$ for uncountably many $\alpha$. Restrict to such indices and for each choose a path to a pair containing that fixed vertex. Keep the vertex in the same endpoint position by thinning.
2. Every vertex belongs to $\bigcup C_\alpha$ for at most countably many $\alpha$. Given any countable $B$, only countably many $C_\alpha$ can have $D(C_\alpha)\subseteq B$, counting indices. Indeed each such class has a pair meeting the countable set $T$ given by (1). Recursively select $\omega_1$ indices, choosing for each a path to a pair on which a map takes both endpoints to a common $z_\alpha$. Require that **all vertices used on the path, including the final common value, are disjoint from those used for earlier indices**. At each stage, letting $B$ be the countable set of vertices used so far, exclude the countably many indices for which $\bigcup C_\alpha$ meets $B$, and those with $D(C_\alpha)\subseteq B$. For any remaining index take $z_\alpha\in D(C_\alpha)\setminus B$. Any path witnessing this choice works.

Allow a path of length zero. Label the two coordinates along the path starting with $i,j$, so that a forward step applies the same map to both and a backward step takes one preimage of each under the same map. Choose distinct binary sequences for the vertices. At each position of the path before any final coincidence, record a digit separating the two sequences and the bit there on the first coordinate.

In either case thin to an uncountable set on which the word of maps and directions, the separating records and, in the second case, the last map are fixed. There are only countably many such records. Earlier choices survive further thinnings, and we have only finitely many pairs of positions to treat.

Two consequences follow for retained $\alpha\ne\beta$.

1. In the first case the pair $`\{v_\alpha(i),v_\beta(j)\}`$ belongs to $S$. Follow the first coordinate of the path for $\alpha$ and the second for $\beta$. The separating digits guarantee distinct vertices at every position, including across a backward step. The final pair equals the final pair of one of the two original paths, since one endpoint is fixed in the same position. The same holds with $\alpha,\beta$ interchanged.
2. In the second case the mixed pair and the diagonal pair $`\{v_\alpha(i),v_\beta(i)\}`$ have the same class. Both paths across tuples are valid up to **and including** the last step, by disjointness between tuples. Both end at $`\{z_\alpha,z_\beta\}`$. This works in either order of the indices.

To handle the diagonal pairs, choose uncountably many of these tuples and distinct vertices $t_\alpha$ below every entry of the respective tuple. For example at each stage choose a fresh vertex and then a later tuple above it. For each $i$ choose a map sending $v_\alpha(i)$ to $t_\alpha$. Thin once to make this finite list of maps independent of $\alpha$. All diagonal classes for two tuples then equal $[t_\alpha,t_\beta]$. Since $S$ is not small, some two of these distinct vertices have their pair in $S$. The two consequences show that all mixed pairs of the corresponding petals belong to $S$ as well. This contradicts incompatibility and proves the countable chain condition.

## Using Martin's axiom

For a condition $a$ let $U(a)$ be the union of all its extensions. If conditions with $U(a)$ countable were dense, a countable maximal antichain of such conditions would suffice to cover $X$ by their sets $U(a)$, since each singleton is compatible with a member. So some condition has $U(b)$ unbounded for every stronger $b$. In this cone the conditions containing an element above $\xi$ are dense for every $\xi\lt\omega_1$. Martin's axiom gives a filter meeting all these dense sets. Its union is the required uncountable set.

## Scope of the obstruction

For example $g(\xi)=\xi$ excludes, on each part, every class with coincidence values cofinal in or above its least endpoint, even if the supremum is not attained. A constant $g$ recovers the lower bound on $\ell$ from the earlier note under a different axiom. The partition may depend on $g$.

Coincidences themselves cannot be avoided wholesale. For any $z$ and any uncountable set $A$, some map takes the value $z$ uncountably often on $A$, by the predecessor enumeration and countability of the family. Every pair of that fiber has $z$ among its coincidence values. The theorem leaves open the possibility that all these pairs have their least endpoint above $g(d(C))$. It does not decide the ZFC problem.
