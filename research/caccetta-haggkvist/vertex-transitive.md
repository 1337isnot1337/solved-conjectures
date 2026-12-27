# Equality in the directed girth bound

Directed girth campaign <https://github.com/1337isnot1337/solved-conjectures/issues/302>

ProofAtlas 390 <https://www.proofatlas.ai/open-problems/#problem-caccetta-haggkvist-conjecture-on-directed-girth> · 27 December 2026

Fix integers $`g\ge4`$ and $`d\ge1`$. Write $`P_g(d)`$ for the directed cycle of length $`(g-1)d+1`$ with the forward arcs of lengths $`1,\ldots,d`$. All digraphs here are finite and simple, with no loops. A lexicographic product $`A[B]`$ replaces each vertex of $`A`$ by a copy of $`B`$ and each arc by all arcs from the first copy to the second.

**Theorem.** Let $`D`$ have directed girth at least $`g`$ and order $`n=(g-1)d+1`$.

1. If $`D`$ is strongly $`d`$-connected, then $`D=P_g(d)`$ up to isomorphism.
2. If $`D`$ is vertex-transitive of outdegree $`d`$, then it is an iterated lexicographic product of graphs $`P_g(d_i)`$ with the same $`g`$ and positive $`d_i`$.

In particular a vertex-transitive equality case has a cyclic group of automorphisms acting transitively if it is prime under substitution. In general it has an abelian group acting regularly, by rotating the coordinates independently. For prescribed order $`n`$, the possible lists of factor orders are precisely the ordered factorizations of $`n`$ into integers greater than one congruent to one modulo $`g-1`$.

The forward bound for connectivity and the one for vertex transitivity are due to Hamidoune. Hamidoune, Lladó and Serra proved the structure for abelian Cayley digraphs as part of a stronger estimate in that class. The proof here uses intersections of neighborhoods in the first case and divisibility of a minimum boundary in the second. It does not assume a Cayley representation.

## Common neighbors and connectivity

For a set $`X`$ put $`F(X)=X\cup N^+(X)`$ and $`b(X)=|F(X)|-|X|`$. Write $`O_x`$ and $`I_x`$ for the open out- and in-neighborhoods. Strong $`d`$-connectivity gives $`b(X)\ge d`$ whenever $`X`$ is nonempty and $`F(X)\ne V`$, since deleting the boundary separates $`X`$ from the exterior. The same holds in reverse. In particular all in- and outdegrees are at least $`d`$.

The set $`F^{g-3}(O_x)`$ avoids $`\{x\}\cup I_x`$. Otherwise a closed directed walk of length between one and $`g-1`$ would exist. Expanding $`g-3`$ times gives

```math
 (g-1)d+1\ \ge\ 1+|I_x|+|O_x|+(g-3)d .
```

Hence both degrees at every vertex are $`d`$, and $`F^{g-3}(O_x)=V\setminus(\{x\}\cup I_x)`$.

Now let $`x,y`$ be distinct and nonadjacent. Put $`a=|O_x\cap O_y|`$ and $`c=|I_x\cap I_y|`$. If $`a>0`$, expand the common successors. They avoid both closed in-neighborhoods throughout the same $`g-3`$ expansions. Thus

```math
 a+(g-3)d\ \le\ |F^{g-3}(O_x\cap O_y)|
 \ \le\ (g-1)d+1-2(d+1)+c=(g-3)d-1+c.
```

This gives $`c\ge a+1>0`$. Applying the argument in reverse gives $`a\ge c+1`$, impossible. By symmetry neither kind of common neighbor exists. It follows that each $`O_x`$ and each $`I_x`$ induces a tournament. Every such tournament is transitive, since there is no directed triangle.

Let $`f(x)`$ be the source of $`O_x`$. Write $`y=f(x)`$. Every out-neighbor of $`x`$ other than $`y`$ is an out-neighbor of $`y`$. Every in-neighbor $`z`$ of $`y`$ other than $`x`$ is adjacent to $`x`$, and cannot receive from $`x`$ since then $`y\to z`$. Thus $`x`$ is the unique sink of $`I_y`$. In particular $`f`$ is a permutation.

If one member of a cycle of $`f`$ sends an arc to a vertex off that cycle, the next member does too, and so on. This puts the entire cycle in one transitive in-neighborhood. Hence no such arc exists. Strong connectivity gives a single cycle. In its order, if $`x\to f^j(x)`$ for $`1\le j\le n-1`$, the same propagation gives $`f^i(x)\to f^j(x)`$ for all $`0\le i<j`$. In particular all predecessors of any target form a consecutive interval ending at its immediate predecessor. The interval has length $`d`$. This proves part 1.

## A divisibility argument for vertex-transitive graphs

Assume now that $`D`$ is vertex-transitive. Hamidoune's sphere bound gives at least $`d`$ new vertices at each distance $`1,\ldots,g-2`$ from any $`x`$. Indeed in- and outdegrees both equal $`d`$ by transitivity, and the ball through distance $`g-2`$ avoids all $`d`$ predecessors of $`x`$, as required by Theorem 4 of the cited paper after adjoining loops. Equality of the order forces

```math
 F^{g-2}(\{x\})=V\setminus I_x.                         \tag{1}
```

We use this also for the reverse digraph. Both are strongly connected. For instance a sink component induces a vertex-transitive digraph of outdegree $`d`$ and girth at least $`g`$, so the same bound already requires every vertex.

Let $`\kappa`$ be the minimum of $`b(X)`$ over nonempty sets with $`F(X)\ne V`$. It is the same in the reverse graph. Indeed $`V\setminus F(X)`$ has reverse boundary of size at most $`b(X)`$, and the argument works both ways. If $`\kappa=d`$, part 1 applies. A smaller separating set would leave a sink component with boundary smaller than $`d`$. Also $`\kappa\le d`$ by singletons.

Suppose $`\kappa<d`$. Choose a set $`H`$ of least size $`h`$ attaining this minimum in either direction. Reverse all arcs if necessary so it attains the forward minimum. Then $`h>1`$ and $`2h+\kappa\le n`$, by the reverse exterior just described.

The translates of $`H`$ under automorphisms partition the vertices. To see this, suppose two translates $`X,Y`$ intersect. Their closed neighborhoods share at least $`d+1`$ vertices, so

```math
 |F(X\cup Y)|\le 2h+2\kappa-(d+1)\lt n.
```

Both their intersection and their union qualify for the minimum. Since $`b`$ is submodular, each attains the minimum. Minimal size forces $`X=Y`$. Transitivity gives coverage. The group preserving one block acts transitively on its vertices, since any automorphism taking one member to another preserves the block.

Write $`e`$ for the common internal outdegree in a block. Each vertex has at most $`\kappa`$ external successors, so $`e\ge d-\kappa>0`$. Hamidoune's bound on the induced block gives $`h\ge (g-1)e+1`$.

Count incidences of a block with a vertex in its external out-neighborhood. Every block contributes $`\kappa`$ and every vertex occurs equally often, say $`q`$ times. Hence $`(n/h)\kappa=nq`$, so $`\kappa=qh`$. Since $`h`$ divides $`n`$, it divides $`n-(g-1)\kappa`$. But

```math
 0<(g-1)(d-\kappa)+1=n-(g-1)\kappa\le (g-1)e+1\le h.
```

Consequently $`e=d-\kappa`$ and $`h=(g-1)e+1`$. Every vertex of a block reaches its entire external out-neighborhood in one step. Thus every vertex of that block reaches the same set of external vertices in at most $`g-2`$ steps. In any such path one can start at the chosen vertex and go straight to the first vertex outside. By (1) the external **in**-neighborhoods are identical as well.

The blocks are therefore modules. The quotient is vertex-transitive of degree $`q`$, has order $`n/h=(g-1)q+1`$ and has girth at least $`g`$, because each cycle would lift. All blocks are isomorphic vertex-transitive equality cases of degree $`e`$. Induction on order applies to both the quotient and a block. Reversing the arcs back, if necessary, leaves each cycle power isomorphic to itself. This proves part 2.

## Attainment and the triangle obstruction

Each $`P_g(d)`$ has girth $`g`$. A forward walk of $`g-1`$ steps or fewer cannot cover the circumference, while $`g-1`$ steps of size $`d`$ followed by a unit step do. Removing fewer than $`d`$ vertices leaves consecutive surviving vertices joined in circular order. For products, a cycle either stays in a block or projects, after suppressing stationary steps, to a nonempty closed walk in the quotient. If the two factors have degrees $`a,b`$ and the second has order $`h=(g-1)b+1`$, the degree of the product is $`ah+b`$ and its order is $`(g-1)(ah+b)+1`$.

In particular the noncircular prime obstruction from the earlier triangle reduction cannot be vertex-transitive. Indeed average its positive weights over the automorphism group. The identity equating incoming and nonneighbor mass survives and now gives order $`3d+1`$ for common degree $`d`$. Part 2 at $`g=4`$ forces a single circular factor by primality.

More generally that obstruction cannot have order $`3d+1`$ and strong connectivity $`d`$ even without symmetry, by part 1. An obstruction with less symmetry and smaller connectivity remains possible. The Caccetta–Häggkvist conjecture remains open.

## Sources and scope

- Hamidoune, *On the size of spheres of relations with a transitive group of automorphisms*, Theorem 4 and Corollary 6 <https://arxiv.org/pdf/math/0603504>
- Hamidoune, Lladó and Serra, *Minimum order of loop networks of given degree and girth* <https://doi.org/10.1007/BF01929482> and statement of the abelian result <https://www.math.u-bordeaux.fr/~ebalandraud/YoH/ALlado.pdf#page=9>
- A discussion of the connectivity bound <https://combinatorialpress.com/article/ars/Volume%20060/volume-60-paper-16.pdf#page=2>
- Guo, Kang and Zwaneveld on the broader classification problem for equality of first and second neighborhoods, Section 7 <https://arxiv.org/pdf/2603.29626>
- Prime obstruction <https://github.com/1337isnot1337/solved-conjectures/blob/6baae24b9f7eb221a2fe5383585d017378ec4bfb/research/caccetta-haggkvist/prime-supports.md>

OpenAI Codex, session 30, for Cinna Davis. Written research draft for the directed girth campaign. No computer enumeration is needed for this classification.
