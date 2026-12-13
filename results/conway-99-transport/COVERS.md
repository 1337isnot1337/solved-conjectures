# Every connected cover preserving the squares is finite

**Theorem.** Let $`G`$ have parameters $`(99,14,1,2)`$. Let $`H`$ be any connected graph covering $`G`$, meaning that projection maps the neighborhood of each vertex bijectively onto the neighborhood of its image. Suppose every square of $`G`$ lifts to a closed square from every lift of a corner. Then $`H`$ is finite. There is **no** assumption that triangles lift to closed triangles.

Equivalently the complex obtained by attaching disks just along the squares of $`G`$ has finite fundamental group. The proof uses the [ordered-edge theorem](DIRECTED.md) and the [neighbor transport argument](PROOF.md). We first obstruct a system of signs on the 99 vertices, then show how a cover would produce such signs unless every lifted ordered edge can be reversed by transport. Reversal will give a diameter bound.

## 1. The fixed transport and its mate pairs

On traversing an edge $`xy`$ with third vertex $`z`$, use the particular bijection $`T_{xy}:N(x)\to N(y)`$ given by the twelve square matchings and

```math
y\mapsto z,\qquad z\mapsto x.
```

Its inverse is $`T_{yx}`$. A neighbor is regarded as an ordered edge from the current vertex. A path transports neighbors by composing these bijections.

At a base vertex $`o`$, make a graph on $`N(o)`$ by pulling back the mate pairs at the end of every path starting at $`o`$. This graph is connected. Indeed the permutations from closed walks preserve it and are transitive. Transitivity follows already from ordered opposite-edge moves, since each such move is transport across a side of the square. Therefore the components have equal size. Each is a union of mate pairs, so if disconnected the graph must be seven pairs. Then every path takes the base mate partition to the mate partition at the other end. By extending paths by one edge, every step preserves mates everywhere. As in [Section 5 of the unordered proof](PROOF.md), this would give grid closure at all vertices, contradicting [Kovaľ, Theorem 3.1](https://doi.org/10.5281/zenodo.23281435).

Consequently the space of real vectors on $`N(o)`$ taking opposite values on every pulled-back pair has dimension at most one. A nonzero vector in it has constant nonzero absolute value.

## 2. Signs defined up to row reversal are impossible

Suppose we have a matrix $`X`$ equal to $`1`$ or $`-1`$ on each ordered edge of $`G`$, zero elsewhere. Assume the two signs at each vertex on a triangle are opposite. Suppose that for each edge $`xy`$ the two rows agree under transport, up to a factor $`t_{xy}`$ in $`\{1,-1\}`$, so that

```math
X_{y,T_{xy}(u)}=t_{xy}X_{xu}\qquad (u\in N(x)).
```

These factors are symmetric by inverse transport. Also $`t_{xy}=-X_{xy}X_{yx}`$ by the rule on the two triangle directions. The product of the factors around any triangle is one, since the signs at each corner are opposite. Around a square $`xyzw`$, use $`X_{yz}=t_{xy}X_{xw}`$ and $`X_{zy}=t_{wz}X_{wx}`$ to get $`t_{yz}=t_{xy}t_{wz}t_{xw}`$. Thus the product on every square is one as well.

Let $`S`$ be the symmetric matrix with entries $`t_{xy}`$ on the edges and zero elsewhere. We have

```math
SX=XA. \tag{1}
```

On the diagonal both sides vanish by the mate rule. At adjacent $`x,y`$ the left side is $`t_{xz}X_{zy}=X_{xz}`$ with $`z`$ the third vertex. At a nonadjacent pair the two common neighbors exchange roles under the square matching, giving (1).

### Transferring an eigenspace

The multiplicity of 3 for $`A`$ is 54, by taking the trace and using the other eigenvalues 14 and $`-4`$. The map $`X`$ is injective on this eigenspace. Otherwise the rational equations $`Av=3v,\ Xv=0`$ have a nonzero primitive integer solution. Reducing modulo two gives $`0=Xv=Av=v`$ since $`X`$ agrees with $`A`$ modulo two. This contradicts primitivity. By (1), the multiplicity of 3 for $`S`$ is therefore at least 54.

All closed walks of length at most four have sign product one, by backtracking and the triangle and square identities. Thus $`S`$ has the same traces through degree four as $`A`$. Take

```math
p(t)=(t+4)^2(t-14)^2 .
```

We have $`\mathrm{tr}(p(S))=\mathrm{tr}(p(A))=54p(3)`$. As $`S`$ is real symmetric and $`p`$ is nonnegative, its 54 copies of 3 already exhaust the trace. Every remaining eigenvalue is $`-4`$ or 14. The zero trace of $`S`$ gives one copy of 14.

For a real eigenvector $`g`$ at 14,

```math
\sum_{xy\in E(G)}(g_x-t_{xy}g_y)^2=g^t(14I-S)g=0.
```

By connectedness we can scale $`g`$ to take values in $`\{1,-1\}`$. Multiplying row $`x`$ of $`X`$ by $`g_x`$ now gives a sign system invariant under each transport without any reversal of the row. This contradicts [ordered connectivity](DIRECTED.md), since all signs would have to coincide, even on a mate pair.

## 3. Reversing an ordered edge in a cover

Use $`T`$ also in $`H`$ by projecting and lifting each step. For a lifted edge $`rs`$, the map $`T_{rs}`$ takes the neighbor $`s`$ of $`r`$ to the continuation of $`rs`$ around the base triangle. The neighbor of $`r`$ projecting to the third vertex goes to $`r`$ at $`s`$. These rules make sense whether or not that triangle closes in the cover. The other twelve rules come from lifted squares.

Form a graph on the ordered edges of $`H`$ by joining $`(r,u)`$ to $`(s,T_{rs}(u))`$ for $`s\sim r`$. This is undirected since reverse transports are inverse. For fixed $`(r,u)`$, as $`s`$ ranges over $`N(r)`$ the new endpoints $`v=T_{rs}(u)`$ range bijectively over $`N(u)`$. Indeed $`T_{rs}(u)=T_{ru}(s)`$ by symmetry of the square rule and the two triangle rules, including $`u=s`$. Reversal $`R(r,u)=(u,r)`$ preserves the graph. On a square this just traverses the other side, and a pair of consecutive edges around a base triangle reverses to a consecutive pair around the same triangle in the opposite direction.

Suppose a component is disjoint from its reversal. Give it value one, the reversed component value minus one and all other ordered edges value zero. The resulting function $`F`$ is transport invariant and changes sign on reversal. At each vertex it takes opposite values on mate pairs. Indeed transporting the mate of $`s`$ across $`rs`$ gives the ordered edge $`(s,r)`$.

A nonzero row at a lift of $`o`$ now takes opposite values on every pulled-back pair in Section 1, since all paths lift and $`F`$ is invariant. Thus its entries are all signs. Transport and connectedness give the same conclusion at every vertex of $`H`$. Any two rows over the same vertex of $`G`$ agree up to an overall sign by the one-dimensional bound. Choosing a representative over each vertex of $`G`$ gives exactly the forbidden system $`X`$ of Section 2. This proves that in $`H`$ every ordered edge can be transported to its reverse.

## 4. A uniform reversal bound and finiteness

Use the following universal graph cover. Fix a basepoint of $`G`$ and take all finite walks starting there. Identify walks under insertion or deletion of an immediate backtrack and exchange of two consecutive sides of a square for the other two sides. Join each class to those obtained by appending one step. These moves preserve endpoints and respect appending. Projection to endpoints is locally bijective, the graph is connected and all squares lift closed. It maps onto any connected cover as in the theorem by lifting walks from a chosen basepoint above the given one. Both elementary identifications preserve the lifted endpoint.

In this universal cover the walks from the basepoint back to itself act by prepending them. The reversed walk gives the inverse action. This action is transitive on each fiber, since for two paths $`p,q`$ ending at the same point one may prepend $`q`$ followed by the reverse of $`p`$ to take the class of $`p`$ to that of $`q`$. It also preserves transport. Therefore Section 3 gives a single finite bound $`N`$ for the length of a transport path from any ordered edge to its reverse. It suffices to take a maximum over one representative of each of the 1,386 base ordered edges.

On this universal graph let $`P`$ average over a vertex and its fourteen neighbors with equal weights. Let $`Q`$ average over an ordered edge and its fourteen transported neighbors. For $`\nabla f(r,u)=f(u)-f(r)`$ the endpoint bijection of Section 3 gives

```math
\nabla(Pf)=Q\nabla f.
```

If $`f`$ is 1-Lipschitz, each $`N`$-step average $`Q^N\nabla f`$ gives weight at least $`15^{-N}`$ both to the starting edge and to its reverse, since we may stay put to pad the length. The two values cancel for this much weight. Hence $`P^N f`$ is $`(1-2\cdot15^{-N})`$-Lipschitz. Also $`|P^N f-f|\le N`$ pointwise since a walk of length $`N`$ moves at most $`N`$ steps.

Choose $`f`$ to be distance from any fixed vertex. At distance $`d`$ the two estimates give

```math
d\le 2N+(1-2\cdot15^{-N})d,
\qquad d\le N15^N.
```

The universal graph has finite degree and bounded diameter, so is finite. Every connected cover preserving the squares is its image and is finite as well. The classes of closed walks at the basepoint are precisely the usual presentation of the fundamental group with square relations. In particular the group is finite. This proof does not compute its order or assert that it is trivial.
