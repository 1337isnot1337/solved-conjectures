# A dense subgraph forced by a small size Ramsey number

Write $`G\to K_{n,n}`$ if every red–blue edge coloring of $`G`$ has a monochromatic copy, with extra edges allowed. Let $`m=e(G)`$ and $`M_n=e^{-2}n^2 2^n`$. We prove three necessary conditions on finite simple graphs with $`G\to K_{n,n}`$.

1. For $`n\ge2`$,
   $`m>2^n(((n-1)!)^2/(e n^2))^{1/(n-1)}=(1-o(1))M_n`$.
2. Fix $`\eta>0`$. If $`m\le(2-2\eta)M_n`$, there is a vertex set $`W`$ spanning at least $`2M_n-m-\eta M_n`$ edges, with each vertex missing at most $`O_\eta(|W|/n)`$ neighbors in $`W`$, for all sufficiently large $`n`$.
3. Suppose $`m\le(1+\tau)M_n`$ with $`\tau\ge0`$ tending to zero. Put $`a=\tau+(\log n)/n`$. There is a set $`W`$ with $`|W|=(1+O(a))\sqrt{2m}`$ spanning at least $`(1-O(a))m`$ edges. At most $`O(am/n)`$ pairs in $`W`$ are missing, and each vertex has at most $`O(|W|/n)`$ missing neighbors there.

In particular, hosts with clique number $`o(n)`$ must have at least $`(2-o(1))M_n`$ edges. Hosts approaching $`M_n`$ would have clique number $`\Omega(n/a)`$. Apply the independent set bound $`|W|/(1+\bar d)`$ to the complement on $`W`$, where $`\bar d`$ is its average degree. For the last conclusion use $`\sqrt m\gg n/a`$.

The numerical comparison is with the $`1/60`$ bound stated by Erdős and Rousseau at https://doi.org/10.1016/0012-365X(93)90521-T and listed at https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyKnn.html. Counting via a spanning matching is classical. See also Alon's fixed-graph estimates at https://doi.org/10.1007/BF02761855. We give the count in full because the graph being counted grows with $`n`$. We make no priority claim. The structural conclusions do not show that hosts of this size exist. The conjecture discussed at https://www.erdosproblems.com/560 would exclude them entirely for large $`n`$.

## Count through a fixed edge

Color edges independently with fair bits. Each copy is monochromatic with probability $`2^{1-n^2}`$. Join two such events if the copies share an edge. This is a dependency graph. If $`L`$ is the maximum number of copies through an edge, each closed event neighborhood has size at most $`n^2 L`$. By the symmetric Lovász local lemma a Ramsey host must satisfy

```math
L>\frac{2^{n^2-1}}{e n^2}.
```

Fix an edge $`uv`$ attaining $`L`$. Put $`u`$ on the left and $`v`$ on the right. Order the $`k=n-1`$ remaining vertices on each side of a copy through $`uv`$ and match corresponding positions. This counts each copy exactly $`(k!)^2`$ times. Conversely, the ordered list of oriented edges and $`uv`$ determine the two sides.

Take $`k`$ independent uniform **unoriented** edges of $`G`$, with replacement. Let $`Z`$ count the choices of orientations that give such a copy with $`uv`$. It vanishes unless the edges form a matching disjoint from $`u,v`$. Consequently

```math
2^k\ge \mathbb E Z=\frac{L(k!)^2}{m^k},
\qquad
2^{-k}\mathbb E Z > \frac{(k!)^2}{e n^2}\left(\frac{2^n}{m}\right)^k
=\frac{2\pi/e^3+o(1)}{n}\left(\frac{M_n}{m}\right)^k .
```

The last equality uses Stirling's formula. This proves the first assertion.

## From orientations to a random process

Let $`F`$ be the graph on $`E(G)`$ joining distinct edges whose endpoints do not span a $`K_4`$, including edges that meet. Call these pairs incompatible. On the sampled positions join two indices if their edges are adjacent in $`F`$. Let $`c`$ be the number of connected components, including singletons. If $`Z>0`$, an incompatibility means some adjacency between the two matching edges is absent. Its endpoints must lie on the same side. Thus orienting either edge forces the other. Hence $`Z\le 2^c`$, also valid when $`Z=0`$.

Give each sampled position a fresh independent fair bit, red or blue. These auxiliary bits need not define a coloring of the host. Conditional on the sampled edges, the probability that no incompatible pair has different bits is $`2^{c-k}`$. Repeated draws of the same edge cause no conflict with each other. Write $`P`$ for the unconditional probability of success. Then

```math
P=\mathbb E 2^{c-k}\ge 2^{-k}\mathbb E Z.
```

Track the sets $`R,B\subseteq E(G)`$ of labels still allowed in red and blue after a successful prefix. Initially both sets contain all edges. A red draw $`x\in R`$ removes its $`F`$-neighbors from $`B`$ and a blue draw acts symmetrically. Write $`d_S(x)=|N_F(x)\cap S|`$. After $`h`$ steps the total number of deletions from both sets is $`D_h=2m-|R|-|B|`$. This number never decreases.

For an integer $`1\le h<k`$ put $`t=(k-h)/(2m)`$ and define

```math
f(R,B)=\frac{1}{2m}\left(
\sum_{x\in R}\exp(-t d_B(x))+
\sum_{x\in B}\exp(-t d_R(x))\right).
```

Some pair of sets satisfies $`f(R,B)\ge P^{1/h}`$. Indeed, after a successful prefix of length $`h`$ each subsequent draw has conditional success probability at most $`1-D_h/(2m)`$, so the probability of completing the sequence is at most $`\exp(-tD_h)`$. During the prefix, the conditional expectation of the indicator of a successful next step times $`\exp(-t(D_{i+1}-D_i))`$ is exactly $`f`$ at the current sets. Iterating gives

```math
P\le\mathbb E\left[\mathbf 1_{\text{first }h\text{ steps succeed}}\exp(-t D_h)\right]
\le \left(\max_{R,B}f(R,B)\right)^h .
```

Only histories surviving to step $`h`$ contribute to the expectation.

## Extracting many compatible edges

It suffices to consider $`0<\eta<1/2`$ since decreasing $`\eta`$ strengthens assertion 2. Put $`p=M_n/m`$. The first assertion implies $`p\le 1+o(1)`$. Choose $`h=\lfloor(1-\gamma)k\rfloor`$ for a sufficiently small fixed $`\gamma=\gamma(\eta)>0`$. The probability bound gives

```math
P^{1/h}\ge (1-o(1))p^{k/h}\ge p-\eta/32
```

for large $`n`$, uniformly for $`1/2\le p\le 1+o(1)`$. Take maximizing sets $`R,B`$. From each set discard labels whose degree into the opposite set exceeds $`t^{-1}\log(32/\eta)`$. Each discarded summand is at most $`\eta/32`$. Each remaining summand is at most one. The sum of the two remaining set sizes is thus at least $`2m(p-\eta/16)`$. Their intersection $`D`$ has

```math
|D|\ge 2M_n-m-\eta m/8,\qquad \Delta(F[D])=O_\eta(m/n).
```

At the endpoint in assertion 3 use $`h=\lfloor k/2\rfloor`$ instead. Now $`P^{1/h}\ge 1-O(a)`$, so the total deficit of the $`2m`$ summands from one, counting absent summands as zero, is $`O(am)`$. Discard from each set every term smaller than $`e^{-1}`$ and take the intersection $`D`$. Since $`1-e^{-z}\ge (1-e^{-1})z`$ on $`[0,1]`$, we obtain

```math
|D|\ge (1-O(a))m,\qquad
\Delta(F[D])\le 1/t=O(m/n),\qquad
\sum_{x\in D}d_D(x)=O(am^2/n).
```

Here $`d_D`$ still denotes degree in the incompatibility graph. For the last estimate sum the deficits of the red terms retained in the intersection, using $`d_D(x)\le d_B(x)`$.

## Return to vertices of the host

Let $`T`$ be the endpoints of $`D`$, and write $`q(v)`$ for the number of edges of $`D`$ incident to $`v`$ in the host. For each $`v\in T`$ fix such an incident edge $`x`$. All edges of $`D`$ except $`x`$ and its incompatible neighbors lie inside $`G[N_G(v)]`$. Thus

```math
\binom{\deg_G(v)}2\ge |D|-1-\Delta(F[D]).
```

For assertion 2, $`|D|\ge 3\eta M_n/4`$, so each $`v\in T`$ has host degree $`\Omega_\eta(\sqrt m)`$. Summing degrees gives $`|T|=O_\eta(\sqrt m)`$. Remove from $`T`$ the vertices with $`q(v)<b\sqrt m`$ for a sufficiently small constant $`b=b(\eta)>0`$. This costs at most $`b\sqrt m\,|T|\le \eta M_n/2`$ edges of $`D`$. The remaining set $`W`$ spans at least $`2M_n-m-\eta M_n`$ edges, so $`|W|=\Theta_\eta(\sqrt m)`$.

For assertion 3 put $`s=\sqrt{2m}`$. The same degree inequality gives $`\deg_G(v)\ge (1-O(a))s`$, hence $`|T|\le (1+O(a))s`$. Also $`|T|\ge\sqrt{2|D|}`$. Since $`|T|(|T|-1)-2|D|=O(am)`$, at most $`O(as)`$ vertices of $`T`$ have $`q(v)<s/2`$. Removing them gives a set $`W`$ of size $`(1+O(a))s`$ still spanning at least $`(1-O(a))m`$ edges.

In either case, for each $`v\in W`$ all $`D`$-edges incident to any other vertex of $`W`$ nonadjacent to $`v`$ are incompatible with the fixed edge $`x`$ at $`v`$. Each such edge is counted at most twice in the sum of the $`q`$ values over those nonneighbors. Dividing $`2\Delta(F[D])`$ by the lower cutoff on $`q`$ gives the maximum missing degree claimed in each assertion.

Finally, at the endpoint every ordered nonadjacent pair $`v,w`$ of distinct vertices of $`W`$ accounts for $`q(v)q(w)\ge m/2`$ ordered incompatible pairs of edges of $`D`$, one at each vertex. Each ordered pair of edges accounts for at most four ordered vertex pairs. Thus the number of missing pairs is $`O(am/n)`$ by the sum of incompatibility degrees above.
