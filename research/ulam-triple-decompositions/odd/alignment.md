# Aligning two systems of different densities

This is the probabilistic step in the [odd-uniformity proof](README.md). One input has many edges on a small set, or has similar bounds on its projections. The other can use all n vertices per part. We first deal with concentrated projections of the larger input. In the remaining case we choose the images of all but one part independently, allowing repetitions. A counting argument gives many choices in the last part. A variance bound lets us retain this gain after discarding repeated images and conflicting labels.

## Parameters and statement

Fix integers $`d\ge2`$, $`q=d+1`$, $`r=2d+1`$. Write
```math
 L=\log n,\qquad a=1/(20r),\qquad \epsilon=a/(1000r),\qquad
 n^{1/r-\epsilon}\le t\le (nL)^{1/r},\qquad h=\lceil tL\rceil.
```
Let $`K\ge1`$ and $`C\ge1`$ be fixed, and put
```math
 1\le z\le L^K,\qquad D=1+\log(nL/t^r),\qquad W=D+2\log z.
```
Constants below may depend on d, K and C. For a hypergraph F write $`\Delta_j(F)`$ for the largest number of edges containing a given j-set. All hypergraphs are simple.

Let Q be a q-uniform hypergraph with the following properties.

1. It has at least $`t^q/C`$ edges, and $`\Delta_j(Q)\le C h^{q-j}`$ for $`1\le j\le q`$.
2. For every $`1\le j\le d`$ there is a collection of at most $`C h^j`$ j-sets such that at least $`t^q/C`$ edges of Q contain a member. Different j can use different edges.
3. Q has a q-partite subgraph with at least $`t^q/C`$ edges and one distinguished part of rows. Each nonisolated row y has degree $`u_y`$ in this subgraph satisfying $`t^d/(CL)\le u_y\le Ct^d`$.

Let R be a q-partite q-graph, on at most n points per part, with
```math
 E=|R|\ge n^d t^q/(Cz^2)
```
edges. Each edge carries a set of at most $`L^K`$ labels, possibly empty. For any fixed $`q-1`$ vertices and any one label there are at most $`L^K`$ edges containing those vertices and carrying that label.

**Alignment lemma.** For sufficiently large n there is an isomorphism of subhypergraphs of Q and R having at least $`c tL/W`$ edges, for a constant $`c>0`$, such that the selected R edges have pairwise disjoint label sets. The isomorphism need only act on the selected vertices. We do not prescribe a correspondence of parts in advance.

## Concentrated projections

Pad the parts of R to size n. We may trim Q to $`O(t^q)`$ edges by keeping the union of suitably sized witness families for the three conditions. For the third condition its row degrees allow us to retain whole rows until we first reach the required edge count. This costs at most an extra $`Ct^d`$ edges.

First suppose a set of at most $`\lceil n^{1-a}\rceil`$ vertices in some part of R carries at least $`E/(4q)`$ edges. Enlarge the set to that size. Map the parts of the subgraph in condition 3 by independent uniform injections into this set and the other whole parts, in any fixed order. Its support has size $`O(t^q)=o(n^{1-a})`$. The expected overlap is
```math
 \gg t^q E/n^{q-a}\gg n^a t^{2q}/(nz^2)\gg h .
```
Here and below $`t^r/n\ge n^{-a/1000}`$, and $`2q=r+1`$. Given a hit, fix its images. For each other edge expose the images except for one fresh vertex. At most $`L^{2K}`$ of the at least $`\lceil n^{1-a}\rceil-1`$ possible choices conflict with the hit's labels. The union bound over $`O(t^q)`$ edges is $`o(1)`$. Counting only hits without conflicts still suffices.

Otherwise delete the vertices of degree greater than $`E/n^{1-a}`$. In each part there are at most $`n^{1-a}`$ such vertices, so we retain at least $`3E/4`$ edges. Keep the deleted vertices as isolates. We next seek a remainder $`R'`$ with at least $`E/2`$ edges satisfying
```math
 \Delta_j(R')\le E(t/n)^j n^{-a}\qquad(1\le j\le d).
 \tag{1}
```
For the vertices this follows already from $`t\ge n^{2a}`$. For each choice of j parts, $`2\le j\le d`$, mark the j-tuples of degree above the right side in the system after vertex deletion. If their incident edges number less than $`E/2^{q+2}`$ for each choice of parts, removing all such edges suffices.

Suppose some choice instead gives a family F of at least $`E/2^{q+2}`$ edges on marked tuples. By condition 2, at least a constant times $`t^q`$ edges of Q contain one of the specified j-sets having degree at least $`c_0 t^{q-j}/L^j`$, for small fixed $`c_0>0`$. Indeed all lower degrees together cost at most $`C h^j c_0 t^{q-j}/L^j`$. Greedily take
```math
 b=\lfloor t/L^{3q}\rfloor
```
disjoint such j-sets. This is possible since the vertices used meet only $`O(b h^{q-1})=o(t^q)`$ edges. For each chosen set discard extensions touching the others, losing at most $`O(b h^{q-j-1})=o(t^{q-j}/L^j)`$ edges. Randomly color the remaining vertices with the other $`q-j`$ part names, retaining extensions that use each name once. Fix a coloring retaining a constant fraction of the total by expectation.

Assign the b sets, each in a fixed order, to independent marked tuples obtained by sampling uniform edges of F and taking the j specified positions. Use independent random injections on the remaining classes. The expected number of hits before imposing disjointness satisfies
```math
 \mathbb E[\text{hits}]\gg b\,\frac{t^{q-j}}{L^j}\frac{E(t/n)^j n^{-a}}{n^{q-j}}
 \gg \frac{b t^{2q} n^{-a}}{n z^2 L^j}\gg h .
```
Condition on the images of any one hit. The marked tuples fail to be vertex-disjoint with probability $`O(b^2/n^{1-a})=o(1)`$ by the vertex bound and the size of F. For conflicts with another hit that has a fresh vertex outside its marked tuple, the earlier union bound applies. Otherwise the two hits have identical images on the other $`q-j`$ parts and use different marked tuples. For any one other tuple there are at most $`n^{j-1}L^{2K}`$ choices that can conflict, by fixing all but one position. Each has probability at most $`n^{q-j}/|F|`$. Thus even over b tuples the probability is
```math
 O(b n^{q-1} L^{2K}/E)=o(1).
```
Count a hit only if the entire tuple assignment is injective and no other hit conflicts with it. This preserves a $`1-o(1)`$ fraction of the expectation and proves the lemma in this case.

## Counting switches of a random map

We can now use (1). Take the subgraph in condition 3 and match the part names to those of $`R'`$ arbitrarily. In $`R'`$ keep just the rows of degree at least $`E/(4n)`$ and their incident edges, giving a system P with at least $`E/4`$ edges.

For every nonrow vertex of the chosen subgraph of Q, choose an independent uniform image in the corresponding part of P. Fix a row y of Q, put $`u=u_y`$, and let
```math
 k=\left\lceil\eta\frac{uL}{t^d W}\right\rceil
```
for a small constant $`0\lt\eta\le1`$ to be specified. For a retained row w of P of degree v, let H count the edges through y that land on edges through w if we send y to w. For now we permit repeated images. Its expectation is
```math
 \mu=uv/n^d\gg u t^q/(nz^2)\gg t^r/(nLz^2).
```

Put $`M_i=\mathbb E[H\,\mathbf1_{H\ge i}]`$. If a map has exactly i hits, $`1\le i\lt k`$, we can choose at least $`u/2`$ edges through y avoiding all nonrow vertices of the hits. Indeed the excluded edges number at most $`di C h^{d-1}=o(u)`$ by condition 1 at pairs and $`k=O(L)`$. Choose any of the v edges through w and reset the images of the d nonrow vertices of the chosen source edge to its corresponding points. The i hits are unchanged and a new hit appears. A resulting map has at most $`H n^d`$ preimages with choices, since we can specify the new hit and the old values at its d points. Every map in the sample space has the same probability. Consequently
```math
 \Pr(H=i)\le 2 M_{i+1}/\mu,\qquad
 M_i\le(1+2i/\mu) M_{i+1}.
```
This argument permits arbitrarily many additional hits in a switch. Starting at $`M_1=\mu`$ gives
```math
 \mathbb E(H-k+1)_+\ge M_k/k\ge
 \frac{\mu}{k}(1+2k/\mu)^{-(k-1)} .
```
Here $`x_+=\max(x,0)`$. When $`k\ge2`$ we have $`k\le2\eta uL/(t^d W)`$, so
```math
 2k/\mu\ll n L z^2/t^r=e^{W-1},\qquad
 (k-1)\log(1+2k/\mu)\ll \eta L.
```
The constants are independent of η. For both $`k=1`$ and $`k\ge2`$ we may thus ensure, by first taking η small enough, that
```math
 \mathbb E(H-k+1)_+\ge \mu n^{-a/20}.
 \tag{2}
```

## Concentration across target rows

Keep y fixed and denote these counts by $`H_w`$. Define
```math
 Z=\sum_w(H_w-k+1)_+,\qquad
 M=\mathbb E\sum_w H_w=u|P|/n^d.
```
By (2),
```math
 \\mathbb E Z\\ge M n^{-a/20},\\qquad M\\gg t^r/(Lz^2)\\ge n^{1-a/500}
```
for sufficiently large n, absorbing constant factors.

For a nonrow vertex x let $`N_x`$ count all hits, with their target rows, that involve x. Resampling the image of x changes Z by at most the sum of the old and new $`N_x`$, since the positive part is 1-Lipschitz. The independent-variable variance inequality gives
```math
 \mathop{\mathrm{Var}} Z\le 2\sum_x\mathbb E N_x^2 .
```
For example, reveal the independent images one at a time and sum the variances of the martingale differences. Each is bounded by half the expected squared change under replacement, by conditioning on the past and applying Jensen to the common future.

To count ordered pairs of hits sharing j nonrow positions, first expose a hit and its images. For a specified set of $`1\le j\le d`$ positions, at most $`C h^{d-j}`$ second source edges share those vertices by condition 1. If these are exactly the shared positions, the remaining images are independent. At most $`\Delta_j(P)`$ target edges, over all rows, contain the prescribed j images. This includes the case $`j=d`$, where two hits can use the same source edge. Thus (1) gives
```math
 \begin{aligned}
 \mathop{\mathrm{Var}} Z
 &\ll M\sum_{j=1}^d h^{d-j}\frac{\Delta_j(P)}{n^{d-j}}
 \\ &\ll M^2 n^{-a} L^{d+1}.
 \end{aligned}
```
In particular, with probability tending to one, $`Z\ge M n^{-a/20}/2`$.

## Keeping injective maps and separate labels

Remove any hit using a vertex whose image is shared by some other nonrow vertex of the source subgraph. Conditional on the hit and its images the chance of this is $`O(t^q/n)`$. Also remove any hit sharing a label with a different hit for this same y and w. Conditional on the hit and its images, each of at most u other source edges leaves a fresh position. After revealing all its other positions, at most $`L^{2K}`$ choices there can cause a conflict. The expected total number of removals for y is therefore
```math
 O\left(M(t^q+u L^{2K})/n\right)=o(M n^{-a/20}).
```
Each removal decreases Z by at most one. By Markov's inequality, after the removals the sum of positive parts is at least $`n^{1-a/4}`$ with probability tending to one. Call such a y good. All estimates are uniform in y. By averaging, fix a map for which the sum of $`u_y`$ over good y is at least $`t^q/(2C)`$.

If any one pair of rows gives h surviving hits, we are done. Otherwise each good y has at least $`n^{1-a/4}/h`$ target rows with at least k surviving hits, using its own value of k. Process good rows in any order until h hits have been chosen or the rows run out. Take k surviving hits per row, trimming the last step if needed. Use new target rows and avoid previously used labels. A previous label excludes at most $`u L^K`$ rows, by fixing the d nonrow images in turn for each source edge. The total excluded is at most
```math
 h+h L^{2K} Ct^d=o(n^{1-a/4}/h),
```
since $`(d+2)/r\lt1-a/4`$ for $`d\ge2`$. Thus there is always a suitable row. All selected nonrow vertices have unique images, and the selected labels are disjoint within and across rows. Unless we have h hits already, the total is at least
```math
 \sum_{y\ \mathrm{good}}\frac{\eta u_y L}{t^d W}\ge
 \frac{\eta t L}{2C W}.
```
This proves the alignment lemma.
