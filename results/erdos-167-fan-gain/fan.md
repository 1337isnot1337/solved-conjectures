# No maximum packing need achieve the proposed fan gain

OpenAI Codex and Cinna Davis

**Question.** Section 7, “Five colours,” of Vamshi Jandhyala's *Tuza's conjecture for graphs with an independent set meeting every triangle* (https://hexagonmath.org/pdf/2612.03499v1#page=16) asks whether a suitable choice among maximum packings always yields a set of gain $|D|$ in (2). The question is posed there for the unrestricted class of graphs with an independent set meeting every triangle.

**Answer.** No. There is a finite simple graph in this class such that, for every maximum packing and every $T$ in (2),

```math
 \sum_{x\in T}d_x-|E(B[T])|<|D|.
```

In fact the deficit can be made arbitrarily large. The examples use unbounded lists. They do not settle the case of lists of size five. Every example below has a triangle cover of size equal to the packing number, so this is an obstruction to the gain criterion only.

## Definitions from the question

Start with a triangle-free base graph $H$. For every vertex $x$ specify a set $L_x$ of colors. Add one vertex for each color, joining it to precisely those base vertices whose lists contain it. All the added vertices form an independent set meeting every triangle. Each triangle consists of a base edge $xy$ and a color in $L_x\cap L_y$. A packing of edge-disjoint triangles is exactly a partial proper edge coloring of $H$ with each colored edge assigned a common color of its endpoints. Write $j(xy)$ for the assigned color.

The following definitions are from Section 3 of the cited paper (https://hexagonmath.org/pdf/2612.03499v1#page=5). Write $U_x$ for the colors in $L_x$ missing at $x$. Let $D$ consist of the base edges $xy$ for which $U_x\cap U_y\ne\varnothing$, and $d_x$ be the degree of $x$ in $D$. Starting from $R_x=U_x$, add $j(xy)$ whenever $R_x\cap U_y\ne\varnothing$ and $xy$ is colored. Iterate to closure, keeping all sets $U_y$ fixed. The graph $B$ has vertex set $`\{x:d_x>0\}`$. Its edges are those base edges $xy$ within this set for which

```math
 R_x\cap R_y\ne\varnothing,\qquad j(xy)\notin R_x\cup R_y.
```

In our graphs every maximum packing colors every base edge. We will bound the gain for all such colorings, without any tie-break.

## Construction

Choose a finite triangle-free graph $F$ with no isolated vertices and $\alpha(F)<|V(F)|/50$. Existence is shown below. Take two disjoint copies of $F$, whose union we call $Q$, and call their $N=2|V(F)|$ vertices centers. Add the matching of corresponding vertices between the copies. Call its members twin edges. For each center $x$ with $r=\deg_Q(x)$, order its incident edges of $Q$ as $e_1,\dots,e_r$ and attach $r-1$ new leaves $z_{x,1},\dots,z_{x,r-1}$. This completes $H$. It is triangle-free, since a triangle crossing between the copies would need two incident twin edges.

For every edge $e$ of $Q$ take distinct colors $p_e,c_e$. For every twin edge $f$ take two more colors $a_f,b_f$. All symbols for different edges and different roles are distinct. The lists are as follows.

* At center $x$ take $a_f,b_f$ for its twin edge and every $p_e,c_e$ for edges $e$ of $Q$ incident with $x$.
* At leaf $z_{x,i}$ take just $p_{e_i},p_{e_{i+1}}$.

Thus a twin edge has precisely the two choices $a_f,b_f$ and an edge $e$ of $Q$ has precisely the choices $p_e,c_e$. This follows from simplicity of $Q$ and the distinct names in its two copies. A leaf edge has the two choices in its leaf list.

All base edges can be colored together. Use $a_f$ on twin edges, $c_e$ on $Q$, and $p_{e_i}$ on $xz_{x,i}$. This gives a packing of size $|E(H)|$. The set of all base edges covers all triangles, so $\nu=\tau=|E(H)|$. In particular every maximum packing is a full coloring.

## What every full coloring forces

Fix any full coloring.

1. Every twin edge lies in $D$ since its unused color is missing at both ends. Thus every center is a vertex of $B$.
2. At a center $x$, the $r-1$ leaf edges use distinct colors among its $r$ colors $p_{e_i}$. Write $s(x)$ for the unique incident edge of $Q$ whose $p$ color they do not use. Any edge $e=xy$ of $Q$ colored $p_e$ must satisfy $s(x)=s(y)=e$. An edge of $Q$ in $D$ must also satisfy this equality. Indeed, if it has color $c_e$ then both ends must miss $p_e$. Thus at most one edge of $Q$ at $x$ is in $D$. At most two of the leaf edges at $x$ lie in $D$, since the only possible common missing color at such a leaf is $p_{s(x)}$ and this is listed at at most two of those leaves. Consequently $d_x\le4$.
3. Every $p_e$ for $e$ incident with $x$ lies in $R_x$. First consider $e=s(x)$. Its color $p_e$ is either missing at $x$ or used on $e=xy$ itself. In the latter case $c_e$ is missing at both ends, so the closure adds $p_e$. Now consider any consecutive pair $p_{e_i},p_{e_{i+1}}$. The leaf edge uses one of these colors, and its leaf misses the other. If the latter is in $R_x$, closure therefore adds the former. If the former is already in $R_x$, this alone does not give the reverse implication. To see the needed direction, write $s(x)=e_j$. The leaf $z_{x,j-1}$, when present, must use $p_{e_{j-1}}$ since the leaf edges avoid $p_{e_j}$. By distinctness each preceding leaf in turn must use $p_{e_i}$ at its own index $i<j$. Similarly every leaf at index $i\ge j$ must use $p_{e_{i+1}}$. Starting at $p_{e_j}$ the closure therefore reaches all the colors to the left and to the right.
4. If $e=xy$ in $Q$ satisfies $e\ne s(x)$ and $e\ne s(y)$, it lies in $B$. It has color $c_e$, and $p_e$ is in both closures by step 3. At $y$, both $c_e$ and $p_e$ are used, so $L_x\cap U_y=\varnothing$. The only edge at $x$ colored $c_e$ is $e$ itself, so the closure cannot add $c_e$ at $x$. The same holds at $y$. This verifies both requirements for $B$.

## The gain bound

Let $D_{\rm leaf}$ be the set of leaf edges in $D$. For any $T\subseteq V(B)$ let $W$ be its set of centers. The total contribution of leaves to the degree sum is at most $|D_{\rm leaf}|$. By step 4, every edge of $Q[W]$ missing from $B[T]$ is among the at most $|W|$ edges $s(x)$ with $x\in W$. Hence

```math
 \sum_{x\in T}d_x-|E(B[T])|
 \le |D_{\rm leaf}|+5|W|-|E(Q[W])|
 \le |D_{\rm leaf}|+25\alpha(Q).
```

For the second inequality sample each vertex of $W$ independently with probability $1/5$. Deleting one endpoint per surviving edge leaves an independent set of expected size at least $|W|/5-|E(Q[W])|/25$.

Now $\alpha(Q)=2\alpha(F)<N/50$. The $N/2$ twin edges all lie in $D$ and are disjoint from the leaf edges. Thus the displayed gain is strictly below $|D_{\rm leaf}|+N/2\le |D|$. This holds for every maximum packing and all $T$, including when the packing is chosen to maximize $|D|$. Taking disjoint copies increases the guaranteed deficit linearly.

For completeness, on $n$ vertices take independent edges with probability $n^{-3/4}$. The expected number of triangles is at most $n^{3/4}/6$. With $u=\lceil n^{7/8}\rceil$, the expected number of independent sets of size $u$ is at most $n^u\exp(-n^{-3/4}u(u-1)/2)=o(1)$. For large $n$ some graph therefore has fewer than $u$ triangles and no independent $u$-set. Delete one vertex per remaining triangle and then the isolated vertices. The latter are an independent set of size less than $u$, so the result has at least $n-2u$ vertices and independence number less than $u$. This gives the required $F$.
