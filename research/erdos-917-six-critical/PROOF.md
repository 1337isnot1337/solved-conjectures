# One dimension bound for all witness rectangles

## Counting lemma

Let $`F`$ be a bipartite graph on $`U,V`$ of sizes $`u,v`$. Take two families of sets $`\mathcal X\subseteq 2^U`$ and $`\mathcal Y\subseteq 2^V`$, whose indicator vectors have ranks $`r,s`$ over $`\mathbb F_2`$. Call an edge $`xy`$ certified if at least one of these conditions holds.

1. Some $`X\in\mathcal X`$ meets the neighborhood of $`y`$ in $`\{x\}`$, or some $`Y\in\mathcal Y`$ meets the neighborhood of $`x`$ in $`\{y\}`$.
2. The edge is a bridge in $`F[X,Y]`$ for some $`X\in\mathcal X`$ and $`Y\in\mathcal Y`$.

Then the number of certified edges, counting each edge just once, is at most

```math
rv+us-rs=uv-(u-r)(v-s).
```

Indeed, take the space of $`U`$ by $`V`$ matrices spanned by putting one indicator of $`\mathcal X`$ into any single column, or one indicator of $`\mathcal Y`$ into any single row. In bases starting with bases of the respective indicator spans, the allowed tensors have their first index in the first $`r`$ positions or their second index in the first $`s`$ positions. This gives the displayed dimension. Restricting the matrices to coordinates in $`E(F)`$ cannot increase dimension.

Each certified edge contributes its unit vector in this restriction. This is immediate for condition 1. For condition 2 take the component $`D`$ of $`x`$ in $`F[X,Y]-xy`$. The matrix

```math
{\bf 1}_{D\cap X}{\bf 1}_Y^{\mathsf T}
+{\bf 1}_X{\bf 1}_{D\cap Y}^{\mathsf T}
```

belongs to the space. Its restriction is the cut of $`D`$ within that rectangle, just $`xy`$. The field has characteristic two, so edges with both ends in $`D`$ cancel. Distinct unit vectors are independent. This proves the lemma.

## Application to critical graphs

The following formulation includes six colors. Let $`h\ge3`$ and let $`G`$ be $`(h+3)`$-chromatic with every edge deletion $`(h+2)`$-colorable. Partition its vertices into $`h`$ ordinary parts of size at least $`a`$ and an exceptional set $`S`$ of size $`s`$. Each ordinary vertex has at most $`d`$ nonneighbors in each other ordinary part. Write $`D=d+1`$. We claim

```math
a\lt \max\{h+2,6\}D+2s.
```

Suppose the opposite.

Fix a coloring with $`h+2`$ colors after deleting a cross edge. The endpoints have the same color. Call a color heavy if it occurs more than $`D`$ times in some part. It is absent from every other ordinary part since even after the deletion a vertex misses at most $`D`$ vertices of that part. Thus the common endpoint color is light.

Every part has a heavy color when $`a\gt (h+2)D`$. At equality, a part lacking a heavy color would have exactly $`D`$ vertices of every color. A vertex in another part other than the two endpoints would then miss at least $`D`$ vertices of its own color there already in $`G`$, which is impossible. Hence there are either $`h`$ or $`h+1`$ heavy colors. In a part with just one heavy color, at most $`2D`$ vertices lack it.

Use one such deletion coloring to fix two parts $`A,B`$ having just one heavy color each. They exist since $`h\ge3`$, and a cross edge exists because $`a\gt d`$. The vertices lacking the respective heavy colors cover the internal edges of these parts. Call the covers $`C_A,C_B`$. Take sets $`U\subseteq A\setminus C_A`$ and $`V\subseteq B\setminus C_B`$ both of size $`t=a-2D`$. With $`F=G[U,V]`$, use the fixed families

```math
\mathcal X=\{N_G(w)\cap U:w\in C_A\cup S\},
\qquad
\mathcal Y=\{N_G(z)\cap V:z\in C_B\cup S\}.
```

Each rank is at most $`p=2D+s`$.

For each edge $`xy`$ of $`F`$ take a new coloring of $`G-xy`$ with $`h+2`$ colors. If $`A`$ has just one heavy color, $`x`$ must have a neighbor $`w`$ of that color, since otherwise $`x`$ could be recolored and the edge restored. This neighbor is in $`A\cup S`$ by heaviness and in $`C_A\cup S`$ by the fixed cover. All of $`X=N_G(w)\cap U`$ have light colors, since $`w`$ is neither endpoint. The same reasoning supplies $`Y`$ containing $`y`$ if $`B`$ has just one heavy color.

- If there are $`h+1`$ heavy colors, at least one of $`A,B`$ has just one. Its witness neighborhood has the unique light color, the same as both endpoints. Thus the opposite endpoint is adjacent to exactly one vertex of that neighborhood, giving condition 1.
- If there are $`h`$ heavy colors, both witnesses exist. In $`F[X,Y]-xy`$ there is a proper coloring with at most two light colors, with $`x,y`$ sharing a color. Any path between them would have odd length and force opposite colors. This gives condition 2.

As $`t\ge2p`$, the rank bound is increasing in both ranks up to $`p`$. Therefore

```math
t(t-d)\le |E(F)|\le 2pt-p^2,
\qquad (t-p)^2\le dt.
```

But $`(t-p)^2\ge t^2/4\ge Dt\gt dt`$, a contradiction.

## Total cross defect

For three parts let $`M`$ count all missing cross edges. For any positive integer $`b`$ move to the exceptional set each ordinary vertex incident to at least $`b`$ missing cross edges. At most $`r\le 2M/b`$ vertices move. Remaining ordinary vertices have defect at most $`b-1`$. If a part empties, take its new minimum size to be zero. The bound just proved gives

```math
a\lt 6b+2s+3r\le 6b+2s+6M/b.
```

Taking $`b=\max\{1,\lceil\sqrt M\rceil\}`$ gives $`a\lt 12\sqrt M+2s+6`$. In particular $`a=\Omega(n)`$ and $`s=o(n)`$ force $`M=\Omega(n^2)`$. The same argument with a constant depending on $`h`$ applies to any fixed $`h\ge3`$.
