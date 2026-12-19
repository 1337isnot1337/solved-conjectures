# Twin-free examples at every sufficiently large order

We prove the construction bound in the [threshold theorem](PROOF.md).
Throughout $`r`$ is fixed and $`n`$ is sufficiently large. The cases
$`r=2,3`$ use the gadgets in the [earlier research handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1514#issuecomment-7635825934).
For $`r\ge4`$ a single vertex used across many cliques gives a smaller
deficit than extending the nested choices of the three-part example.

## 1. Common setup

Reserve $`h=O_r(\log n)`$ outside vertices as specified below.
The remaining $`n-h`$ vertices form a balanced complete
$`r`$-partite core. In each part choose distinct words for its vertices,
with one coordinate for each independently variable choice in the
instructions. Include a base word and every change to a single
coordinate of it, with all alternative symbols. There are only
$`O_r(\log n)`$ required words, and in each case we give at least
$`n`$ possible words per part. In particular every symbol occurs at
every coordinate. No uniformity of symbol frequencies is needed.

We first put no edges between the separate outside groups described
in the construction. We will check that there is no $`K_{r+1}`$ and
every missing edge incident to the core is already blocked. Here a
blocked pair has a common clique of size $`r-1`$ in its neighborhood.
For two vertices of the same core part take one core vertex of
each other part. Once the other checks are made, add edges on the
outside as long as doing so creates no $`K_{r+1}`$. The resulting
graph is saturated. It retains the same core neighborhoods, and the
neighborhood distinctions verified below all persist.

The deficit can be bounded by subtracting the edges from the core
to the outside from

```math
 t_r(n)-t_r(n-h)=(r-1)hn/r+O_r(h^2+1).
```

Any outside edges can only reduce it.

## 2. Two parts

Let $`m=\lceil\log_2 n\rceil`$. For each core part put $`m`$
separate edges outside, giving $`h=4m`$. Each vertex of that part
chooses one endpoint of each of its assigned edges and no vertex
from any other edge. This gives $`2^m`$ words per part.

The two ends of an outside edge have no common core neighbor, and
an outside vertex meets just one core part. Thus there is no
triangle. A missing adjacency to the unchosen endpoint is blocked
by the chosen endpoint. A missing adjacency to a vertex assigned to
the other part is blocked by any one of its core neighbors.

Each outside vertex has nonempty proper adjacency in its assigned
part. The two ends have complementary neighborhoods there, and
distinct coordinates are distinguished by changing just one of them.
The core vertices are distinguished by their words and parts.
Each vertex of the core sees exactly $`m`$ outside vertices.
The deficit is at most

```math
                   2mn-m(n-4m)+O(m^2)=n\log_2 n+O(n).
```

## 3. Three parts

Let $`m=\lceil\log_6 n\rceil`$ and take $`m`$ groups of three
triangles, each triangle separate, so $`h=9m`$. In each triangle
label the vertices $`a,b,c`$. Give the three core parts the following
roles, rotating roles cyclically within each group.

| Role | Possible neighborhoods in this triangle |
| --- | --- |
| First | any two of $`a,b,c`$ |
| Second | just $`a`$ or just $`b`$ |
| Third | just $`c`$ |

Each part has $`6^m`$ words. A label occurs in exactly two parts,
a pair is seen together only in the first part, and no core vertex
sees a whole triangle. Thus the graph has no $`K_4`$.

In the first role the other two labels block the missing choice.
In the second role the alternative between $`a,b`$ is blocked by the
current choice and a first-role vertex seeing both. For any label
wholly absent from a part, the two other parts supply adjacent
witnesses seeing that label. This covers every missing core adjacency.

Every outside label varies in the first role. Within the same
triangle this distinguishes all three. For different triangles
change the first label's membership by changing its first-role
coordinate while keeping the second label's membership fixed.
Every outside vertex thus has a different neighborhood on the core
and has partial adjacency in some core part. Every core vertex has
full or empty adjacency to each core part. Distinct core vertices
are distinguished by their parts or by their words on the outside.

In each group every core vertex has four outside neighbors.
The deficit is at most

```math
            6mn-4m(n-9m)+O(m^2)=2n\log_6 n+O(n).
```

## 4. A shared vertex for each part

Take $`r\ge4`$ and $`m=\lceil\log_{r-1}n\rceil`$. For every core
part $`A`$, make a separate outside group containing a vertex $`z_A`$
and $`m`$ disjoint cliques of order $`r-1`$. Join $`z_A`$ to every
vertex of these cliques. There are no other edges on the outside
initially. Thus $`h=r(1+(r-1)m)`$.

In each clique of the group of $`A`$ use the names of the other
core parts as its labels.

* Every vertex of $`A`$ sees $`z_A`$ and all but one label in each
  clique of its group, with the omissions specified by its word.
  This gives $`(r-1)^m`$ words.
* Every vertex of a part $`B\ne A`$ misses $`z_A`$ and sees all
  labels except $`B`$ in every clique of this group.

**Clique avoidance.** A clique of $`j`$ labels rules out their
$`j`$ namesake parts, so meets at most $`r-j`$ parts in common.
If the clique also uses $`z_A`$, the only possible core part is $`A`$,
and no vertex of $`A`$ sees all $`r-1`$ labels of a single clique.
The vertex $`z_A`$ alone can meet only $`A`$. These observations
exclude all $`K_{r+1}`$.

**Blocking.** For a choice omitted in $`A`$, use $`z_A`$ and the
other $`r-2`$ labels. For a label absent from its namesake part
use one vertex of each of the other $`r-1`$ core parts seeing that
label. For $`z_A`$ and a vertex of $`B\ne A`$, take all labels but
$`B`$ in any one clique of this group and a vertex of $`A`$ omitting
$`B`$ there. Each is a common $`(r-1)`$-clique.

**Distinct neighborhoods.** A label has partial adjacency in
exactly one core part. Within that part's group, the choices at one
coordinate distinguish the labels of that clique and separate them
from labels of every other clique. The vertices $`z_A`$ have full
adjacency to just one core part each. Core vertices have full
adjacency to $`r-1`$ core parts, and their words distinguish them
within a part. These distinctions survive saturation on the outside.

Each core vertex sees exactly $`r-2`$ labels of each outside clique
and exactly one shared vertex. The resulting deficit is at most

```math
 (r-1)(1+(r-1)m)n-(1+r(r-2)m)(n-h)+O_r(h^2)
      = n\log_{r-1}n+O_r(n).
```

The shared vertices contribute only $`O_r(n)`$ to the deficit.
Sharing one vertex across all coordinates of a part is what allows
each further omission to encode a choice from $`r-1`$ labels.
