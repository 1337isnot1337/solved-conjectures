# Symmetry restrictions and the affine plane

Continue the [six-color problem](README.md) under [issue 1827](https://github.com/1337isnot1337/solved-conjectures/issues/1827). The host has $n=6d+1$ vertices and each color has degree $d>0$. A *split* $P$ is an unordered partition of the six colors into two triples. Merge each triple to obtain a binary coloring. A class for $P$ consists of vertices whose binary rows agree outside each compared pair, as in the [four-neighborhood argument](FOUR-TWINS.md#counting-all-splits).

**Theorem.** Suppose there is no rainbow $`K_{2,3}`$.

1. If each of the ten binary colorings is vertex-transitive, then $d=4$ and the original coloring is the direction coloring of an affine plane of order five. The ten groups may be different. In particular the conclusion holds for a transitive color-preserving group, including every balanced Cayley coloring.
2. Some split has a class of size strictly larger than $n/66$. For any group of color-preserving automorphisms, the greatest common divisor of its vertex orbit sizes is at most 65.
3. Even if the group acts transitively on vertices while permuting the six colors, we must have $n\le325$, equivalently $d\le54$.

Here the third assertion requires a single permutation of the colors for each automorphism, valid on all edges. The theorem leaves unrestricted, asymmetric hosts open. It addresses the [six-color bipartite case of Erdős 811](https://www.erdosproblems.com/811). The [prior direction construction](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/paper/erdos811.tex#L384-L391) shows the first conclusion is sharp. The [Cayley result on two disjoint triangles](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-tuza-rainbow-triangles/all-cayley.md) concerns a different graph.

## The case without a shared split

First suppose no distinct pair shares a class in any split. Retain the [matrix and color graph](FOUR-TWINS.md#the-matrix-of-a-pair), with normalized agreement $h$ and split count $k$. For each distinct pair $k=0$, so $h\ge a=1-1/d$. The off-diagonal mean of $h$ is exactly $a$, since the overall mean is $6d/n$ and every diagonal entry is 6. Thus every distinct pair attains equality.

For $x\ne y$, let $i$ be their edge color. We show $i$ is isolated in the color graph. An isolated color contributes its entire row sum to $h$, so only $i$ can be isolated. In the [Tutte argument](FOUR-TWINS.md#the-matrix-of-a-pair), deleting two colors gives $h\ge2-1/d$ and is impossible. If deleting one color $j$ leaves two isolated colors, choose two of them. Together their rows have mass at least $2-1/d$ and can send off-diagonal mass only to column $j$. Equality forces them to use that entire column, of mass 1. Their combined diagonal contribution is exactly $a$. Applying the same argument to the transpose shows row $j$ sends its entire mass to those two columns. Thus $j$ and the two chosen colors form one side of a split, contrary to $k=0$. The zero-deletion case therefore applies and has an isolated color, as required.

Consequently the endpoints of each edge of color $i$ have the same neighbors in that color apart from each other. Each color is a disjoint union of cliques of order $d+1$. Thus $d+1$ divides $6d+1$ and hence 5, giving $d=4$. The cliques are the lines of an affine plane. Every pair of points lies on a unique line, and each of the six parallel classes partitions the points into five lines of size five. Each line meets every line of another class exactly once, since it has five points and meets any such line at most once.

Conversely, for two proposed poles of a rainbow copy, their own edge color cannot appear on a two-edge path between them without appearing twice. Hence this coloring avoids a rainbow copy.

## Class sizes and orbits

Fix one split, take one side to define a graph of degree $3d$, and let a group preserving this binary graph have vertex orbits $V_i$ of sizes $m_i$. Set $g=\gcd_i m_i$. For a class $C$ meeting $V_i$, let $t_i=\lvert C\cap V_i\rvert$. The images of this intersection partition $V_i$ into equal sets, so $t_i$ divides $m_i$. In $V_i$, each vertex has the same number $b_{ij}$ of neighbors in $V_j$.

If $i\ne j$, every vertex of $V_j$ sees either all of $C\cap V_i$ or none. Thus $t_i$ divides $b_{ji}$, and double counting gives

```math
 \frac{m_i}{t_i} b_{ij}=m_j\frac{b_{ji}}{t_i}.
```

This is a multiple of $g$. Within $V_i$, the graph has complete or empty interfaces between the classes, and all classes have the same internal type by transitivity on $V_i$. Thus $t_i$ divides $b_{ii}+\epsilon$, with $\epsilon=1$ for a clique and 0 otherwise. Summing gives

```math
 g\mid \frac{m_i}{t_i}(3d+\epsilon).
```

Both $3d$ and $3d+1$ are coprime to $n=6d+1$, a multiple of $g$. Hence $g$ divides $m_i/t_i$, and summing $t_i\le m_i/g$ over the orbits met by $C$ gives $\lvert C\rvert\le n/g$.

For a transitive binary coloring, $g=n$, proving the first assertion by the case without a shared split. If a transitive group also allows swapping the two sides, its subgroup preserving both has index at most two and remains transitive since $n$ is odd.

## A large class in a single split

We sharpen the squared-entry bound from the [matrix argument](FOUR-TWINS.md#the-matrix-of-a-pair) to

```math
 E h^2=E\sum_{i,j} B_{ij}^2\ge\frac{23}{12}-\frac2d.
```

For a distinct pair add $1/d$ in the diagonal position of the edge color to obtain a doubly stochastic matrix. This increases the sum of squares by at most $2/d$ and leaves the color graph unchanged. The diagonal pair already gives the identity matrix.

* An isolated color gives a squared sum at least $1+5/5=2$ by row Cauchy–Schwarz, and a split gives at least $6/3=2$.
* If deleting one color leaves two isolated colors, those two rows have at most two positions each. The three rows other than these and the deleted one have at most four each. The lower bound is $2/2+3/4+1/6=23/12$.
* If deleting two colors leaves four isolated colors, let $u$ be the sum of their four diagonal entries. The two rectangular blocks between the four and the two each have mass $4-u$. Their sixteen entries and the four diagonal entries contribute at least $`u^2/4+(4-u)^2/4\ge2`$.

Let $m$ be the maximum size of a class in any of the ten splits. For a fixed vertex at most $10(m-1)$ other vertices share any split with it. The off-diagonal mean of $h$ is $a$ as above. Over distinct pairs the means of $`(h-a)_+`$ and $`(a-h)_+`$ therefore coincide, and the latter is at most $10a(m-1)/(n-1)$ since $k=0$ implies $h\ge a$. Using $0\le h\le6$,

```math
 (h-a)^2\le (6-a)(h-a)_+ + a(a-h)_+.
```

Adding the diagonal back to the second moment yields

```math
 n\left(\frac{23}{12}-\frac2d\right)
 \le 36+(n-1)a^2+60a(m-1).
```

It follows that $`60a(m-1)\ge 11d/2-409/12-8/d`$. For $d\ge4$ this right side is greater than $11d/2-37$. If $m\le n/66$, the left side is at most $60(n/66-1)=(60d-650)/11$, a contradiction. For $d\lt4$ the class size bound is automatic. Combining $m>n/66$ with the orbit bound proves the second assertion.

Finally let a vertex-transitive group act on the colors. The kernel of the action on the six colors is normal, so its vertex orbits have equal size $g$. Their number divides both $n$ and the order of the image on colors, which divides $6!=720$. Since $n$ is coprime to six, the number is at most five. Hence $n\le5g\le325$, as claimed.

Written proof by Cinna Davis and OpenAI Codex, 14 December 2026. No independent review or Lean verification.
