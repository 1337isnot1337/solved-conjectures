# Two ways of joining triangles improve the linear coefficient

**Theorem.** Every word-representable graph of order $`n\ge3`$ satisfies

```math
 R(G)\le\left\lfloor\frac{41n+29}{74}\right\rfloor .
```

This improves the coefficient $`5/9`$ by $`1/666`$. The [two-mark estimate](pairs.md) has the better constant term, so one should use the minimum where both apply. Neither proves the [half-order conjecture](README.md).

We combine two arguments. A large number of disjoint paths through triangles allows cheaper tours. When these paths are scarce there are many triangles on which to use the [matching construction](triangles.md).

## Reduction and notation

Reduce to connected graphs as in [the cycle argument](blocks.md#reduction-to-connected-graphs). Use a semi-transitive orientation with the maximum number of sources. Write $`A`$ for its sources and $`B`$ for the remaining vertices. By [the orientation argument](pairs.md#choosing-an-orientation) the minimum assignment cost is $`q=|A|`$. Choose a minimum assignment with as few cycles as possible. For any two of its cycles the sum of their densities (cost divided by length) is at most one by [the swap inequality](blocks.md#costs-per-vertex).

Put $`v=2R(G)-n-2`$. If $`v\lt0`$ then $`R(G)\le\lceil n/2\rceil`$, which suffices for $`n\ge3`$. We therefore assume $`v\ge0`$. As in [the earlier reduction](pairs.md#arithmetic-for-the-general-bound) there must be a high cycle $`H`$ of density greater than half. Among assignments with the two optimality properties above choose one minimizing the excess of sources over other vertices on this cycle. All the other cycles are called light. Write $`M,r`$ for the length and cost of $`H`$, and $`L,T,p`$ for the number, total length and total cost of the light cycles. Put

```math
 d=2r-M,\qquad b=T-2p,\qquad s=b-L.
```

Each light cycle has length at least twice its cost plus one, so $`s\ge0`$. The [two-mark calculation](pairs.md#arithmetic-for-the-general-bound) gives

```math
 v\le L-1+d-b,\qquad L\ge2v+3.
```

In particular $`d\ge v+1+s`$ and $`L\ge3`$. The earlier proof also gives the following alternatives. If $`v\ge1`$ or $`b\le L+1`$ then $`L\ge2v+5`$. In the remaining case $`v=0`$ and $`n\ge20`$. The desired estimate is equivalent, up to integer rounding, to

```math
 8n\ge74v+89 .
 \tag{1}
```

Indeed (1) yields $`148R(G)\le82n+59`$ and the left side is even. Thus we may take $`L\ge2v+5`$.

There cannot be three consecutive sources on $`H`$. Removing the middle one saves exactly one. We could insert it into a light cycle for an increase of at most one by the [averaging argument](assignment.md#joining-the-cycles) applied to the singleton loop of cost one and that cycle. More explicitly, replacing one arc of a cycle of length $`m`$ and cost $`c`$ by the route through the removed source has mean cost increase at most $`2-c/m\lt2`$ by the opposite-cost sums. Integrality gives the claim. This preserves the minimum cost and cycle count but reduces the high excess by one, with the receiving cycle still at or below half. This contradicts the choice, or the necessity of a high cycle if none remains.

## Measuring deviations from triangles

Let $`\ell`$ of the light cycles be triangles, i.e. of length three. Put $`J=L-\ell`$ and $`e=p-L`$. The other $`J`$ light cycles have total cost $`p'=J+e`$. We have $`T=3L+2e+s`$. If every light cycle has density less than a third then $`s\ge L`$, $`T\ge4L`$ and $`n\ge d+T\ge11v+26`$, giving (1). If $`J\gt s`$, at least one nontriangle light cycle has length twice its cost plus one and cost at least two. Its density is at least $`2/5`$. Consequently $`M\ge5d`$ by the swap inequality, and $`n\ge5d+3L\ge11v+20`$, again enough.

We can now use $`J\le s`$ and $`M\ge3d`$, the latter by the presence of a light cycle of density at least a third. Define nonnegative integers $`k,f,\delta`$ by

```math
 M=3d+2k,\qquad L=2v+5+f,\qquad d=v+1+s+\delta .
```

Parity of $`M,d`$ justifies the first definition. Then

```math
 n=9v+18+2k+3f+4s+3\delta+2e .
 \tag{2}
```

We will prove

```math
 2v\le 5f+13J+12e+16k+55 .
 \tag{3}
```

The variable terms on the right are bounded by eight times $`n-9v-18`$ by (2) and $`J\le s`$. This gives (1).

## Joining directed paths

Write the triangle cycles as $`p_i,y_i,v_i`$ in assignment order, with $`p_i`$ a source, as in [the matching lemma](triangles.md#setup). On distinct indices draw

- a red arrow $`i\to j`$ when $`c(y_i,v_j)=0`$,
- a blue arrow $`i\to j`$ when $`c(v_i,p_j)=1`$.

In either color the arrows are acyclic. A directed cycle would allow us to reassign successors around the participating triangles using the indicated arrows, preserving cost and joining those triangles. Remove vertex-disjoint directed paths of three vertices in either single color until none remains. Write $`m`$ for the number of remaining indices. Each remaining vertex in each color has no outgoing or no incoming arrow on the remainder. Classifying by these two choices per color gives at most four classes, each containing no arrow in either color. Choose a largest class $`W`$ (empty if necessary), of size $`w\ge m/4`$. This satisfies [condition (1) of the matching lemma](triangles.md#matching-lemma) since $`v_j\not\prec y_i`$ across triangles.

Here is a cost bound for the removed paths. In each red path cut every triangle at $`y_i\to v_i`$ and concatenate the resulting lists $`v_i,p_i,y_i`$ in path order. The two joins cost zero. In each blue path instead cut at $`v_i\to p_i`$, saving three, and use $`p_i,y_i,v_i`$ in path order. The two joins cost one each. Thus the paths together cost their original triangle costs minus one per blue path.

Cut an arc between two sources on $`H`$, saving one. Put this list first, then the blue paths, then the red paths, closing back to $`H`$. Each join out of a blue path costs at most two. Between red paths a join costs at most one since a triangle terminal cannot precede the start of another triangle. The join out of the list on $`H`$ costs at most one since it ends at a source. The final join from a red path, if present, costs at most two. Thus the total exceeds the original costs by at most the number of paths plus one. If there are no paths just use $`H`$.

For the remaining $`m+J`$ cycles take the [two-order tour](blocks.md#a-bound-for-joining-blocks) at extra cost at most $`\lceil(m+J)/2\rceil`$, and join the tours by averaging at extra cost at most one. Skip these steps if there are no remaining cycles. We obtain

```math
 R(G)\le q+(\ell-m)/3+\lceil(m+J)/2\rceil+2 .
```

Since $`2(R(G)-q)=v+2+b-d=L+1-\delta`$, this gives

```math
 4w\ge m\ge L-J-3\delta-12 .
 \tag{4}
```

## Using the remaining triangles

Use the notation $`S,F,U,F_0`$ of [the word construction](triangles.md#setup). Let $`h`$ be the number of assignment arcs on $`H`$ from $`B`$ to $`B`$. Since $`H`$ has $`2d+k`$ sources and $`d+k`$ other vertices, counting transitions between the two kinds gives

```math
 |S|=|F|=d+h,\qquad |U|=k-2h.
```

The successors of $`F`$ and the predecessors of $`S`$ are both sets of $`d+h`$ vertices in $`B`$ on $`H`$ by the absence of three consecutive sources. Their intersection has size $`|F_0|`$. Thus

```math
 |F_0|\ge d-k+2h,\qquad |F\setminus F_0|\le k-h.
```

Put $`C=|B|+1-R(G)=(L-2v-1-\delta)/2`$ and $`D=C+2+k+J+e`$. If the matching in [the lemma](triangles.md#matching-lemma) has size $`j`$, its two estimates give

```math
 j\le D,\qquad \min\{w-j,|F_0|\}\le D+j+k .
```

If the minimum is the first entry, $`w\le3D+k`$. With (4) this gives

```math
 L-J-3\delta-12\le 12C+24+16k+12J+12e.
```

Substituting $`C,L`$ yields $`2v\le 5f+13J+12e+16k+55-3\delta`$, as required. If the minimum is the second entry then $`d-k\le2D+k`$, so $`v\le f+7+2J+2e+4k-s-2\delta`$. This too gives (3).

This proves the theorem. It is a written partial result toward [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026, without independent mathematical review or Lean verification.
