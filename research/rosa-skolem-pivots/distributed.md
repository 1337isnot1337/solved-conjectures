# Rosa's conjecture with triangles added at many vertices

**Research result, 11 December 2026.** Written argument and finite
checks by the same research thread. No independent review or Lean
verification. This strengthens the [one-vertex result](linear.md)
in the range described below. The unrestricted conjecture remains
open in this work.

## The result

Take any triangular cactus $`G`$ of order $`r\ge1`$. At each vertex
$`v`$ of $`G`$ attach $`k_v\ge0`$ new triangles. Each attachment uses
two fresh vertices and there are no further attachments to those
vertices. Write

```math
 T=\sum_v k_v,\qquad K=\max_v k_v,\qquad n=r+T.
```

**Theorem.** If $`K\ge 2\,200r`$, the resulting cactus has a
graceful labelling for $`n\equiv0,1\pmod4`$ and a near-graceful one
for $`n\equiv2,3\pmod4`$. Any one maximizing vertex can receive zero.
In particular this holds for every distribution once
$`T\ge 2\,200r(2r+1)`$.

There is no restriction on the relative sizes of the other groups.
For example, take a chain of $`r`$ triangles and attach $`2\,200r`$
triangles at each of its $`2r+1`$ vertices. The largest proportion of
triangles through any one vertex tends to zero as $`r`$ grows. This
range is inaccessible to a hypothesis requiring a fixed positive
fraction at one vertex.

Order counts triangles. The [labelling rules](proof.md) require
injective vertex labels in $`[0,3n]`$ and differences $`1,\ldots,3n`$
in the graceful case. In the near-graceful case both upper
endpoints $`3n`$ are replaced by $`3n+1`$, with difference $`3n`$ omitted.

## 1. A lemma on simultaneous attachments

Start with a gracefully labelled triangular cactus of order $`b\ge1`$.
Let $`C=3b`$, and let $`X`$ be any set of vertex labels
including zero. Take integers

```math
 q\ge1,\quad q\equiv0,1\pmod4,\quad s\ge3C+1,\quad
 L=2s+1,\quad t=s-C.
```

**Lemma.** Add $`t`$ triangles at zero and distribute another
$`qL`$ triangles in any way among the vertices labelled by $`X`$.
The given labelling extends as predicted by Rosa to order

```math
 n=b+t+qL,\qquad N=n+2b=s+qL .
```

In this construction the small new differences run from $`C+1`$
through $`N`$. The large new differences are $`N+u`$, where $`u`$
runs through $`1,\ldots,2(n-b)`$ with the usual final change in
the hooked case. In fact $`N+2(n-b)=3n`$.

For any two positions $`u<v`$ of difference $`i=v-u`$ the two triples

```math
 (x,x+i,x+N+v),\qquad (x,x+N+u,x+N+v)
\tag{1}
```

both give differences $`i,N+u,N+v`$. The old label $`x`$ is where
the triangle attaches. We need all other labels in (1) to be fresh.

### The last positions

Take a Langford sequence of defect $`C+1`$ and order $`t`$ on the
last $`2t`$ positions, following $`2qL`$ positions for the main part.
Use a hook at the end if $`n\equiv2,3\pmod4`$. These pairs give
the differences $`C+1,\ldots,s`$. Use the first triple of (1) with
$`x=0`$. This supplies the $`t`$ reserved triangles at zero.

For existence, $`t\ge2C+1`$. A graceful triangular cactus has
$`b\equiv0,1\pmod4`$ because the sum of the differences on each
triangle is even, so $`3b(3b+1)/2`$ is even. The defect is odd for
$`b\equiv0`$ and even for $`b\equiv1`$. Hence the ordinary tail
is available for $`b+t\equiv0,1\pmod4`$ and the hooked tail for
$`b+t\equiv2,3\pmod4`$. If $`q\equiv0`$ then $`n\equiv b+t`$.
If $`q\equiv1`$ then $`n\equiv1-(b+t)`$ since $`L=2(t+3b)+1`$.
The ordinary and hooked classes are therefore the same for $`n`$
as for $`b+t`$. These assertions use [Simpson's theorem as stated in
Dyer et al., Theorem 2.2](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=7).
In the hooked case position $`2(n-b)`$ is replaced by $`2(n-b)+1`$.

### The first positions

Pair the block numbers $`1,\ldots,2q`$ by any ordinary Skolem
sequence of order $`q`$, available by the [Skolem existence
criterion](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=4).

Each block consists of $`L`$ consecutive positions. For a pair of
block numbers $`U<V`$ and each $`-s\le j\le s`$ take

```math
\begin{aligned}
 u&=(U-1)L+1+(j\bmod L),
\\ v&=(V-1)L+1+(2j\bmod L).
\end{aligned}
\tag{2}
```

Remainders are nonnegative. Each of the two blocks is used exactly
once since $`L`$ is odd. When $`j<0`$ the remainders are $`L+j,L+2j`$,
and for $`j\ge0`$ they are $`j,2j`$. Hence

```math
 i=v-u=(V-U)L+j.
\tag{3}
```

As $`V-U`$ runs through $`1,\ldots,q`$, the intervals of differences
fit together to give $`s+1,\ldots,N`$ exactly once.

Order **all** the pairs (2) by increasing $`v`$. Give them the
prescribed list of $`qL`$ attachment labels $`x`$ in nondecreasing
order, with repetitions. For $`j<0`$ use the first triple in (1).
For $`j\ge0`$ use the second. Each choice addresses a different
possible collision.

### Verification of the new vertex labels

All the new labels exceed $`C`$. Group them by how they arise.

1. **The labels $`x+i`$.** The last positions contribute
   $`C+1,\ldots,s`$. In the main part put $`h=V-U`$. Only negative
   $`j`$ contribute these labels, so each lies in
   $`[hL-s,hL-1+C]`$. The intervals are disjoint as $`h`$ varies,
   since $`C<s`$ and $`L=2s+1`$. Their first lower endpoint is
   $`s+1`$ and their last upper endpoint is less than $`N`$.
   For fixed $`h`$ we have one pair of blocks. Over its negative
   $`j`$ the right position $`v`$ increases strictly, so $`x`$
   does not decrease and $`x+i`$ increases strictly.
2. **The labels $`x+N+v`$.** They increase strictly in the sorted
   list, since the shifts do not decrease. Their largest possible
   value in the main part is $`N+2qL+C`$. The last positions
   contribute strictly larger labels. Indeed the smallest difference
   in that tail is $`C+1`$, so its first $`C+1`$ positions are all
   smaller members of pairs. The first triple of (1) leaves their
   high labels unused.
3. **The labels $`x+N+u`$.** These occur only for $`j\ge0`$.
   Their zero-based coordinates inside block $`U`$ are $`j+x`$,
   strictly increasing with $`j`$ since $`v`$ increases in this range.
   They are at most $`s+C<L`$, so the labels stay in their own
   block. A label of group 2 from a higher-numbered block cannot
   meet one. For an earlier group 2 position $`v'<u`$ with
   shift $`x'`$, the inequality $`v'<u<v`$ gives $`x'\le x`$ by the
   sorted assignment. Hence $`v'+x'<u+x`$. No block is used both
   as a $`U`$ and as a $`V`$.

Groups 2 and 3 are strictly above $`N`$. All high labels from the
main part lie below the largest one from the tail, so all labels
are in range. This proves the lemma.

## 2. Fitting the order and the prescribed counts

Put $`p=T/K`$, so $`1\le p\le 2r+1`$. Take the smallest integer
$`Q\ge\max(3,p)`$ with $`Q\equiv1,3\pmod8`$, and put $`q=(Q-1)/2`$.
Then $`q\ge1`$ and $`q\equiv0,1\pmod4`$. If $`p\le3`$ then $`Q=3`$.
Otherwise $`Q<p+6`$, by the gaps between allowed residues. Thus

```math
 Q\le 2r+5,\qquad Q\le3p.
```

For the first bound use that $`Q`$ is odd and $`Q<2r+7`$.
Choose the least multiple $`b=4z\ge50r`$ for which

```math
 2n+16z+1\equiv0\pmod Q .
```

It exists since $`Q`$ is odd. We have $`b<50r+4Q\le78r`$. Set

```math
 L=(2n+4b+1)/Q,\qquad s=(L-1)/2,\qquad C=3b,\qquad t=s-C.
```

Then $`L`$ is odd, $`n=b+t+qL`$, and

```math
 L\ge 2T/(3p)=2K/3\ge4400r/3>18b+3.
```

This gives $`s\ge3C+1`$ as in the lemma. The number of triangles
needed at the chosen vertex for the preparation and the lemma is

```math
 b-r+t=(L-1)/2-2b-r.
```

It is at most $`K`$. Indeed $`T=(QL-1)/2-2b-r`$, so subtracting
$`p`$ times the required amount from $`T`$ gives

```math
 (Q-p)L/2+(p-1)(2b+r+1/2)\ge0 .
```

Add $`b-r`$ triangles at the maximizing vertex first. The number
of triangles missing it is at most $`r-1`$. The [one-vertex
theorem](linear.md) gives a graceful labelling of this seed with
zero there, since $`50(r-1)+49<50r\le b`$. If the vertex belongs
to all the triangles, ordinary Skolem existence gives the same
conclusion directly.

Reserve $`t`$ further triangles at zero as in the lemma. For the
other $`qL`$ triangles use exactly the remaining multiplicities,
including any surplus at zero. This proves the theorem.

## 3. One central triangle

For a triangle with arbitrary numbers of new triangles at its
three corners we can lower the threshold to $`n\ge229`$. This
application concerns the total order, including the central
triangle.

Take $`q=1`$. For $`n\equiv0,1,2\pmod3`$ use respectively
$`b=5,9,4`$ and set $`s=(n+2b-1)/3`$. Then $`s`$ is integral and
$`s\ge9b+1`$ since $`n\ge25b+4`$. Start with a regular windmill
of $`b`$ triangles at the corner with the most additions. An
ordinary Skolem sequence gives a graceful labelling with zero
at that corner.

The windmill and the lemma together require
$`b-1+t=(n-4b-4)/3`$ additions at this corner. This is at most
$`(n-1)/3`$, so enough are available. The remaining $`L`$ additions
can be distributed as prescribed across the three original labels.
The lemma applies since $`n=b+t+L`$.

## Scope and checks

[Alkasasbeh, Dyer and Shalaby, Theorem 4.3](https://arxiv.org/pdf/2006.16396v2#page=26)
give an extension at one zero-labelled vertex of a graph with an
existing labelling. The present argument allows simultaneous
attachments at many prescribed vertices, starting with any triangular
cactus, without assuming a labelling for it. The [source audit](audit.md)
covers Rosa's formulation, the earlier cases with a bounded number
of pendants and the Skolem and Langford references. Additional
searches for graceful labellings of triangular cacti, several windmill
centres and additions at multiple vertices found no result covering
the theorem. This search was bounded.

The [Python checker](check_distributed.py) tests the parameter choice
on 12,078 inputs. Separately it constructs 1,488 complete labellings
from explicit small graceful seeds, including each residue class of
the final order. It verifies all 967,224 triangles, their attachment
multiplicities, injectivity, ranges and edge differences. The
proof is independent of these finite checks.
