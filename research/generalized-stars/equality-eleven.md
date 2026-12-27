# Equality for four-cliques at vertex degree eleven

Let $`H`$ be a simple triple system on $`n=6a+b`$ points, with
$`0\le b\lt6`$ and at most eleven triples through any point. Write
$`\mathcal F`$ for its four-cliques, the four-sets whose four triples
belong to $`H`$. The [degree-range theorem](eleven.md) gives the
maximum
```math
 R(n)=15a+\binom b4.
```

**Equality theorem.** The following list gives exactly the families
$`\mathcal F`$ of size $`R(n)`$, up to relabelling. A complete block
contributes all four-sets on its points. All blocks and remainders in
a construction are disjoint.

* At every order, take $`a`$ complete blocks of size six and a complete
  remainder of size $`b`$.
* When $`b=4`$ and $`a\ge1`$, one may instead take $`a-1`$ complete
  blocks of size six and a ten-point remainder with sixteen cliques.
  There are **six exceptional remainders**, four with a point in eight
  cliques and two with maximum clique degree seven.

Thus at $`n=10,16,22,\ldots`$ the maximum has **seven** clique families
up to isomorphism, including the ordinary one. At every other order
there is just one. This count concerns families of four-sets. A family
can have several different triple systems realizing it.

## The six exceptional remainders

The table describes the choices distinguishing the six types. The
linked proofs give the full constructions and recover these choices
from the family itself.

| Construction | Choices on the ten points | Types |
| --- | --- | --- |
| [Two complete five-sets sharing a triple](group-equality.md) | The new matching on the four peripheral points equals the old one or differs from it. Its two edges use equal or distinct outside pairs. | 4 |
| [Two centres with four middle points](light.md) | The exceptional pair on one side equals the repeated pair on the other side, or meets it once. | 2 |

In the first construction the common triple consists of the three
points of clique degree eight. In the second the four highest degrees
are seven. These degree counts separate the two constructions. In
either case the points of clique degree ten in the full family are
exactly those of the ordinary six-point blocks. Their blocks are recovered
by grouping points that occur together in a four-set. The ten-point
classification therefore remains valid after any number of complete
six-point blocks have been added.

## Which hosts realize a family?

Take the **shadow** of the listed family, meaning the union of its
three-subsets. Add any further triples, including triples meeting
different blocks, subject only to the degree cap. This gives precisely
all optimizing hosts.

Indeed, the shadow is mandatory. Each point of a six-point block
lies in ten shadow triples. A remainder of size below four contributes no triples,
and one of size four or five contributes every triple on it. The two
exceptional constructions have maximum shadow degree eleven, as checked
in their proofs. Thus the shadow realizes at least the listed cliques,
whose count is $`R(n)`$ since $`R(10)=16=15+R(4)`$. The upper bound
prevents any other clique, even after more triples are added. Each
exceptional shadow already has $`36=\lfloor 110/3\rfloor`$ triples
on its ten points, so no further triple wholly within it is possible.

## Removing complete six-sets

Start from an optimizing host and keep just the triples used by its
cliques. Write $`d(x)`$ for the number of cliques containing $`x`$.
Every six-set meets at least fifteen cliques. Otherwise its complement
would contain more than $`R(n)-15=R(n-6)`$ cliques.

If every triple of a six-set is present, each point of that set
already belongs to ten internal triples. A clique crossing the boundary
contains an inside point and an outside point. The two triples of the
clique through that pair would raise the inside degree to at least twelve.
Thus the fifteen internal cliques can be removed together, leaving
equality on the remaining vertices. Repeat, keeping only the shadow
at each step. If fewer than six points remain, equality requires every
four-set on them.

Suppose now there are at least six points left, and use $`n`$ for
their number. No six-set is complete. We need two strict versions of
the [deletion estimates](eleven.md#deleting-six-vertices).

1. A six-set with one, two or three missing triples meets at most
   thirteen, twelve or fourteen cliques respectively. Each bound is
   strictly below fifteen.
2. Consider a six-set missing precisely the four triples through a pair
   $`p,q`$. Let $`B`$ be its other four points. Nine internal cliques
   remain. Each point of $`B`$ lies in nine internal triples and can
   support only two external triples. A crossing clique there must
   have just one outside point, and the union of those two triples
   determines it. It uses at least two points of $`B`$, since it cannot
   use both $`p`$ and $`q`$. At most two such cliques occur. Crossings
   avoiding $`B`$ must use $`p`$ or $`q`$. Each of those points has
   five available external triples, supporting at most two further
   cliques by the [triangle bound](eleven.md#links-at-high-points).
   To reach fifteen would require two crossings meeting $`B`$ and
   four avoiding it. The first two must use two points of $`B`$ each.
   One of them uses, say, $`p`$, consuming two external triples at
   $`p`$ that meet $`B`$. Only three triples remain for crossings at
   $`p`$ avoiding $`B`$, hence at most one such clique. Together with
   at most two at $`q`$ this falls short of four.

The [link argument](eleven.md#links-at-high-points) uses exactly these
exclusions and the absence of a complete six-set. Hence every point
in at least seven cliques has six neighbours and lies in eleven host
triples. No point lies in more than eight cliques, and a point in
eight gives two complete five-sets sharing a triple. The
[group case](group-equality.md) and the [case of at most seven
cliques per point](light.md) now force the residual order to be ten
and give the six constructions above. This proves necessity.

## Scope and checks

The [Lean statement](StarEqual.lean) `Stars.triple_eleven_equality`
characterizes equality for the four-clique family of a host satisfying
the degree bound, using `Stars.Eleven.Pattern`. The
[peeling lemma](StarEqualPeel.lean) retains equality in every trimmed
remainder. The [reverse count](StarEqualGlue.lean) adds disjoint
six-point blocks back. The equivalent host criterion in
[`Stars.triple_eleven_contains`](StarEqual.lean) asks whether the host
contains the shadow of a prescribed family.

The [six explicit examples](StarEqualExampleData.lean) use the labels
$`0,\ldots,9`$. In the first four, take the two complete five-sets
$`01234`$ and $`01256`$, writing sets as strings of digits. The new
matching is either $`34,56`$ or $`35,46`$. Use $`78`$ on the first edge,
and $`78`$ or $`79`$ on the second. In the last two examples the centres
are $`012,345`$ with marks $`01,34`$. Use repeated pairs $`67,89`$
and exceptional pairs $`89,67`$ or $`68,79`$.

To distinguish the examples, sum squared intersection sizes
over **ordered** pairs of four-cliques, including the diagonal.
```math
 I(\mathcal F)=\sum_{F\in\mathcal F}\sum_{G\in\mathcal F}|F\cap G|^2.
```
Every permutation preserves this quantity.

| Index | Ten-point family | $`I(\mathcal F)`$ |
| --- | --- | --- |
| 0 | Same matching, equal outside pairs | 1128 |
| 1 | Same matching, distinct outside pairs | 1122 |
| 2 | Different matching, equal outside pairs | 1104 |
| 3 | Different matching, distinct outside pairs | 1098 |
| 4 | Swapped middle pairs | 1108 |
| 5 | Mixed middle pairs | 1116 |
| 6 | Ordinary complete blocks of size six and four | 1696 |

In [`Stars.Eleven.Examples`](StarEqualExample.lean), `extremal` proves
that each displayed shadow has thirty-six triples, respects the cap,
and gives the prescribed sixteen cliques and intersection sum.
The theorem `nonisomorphic` distinguishes the six hosts by those sums.
The [relabelling for intersecting five-sets](StarEqualGroupIso.lean)
and the [relabelling for two centres](StarEqualSideIso.lean) give
the explicit list. The [all-orders equivalence](StarEqualCanonical.lean)
`Stars.triple_eleven_six_examples_iff` uses an embedding of the ten
labels into the host. Both scripts check the six exceptional sums.

At order ten, [`seven_extremal` and `seven_nonisomorphic`](StarEqualSeven.lean)
give attainment and separation of all seven four-clique families,
including the ordinary construction. The [exhaustion theorem](StarEqualSevenOnly.lean)
`seven_only` proves that every optimizer has a unique index from zero
through six, allowing arbitrary permutations of the ten labels. For
larger orders, the count of isomorphism classes follows by the
block recovery argument above.

Run the following from this directory with Python 3. Both scripts
use only the standard library. The proof above and its two case
arguments do not depend on the searches.

```sh
python3 -I -B check_group_equality.py
python3 -I -B check_light.py
```

This refines the [degree-eleven maximum](eleven.md) on the
[generalized-stars research track](README.md). At the binomial cap
$`10=\binom52`$, the [earlier classification](ten.md) gives just the
ordinary family. It addresses the $`s=3,t=4,r=6,i=1`$ instance of
[Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19).
Here the cap is one larger. The general problem and
[Question 6.4 on generalized stars](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28)
remain outside the scope of this classification. See the
[sources and checks](sources.md) for prior work. Clear1nsight used
OpenAI Codex for the arguments, Lean proofs and finite checks.
