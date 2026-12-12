# Choosing both ends of an order

This lemma supplies the small-set case of [the interval construction](interval-order.md). Write $`r=q+1`$, $`q\ge8`$, $`t_j=\lambda/(r-j)`$. Let W be nondecreasing and supermodular on sets of the r positions V, starting at zero and ending at $`\lambda>0`$. We use the notation $`W(y\mid S)=W(S+y)-W(S)`$.

## A closure observation

For $`p=2`$ or 3 start with p positions and adjoin y whenever there is a p-set S already present with $`W(y\mid S)>t_p`$. Continue until no addition is possible. The final set is the least closed superset of the start since adding positions cannot disable a rule. It is proper, since otherwise the last $`r-p`$ additions would cost more than $`(r-p)t_p=\lambda`$ by supermodularity.

For $`p=2`$ some starting pair has at least three positions outside its closure. For $`p=3`$ this also holds if we require all starts to contain one prescribed position z. Indeed, otherwise any two of the closures have intersection of size at least $`r-4\ge p`$, containing z if prescribed. That intersection is closed and contains the closure of an allowed start. A smallest closure must therefore be contained in every closure. But we can include its at most two missing positions in a start, even with the prescription. This would give the whole set.

In particular we may choose a pair Z with three outside positions y satisfying $`W(y\mid Z)\le t_2`$.

## A triple with two thresholds

Let $`s\ge0`$ and $`T=t_3-s\ge t_1`$. We can choose a starting position z, a triple Z containing z, and three outside positions such that on two of them y we have
```math
 W(y\mid z)\le T,\qquad W(y\mid Z)\le t_3 ,
 \tag{1}
```
and on the third w we have
```math
 W(w\mid z)\le t_3,\qquad W(w\mid Z)\le t_3+s .
 \tag{2}
```
Here an individual conditioning position denotes its singleton.

Use closures with two rules. Adjoin any position with increment greater than T over a singleton already present, or greater than $`t_3`$ over a triple already present. The closure of one position is proper, since reaching all positions would cost more than $`qT\ge\lambda`$.

* If some z has closure of size at most two then at most one other position has increment greater than T over z. Use the closure observation for $`p=3`$ prescribing z. It gives a triple Z through z with three outside positions of increment at most $`t_3`$ over Z. The bounds follow by supermodularity, using the possible exception as w.
* If a singleton closure has size between three and $`r-3`$, use its starting position z, any triple Z in it through z and any three positions outside it. All three satisfy (1).
* Otherwise every singleton closure misses at most two positions. As in the closure observation, a smallest closure C lies in every one of them, since pairwise intersections are nonempty and closed. It misses exactly two positions, since a sole missing position could start a closure containing all of V.

In this last case take the two positions outside C for (1). We still need (2) inside C. Use closures restricted to C with singleton threshold $`t_3`$ and triple threshold $`t_3+s`$. Again every singleton closure is proper within C since $`(|C|-1)t_3=\lambda`$. If one contains at least three positions, take its starting z and a triple Z through z in it. Any w in the rest of C gives (2).

Suppose then that all these restricted closures have size at most two. Fix any z in C. At most one other position of C has increment above $`t_3`$ over z. Grow the original two-rule closure from z, choosing this position first if it exists. This closure is C by minimality. Before it reaches size three both additions use singleton rules, so the resulting triple Z has weight greater than $`2T`$. Every w in $`C\setminus Z`$ satisfies the first bound in (2). If all failed the second bound, then
```math
 \lambda\ge W(C)> 2T+(q-4)(t_3+s)=\lambda+(q-6)s,
```
a contradiction. This proves the assertion.
