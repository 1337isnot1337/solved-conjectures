# The Property B problem and large intersections

[Erdős 901](https://www.erdosproblems.com/901) asks for the order
of the smallest number $`m(n)`$ of edges of an $`n`$-uniform
hypergraph with chromatic number three. For $`n\ge2`$ this is the
same as the smallest size of a family without a proper two-coloring.
In an edge-minimal such family, removing one edge permits a proper
two-coloring. Recolor one point of the removed edge with a third
color to obtain a proper three-coloring of the whole family.

[Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2)
suggested $`m(n)=\Theta(n2^n)`$. The classical general bounds are

```math
2^n\sqrt{n/\log n}\ \ll\ m(n)\ \ll\ n^2 2^n.
```

## Recoloring under a condition on the initial cut

[Conditional recoloring and simultaneous singleton contacts](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/BIASED-CUTS.md) studies up to $`2^n\sqrt n(\log n)^\delta`$ edges for any fixed $`0<\delta<1/6`$. In one sufficient condition, put $`B=(\log n)^{2/3}`$. Draw the bias uniformly from the interval in the paper, then color independently at that bias. If with probability bounded away from zero both monochromatic families have maximum degree at most $`e^B/(\log n)^3`$, then a proper two-coloring exists for all sufficiently large $`n`$.

In a noncolorable family, one earlier random draw must simultaneously produce singleton intersections at almost all points of many distinct edges. The draw may have small probability. The proof gives necessary structure and a conditional coloring result. The unconditional lower bound below is unchanged.

## A square-root lower bound

The [reviewed proof](https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-901-property-b/ROUNDS.md) gives $`m(n)>10^{-18}2^n\sqrt n`$ for all sufficiently large $n$. It restarts the query procedure on smaller families of edges. The [independent internal review](ROUNDS-AUDIT.md) checks the stopping times, the probability estimate across branches and the conditional law of the ranks at each restart. The [restart checker](check_restarts.py) tests that conditional law on the Fano plane.

The [finite checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_rounds.py) tests the dyadic covering argument and a change of measure in small examples. The [earlier published partial result](https://github.com/1337isnot1337/solved-conjectures/blob/bc442581c0553d9904910a2cf6bb2c48d3c9c080/results/erdos-901-property-b/CAPPED.md) retains the iterated logarithm.

## Bounded defects after greedy coloring

The [weighted extension](DEFECTS.md) is a **research candidate awaiting independent review**. For each fixed $C$ and at most $`C2^n\sqrt n`$ edges, it would bound the number of surviving monochromatic edges by a constant depending only on $C$. One large set of orders would control the failure probability of every test set of size $n$. The [finite checker](check_defects.py) tests the restriction on orders and a minimax example. Eliminating the remaining defects is open.

**Later use of the argument.** [Thomas Shanahan, Theorem 1](https://hexagonmath.org/pdf/2612.10809v1#page=2) gives a lower bound of order $`r^n n^{1-1/r}`$ for fixed $`r\ge2`$ colors and also considers fractional colorings and separate edge families for each color. At two colors this gives the same order with a smaller constant. [Section 2](https://hexagonmath.org/pdf/2612.10809v1#page=3) credits [the project’s restarted queries](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/ROUNDS.md), [weighted tests](https://github.com/1337isnot1337/solved-conjectures/blob/28040e48c4ba360593ed1ccf4dfa4c8a97df5254/research/erdos-901-property-b/DEFECTS.md) and [two-family argument](https://github.com/1337isnot1337/solved-conjectures/blob/5b9ccb5a45f0ed8eb72972cb91c7778e0269ffc2/research/erdos-901-property-b/FINITE-PALETTE.md), then removes a restriction on the number of targets.

The [post-pass repair criterion](REPAIR.md) gives a sufficient condition for two sets of flips to correct every defect. Its proposed application to the square-root scale depends on the unreviewed weighted argument. The [repair checks](check_repair.py) also exhibit cases where the criterion leaves a possible repair undetected.

## A lower bound with an iterated logarithm

The [capped second moment argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/CAPPED.md) gives the following **published partial bound** for all sufficiently large $n$.

```math
 m(n)>10^{-12}\,2^n\sqrt{\frac{n}{\log\log n}}.
```

A failed coloring supplies many witnesses in the random order. After exposing high-degree vertices we redraw the remaining ranks on the failing edge. The number $U$ of edges now contained in the early set increases. Integrating the derivative of the expectation of $`U^2/(n+U)`$ bounds the total contribution over all cuts. The order asked for in Erdős 901 remains open.

The [finite verifier](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_capped.py) checks the derivative identity, the comparison for nested families and the adaptive coupling. These checks do not certify the asymptotic argument.

The [first version](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/LOG-GAIN.md) and the [two-threshold argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/STRONGER.md) give weaker bounds by comparing individual links. The [earlier verifier](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_log_gain.py) checks finite identities in the first version.

The [independent review](https://github.com/1337isnot1337/solved-conjectures/blob/0b445174afdbe076f46cc546207b28c0e59e7453/research/erdos-901-property-b/CAPPED-AUDIT.md) covers the choice of scale, both stopping estimates, the coupling, the final integral and the constants.

## A degree condition without the iterated logarithm

The [two-family inequality](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/SIGNED.md) implies that a family without Property B with $`m\le 2^n\sqrt n`$ edges and maximum vertex degree $`\Delta`$ has $`m\Delta\gg4^n`$. For each fixed $D>0$, families with $`\Delta\le Dm/n`$ therefore require $`m\gg_D2^n\sqrt n`$ edges. This argument uses an additional logarithmic term in the potential and permits different families of edges for the two colors.

## A necessary intersection condition

**Partial result.** Fix $`0\lt\epsilon\lt1`$ and $`A\ge3`$. If a
non-two-colorable family has at most $`n^{1-\epsilon}2^n`$ edges,
even after deleting any $`2^n/16`$ or fewer edges the surviving
family $`J`$ must have

```math
\sum_{\substack{e,f\in J,\ e\ne f\\ j=|e\cap f|>s}}
j n^{-Aj/n} 2^{-|e\cup f|}
\ \gg_{\epsilon,A}\ \frac{n}{(\log n)^3},
\qquad
s=\frac{\log_2 n}{\binom{1+\lceil6/\epsilon\rceil}{2}} .
```

The theorem concerns the weighted tail of the intersection sizes.
It still allows an obstruction with sufficiently many large overlaps.
In particular it gives no improvement to the unrestricted lower
bound in this note.

[Proof](PROOF.md) · [Finite checks](check_restrictions.py) ·
[Issue and source search](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

## A strict gain in the lower-bound constant

The [random-order argument with partial exposure](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/STRICT.md) gives, for all sufficiently large $n$,

```math
 m(n)>2^n\sqrt{\frac{(1+10^{-150})n}{2\log n}}.
```

The change is in the constant. The proof compares stopped second moments with the correlation polynomial of the exposed edges. [Exact finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_strict.py) cover the update identities, the polynomial and the numerical margins.

## Covering the remaining colorings

The [alteration bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/ALTERATION.md) groups colorings left by an initial random sample and covers each group by one edge. It improves lower-order terms in the upper bound while leaving the leading coefficient unchanged.

```math
 \frac{m(n)}{2^n}\le\frac{e\log 2}{4}(n^2-n)-e\log n-\frac e2\log\log n+O(1).
```

[Finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_alteration.py) cover layer counts, matching coefficients and group weights.

## Near-minimum obstructions on quadratically many vertices

For each fixed $`0\lt\epsilon\le1`$, the [quadratic compression theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/QUADRATIC.md) gives a non-two-colorable family with at most $`(1+\epsilon)m(n)`$ edges on $`O(n^2\epsilon^{-1}\log(e/\epsilon))`$ vertices. In particular, the minimum on $`n^2`$ vertices has the same order as the unrestricted minimum. The order itself remains open. The proof uses a sequence of sets with increasing requirements on the density of both colors. The [finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_quadratic.py) cover the projection, extensions and balanced coloring probabilities.

## An internal codegree condition

[Ordered prefixes and their proof](CODEGREES.md) · [Finite checks](check_codegrees.py)

For $`|H|\le 2^n n^\alpha`$ with fixed $`\alpha\ge0`$, every family
without Property B contains a subfamily in which every edge has a
linear-sized set of vertices whose subsets of size
$`\lfloor cn/\log_2 n\rfloor`$ all lie in exponentially many edges
of that same subfamily, for sufficiently small fixed $c>0$.
In particular some pair of distinct edges meets in at least
$`(1/(\alpha+1/2)-o(1))n/\log_2 n`$ points. The proof counts low
codegree witnesses at the moment of their last reveal.

## Where large intersections have to occur

The [neighborhood theorem](CONTACTS.md) gives a second necessary
condition under the same size bound $`|H|\le n^{1-\epsilon}2^n`$.
For at least $`2^n/n`$ different choices of a central edge, one can
select $`\Omega_\epsilon(n)`$ neighbors that meet the center in
pairwise disjoint sets of size one or two. For $`\epsilon>1/3`$
all those sets can have size one.

Among those neighbors there are polynomially many with **all**
pairwise intersections larger than $`c_\epsilon\log n`$ for some
$`c_\epsilon>0`$. The proof first bounds the fraction of tuples
with all intersections small, then passes to a smaller family and
uses Ramsey's bound. It looks at the random choices outside a
center before deciding which vertices to mark on that center.
Conditioning on the marks lets a single marked vertex handle a
contact even if another vertex in it is unmarked.

Run `python3 check_contacts.py` for the exact checks of the
expectations, the packing and the conditional probability bound.
The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1607)
records the distinction between the linear-sized family and the
smaller pairwise guarantee. These results are partial.

## Repeated collections of distinct contacts

The [dense contact theorem](DENSE-CONTACTS.md) uses the same outside
exposure idea with a different choice of marks. For fixed
$`1/2\le\alpha\le1`$, suppose $`|H|\le n^\alpha2^n`$ and $H$ has no
proper two-coloring. For each fixed $`0\lt\eta\lt1`$ and large enough
$n$, there are at least $`2^n/n^{\alpha+\eta}`$ centers. At each of
them, one can take at least $`2^n/n^{2\alpha+\eta}`$ collections of
neighbors, without repeating a neighbor between collections there.
For one size $`1\le a\le\lfloor3\alpha\rfloor`$ fixed at this center,
each collection realizes

```math
              \Omega\left(n^a/(\log n)^{a-1}\right)
```

different contacts of size $a$, with at most
$`\lceil(n/\log n)^{a-r}\rceil`$ through each $r$-set for $`1\le r\le a`$.
The theorem also bounds how long one can keep choosing neighbors with
little overlap outside the center. [Exact finite checks](check_dense_contacts.py)
cover the subset caps, sparse matching estimate and conditional draws.
This continues [ProofAtlas 433](https://www.proofatlas.ai/open-problems/#problem-erdos-lovasz-property-b-hypergraph-size-problem).
The unrestricted order remains open.

## Simultaneous choices across centers

The [cross-center theorem](CROSS-CENTERS.md) makes all the selected
neighbors distinct across exponentially many centers. It also requires
repeated agreement on the **exact intersections**. For example, at
most $`n2^n`$ edges in a family without Property B force a linear
number of disjoint contacts per selected center, each with $n$
neighbors. Select any $`\lfloor n/(8\log_2 n)\rfloor`$ of those neighbors
at one center. At least $`2^{n/3}`$ other selected centers have exactly
the same intersection with each chosen neighbor. This holds for all
sufficiently large $n$. The [finite checks](check_cross_centers.py)
cover weighted row selection, repeated labels and the deletion count.

## How often can the same point supply a contact?

The [balanced restriction and spreading theorem](SPREAD.md)
retains the simultaneous choices, with a change in the polynomial
factor in the number of centers. Across those centers, each point
occurs in contacts at a fraction $`O((\log n)/n)`$ of the centers.
Even if $`o(n^2/\log n)`$ points are excluded from the contacts
after all choices are fixed, all but a vanishing fraction of the
centers keep at least half their rows. The [finite checks](check_spread.py)
test the balanced law and the cumulative count of uses. This controls
the chosen intersections, leaving the unrestricted order open.

## What the condition measures

The factor $`2^{-|e\cup f|}`$ is the probability that both edges
are red in a fair coloring. The polynomial damping allows some
nearly identical edges. For example, suppose that in $`J`$ each edge
$`e`$ has at most $`C 2^{n-j}/j^2`$ other edges meeting it in exactly
$`j`$ places whenever $`j>s`$. Then the sum is
$`O(n^{1-\epsilon}\log n)`$ and the original family has Property B
for sufficiently large $`n`$. There is no maximum degree assumption
or restriction on the number of intersections of size at most $`s`$.

For comparison, sample at most $`n^{1-\epsilon}2^n`$ independent
uniform $`n`$-subsets of an $`n^2`$-element set. Given the first set,
the probability that a second set contains any specified $`j`$ of
its points is at most $`n^{-j}`$. Thus the probability of intersection
at least $`j`$ is at most $`1/j!`$. The expected weighted tail is
at most

```math
n^{2-2\epsilon}\sum_{j>s} j 2^j/j!,
```

which decays faster than any inverse power of $`n`$, since
$`s`$ is a fixed positive multiple of $`\log n`$. This is a scale
comparison only. The theorem is deterministic.

## Argument and checks

An adaptive partial coloring exposes first the vertices carrying
the most weight above a threshold. The rule needs only the weights
of constraints still alive. The difference between expected red
and blue counts is a martingale. Conditioning on a single specified
monochromatic edge turns the exposure of any vertex of that edge
into a predictable drift. This bounds the weight of edges shortened
substantially by the adaptive phase.

A second random restriction preserves only a sparse set of free
variables. A fixed high moment handles tuples with small pairwise
intersections. In a tuple with a large intersection it is enough to
charge a pair. The asymmetric local lemma completes the coloring
and allows a separate exceptional family.

Run `python3 check_restrictions.py` for exact arithmetic checks of
the conditional expectation and stopped pair identities, the drift
and the free-intersection formula. It runs all 128 full assignments
for each of two seven-vertex families at each of three stopping
thresholds. It also checks 60 small residual pair configurations.
The proof does not use a finite cutoff.

## Prior work and limits

- [Radhakrishnan and Srinivasan](https://doi.org/10.1002/%28SICI%291098-2418%28200001%2916%3A1%3C4%3A%3AAID-RSA2%3E3.0.CO%3B2-2)
  and [Cherkashin and Kozik](https://arxiv.org/abs/1310.1368) give
  the general lower order above. The latter analyze random greedy
  coloring through pairs meeting once.
- [Ferber and Shapira](https://arxiv.org/abs/1903.04968) study the
  minimum number of pairs meeting once and its equality case.
  [Akhmejanova and Shabanov](https://arxiv.org/abs/1909.00448)
  impose an upper bound on the largest pairwise intersection and
  consider maximum edge degree.
- The December 11, 2026 search in the issue includes primary papers,
  available citing records, recent preprints, proof claims, repository
  history and search limitations. Further searches on weighted
  intersections, martingale restrictions and bounded edge intersections
  turned up no matching theorem. This is self-checked research, with
  no independent review or Lean formalization.
