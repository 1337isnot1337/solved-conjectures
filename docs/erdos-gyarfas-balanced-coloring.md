# Erdős–Gyárfás balanced coloring conjecture

**External solution.** On 17 December 2026 Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer released a [manuscript and Lean proof of Erdős 617](https://github.com/H0W4RD-dev/erdos-617-proof/tree/609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf). The [theorem `erdos_617`](https://github.com/H0W4RD-dev/erdos-617-proof/blob/609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf/Lean/Erdos617.lean#L30-L52) covers every $`r\ge3`$. [Papex](https://papex.org/ai-claims/14c7d895/proposed-proof-of-erdos-617-for-every-r-3-with-a-lean-proof) reports a successful Lean kernel replay. See the [closure of issue 45](https://github.com/1337isnot1337/solved-conjectures/issues/45#issuecomment-8011254393). This page preserves the earlier partial arguments.

For every integer $r\ge3$, an $r$-edge-coloring of the complete graph on
$r^2+1$ vertices must have $r+1$ vertices whose induced edges omit a
color. Equivalently, its color graphs cannot all have independence number at
most $r$.

**Earlier fixed cases.** Robert Sneiderman’s July preprints address [five colors on 26 vertices](https://zenodo.org/records/21480766/files/erdos-617-r5.pdf#page=1) and [six colors on 37 vertices](https://zenodo.org/records/21480798/files/erdos-617-r6%20%282%29.pdf#page=1). The [record of the individual cases](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0617) also identifies fixed-case formalizations by Kara and Winter’s agents. [Ramazan Kara’s verification](https://zenodo.org/records/21535386/files/erdos617-r5-formal-verification.pdf#page=1) credits Sneiderman for the five-color mathematics. It reports checking a split into 89 cases with LRAT certificates and connecting them to the coloring theorem in Lean. These fixed cases do not cover arbitrary $`r`$.

**Seven to eleven colors.** [Sneiderman’s seven- and eight-color manuscript](https://zenodo.org/records/21480824/files/erdos-617-r7-r8.pdf#page=1) treats 50 and 65 vertices. On [pp. 5–6](https://zenodo.org/records/21480824/files/erdos-617-r7-r8.pdf#page=5) the equality argument passes from a total size of $`ar`$ to size $r$ for each old part. The [record of Nick Winter’s review](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0617/claims/2026_07_20_sneiderman_r7_r8) supplies the missing step. A part larger than $r$ would give a forbidden clique of size $`r+1`$. With that possibility excluded, the total forces equality in all $a$ parts. The review also limits a later bound to one degree case and flags the [same inference at nine colors](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0617/claims/2026_07_21_sneiderman_r9). [Adam Lee Terpstra’s AI-assisted release](https://github.com/terpstra-research/erdos-617-r10-r11/blob/b0810a0ac878b0fd52c954125db4e98be919081d/README.md#L1-L19) reports the ten- and eleven-color cases on 101 and 122 vertices. We have not rerun these computations.

**Earlier fixed case.** [Qiankai Tong’s 1 November manuscript](https://zenodo.org/records/23856032/files/main.pdf#page=1) proves the twelve-color case on 145 vertices. It explicitly describes its internal checks and lack of human peer review. This predates the general argument above.

**Examples for six colors.** [Andrew Ramos’s archive](https://doi.org/10.5281/zenodo.25243147) reports balanced colorings on 30 and 31 vertices. The note credits Grok Bot for the search and verification code and reports Lean certificates. We have not replayed them. These examples give a lower bound on the maximum order. At six colors the general theorem above rules out order 37.

## Literature checked in November 2026

- [Erdős and Gyárfás, Conjecture 1 and p. 80](https://doi.org/10.1016/S0012-365X(98)00323-9)
  pose the statement, prove the three- and four-color cases, and construct
  a sharp $r^2$-vertex example from an affine plane when one exists.
- [Gyárfás, §2.2](https://doi.org/10.1016/j.ejc.2023.103695) revisits the
  problem and the related threshold where the tested subset size is the
  ceiling of the number of vertices divided by $r$.
- [Xia and Szeider](https://arxiv.org/abs/2610.24484) give a proof of the
  five-color case using certified computations. The fixed cases and their reviews are listed above.
- [The Erdős Problems wiki research record, §4](https://erdosproblems.ai/wiki/research/erdos_617/independent/small_independence_and_packing_obstructions)
  already excludes $r$ disjoint monochromatic $r$-cliques of a single
  color. This excludes any extension of the affine-plane construction
  that keeps the old line cliques. The same research record gives lower
  bounds on how many old edges must be recolored.
- [Clique residue and affine repair, §3](https://erdosproblems.ai/wiki/research/erdos_617/independent/clique_residue_and_affine_repair)
  uses the independent-transversal obstruction on a prescribed set of
  disjoint full cliques. The useful threshold is an independent set
  of size $r-t+1$ outside $t$ cliques.
- [OutBlade's notes, §2](https://github.com/OutBlade/erdos-notes/blob/main/notes/617-balanced-colourings.md)
  bound the product of fractional clique cover numbers in two colors.

The general claim was checked against the original paper, the coauthor's
retrospective, recent arXiv results, the problem archive and its linked
research reports, and public code repositories in November 2026. This search
predates the full proof linked above.

## When the residue forces complete cross matchings

Suppose a hypothetical balanced coloring contains $t\ge2$ vertex-disjoint
cliques of order $r$ in color $`i`$. Let $R$ be the other vertices and let
$s$ be the independence number of their color-$`i`$ graph. If
$s\ge r-t+2$, the color-$`i`$ graph on the packed cliques is a rook graph.
In other words, between every two packed cliques there is a perfect
matching, and the matchings identify the vertices consistently across
all cliques. For any maximum independent set $S$ in $R$, each vertex
of $S$ is adjacent in color $`i`$ to precisely one of the resulting columns,
and those columns are distinct.

### Proof

Write $Q_1,\ldots,Q_t$ for the cliques. Every external vertex has at most
one edge of color $`i`$ to a given $Q_j$, since the other $r-1$ colors
must each occur in the $r$ edges into that clique. In particular, the
edges of color $`i`$ between any two cliques form a matching.

The [transversal lemma in the prior packing argument](https://erdosproblems.ai/wiki/research/erdos_617/independent/clique_residue_and_affine_repair)
says that if $m\ge2$ parts have size at least $m-1$, the edges between
any two form a matching, and there is no independent transversal, then
all parts have size $m-1$ and the matchings are perfect and consistent.
For $m=1$, the no-transversal condition simply requires the only part
to be empty.

Fix $S$ of size $s$, and set $m=r+1-s$. In every $Q_j$ the vertices
having no neighbor in $S$ form a list of size at least $r-s=m-1$.
For any $m$ of the $t$ lists, an independent transversal would
extend $S$ to an independent set of order $r+1$. The lemma forces
all lists to have size $m-1$. Thus every member of $S$ has one
neighbor in each $Q_j$ and these neighbors are distinct in each
clique. The lists are joined by perfect matchings if $m\ge2$.
They are consistent when $m\ge3$ by applying the lemma to a
selection containing any given three lists. When $m\le2$ the
lists have size at most one and consistency is immediate.

Now remove one vertex $u$ from $S$. Each list gains exactly one vertex,
the neighbor of $u$. Because $s\ge r-t+2$, we have $m+1\le t$.
Applying the lemma to any $m+1$ enlarged lists gives a perfect matching
between each pair. Every old list vertex already has its old mate,
so the two newly available vertices must be matched to each other.
Doing this for every $u$ proves the assertion about the full
matchings and about the corresponding columns.

### Edge consequence

The packed cliques, their cross matchings, and edges from $S$ into
the cliques force the following lower bound, with the last term
counting edges of color $`i`$ entirely within $R$.

```math
e(G_i) \ge t\binom r2+r\binom t2+st+e(G_i[R]).
```

In particular, if $r\ge13$ and $t\ge2r/3$, the two clique terms
alone exceed the average color budget $r(r^2+1)/2$. In that range a
sparsest color with such a packing must therefore satisfy
$\alpha(G_i[R])\le r-t+1$. This comparison uses
$r^2-12r-9>0$ for $r\ge13$. It complements the prior bound at
$s=r-t+1$, which forces $t-1$ matched columns across the $t$ cliques.

The argument assumes a large packing of monochromatic cliques. The
arbitrary coloring case includes color graphs for which no such packing
has been established.
