# Scope, sources and verification

**11 December 2026.** [Proof](PROOF.md) · [Finite checks](verify_checksum.py) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1356)

This is a self-reviewed written solution. There has been no independent
mathematical review or external refereeing. The construction has a partial
[Lean formalization](FORMALIZATION.md). The work was
developed by OpenAI Codex in Cinna Davis's research project. The scripts
test the construction on finite cases. No computer calculation is needed
for the proof.

## Statement matched to the source

Oleg Pikhurko, Jiabao Yang and Xiutao Zhu, *Turán densities of hypergraph
augmentations*, [v2, 22 October 2026](https://arxiv.org/abs/2610.11757v2),
ask in [Open Problem 6.1, p. 23](https://arxiv.org/pdf/2610.11757v2#page=23)
for the density of the augmented five-cycle within a constant factor
as $`r\to\infty`$. This is one pentagon and one common stem. The limit
in the number of vertices comes first. Their [Theorem 1.5 and the
preceding bound](https://arxiv.org/pdf/2610.11757v2#page=4) leave a
multiplicative gap of $`(\log r)^{1+o(1)}`$ for this example.

The new lower bound $`1/(728r)`$ and known upper bound $`1/r`$
determine the requested order. The construction works for every size
of the vertex set and every uniformity, with every graph link bipartite.
It gives the same order for all fixed three-chromatic graphs, including
triangle-free ones. It leaves the leading constants open. In particular
it does not answer the separate question on p. 23 asking for a relative
asymptotic for the augmented triangle.

## Dependencies and distinctions

* Section 5 of Pikhurko, Yang and Zhu uses a first checksum on vertex
  labels and a second on local colors. The earlier
  [product approach in this repository](https://github.com/1337isnot1337/solved-conjectures/tree/3777cc34c3e885f3dea725665fc5523c32590ba2/research/pyz-odd-cycle-augmentations)
  proves the ordered-set lemma used here and couples its tests by
  finite-field products. Its bound is exponential in the maximum load.
  We do not assume the stronger product estimate proposed there.
* The use of one parity across a product of pairs comes from the
  [zero-or-two work](https://github.com/1337isnot1337/solved-conjectures/blob/3a9eefe475b7ef1fe0d406e536573eb0b4b08b58/research/frankl-furedi-zero-two/PROOF.md).
  We use a choice of parities for each position. The new step is to
  encode the successful indices in the space left by the alternating
  counts in (4). This pays for a bin of size $`t`$ in proportion to
  the number of bins reaching the preceding level. It requires no
  separate factor equal to the maximum number of available local tests.
* [Sidorenko](https://arxiv.org/abs/2205.02006) and the first part of
  Pikhurko, Yang and Zhu concern a cap on the number of edges on
  $`r+1`$ points. The case of at most two rules out triangles in links.
  A five-cycle can occur in a triangle-free graph. The repository's
  [growing-facet theorem](https://github.com/1337isnot1337/solved-conjectures/pull/1406)
  takes the number of forbidden facets to infinity.
* [Pejić, Corollary 10](https://arxiv.org/pdf/2611.25244v2) varies the
  number of disjoint factors in a hypergraph product. [Feng](https://arxiv.org/abs/2611.38695)
  treats the daisy whose graph on the four petals is complete. [Yang](https://arxiv.org/abs/2610.11642)
  studies bipartite links at uniformity three. The records on
  [five vertices with all five facets](https://doi.org/10.5281/zenodo.24832679)
  and [five vertices with four facets](https://doi.org/10.5281/zenodo.24840620)
  also have fixed uniformity. A tight five-cycle in uniformity three is
  yet another configuration.

The search on 11 December included the title, author combinations,
identifier, question number, augmentation, suspension, pentagon, link,
common stem and daisy formulations. I checked the source version, the
[author bibliography](https://pikhurko.github.io/Papers.html), related
papers, citation records, both repository branches, earlier issue and
PR records and recent coordination. The search included arXiv, Crossref,
OpenAlex, Semantic Scholar, DataCite including Valency, Hexagon, Palomar,
the Omega tracker, Principia sources and backup solutions at
`a1b337195`, Lee Marshall's results and releases, Formal Conjectures,
Mathlib, personal proof repositories, Justin Sun Prize submissions,
OpenAI's index, Left to Solve, MathDiscoveries, graph-theory-AI,
count-ex-machina, the open-problems catalogue, aiXiv and indexed web,
forum and social searches, including Wikipedia and Erdős-related sites.
This is a bounded search. Several checks used only trees, metadata or
indexed results. OpenAlex limited the forward-list requests. Semantic
Scholar returned Pejić in an earlier query and rate limited a later one.
Some direct endpoints, including Wikipedia, were unavailable. I found
no prior resolution of the matched statement. This does not establish
priority.

## Checks of the argument

1. **Inserting in the middle.** Vertices later in one bin can change
   position. That bin enters no test with $`p\ge t`$ after reaching size
   $`t`$, so even a complete change to the lower digits fits within (3).
   For two extensions at the same level the difference is bounded by
   $`t!-1`$ directly. Using twice this bound would lose the separation.
2. **Identifying the bin.** The gained bin enters both adjacent counts
   in (4) with opposite signs. Both contributions move the increment
   in the same direction when comparing two bins. With all positive
   weights, inserting in the left or right empty bin of loads
   $`(0,2,0)`$ gives identical increments. The verifier checks this
   failure as well as the signed formula.
3. **Avoiding wraparound.** Only increments from a common face need
   to lie in the assigned intervals. For a within-bin link the
   occupancy and all higher digits are fixed even for disjoint pairs.
   The remaining range is shorter than the modulus. This separate
   observation fixes the test indices across the entire within-bin link.
4. **Simultaneous tests.** A single table entry at a transversal is a
   fair bit independent of the others in its sum. There is no assumption
   of independent outcomes across edges. After the tables and indices
   are fixed, the resulting binary functions are the same throughout
   the section. The gap flips handle pairs separated by stem vertices.
5. **Order of limits.** The construction is uniform in $`n`$. In the
   upper bound the triangle estimate uses fixed $`F`$ and the resulting
   error is summed over stems for fixed $`r`$. Only then does $`r`$ grow.

## Reproducible finite checks

Run `python3 verify_checksum.py` in this directory, without optimization.
The script uses the Python standard library. On Python 3.12 the run gave

```text
increment identities and pairs of bins: 84035 168070
occupancy profiles: 1595
instances: 29
sets, within caps, passed, passed with coupled tests: 26033 18280 13663 9278
nonempty links, links with multiple edges: 169481 79219
```

The first checks enumerate five-bin loads from zero to six and use wide
intervals to stress high levels. The average calculation counts every
occupancy profile for $`2\le r\le18`$ with its multiplicity and uses exact
fractions. The length check uses the actual caps through $`r=256`$.
For the graph check, the verifier builds all residue classes on 29 fixed
examples, including a fourth level at $`r=24`$, and two-colors the links
by graph traversal. The earlier [ordered-set checks](https://github.com/1337isnot1337/solved-conjectures/blob/3777cc34c3e885f3dea725665fc5523c32590ba2/research/pyz-odd-cycle-augmentations/verify.py)
test that ingredient separately.
