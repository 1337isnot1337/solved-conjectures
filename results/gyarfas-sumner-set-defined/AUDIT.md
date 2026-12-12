# Scope and checks for the set-defined theorem

[Proof](PROOF.md) · [Finite diagnostic](check.py) ·
[Problem thread](https://github.com/1337isnot1337/solved-conjectures/issues/320)

## Question

The primary source is Sarosh Adenwalla, Samuel Braunfeld, Tomáš Hons,
John Sylvester and Viktor Zamaraev, *Set-defined graph classes:
χ-boundedness meets tropical algebra*,
[arXiv:2607.23754v2, 20 November 2026](https://arxiv.org/abs/2607.23754v2).

* [Definition 1.1](https://arxiv.org/pdf/2607.23754v2#page=4)
  requires fixed dimension and a common Boolean function of the
  cross-equalities. The class can restrict which tuple sets occur.
  Section 2 relates this to equality-based labeling schemes.
* [The question following Conjecture 1.12](https://arxiv.org/pdf/2607.23754v2#page=8)
  asks about Gyárfás–Sumner for arbitrary set-defined classes. In
  [v1, 26 July](https://arxiv.org/pdf/2607.23754v1#page=7) this is
  the discussion following Conjecture 1.9. The authors establish the
  assertion for nearly full classes in v2 Corollary 1.6. In particular
  their proof allows drawing on other tuple sets present by fullness.
  Taking an induced-forest-free part of a full class need not preserve
  that hypothesis.
* The result here treats every finite tuple set individually. The
  constants work for every test and depend only on the dimension and
  excluded forest. This proves the hereditary class assertion because
  a missing forest in a hereditary class cannot occur as an induced
  subgraph of any member. Polynomial boundedness once χ-boundedness
  is known also follows from the source's Corollary 1.3. The proof
  here gives its own explicit polynomial.

The source authors proposed the problem. The new argument was developed
in the Cinna Davis repository in the
[12 December campaign](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7650392089).
The [first written outline](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7650447027)
records the finite proof. It draws on the idea of fixing labels in the
[November shift-subgraph proof](https://github.com/1337isnot1337/solved-conjectures/blob/fffbd411f9499503a0b8330db517ac3ca7af1160/research/gyarfas-sumner/finite-shift-unions.md).
The two arguments have different scopes.

The new result includes a union of any fixed number of induced shift
graphs, using concatenated pairs with fresh isolated pairs for missing
vertices. An arbitrary deletion of edges need not follow the equality
test used for that representation. The November theorem handles such
deletions. Conversely, in a general set-defined graph the labeled pairs
from a decomposition can have large fibers. The proof here uses the
full tuple test to choose interchangeable neighbors. It does not
settle arbitrary unions of shift-colorable graphs, the stronger
shift-witness conjecture in v2 Conjecture 1.11 or unrestricted
Gyárfás–Sumner.

The coordinate functions and diagonal-pattern coloring in the first
reduction are the source authors’ functional sets and discrete-clause
argument (Section 3.6, Lemmas 4.7–4.11 and Theorem 4.12).
The new steps use the smallest target closure in the actual tuple
family, a recursion that counts all newly determined coordinates, and
prediction and reconstruction to forbid chords with no fullness
assumption.

## Audit of the finite argument

Checked 12 December 2026. This is an author-side proof check, without
independent review or Lean. The [temporary owner exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
covers the independent review requirement.

1. **Test and initial colors.** Removing repeated coordinates works
   only after splitting by their equality partition. The remaining
   cross-equalities recover every entry of the original matrix inside
   one part. Within a fiber of a diagonal pattern, a maximal disjoint
   family is a clique, since labels internal to a tuple are distinct.
   The size of a covering list depends on the clique number. This is
   the only step paying a factor involving that number. Numbering is
   local to the fiber, which is enough to break a fixed pattern.
2. **Progress.** A dependency on a set of coordinate positions means
   an actual function on the current tuple projections. Restricting
   vertices preserves it. Pattern occurrence can only disappear. Thus
   a single strict increase of any closure, or loss of any pattern,
   pays for a recursive step. In particular the three-color argument
   in the functional case removes the chosen ordered pattern even if
   the same subgraph has other types of edges.
3. **Fibers.** The rich-fiber condition by itself would be insufficient.
   An outgoing edge of the selected pattern is also required. Its
   endpoint fixes all comparisons with the parent's labels at the
   determined positions of every other vertex in the fiber. The remaining
   labels can avoid all earlier values. In a failed layer, a selected
   edge ending at a rich fiber would certify retention of its source.
   In every poor fiber one fixed list, independent of the source,
   supplies a new determined coordinate after partitioning.
4. **No circular choices.** Closures, functions and the selected
   pattern are fixed on the current set before the nested layers are
   computed. The predicted labels of future children are known when
   their parent is selected. Only coordinate values on existing
   projections are used in reconstruction. Each forbidden label rules
   out at most one disjoint candidate and the strict cardinality
   inequality leaves a choice.
5. **Both orientations matter.** For a hypothetical unwanted edge, the
   later child shares only determined labels. Its earlier neighbor may
   predate its parent, in which case a single reconstruction suffices.
   Otherwise the neighbor was chosen after the parent's predictions
   became available. Both endpoints now share only determined labels.
   If they have different parents the later parent's fresh label
   contradicts one of the two reconstructions, regardless of the order
   of the branches. If they have one parent the shared pattern is
   diagonal. Root cases need no parent for the first vertex.
6. **Parameters.** The rank bound uses only the number of coordinate
   subsets and possible ordered patterns. The exponent uses the
   proper subsets, including the empty subset. The full diagonal
   cannot occur between distinct tuples. A forest embeds as an
   induced subgraph of a single tree by using fresh joining vertices.
   The proof applies also to dimension one and to constant coordinates.

## Finite test with two negative controls

Run `python3 check.py` from the directory of [the script](check.py),
using the standard library with assertions enabled. The 12 December
run examined 4,262 protected histories with two to six vertices.

The diagnostic specializes to tuples $`(a,b,c)`$, with
$`b_{\rm child}=a_{\rm parent}`$ and $`c=f(b)`$. The intended
parent edge has exactly that one match. The determined positions are
$`b,c`$. The checker generates every parent-before-child index tree in
this size range and label choices up to relabeling for this model.
It includes two modes, one admitting reconstruction of $`b`$ from
$`c`$ and one forbidding an edge sharing only position $`c`$ at an
endpoint. It tests the actual equality patterns at every non-parent
pair for a possible extra edge under these necessary conditions.
No such pair survived with both protections.

When one protection is removed, the following possible extra edges
survive, with vertices in placement order.

* Without reconstruction, a path with labels
  $`(0,1,2),(4,0,3),(5,4,1)`$ can acquire the first-to-last chord.
  The last label $`1`$ of the grandchild determines its second
  label $`4`$ in the injective mode.
* Without anticipation, take a root $`(0,1,2)`$, two children
  $`(4,0,3),(5,0,3)`$ and a child $`(6,4,5)`$ of the first.
  The second child and the last vertex share $`5`$. The first child's
  predicted label would already have excluded that choice.

These are checks of the placement rule in one model. The code does
not verify a universal chromatic bound or replace the proof.

## Bounded search for earlier solutions

The 12 December screen used the arXiv identifier and both versions,
author names, *set-defined graphs*, *set-defined classes*, *shift-colorable*,
*equality-based labeling*, *bounded factorization norm*, *stable graphs*,
*induced forests* and both accented and unaccented Gyárfás–Sumner.
The source's current PDF matched v2.

* Searches of both repository branches, open and closed issues and PRs
  found the narrower shift-graph arguments in issue 320. The published
  work using shifts for bipartization concerns an edge-deletion
  question. Neither proves this χ-bound. The November theorem used
  injectivity of constituent representations.
* I checked arXiv, DataCite including Zenodo, Figshare and Valency,
  Crossref, the author pages of [Sylvester](https://j-sylvester.github.io/)
  and [Zamaraev](https://www.victorzamaraev.com/publications/), and
  [Erdős 738 and its discussion](https://www.erdosproblems.com/forum/thread/738).
  The [general polylogarithmic estimate](https://arxiv.org/abs/2611.06699)
  depends on graph order. A [path-induced tree](https://arxiv.org/abs/2302.08922)
  allows unwanted edges between branches. [The domatic analogue](https://arxiv.org/abs/2606.02030)
  controls a different parameter.
* The two Semantic Scholar citations of the primary source were
  [model theory of Johnson graphs](https://arxiv.org/abs/2610.40054)
  and [a high-girth subgraph construction](https://arxiv.org/abs/2609.40192).
  The citation returned for the polylogarithmic result gave
  [a subpolynomial bound in the order](https://arxiv.org/abs/2611.41156).
  OpenAlex indicated the same counts but rate-limited listing requests.
  A separate Semantic Scholar bulk query also hit a rate limit.
  OpenCitations returned empty lists.
* Other checks included GitHub repository, issue and PR searches,
  the Mathlib and formal-conjectures trees, open-math-agents, Principia,
  Omega, ai-math-results, the Justin Sun prize, OpenAI's manuscript
  index, graph-theory-AI, count-ex-machina, open-problems-catalog,
  Hexagon, Palomar, mathdiscoveries, erdosproblemaday, aixiv, Wikipedia
  and indexed social posts. Nearby formal hits covered paths or
  radius-two trees. These checks included indices and targeted
  searches, without reading every proof body.

I found no previous resolution of the arbitrary set-defined case in
these sources. This is a bounded search and the proof is unrefereed.
