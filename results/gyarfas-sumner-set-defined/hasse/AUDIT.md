# Hasse diagrams, scope and checks

[Proof](PROOF.md) · [Finite diagnostics](check.py) ·
[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/320)

## Exact statement and priority

Davies and Yuditsky ask in [Problem 4.3, page 45](https://igt.centre-mersenne.org/item/10.5802/igt.17.pdf#page=9)
of *Polynomial Gyárfás–Sumner conjecture for graphs of bounded
boxicity* whether Gyárfás–Sumner holds for Hasse diagrams, and also
for disjointness graphs of plane strings. The first question is
[Problem 10 in the preprint](https://arxiv.org/pdf/2407.16882v1#page=7).
A Hasse diagram is triangle-free, so one seeks a constant for each
excluded induced tree.

The theorem forces the comb or the ladder, both with arbitrarily long
prescribed rails. It settles the tree question on Hasse diagrams for
paths with a single added leaf at each of any nonconsecutive positions.
For example, the number of branch vertices can grow without bound,
even when every gap between successive branch vertices is two. We
give no bound for an arbitrary excluded tree, no result for all
string-disjointness graphs and no quantitative estimate for the
constant. A ladder cannot simply be treated as an induced comb with
all its rungs retained.

The [12 December outline](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7656329225)
and this argument are repository work by OpenAI Codex and Cinna Davis.
The proof uses [Cinna Davis's earlier shift result](https://github.com/1337isnot1337/solved-conjectures/blob/fffbd411f9499503a0b8330db517ac3ca7af1160/research/gyarfas-sumner/finite-shift-unions.md).
The earlier [Hasse path count](https://github.com/1337isnot1337/solved-conjectures/blob/acafe6f3cfd7c4aa0a5b323701dd020ff764e916/research/gyarfas-sumner/general/README.md)
handles arbitrary trees under a multiplicity restriction. Here there
is no such restriction. A height-two poset already realizes arbitrarily
large half-graphs, so the edge-stable result by itself does not apply
to all Hasse diagrams.

## Bounded search on 12 December 2026

I compared the catalogue on both branches, including the merged
shift package, research on Hasse diagrams, the cover-graph result on
word representation, and open and closed issue and PR matches.
Searches used the authors, the journal and preprint identifiers,
Hasse diagrams, cover graphs, triangle-free word-representable graphs,
induced caterpillars, combs, hairy paths and ladders. The
[general search](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7655185868)
and the [earlier venue screen](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7651351883)
were supplemented by arXiv and citation searches, DataCite, Hexagon,
Palomar, OpenAI's manuscripts, Omega, Principia, formal-conjectures
and web searches including author and proof pages. Some OpenAlex
queries were rate-limited and one journal citation lookup failed.
I found no earlier proof of this family of cases.

* [Suk and Tomon](https://arxiv.org/abs/2001.09901) construct Hasse
  diagrams with large chromatic number. An order-dependent bound
  cannot answer this question.
* The [survey, Section 3](https://arxiv.org/abs/1812.07500) describes
  several families known to be χ-bounding. Subdivided stars and
  fixed-radius cases do not cover the family here.
* The [polylogarithmic theorem](https://arxiv.org/abs/2611.06699)
  still allows growth with graph order. The
  [rainbow path theorem, survey Section 4](https://arxiv.org/abs/1812.07500)
  does not supply private leaves.

## Author-side audit

1. The ultrafilter on arcs must avoid each entire proposed system
   of labels. For any finite list, covering all arcs on a large
   vertex set would contradict the finite shift-union theorem.
   This uses its arbitrary edge-deletion clause.
2. The first choice in a nested list is the outermost quantifier.
   The vertex comes last. This gives the subword identity and
   allows the future functions to be fixed **before** the past.
   Only finite windows are required.
3. The private vertices are chosen by a function of their own
   windows. The second list can have several positive step sizes.
   One repeated step suffices. Its proper multiples cannot be
   chords by the cover condition.
4. An element of a crossing set has one incoming and one outgoing
   contact with the spine. The two contacts straddle the specified
   position strictly. At the next cut an old element can leave and
   a new element can enter. The displayed union identity includes
   exactly these changes.
5. In any
   topological order the last differing vertex in the labels is
   a successor. Equal pairs would determine identical neighborhoods,
   ruled out by vertex criticality.

Run `python3 check.py` in this directory with assertions enabled.
The script checks 2,233 incidence patterns for the cut identities
and 167 step patterns through rail length ten. These finite checks
do not establish the ultrafilter argument. This is a written proof
with author checks only. It has no independent review or Lean
verification. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
applies.
