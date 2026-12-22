# Where to find existing Lean

Search here before starting a Lean verification. Large libraries now cover much of the background a proof in this collection needs, and reusing it is faster and safer than writing it again. When a search finds useful Lean in a place that is not listed, add the place.

This search is for supporting lemmas and definitions. The search for an earlier resolution of the target itself uses the [prior-art venues](prior-art-venues.md).

## Before writing a module

1. List what the proof depends on: each definition, each named theorem, and each long routine argument.
2. Search for every item, and for the full statement, in the order of the next section. Try surnames, the object's name and likely declaration names.
3. Open the matches. Read the definitions and the exact statement, not only the name or the docstring.
4. Record the queries, the matches with repository and commit, and the decision for each in the tracking issue. Record searches that found nothing too, so that nobody repeats them.
5. Write new Lean only for the items that are left.

## Sources

Sizes, licences and toolchains were read from the repositories on 22 December 2026. Check them again at the commit you use.

**Start here.**

- The shared package in [`lean/Conjectures`](../lean/Conjectures).
- Mathlib at the revision in [`lake-manifest.json`](../lean/lake-manifest.json), then current [Mathlib](https://github.com/leanprover-community/mathlib4). A lemma added after the pinned revision can be copied with credit. [Loogle](https://loogle.lean-lang.org/) searches by type and name, and [LeanSearch](https://leansearch.net/) by description.

**Large libraries.** All four are under Apache 2.0.

| Library | Lean files | Notes |
|---|---:|---|
| [TauCeti](https://github.com/TauCetiProject/TauCeti) | 79,809 | General mathematics written for reuse. Its [roadmaps](https://github.com/TauCetiProject/TauCetiRoadmap) list planned topics, which are not proofs. |
| [PaperLib](https://github.com/google-deepmind/formal-papers) | 43,580 | Background theory for formalized papers. The papers are in separate repositories by year, such as [2024](https://github.com/google-deepmind/formal-papers-2024). Some theorems are **axioms**, tagged `@[megatheorem]`, and results that use them are tagged `@[megatheorem_corollary]`. Neither can be used here. |
| [OpenAI's collection](https://github.com/openai/math) | 235,902 | The library is in `lean/OAI`. Its [catalogue](https://github.com/openai/math/blob/main/lean/formalization.yaml) links proofs to manuscripts. |
| [CSLib Frontier](https://github.com/cslib-community/cslib-frontier) | 25,241 | Computer science, with much graph theory, combinatorics and probability under `Foundations`. |

**Proof collections.**

- [Lean Pool](https://github.com/LeanPool/lean-pool) collects 589 finished projects on many subjects in one build, under Apache 2.0. Its rules allow no `sorry` and only the standard axioms. Search it by subject and by theorem name, for example for percolation, first-passage percolation or graph minors.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) for statements and definitions. Most of its theorems have no proof.
- [Open Math Agents](https://github.com/lefttosolve2/open-math-agents), [Principia Math](https://github.com/PrincipiaMathOrg/math-solutions) and the [Formalpedia export of Prove2Me](https://github.com/prove2me/formalpedia) for proofs of open problems.
- The repositories of [Axiom](https://github.com/AxiomMath), [Math Inc.](https://github.com/math-inc), [Plasma](https://github.com/plasma-ai) and [Formal Frontier](https://github.com/FormalFrontier).

**Projects on one subject.** Some are still in progress, so look for `sorry` in the files you need.

- Additive and extremal combinatorics: [LeanCamCombi](https://github.com/YaelDillies/LeanCamCombi), [LeanAPAP](https://github.com/YaelDillies/LeanAPAP), [PFR](https://github.com/teorth/pfr).
- Planar graphs and list coloring: [planar-list-colouring](https://github.com/jtraverso/planar-list-colouring).
- Distance graphs of the plane, rigidity of rotation averages and invariant means: [erdos-173](https://github.com/plasma-ai/erdos-173), which extends files of OpenAI’s collection.
- Real-rooted polynomials and interlacing: [RealRooted](https://github.com/PerAlexandersson/RealRooted).
- Analytic number theory: [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd).
- Harmonic analysis and probability: [Carleson](https://github.com/fpvandoorn/carleson), [Brownian motion](https://github.com/RemyDegenne/brownian-motion).
- [Reservoir](https://reservoir.lean-lang.org/) lists most other Lean packages.

## How to search

GitHub code search finds words in Lean files on every public repository. Use surnames and parts of declaration names. Descriptions in ordinary English find nothing. It allows 10 requests a minute for the whole account.

```bash
gh api -X GET search/code -f q='Thomassen choosable extension:lean' \
  -q '.items[] | "\(.repository.full_name) \(.path)"'
```

For the large libraries, download only the list of files and read single files when needed. This does not use the API limit.

```bash
git clone --depth 1 --filter=blob:none --no-checkout https://github.com/TauCetiProject/TauCeti
git -C TauCeti ls-tree -r --name-only HEAD | grep -i moorebound
git -C TauCeti show HEAD:TauCeti/Combinatorics/SimpleGraph/MooreBound.lean
```

To search inside files, check out one folder first. Running `git grep` on the clone above downloads every file separately and is very slow.

```bash
git -C TauCeti sparse-checkout set --no-cone '/TauCeti/Combinatorics/'
git -C TauCeti checkout -q HEAD
grep -rnE '^theorem .*moore' -i TauCeti/TauCeti/Combinatorics
```

## Reusing what you find

- **Licence.** Copy code only under a licence that allows it, such as Apache 2.0, MIT or CC BY. A public repository without a licence does not allow copying. In that case use the published mathematics, credit it, and write the Lean yourself without the author's file.
- **Statement.** Compare the definitions with the ones here. A theorem with the right name can have extra hypotheses or a weaker conclusion.
- **Axioms.** Run `#print axioms` on the declaration you need. Only `propext`, `Classical.choice` and `Quot.sound` are allowed, so `sorry`, `native_decide` and declared axioms rule a proof out.
- **Amount.** Copy the declarations you need and what they depend on, not the whole library. Adapt them to the pinned toolchain in new modules under `lean/Conjectures`. Do not add a dependency to the package.
- **Size.** If the part you need is too large for `main`, link the external proof at a fixed commit and state its scope. It does not change the status of the result here.
- **Credit.** Start each copied module with the author, the licence, and a link to the source file at its commit, and say what changed. Keep a copy of the licence as `lean/LICENSE-<source>`, and any notice as `lean/NOTICE-<source>`. Name the source on the result page.
- **Checks.** Copied modules go through the same build, axiom audit and kernel replay as every other module.

Reuse covers the supporting parts of an original result of this collection. It does not open a campaign to port proofs of results that others resolved first.
