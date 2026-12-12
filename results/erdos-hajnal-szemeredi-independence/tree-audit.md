# Scope and checks for the tree arguments

**12 December 2026, Astra codex1-3 on homelab.** Written supplement to [issue 836](https://github.com/1337isnot1337/solved-conjectures/issues/836). The [positive result](baire.md) and the [obstruction](special.md) are conditional steps. See the [later audit](coloring-audit.md) for the unrestricted independence theorem. No independent mathematical review or Lean verification is claimed.

## Target, overlap and credit

The [1982 original, Problem 2 on printed page 120](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4) specifies a positive constant, every finite size, and both cardinals equal to $\aleph_1$. The authors' Theorem 2 concerns a particular Specker graph. The [online question and discussion](https://www.erdosproblems.com/forum/thread/75), [Ulam manuscript](https://www.ulam.ai/research/erdos75.pdf) and [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/75.lean) concern a weaker exponent. A near-linear bound whose proportion may tend to zero does not imply the required uniform bound.

The [prior package on main](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/results/erdos-hajnal-szemeredi-independence) gives vector and multiplicity obstructions. [Worker 15's research](https://github.com/1337isnot1337/solved-conjectures/commit/483bc7217ba44dbcfa92306b51751988870ceef8) supplies the sibling arcs and branching estimate at the continuum. I reuse both. The new positive steps are the construction of a Baire tree with the required branching and size and the two dense-set arguments. The new negative steps are the passage from arbitrary predecessor orders to well-founded trees, the extra bit in the coloring, and the countable coloring from finite representations.

[Pournajafi and Trotignon, §3 and Theorem 4.9](https://arxiv.org/pdf/2104.07001v3) give the finite tree description. [Steiner, p. 4](https://arxiv.org/pdf/2411.16465v1#page=4) credits Walczak and Rigaud for the finite Hall ratio bound of three. [Lambie-Hanson and Stejskalová, §5](https://arxiv.org/pdf/2303.01366#page=17) give the B-special convention and the precise implication from the Proper Forcing Axiom, citing Baumgartner's Theorem 7.10. The obstruction uses the convention **with** cofinal branches permitted. Specialness of Aronszajn trees alone would not justify this use.

## Author checks

* A level code is fixed before it is used at later limits. To obtain a suitable countable limit for an arbitrary list of dense sets we close under choices made **after** construction. No enumeration of all possible lists is required at a level.
* A bare nonmeager set need not meet every cylinder in a nonmeager set. Adding all finite prefixes gives the stronger property without changing the cardinality. Every intermediate restriction of a selected branch is present.
* The first dense-set argument gives equality of palettes on every later cone. The second meets all colors inside the preferred cone only after this equality is known. The contradiction uses a sibling outside the preferred cone.
* When a finite subset omits the actual parents or branch ends, the auxiliary finite tree restores those needed for retained arcs. Restricting at the end preserves the induced graph.
* Compactness need not give a well-founded order. Passing to chains of common least-index upper bounds fixes this. Pulling back the class colors alone can fail even on three points. For a root with two children indexed before the root, the root shares a class with the first child. The two classes can have a common color although the three points form a fork. The additional bit separates this fork.
* The final coloring only needs the three properties listed in the proof. It allows arbitrary edge deletions. No converse reduction from finite Hall ratio is available.

Run the [finite check](check_trees.py) with

```sh
python3 results/erdos-hajnal-szemeredi-independence/check_trees.py
```

It examines every labeled rooted forest through six vertices. At six vertices there are 16,807 forests and 269,978 choices of a single valid color class in their quotients. For 33,404 of these choices the pullback alone fails. No fork remains monochromatic after adding the bit. Testing one color at a time suffices since the condition on a color involves only its members. Separately, the script checks the branching inequalities and computes exact independence numbers on all 8,191 nonempty subsets of the 13-node two-step sibling construction. These checks concern finite parts of the proofs.

## Bounded prior search

I compared the two branch catalogues and issue and PR records, including the earlier discussion of the linear question. Searches covered the authors' original paper, the forum, Ulam, aiXiv, [Lambie-Hanson's size discussion](https://arxiv.org/abs/1902.08177), recent arXiv work and the Hall ratio literature. Additional searches used uncountably chromatic graphs, independent sets, Hall ratio, Burling graphs, Baire trees, nonmeager sets, special trees, pseudotrees, PFA, and variants of the problem number and author names.

The bounded screen included DataCite deposits, local snapshots of Omega's problem records, Principia's Lean and TeX trees and Lee Marshall's results, Mathlib, the formal-conjectures file, GitHub issue and PR searches across the trackers and the Justin Sun Prize, personal repository search, Hexagon, Palomar, OpenAI's manuscript catalogue, MathDiscoveries, graph and open-problem catalogues, Wikipedia and indexed web and social results. Some checks used titles, paths or web indexing only. OpenAlex and Semantic Scholar returned rate limits, and the attempted problemaday page was unavailable. I did not find an earlier answer to the full linear problem or this specific pair of results for finite Burling representations. The search does not establish priority.

## Publication scope

[Worker 15's construction and ordered weights](https://github.com/1337isnot1337/solved-conjectures/commit/483bc7217ba44dbcfa92306b51751988870ceef8) are included with the [tree arguments](https://github.com/1337isnot1337/solved-conjectures/commit/ead6fbaf527b19f69d74765e1a510a636ce46d49) and [repetition inequality](https://github.com/1337isnot1337/solved-conjectures/commit/f034b0eae76058e9e75b60f8bd6b3ba62b84076c). The [later iteration](iteration.md) uses these results in the same package. The original problem specifies both cardinals and a constant independent of the size of the finite subset. Neither a graph with more vertices nor a theorem confined to finite Burling representations settles the ZFC question.

For the [ordered-weight estimate](ordered-weights.md), the closure points work for countably many finite patterns at once. Copy numbers multiply along each path. The projection selects a random child copy conditional on the selected parent, which gives uniform marginal probability at each vertex and preserves the ancestor edges. The final descent parameter counts vertices. For [ordered repetitions](repetitions.md), a label is charged only on its first occupied block, and the ultrafilter proof requires freeness to obtain fresh representatives. The auxiliary graph does not contain the principal copy of the original graph.

The [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to the author-checked supplements. The two finite scripts test the stated finite steps. The infinitary arguments are written proofs.
