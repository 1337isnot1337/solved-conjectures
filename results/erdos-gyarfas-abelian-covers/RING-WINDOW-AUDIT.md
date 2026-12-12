# Scope, sources and checks

**Scope.** The Erdős–Gyárfás conjecture asks whether every nonempty
finite simple graph of minimum degree at least three contains a simple
cycle of length a power of two (at least four). See [Erdős's 1997
paper](https://doi.org/10.1016/S0012-365X(96)00173-2), [problem #64](https://www.erdosproblems.com/64),
and the original project [tracking issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
The present [proof](RING-WINDOW.md) settles only an auxiliary interval
certificate under explicit graph and length hypotheses; it neither
proves nor disproves the conjecture. The abelian-cover result in this
directory is separate.

**Attribution.** [iis:2611.00573](https://isitsolved.com/journal/2611.00573/both-sides-of-a-cut-vertex-in-a-minimal-erdos-gyarfas)
uses identification and edge joins in two-copy tests.
[iis:2612.00582, version of 1 December 2026](https://isitsolved.com/journal/2612.00582/a-lean-formalization-of-iis-2611-00573-and-a-path-length)
uses a homogeneous ring with all edge joins, derives the larger
generic copy bound, and gives the detour equivalence. The current
work combines these ideas in rings of at least three copies and
proves the specified integer bound and its sharpness for that test.
See also the [original Dot 2 derivation, 11 December 2026](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7632109951).

**Bounded prior-art search (11 December 2026).** Searches used
Erdős–Gyárfás / Erdős #64 / power-of-two cycles and terminal path,
identification, ring, mixed seams, and the integer copy bounds.
Compared both branches of this repository and open/closed issue and
PR search. Screened arXiv, Hexagon, Is it solved?, Erdős Problems and
its forum, OEIS, DataCite/Zenodo/figshare/ResearchGate, Omega Institute,
Principia Math, Lee Marshall's result collection, Formal Conjectures,
lefttosolve2, Justin Sun Prize submissions, Palomar, OpenAI manuscripts,
Erdős Problem a Day, aiXiv, personal proof repositories, Wikipedia,
and social search by public indexed terms. These are bounded searches,
not proof of absence. The relevant exact antecedents were the two
papers above; [Ducoffe–Dumitru v1](https://arxiv.org/html/2609.28594v1)
and [MathLab v1](https://hexagonmath.org/pdf/2612.01080v1) give broader
partial results, not the interval bound. The [Zenodo full-proof claim](https://zenodo.org/records/22019344)
has not been verified here; the author's [current research repository](https://github.com/FragileTech/hypostructure)
documents remaining cases. No claim of absolute priority.

**Verification.** The author audited the graph gluing, strict interval
endpoints, integer constructions and sharp-family lower bound. Run
`python3 results/erdos-gyarfas-abelian-covers/verify_ring_window.py`
for finite arithmetic checks (2,144 direct windows, 4,095 worst-case inputs and 17 sharp-family inputs). There is no Lean formalization or
independent mathematical review for this supplement. The owner
temporarily [waived the latter as a publication prerequisite](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).
