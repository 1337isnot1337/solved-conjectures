from pathlib import Path
import subprocess, sys
from importlib.metadata import version

slug='erdos-901-property-b'
title='Erdős–Lovász Property B problem'
out=Path('results')/slug
out.mkdir(exist_ok=True)
new='f092c9aabd55fa2b724046d111af5fb0575d4715'
old='ceab9041f96d1ce25b7a5de2c4657a323e0d5bd6'
url='https://github.com/1337isnot1337/solved-conjectures/blob/'+old+'/research/'+slug+'/'
def read(name):
    return subprocess.check_output(['git','show',new+':research/'+slug+'/'+name],text=True)
def before(name,anchor,chunk):
    p=Path(name)
    data=p.read_text()
    assert data.count(anchor)==1, anchor
    p.write_text(data.replace(anchor,chunk+anchor))
proof=read('CODEGREES.md')
proof=proof.replace('](CONTACTS.md)',']('+url+'CONTACTS.md)').replace('](PROOF.md#',']('+url+'PROOF.md#')
(out/'CODEGREES.md').write_text(proof)
(out/'check_codegrees.py').write_text(read('check_codegrees.py'))
(out/'README.md').write_text(r'''# Erdős–Lovász Property B problem

**Partial result.** A small obstruction to two-coloring must contain a large family in which every edge has many vertices that occur together in exponentially many other edges. The theorem gives a uniform guarantee for **all** subsets of a specified size among those vertices.

**Lean status:** none.

[Proof](CODEGREES.md) · [Sources and audit](AUDIT.md) · [Finite checks](check_codegrees.py) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

## The question

[Erdős Problem 901](https://www.erdosproblems.com/901) asks for the order of the minimum number $m(n)$ of edges in an $n$-uniform hypergraph of chromatic number three. This is also the minimum for failure of Property B, the existence of a coloring with two colors in which no edge is monochromatic. Indeed in an edge-minimal obstruction one can delete an edge, two-color the remainder and use a third color on one vertex of the deleted edge, for $`n\ge2`$.

[Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) suggested order $`n2^n`$. The structural result below leaves this question open.

## What the theorem forces

Suppose a family without Property B has at most $`2^n n^\alpha`$ edges for fixed $`\alpha\ge0`$. Fix $`0\lt\beta\lt1`$ and set $`a=1/(2-\beta)`$. For all sufficiently large $n$ there is a subfamily $J$ with at least $`2^n/(1024 n^a)`$ edges. In each edge of $J$ we can choose $`\lfloor\beta n\rfloor`$ vertices such that every $`\lfloor cn/\log_2 n\rfloor`$ of the chosen vertices occur together in at least

```math
 2^{(1-\beta-c(\alpha+a)-o(1))n}
```

edges of $J$. Here $c$ is any fixed positive constant below $`(1-\beta)/(\alpha+a)`$. The [ordered statement](CODEGREES.md#a-finite-form-with-ordered-prefixes) controls every prefix of the chosen list.

For example, if $`|H|\le n2^n`$, take $`\beta=1/2`$ and $`c=1/5`$. Every subset of the indicated size in a chosen half-edge then lies in at least $`2^{(1/6-o(1))n}`$ edges of $J$.

The proof deletes edges without the required internal degrees, then colors vertices with high conditional loads. Counting a witness at the step revealing its last vertex controls how much weight the discarded edges can have. A random ordering and the local lemma complete the coloring if the surviving family is too small.

If you use the result, please credit the authors of the original problem and Cinna Davis’s project, and cite [itsdavis.com](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/CODEGREES.md). For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
'''.replace('in a chosen half-edge','among the chosen vertices'))
(out/'AUDIT.md').write_text(r'''# Internal codegrees and Property B — sources and audit

**12 December 2026.** Author checks by Astra for Cinna Davis’s project. The [research version](https://github.com/1337isnot1337/solved-conjectures/blob/f092c9aabd55fa2b724046d111af5fb0575d4715/research/erdos-901-property-b/CODEGREES.md) and its [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1607) record the scope. No independent mathematical review, refereeing or Lean verification is claimed. The [owner’s temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies.

## Source and comparison

The original quantity is $`m_2(r)`$ in [Erdős and Lovász, *Problems and results on 3-chromatic hypergraphs and some related questions*, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2). We use $n$ for $r$. The hypothesis concerns the number of edges of an arbitrary uniform family. We obtain a necessary condition, leaving the order of $m(n)$ open. The classical bounds are

```math
 2^n\sqrt{n/\log n}\ll m(n)\ll n^2 2^n.
```

See [Radhakrishnan and Srinivasan](https://doi.org/10.1002/%28SICI%291098-2418%28200001%2916%3A1%3C4%3A%3AAID-RSA2%3E3.0.CO%3B2-2) and the [survey of bounds and order argument in Grill and Linzmayer, Section 2](https://arxiv.org/pdf/2403.05674#page=3). The coloring step adapts [Cherkashin and Kozik](https://arxiv.org/abs/1310.1368).

* [Ferber and Shapira, Proposition 1.1](https://arxiv.org/pdf/1903.04968#page=1) count pairs meeting once. The [earlier project argument](https://github.com/1337isnot1337/solved-conjectures/blob/ceab9041f96d1ce25b7a5de2c4657a323e0d5bd6/research/erdos-901-property-b/CONTACTS.md) locates intersecting neighbors with disjoint contacts. The new theorem controls every small subset in a linear-sized prefix of each retained edge.
* [Kostochka and Kumbhat, (4)](https://kostochk.web.illinois.edu/docs/2012/rsa09k.pdf#page=3) give lower bounds with a fixed maximum intersection. [Akhmejanova and Shabanov](https://arxiv.org/abs/1909.00448) give an edge-degree theorem with a uniformity threshold depending on the intersection bound. The new sizes grow on the scale $`n/\log n`$ and the codegrees are internal to the selected family.
* The [search record](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-7649493747) covers the original question, recent papers, theorem collections and prior repository work. Additional searches covered bounded intersections, partial Steiner systems, high codegrees and non-two-colorable families. Neither the distinct transfinite problem in [Komjáth’s entry](../komjath-property-b/) nor the directed hypergraph question in [issue 1750](https://github.com/1337isnot1337/solved-conjectures/issues/1750) addresses this extremal quantity. The bounded search found no equivalent statement. Priority remains subject to further literature evidence.

## Checks of the proof

1. The first deletion witnessing a low degree at $T$ bounds all such deletions for that prefix length. The exposed order can be chosen after the deletion process.
2. At the last reveal of a proposed witness, both membership and the count of exposed positions are known. Conditional expectation thus applies even if later choices depend on the colors. Charging each signed copy at most $k$ times bounds the exposure cap without independence of selected vertices.
3. For unequal lengths the paired factors in the rank integral are at most one. The unmatched factors cost at most $`n^{a\beta}`$. The identity $`a(2-\beta)=1`$ makes each of the two long-event load terms of order at most $1/n$. Short events use a single bound on their total probability.
4. A conflict of first and last requests requires a unique common vertex. The argument permits repeated residual sets. Any surviving empty constraint would already violate the short-weight bound.
5. [The finite checks](check_codegrees.py) retain 18 of 22 edges with illustrative small thresholds. All 256 underlying colorings for each of three stopping rules give nine distinct exposure paths. The shortest cap selects no witnesses, while the full cap gives positive witness weight. The checks compare expected charges and conditional weights and evaluate 147 rank integrals by a second count. They do not decide the asymptotic statement.
''')
before('README.md','- [Erdős’s four-cycle threshold conjecture]',r'''- [Erdős–Lovász Property B problem](results/erdos-901-property-b/). If a non-two-colorable $n$-uniform family has at most $`2^n`$ times a fixed power of $n$ edges, a large subfamily has a linear-sized set in every edge whose subsets of size $`\lfloor cn/\log_2 n\rfloor`$ all occur in exponentially many of its edges, for small fixed $c>0$.
''')
before('CONTENTS.md','- **Erdős’s four-cycle threshold conjecture.',r'''- **Erdős–Lovász Property B problem (partial).** For fixed $`\alpha\ge0`$, any non-two-colorable $n$-uniform family of at most $`2^n n^\alpha`$ edges contains two edges meeting in at least $`(1/(\alpha+1/2)-o(1))n/\log_2 n`$ vertices. The stronger theorem forces exponential codegrees on every small subset of ordered prefixes inside a common subfamily. The minimum size remains open. [Proof, sources and checks](results/erdos-901-property-b/).
''')
before('docs/lean-status.md',"| Nuttall's conjecture |",'''| Erdős–Lovász Property B problem | Not formalized | [Written structural theorem](../results/erdos-901-property-b/) with finite checks of the exposure and rank arguments. The unrestricted minimum is open. |
''')
before('docs/verification.md',"## Komjáth’s stable-core reduction",'''## Erdős–Lovász Property B problem

Run `python3 results/erdos-901-property-b/check_codegrees.py`. It checks the deletion and adaptive exposure argument on an eight-vertex example and compares two exact computations of the rank integral. The [proof](../results/erdos-901-property-b/CODEGREES.md) establishes the asymptotic codegree theorem. [Scope and sources](../results/erdos-901-property-b/AUDIT.md) record the limits of the finite checks.

''')
before('.github/workflows/verify.yml','      - name: Check the protected recoloring step', '''      - name: Check Property B codegrees and rank integrals
        run: python3 results/erdos-901-property-b/check_codegrees.py
''')
before('scripts/build_site.py','    "frankl-generator-families": "Combinatorics",','    "erdos-901-property-b": "Combinatorics",\n')
before('scripts/build_site.py','    "Soukup’s complementary graph product problem":','    "Erdős–Lovász Property B problem": "erdos-901-property-b",\n')
before('site/search-aliases.json','  "erdos-23-vega":','  "erdos-901-property-b": ["Erdős Problem 901", "Erdos 901", "Erdos Lovasz", "property B", "non-two-colorable hypergraphs", "internal codegrees", "partial Steiner systems"],\n')
before('HISTORY.md','## 12 December 2026 — Matched clusters', '''## 12 December 2026 — Internal codegrees for Property B

Added a [partial result for Erdős 901](results/erdos-901-property-b/) on large intersections in small obstructions to two-coloring. The theorem forces exponential codegrees for all small subsets of a linear-sized set in each retained edge. The minimum number of edges remains open.

''')
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results
oldrows=parse_results(subprocess.check_output(['git','show','origin/main:README.md'],text=True))
assert oldrows==parse_results(Path('README.md').read_text())
print(len(oldrows),'ranked rows unchanged')

