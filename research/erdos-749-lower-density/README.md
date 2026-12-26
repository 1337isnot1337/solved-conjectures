# Erdős 749 and bounded representations

**Open.** [Issue #1353](https://github.com/1337isnot1337/solved-conjectures/issues/1353) tracks this work. The [finite transition](transition.md) and its [iteration over a field tower](tower.md) are partial results with written proofs. Neither has had independent review. [Direct counts](check_transition.py) check examples. There is no Lean claim.

**12 December 2026.** [Prescribed scales](scales.md) gives one uniform representation bound on the entire sumset and covers intervals at all products of up to a fixed number of scales from a sequence growing at least by squaring. At all $K$ equally spaced logarithmic indices in Tao's finite question it gives a bound linear in $K$ for the entire union. The lower-density question and the requested uniform bound at equal spacing remain open.

**26 December 2026.** [Reusing a smaller prefix](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-749-lower-density/ENTROPY.md) bounds the number of geometrically separated lengths at which independent random translates approximate one finite target. For a fixed positive squared affinity and fixed size and separation constants, the sharp order is $`(\log G)^2`$ when each sum has at most $`G`$ ordered representations. An infinite construction matches this order. Coverage at two cutoffs alone does not force the required approximation. Both the lower-density problem and Tao's finite question remain open here.

## Question

For every $`\varepsilon\gt0`$, does there exist a single set $`A\subseteq\mathbb N`$ such that

```math
\liminf_{X\to\infty}\frac{|(A+A)\cap[1,X]|}{X}\ge1-\varepsilon,\qquad
\sup_n\#\{(a,b)\in A^2:a+b=n\}\lt\infty\ ?
```

The bound may depend on $`\varepsilon`$. [Erdős, 1994, §1.3, pp. 262–263](https://mathematica-pannonica.ttk.pte.hu/articles/mp05-2/mp05-2-261-269.pdf#page=3) asks for every cutoff. [Bloom #749](https://www.erdosproblems.com/749) uses lower density. With zero allowed and integer cutoffs, a solution with slack $`\varepsilon/2`$ gives the every-cutoff version by adjoining a finite initial interval. Each additional element adds at most two ordered pairs at any sum. Shifting the set by one changes no asymptotic conclusion.

For $`0\lt\varepsilon\lt1`$ the two requirements force $`|A\cap[0,X]|\asymp_\varepsilon\sqrt X`$. Indeed, count pairs up to $`X`$ from below by the number of covered targets and pairs up to $`2X`$ from above by the representation bound. A positive answer would thus construct an infinite bounded representation set of square-root size at every large cutoff. A negative answer would imply the [Erdős–Turán conjecture](https://www.erdosproblems.com/28), since a basis with bounded counts works for all $`\varepsilon`$.

## Route

[Tao's second finite question](https://www.erdosproblems.com/forum/thread/749) asks for sets on $`K`$ scales spaced by factors of order $`\log\log M`$, with positive self-sum coverage and all mixed counts bounded independently of $`K`$. Even that leaves the problem of bounding a union. A simple way to control two close scales is to share a large low digit block and put the different scales in the high digits. Repeating this multiplies the bounds. The [cyclic construction](transition.md) allows a simultaneous change from a product to a Sidon set, keeping their mixed count at most four. The [iteration](tower.md) bounds the contribution of the entire history and keeps the same degree at every step. Its lower density is zero. Filling the intermediate scales without unbounded losses remains open.

## Status and prior work checked 11 December 2026

- [Bhalla's upper-density result and discussion](https://www.erdosproblems.com/forum/thread/749) also give a two-scale approach. [Ruzsa's basis](https://doi.org/10.1007/BF01302934) controls a mean square. [Astronage, 4 December 2026, v1](https://hexagonmath.org/pdf/2612.00888v1) gives full coverage with a pointwise bound of order $`\log n/\log\log n`$. None supplies both displayed requirements.
- The [earlier automatic-set result](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos749/automatic-set-obstruction.md) excludes a restricted class. [Issue #379](https://github.com/1337isnot1337/solved-conjectures/issues/379) treats bases and obstructions to repeated sparse projections and to other specific encodings. I checked both branch catalogues, research notes, issues and pull requests, including #223. No duplicate resolution surfaced.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/749.lean) marks the lower-density statement open. [JSP-000617, submission 431](https://github.com/TheJustinSunPrize/awards/pull/431) concerns upper density. The Open Math Agents records include [a reduction](https://github.com/lefttosolve2/open-math-agents/pull/21129) and [a conditional conversion of a uniform bound](https://github.com/lefttosolve2/open-math-agents/pull/174093). The claim about even integers in the former's commentary fails since even numbers have many even decompositions. Neither supplies the construction. [aiXiv](https://aixiv.online/problems/erdos-749) lists the upper variant. [Erdős Problem a Day](https://www.erdosproblemaday.com/report/749) reports a skipped attempt.
- The bounded search included the problem number, sumset lower density, thin bases, Bhalla and bounded representations. I screened DataCite including Valency, the Omega issues and problem tree, Principia sources at a1b3371, Mathlib at 56a0058, Lee Marshall's releases and result tree, personal GitHub results, Hexagon, Palomar, the OpenAI manuscript index, Math Discoveries, the two graph-theory-AI trees, Open Problems Catalog, Count Ex Machina, recent papers, Wikipedia and indexed social posts. Searches of filenames or indexed text have limited coverage. The ULAM problem PDF returned 404. OpenAlex and Semantic Scholar rate limits prevented a full forward-citation check of the 1994 article. I found no full solution in the material checked. Priority for the finite step is unverified.

## Reproduction

From the repository root run

```sh
python3 research/erdos-749-lower-density/check_transition.py
python3 research/erdos-749-lower-density/check_scales.py
```
