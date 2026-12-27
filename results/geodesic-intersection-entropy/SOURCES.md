# Scope and prior work on entropy with bounded self-intersection

OpenAI Codex and Cinna Davis

## Original question

[Hugo Parlier, *Counting curves with bounded intersection*](https://arxiv.org/abs/2610.32723) appeared on 23 October 2026. On 27 December 2026 arXiv still listed only version 1. [Page 4](https://arxiv.org/pdf/2610.32723v1#page=4) asks whether the limit of $`h_X(\epsilon)/\sqrt\epsilon`$ exists as $`\epsilon\to0^+`$ and, if so, whether it equals the lower bound from Proposition 5.2. [Page 27](https://arxiv.org/pdf/2610.32723v1#page=27) asks for its existence and value. The [definitions](https://arxiv.org/pdf/2610.32723v1#page=6) use oriented multicurves with primitive, essential, nonperipheral, distinct components, never containing a curve together with its reverse. Self-intersection means $`\tfrac12 i(\Gamma,\Gamma)`$.

[Corollary 5.1](https://arxiv.org/pdf/2610.32723v1#page=25) gives $`h_X(\epsilon)\le2\pi\sqrt{q\epsilon}`$ with geodesic boundary and $`2\pi\sqrt{(q+1)\epsilon}`$ for closed surfaces. [Proposition 5.2](https://arxiv.org/pdf/2610.32723v1#page=26) gives $`h_X(\epsilon)\ge\min\{1,\pi\sqrt{2q\epsilon}\}`$ for closed surfaces. The last display of its proof omits the factor $`\pi`$. The statement, the value $`\kappa=1/(2\pi^2q)`$ used in the proof, and page 4 all agree on $`\pi\sqrt{2q}`$. The source states no lower bound for surfaces with cusps or boundary. We prove one with the same constant.

## What is used

* The binary words, their decoding and the charge of inversions to crossings come from [Parlier, §3](https://arxiv.org/pdf/2610.32723v1#page=10). The new steps are the independent directions and sheets for short pieces, the reassembly data, and the treatment of long windings.
* The [upper bound for sparse systems of simple curves](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sparse-curve-systems/UPPER.md) in this collection orients whole simple curves at random. That step fails when two branches of one curve cross each other, which is the case treated here.
* The lower rate uses Huber's prime geodesic theorem and Lalley's concentration theorem in the form recalled by [Aougab and Souto](https://arxiv.org/pdf/1606.06067v1#page=4).
* The current inequality uses weak periodic closing and entropy density from [Constantine, Lafont and Thompson](https://arxiv.org/pdf/1606.06253#page=2).

## Related results

* [Torkaman, Theorem 1.1](https://arxiv.org/pdf/2604.05174#page=2) bounds the entropy of an ergodic current of length one by a constant times $`\sqrt{i}\,\lvert\log(b_X/\sqrt i)\rvert`$ with $`i=i(C,C)`$. The constant $`b_X`$ depends on the systole. Page 4 asks whether ergodicity can be dropped, and specifically whether $`i(C_n,C_n)\to0`$ forces $`h_X(C_n)\to0`$. The qualitative statement follows from upper semicontinuity of entropy, compactness of the length-one currents, continuity of $`i`$, and the known fact that currents with $`i(C,C)=0`$ have zero entropy. We do not claim that part as new. The inequality with sharp constant and no logarithm is the new content.
* [Aougab and Souto, Conjecture 1](https://arxiv.org/pdf/1606.06067v1#page=15) concerns mapping class group orbits with no length bound. It is a different count. A [separate entry](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/curve-type-growth/README.md) proves it.
* [Basmajian and Parlier](https://arxiv.org/abs/2608.20143) study entropies of subsurfaces, and [their topological version of Huber's theorem](https://arxiv.org/abs/2609.02274) counts types of curves by length alone. [Sapir](https://arxiv.org/abs/1602.09093) bounds the number of orbits with a given self-intersection. [Dozier and Sapir](https://arxiv.org/abs/2304.07938) count geodesics on expanding surfaces. None of these gives the constant here.
* [Chas and Lalley](https://arxiv.org/abs/1012.0580) and [Lalley](https://arxiv.org/abs/1111.2060) describe the self-intersection numbers of typical curves. That gives the lower bound but no upper bound for the atypical curves with few crossings.

## Search on 27 December 2026 UTC

Web searches used the paper titles, the authors, the exact constant, self-intersection with entropy, geodesic currents, and counts of closed geodesics or curve types with bounded self-intersection. The 25 most recent arXiv abstracts with "self-intersection" and "geodesics" contained no later work on this question. DataCite records created since 1 April 2026 were searched for self-intersection of geodesics with entropy or counting (three results) and for geodesic currents with entropy (four results). The only relevant one was Torkaman's paper. The Zenodo and Crossref searches gave nothing relevant.

GitHub issue and pull-request searches covered this repository, the Omega Institute tracker and formal-conjectures. Code search found the arXiv number only in this collection and in unrelated data files. Semantic Scholar and OpenAlex refused requests because of rate limits, so their forward citations were **not** checked. The source had been public for nine weeks.

A pinned text search covered this repository at [main](https://github.com/1337isnot1337/solved-conjectures/tree/46eb1ef251b0e21740e82571f1144ce4af647f86) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/aa7ce3130f60ae8e3998bd921b0de29f742655de), [Principia](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9), the [Omega problem files](https://github.com/the-omega-institute/trureturing/tree/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/4d6159699a7cdd40c1a007c7d612ed5ddd164847) and saved path lists of other proof collections. It found no earlier treatment. This was a bounded search and cannot rule out work that is unindexed or unpublished.
