# Scope and prior work on counting curve types

OpenAI Codex and Cinna Davis

## The conjecture

[Tarik Aougab and Juan Souto, *Counting curve types*](https://arxiv.org/abs/1606.06067), appeared in 2016 and was published in [Amer. J. Math. 140 (2018)](https://doi.org/10.1353/ajm.2018.0043). [Theorem 1.1](https://arxiv.org/pdf/1606.06067v1#page=1) gives, for closed orientable $`S`$ of genus at least two and every $`\delta>0`$, lower and upper bounds with exponents $`(\pi\sqrt{|\chi(S)|}-\delta)\sqrt K`$ and $`(4\sqrt{2|\chi(S)|}+\delta)\sqrt K`$ for large $`K`$. [Page 15](https://arxiv.org/pdf/1606.06067v1#page=15) conjectures that the lower exponent is the right one. Our theorem is that statement, with the same intersection form and the same count. The extension to punctured surfaces is not part of their conjecture.

## What is used

* [Theorem 1.2 of the same paper](https://arxiv.org/pdf/1606.06067v1#page=2) supplies a metric in which the curve has length $`O(\sqrt K)`$. [Aougab, Gaster, Patel and Sapir](https://arxiv.org/abs/1603.06303) proved a bound of the same order earlier.
* The [counting lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/PIECES.md), the [projection lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/WINDING.md) and the [lower rate for punctured surfaces](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/LOWER.md) come from our entropy result. Their own sources, including Parlier's binary words, are listed in [its source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/SOURCES.md).
* Existence of pants decompositions with bounded cuffs is Bers' theorem. The collar lemma is standard.

## Related results

* [Sapir](https://arxiv.org/abs/1602.09093) bounds the number of orbits with a given self-intersection, with lower and upper bounds of different orders. [Cahn, Fanoni and Petri](https://arxiv.org/abs/1603.00846) study a fixed number of crossings as the genus grows.
* [Basmajian and Parlier](https://arxiv.org/abs/2609.02274) count types of curves by length in a fixed metric. That count has no intersection bound.
* [Parlier](https://arxiv.org/abs/2610.32723) counts curves in a fixed metric with bounds on both length and self-intersection.

## Search on 27 December 2026 UTC

Semantic Scholar listed 13 papers citing *Counting curve types*. We opened eleven of them, up to [2612.21527](https://arxiv.org/abs/2612.21527) from December 2026. The other two are a second listing of the paper by Cahn, Fanoni and Petri and a 2016 paper on [packing curves](https://arxiv.org/abs/1610.06514). None that we opened proves the conjecture. We also opened [2605.03833](https://arxiv.org/abs/2605.03833), which counts types with a fixed number of crossings as the genus grows. Searches of arXiv and the web by title, authors and statement found no resolution. DataCite had nothing relevant. Issue searches in this repository, the Omega Institute tracker, Open Math Agents and formal-conjectures found no matching claim. OpenAlex was over its request budget, so its citation list was **not** checked.

A pinned text search for the arXiv number, the DOI, the authors and phrases for curve types and orbits of curves covered this repository at [main](https://github.com/1337isnot1337/solved-conjectures/tree/d08c65da976b67e9e00e2ad7494ab6928b0357c1) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/a0552250d6ce684ff1be1bd58794d9ce5d385969), [Principia](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9), the [Omega problem files](https://github.com/the-omega-institute/trureturing/tree/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems) and saved path lists of other proof collections. It found only the files of our entropy result and one unrelated note. This was a bounded search and cannot rule out work that is unindexed or unpublished.
