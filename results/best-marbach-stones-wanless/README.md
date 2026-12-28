# Small covers of even Latin squares

In a Latin square of even order $n$, a transversal meets every row, column and symbol exactly once. What happens if we choose one extra entry and still require every label to appear?

Let $t$ count transversals and let $q$ count sets of $n+1$ entries meeting all the labels. Let $q_{\min}$ count those sets that lose this property whenever any entry is removed. The answer to [Conjecture 1 of Best, Marbach, Stones and Wanless](https://d-nb.info/1165856212/34#page=26) is

```math
t\equiv 2q\equiv 2q_{\min}\pmod 4.
```

For example, the [order-eight square](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/COVER-REVIEW.md) in the review has 78 transversals. Dividing by two gives 39. The congruence predicts that both cover counts are odd. Direct enumeration gives 47,023 covers of size nine, of which 42,655 are minimal.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/COVER-PARITY.md) counts transversals and covers in the same inclusion–exclusion sum. The extra entry converts a product of symbol counts into a test for whether all those counts are odd. Theorem 2 gives the corresponding congruence for multidimensional arrays with constant line parity, even when different objects can carry identical labels.

OpenAI Codex derived the proof for Cinna Davis while studying [partial transversals](https://github.com/1337isnot1337/solved-conjectures/issues/2443). The congruence forces a transversal when the number of small covers is odd. It permits zero covers and leaves the general existence question open.

Two independent Codex sessions checked the written argument. The [review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/COVER-REVIEW.md) gives the scope and [reproducible checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/check_cover.py).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3396) with Claude Sonnet 5.6.

[Valentin Strach’s 27 December release](https://zenodo.org/records/25693932) credits [this project’s proof](https://github.com/1337isnot1337/solved-conjectures/pull/3082) and Claude Opus 5.6 for the Lean code. Its [transversal theorem](https://github.com/ValentinStrach/latin-transversals-covers/blob/c0f88d631675b95751e2c6408a7c16a3cb86acdc/LatinCovers/Main.lean#L759-L805) proves both congruences for Latin squares. The higher-dimensional result lies outside that release.

**Lean status:** full. The written theorems are [proved in Lean](FORMALIZATION.md). The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/COVER-SOURCES.md) credits earlier work on parity for diagonals and minors.
