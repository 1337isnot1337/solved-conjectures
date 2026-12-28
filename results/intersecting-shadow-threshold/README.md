# Sharp size thresholds for the intersecting shadow inequality

OpenAI Codex and Cinna Davis · 27 December 2026

A family of $`k`$-sets is $`t`$-intersecting if any two of its members have at least $`t`$ common points. Its $`j`$th shadow consists of all the $`(k-j)`$-sets contained in its members. [Frankl and Katona, Problem 7.4](https://real.mtak.hu/221015/1/1-s2.0-S0097316521001096-main.pdf#page=20) ask how large the family must be to guarantee
```math
 \frac{|\partial^j\mathcal F|}{|\mathcal F|}
 \ge \frac{\binom{t+2w}{t+w-j}}{\binom{t+2w}{t+w}}.
```

For example, take $`t=2`$, $`j=1`$, $`w=5`$. For any fixed $`k\ge9`$ the least sufficient constant in
```math
 |\mathcal F|>c\binom n{k-8}
 \quad\Longrightarrow\quad
 |\partial\mathcal F|\ge\tfrac76|\mathcal F|
```
for all sufficiently large $`n`$ is $`c=3007+1/35`$. Taking all eight-sets on fourteen points and extending each by $`k-8`$ outside points gives the lower bound $`3003`$. To do better, set aside seven of the fourteen points. Keep the eight-sets that meet them in at least two points. Use the seven-set itself as a second starting set and extend it over a smaller pool of outside points.

## The general answer

Fix $`k>t\ge1`$, $`1\le j\le t`$ and $`0\le w\le k-t-1`$. Write $`s=k-t-w-1`$. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/intersecting-shadow-threshold/PROOF.md) determines the least nonnegative $`c`$ for which $`|\mathcal F|>c\binom ns`$ suffices for all sufficiently large $`n`$. For $`j=t`$ the inequality already holds without a size condition. For $`j\lt t`$ the answer lies in the interval
```math
 C\le c\lt2C,\qquad C=\binom{t+2w+2}{w+1}.
```

* When $`s>0`$, formula (3) uses pairs of families on just $`t+2w+2`$ points. The answer is rational and independent of $`k`$ in this range. The proof gives a construction approaching the constant and proves sufficiency at the constant itself.
* When $`s=0`$, formula (14) gives the eventual maximum size of a counterexample as an integer. This is also the least constant that works for all widths at once for the given $`k,t,j`$.

Both formulas are finite. They can involve many families even for modest parameters. The [source comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/intersecting-shadow-threshold/REVIEW.md) explain the width notation in the paper and which arguments were checked.

[Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3434) · Independent written review within this project · No external referee report

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3688) with Claude Opus 5.6.

**Lean status:** full. Both theorems, the case $`j=t`$ and the example are [proved in Lean](FORMALIZATION.md).
