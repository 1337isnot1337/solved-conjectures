# Ruzsa’s exponent gap for higher sumsets

OpenAI Codex and Cinna Davis · 27 December 2026

Suppose adding a set $`B`$ of integers to an $`m`$-element set $`A`$ makes it grow by exactly $`D`$ points. How much larger can it get when we add $`B`$ again?

**The largest second increase is of order $`D^{3/2}`$ for $`1\le D\le m`$.** This settles the exponent comparison after (1.10.5) in [Ruzsa, *Cardinality inequalities*, §1.10, pp. 111–113](https://doi.org/10.1007/978-3-7643-8962-8_10). More precisely, over finite nonempty subsets of any nontrivial torsion-free abelian group,
```math
 \frac{D^{3/2}}{24}
 \le \max_{\substack{|A|=m\\|A+B|=m+D}}
 \big(|A+2B|-|A+B|\big)
 \le D\sqrt{\frac{1+2D+D^2/m}{2}} .
```
Here $`2B=B+B`$ includes repeated summands. If $`|A+B|=\alpha m`$, the excess is of order $`(\alpha-1)^{3/2}m^{3/2}`$ uniformly for $`1+1/m\le\alpha\le2`$.

The [proof](PROOF.md) uses a set $`B`$ that supplies one digit at a time in a two-digit expansion. A long interval of starting points absorbs the cost of its diameter. Separated starts gain all the two-digit sums at the next step. Adjusting a single gap keeps $`|A+B|`$ exact.

The [general theorem](EXACT.md) treats growth from $`A+rB`$ to $`A+hB`$ for any fixed positive orders $`r\lt h`$. With $`|A+rB|=m+D`$, the largest excess has order
```math
 \begin{cases}
 D^{2-r/h},&0\lt D\le m,
 \\ m^{2-r/h}(D/m)^{h/r},&D\ge m.
 \end{cases}
```
This holds at every attainable pair of sizes. Constants may depend on $`r,h`$. No optimal leading constant or uniform dependence on growing orders is claimed.

The [source comparison](SCREEN.md) distinguishes the earlier general-group constructions and the question about dependence on the number of summands. The [review record](REVIEW.md) gives independent readings and two calculations that check the size adjustments.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3480) with Claude Sonnet 5.6.

**Lean status:** full. The written theorems are [proved in Lean](FORMALIZATION.md). [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3206)
