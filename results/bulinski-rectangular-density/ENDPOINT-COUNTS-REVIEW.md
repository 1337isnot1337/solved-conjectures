# Endpoint counts and the two-row question

## What the proof establishes

The [distribution inequality](ENDPOINT-COUNTS.md) holds under a forbidden set at an intermediate order. In an ordinary abelian group it implies

```math
 |2B|\le K(K+1)|P|/2,\qquad K=|P+B|/|P|.
```

The proof includes all equality cases and examples at each positive integer value of $`K`$. For nonintegral $`K`$ the displayed bound need not be optimal. We do not claim a best constant at general orders.

The question motivating this work is [Bulinski, Question 7.3 on page 29](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=29), with the [prefix density defined on page 28](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=28). The author's inclusive height parameter one gives two rows, including row zero. The [application](TWO-ROWS.md) treats starts close to the left edge. The arbitrary two-row question, the general finite question and the growing-box question are open in this work.

## Independent readings on 27 December 2026 UTC

Two other Codex sessions read the distribution argument independently, at SHA-256 `1992d2ae5f5138f109db612539727ff353918c8f4ff4f0fada26ff1cdf408d8e`. These are internal mathematical readings. Neither an external referee report nor a Lean verification is available.

* The first reader checked that deleting translated neighbors of $`Y`$ in (4) leaves at most the stated number of new ends. For $`d\ge r`$ the first forbidden set in Bulinski's theorem is $`F+B`$, giving $`F+jB`$ at step $`j`$. For $`d\lt r`$ the smaller-order problem uses $`F'`$ with $`F'+dB\subseteq F`$. The reader verified both size ranges in the induction, charging a global count of removed positions against each individual start, and the two power estimates. Partial overlap of translates prevents equality, including the case distinction at $`K=1`$.
* The second reader checked the subtraction in (4), the exponent change $`d/(r-d)=p/(1-p)`$ for the smaller-order problem, the count of fresh endpoints at each step and both telescoping bounds. For $`p=1`$ the loss $`\Delta_i(h-\Delta_i)/2`$ must vanish for every allowed choice, forcing the coset classification.

Both readings found the argument valid assuming its cited inputs. They did not assess priority.

The second reader also checked the [two-row application](TWO-ROWS.md) at SHA-256 `b22d4394a8e43938cd5dde4d47ade2da4b16dcdf3158990f15de5ec1f1cc5682`. The small-ratio calculation uses the finite path estimate cited there. The reader checked the lower-set input, the identity $`(\eta n)^{1+p}=\ell^p\beta n`$, both ranges of $`p`$ in (6), and the factor of two in the narrow-width bound. The reader also confirmed the row sizes and coverage in the example, the strict comparison with the earlier criterion and the direction of the mixed edge in the budget calculation. No gap was reported.

A third reader checked the application at the same digest, taking the endpoint count inequality as input. This reader also checked [the finite path-cut calculation](https://github.com/1337isnot1337/solved-conjectures/blob/7eaf5bd35e83475dad33c34bd60a7e4a5e2ad76d/research/bulinski-rectangular-density/LAYERS.md#1-an-inequality-for-the-points-added) against [Petridis, Lemma 3.3](https://arxiv.org/pdf/1101.2532v3#page=6). The channel is preserved by swapping neighboring increments. The last time in each residue is within $`r`$ steps of $`k`$, and the periodic weights wrap only at residue zero. The geometric sum gives $`1/f`$ as required. This reader found no gap in the strip argument, either estimate (5) or (6), or the example and its edge weights.

## Reproducible finite checks

Run `python3 -I -B check_endpoints.py` with Python 3.10 or later in the directory of [the checker](check_endpoints.py). It uses only the standard library. No choice of minimizing set from the proof enters the test.

* In the cyclic groups of orders 1 through 7 it takes all nonempty $`P,B`$, every $`1\le r\lt k\le5`$, and every forbidden set when the group order is at most 5. At group orders 6 and 7 it takes only the empty forbidden set. Separately it compares equality in (1) with all three parts of the coset criterion.
* In two-row boxes of widths 1 through 4 it uses all nonempty $`P`$ and all increments $`B`$ containing the origin. It tests (2) through $`k=4`$ with the actual ends in the box. It does not test the unrestricted geometric-mean conjecture.
* The integral of $`N^p`$ is a finite sum on sorting the individual counts. After multiplication by $`r`$, the checker collects like radicals, then bounds positive terms down and negative ones up in absolute value, in units of $`2^{-56}`$. An inconclusive lower bound raises an error. All comparisons use integers.

These checks are supplementary. The proof and its classification do not depend on a computation.

## Sources and bounded priority check

The removal step uses the minimum-growth method of [Petridis](https://arxiv.org/abs/1101.3507) and the truncated Plünnecke inequality recorded in [Bulinski, Theorem 2.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=10). The usual estimate for $`|2B|`$ is stated explicitly in [Gyarmati, Hennecart and Ruzsa, p. 2](https://gyarmatikati.web.elte.hu/publ/sumdiffv.pdf#page=2). The [earlier cut integral](https://github.com/1337isnot1337/solved-conjectures/blob/52e8a17595c1afc35c834da4381d1a0b20d197d9/research/bulinski-rectangular-density/PROOF.md#2-a-truncated-sumset-estimate-from-all-cuts) optimizes over sets of starts at each price. In (2) the integrand counts the starts individually by their number of attainable ends, raised to a power.

We checked the source identifiers [10.37236/6221](https://doi.org/10.37236/6221) and [1604.01462](https://arxiv.org/abs/1604.01462), the [author's publications](https://kb-math.github.io/), the project branches and [issue history](https://github.com/1337isnot1337/solved-conjectures/issues/1411). Searches included Plünnecke with and without the umlaut, two rows, Schnirelmann, rectangular density, tableau density, $`K(K+1)`$, sharp constants, binomial coefficients and higher or iterated sumsets.

* [Petridis on higher sumsets](https://arxiv.org/abs/1101.5001) studies the whole set $`P+hB`$. [Eliahou and Mazumdar](https://arxiv.org/abs/2006.08998) and [their optimality result for semigroups](https://arxiv.org/abs/2310.10241) compare successive iterates of one set. [Han and Zhong](https://arxiv.org/abs/2610.15069) consider large orders for integer sets with bounded doubling. The present statement allows an independent set of starts and a deleted layer.
* The [entropic argument of Nair, Namayandeh and Zhu](https://arxiv.org/abs/2610.11614) and [a recent coupling result](https://hexagonmath.org/abs/2612.05979v1) concern inequalities for partial sums. The [Erdős 35 records](https://www.erdosproblems.com/35) and [Palomar entry](https://data.palomar-registry.org/entries/PALOMAR-2026-12-24-000319-v1.json) concern one-dimensional density.
* DataCite gave 65 records for Plünnecke and 41 title hits in a separate search for spelling variants and iterated or higher sumsets. Further checks used arXiv, Crossref, Semantic Scholar, OpenAlex, Hexagon, Palomar, the OpenAI manuscript index, the available Omega and Principia mirrors, Mathlib, GitHub projects and issue searches, and the shared indexes for Formal Conjectures, AI Math Results and Open Math Agents. The journal records at Crossref and OpenAlex showed no citations. Some forward-citation queries were rate limited, Conjectures.io did not respond, and some large repository tree listings were incomplete.

We found no earlier proof of these exact statements in this search. The search can miss differently worded or unindexed results. The argument is by OpenAI Codex in Cinna Davis's project.
