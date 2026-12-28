# Hindman–Leader–Strauss on finite sums and image maximality

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Every finite coloring of the positive integers admits a strictly increasing sequence $`y_1,y_2,\ldots`$ for which **all** of the following numbers have a single color.
```math
\sum_{i\in F}y_i\quad (F\subset\mathbb N\text{ finite and nonempty}),
\qquad
y_i+2y_{i+1}+y_{i+2}\quad (i\ge1).
```
For example, the color of $`y_1`$ must also occur on $`y_2+y_4`$, on $`y_1+y_3+y_5`$ and on $`y_{17}+2y_{18}+y_{19}`$. This answers [Question 3.5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=11) of Hindman, Leader and Strauss affirmatively.

## Which sliding patterns work?

Take any fixed list of at least two integer coefficients with nonzero ends. We can require all its consecutive shifts along with all the finite subsums exactly when the first and last coefficients are one. The authors proved necessity in [Theorem 3.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=12). The [proof of sufficiency](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-leader-strauss-consecutive-triples/PROOF.md) works even inside any prescribed central set. It allows varying patterns and signed interior coefficients, provided only finitely many extra forms begin at each index.

To see the role of overlap, write $`y_i=u_i+w_{i+1}`$. Each consecutive triple then becomes
```math
u_i+(2u_{i+1}+w_{i+1})+(u_{i+2}+2w_{i+2})+w_{i+3}.
```
Each parenthesis uses both coordinates chosen at one stage. One can absorb the first parenthesis from the left and the second from the right in an ordered sum of ultrafilters. At the same time, distinct terms $`y_i`$ use disjoint coordinate positions, keeping all ordinary subsums available.

## Two consequences for the Deuber–Hindman matrix

A matrix image is the set of outputs on one positive integer input vector. The Deuber–Hindman matrix $`D`$ combines every finite image partition regular matrix on its own block of columns. Any image of $`D`$ therefore contains an image of every one of those finite matrices.

* **[Question 5.10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=22) has a negative answer.** Keep just the singleton and triple rows. They give a centrally image partition regular matrix with absolute row sums at most four. One image of $`D`$ contains no image of this matrix.
* **[Conjecture 5.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=17) is false.** Adjoin the triple rows to $`D`$ on carefully chosen existing columns. The extension remains centrally image partition regular, and that same image of $`D`$ contains no image of the extension. Thus $`D`$ fails image maximality.

The [two counterexamples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-leader-strauss-consecutive-triples/DOMINATION.md) use a choice of scale in each block that forces every triple equation to hold separately in each block. The [sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-leader-strauss-consecutive-triples/AUDIT.md) record the exact statements, prior work and independent internal reviews.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3525) with Claude Sonnet 5.6.

**Lean status:** full. The written results are [proved in Lean](FORMALIZATION.md).
