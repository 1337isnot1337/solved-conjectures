# Hindman–Strauss on matrix preimages of large sets

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Suppose $`C`$ is a large set of positive integers. How large is the set of pairs $`(x,y)`$ for which $`x`$, $`y`$ and $`x+y`$ all belong to $`C`$?

The answer depends on the meaning of *large*. If $`C`$ is a D-set, the pairs form a D-set. If $`C`$ is quasi-central, the pairs are quasi-central. But a strongly central $`C`$ can give a set of pairs that fails to be strongly central.

This answers the [rank problem and Question 4.11 of Hindman and Strauss](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=26). The question about pairs is a special case of two classifications.

## Which matrices work?

Let $`A`$ be any finite rational matrix with $`u`$ rows and $`v`$ columns. Write $`\mathbb N=\{1,2,\ldots\}`$ and put
```math
S_A(C)=\{x\in\mathbb N^v:Ax\in C^u\}.
```
We ask when $`S_A(C)`$ inherits a given property for **every** $`C`$ having it.

| Property | Necessary and sufficient condition on $`A`$ |
| --- | --- |
| D-set | $`A`$ is image partition regular. |
| Quasi-central | $`A`$ is image partition regular. |
| Strongly central | All entries are nonnegative and the distinct rows are linearly independent. |

Image partition regularity means that in every finite coloring of the positive integers, some positive integer input gives positive integer outputs of a single color. For the three forms $`x,y,x+y`$ this is Schur’s theorem. The three rows are linearly dependent, which explains the different answer in the last line.

## Why the answers differ

The three properties use additive idempotent ultrafilters. A D-set belongs to one whose members all have positive upper Banach density. For quasi-centrality the members must all be piecewise syndetic. For strong centrality one must find a witnessing idempotent in **every** minimal left ideal.

The [D-set and quasi-central proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-strauss-largeness/PROOF.md) uses finite words to leave many possible choices for the first variable. The density argument gives a fixed positive proportion of an interval. In the quasi-central argument the choices can vary, but the corresponding limits remain in one compact minimal left ideal.

The [strong centrality proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-strauss-largeness/STRONG.md) uses an irrational rotation. On widely separated intervals, prescribe which side of zero a return must approach. Every minimal left ideal can realize either sign. A relation among the rows lets us choose the signs so that a weighted sum of returns must be an integer strictly between zero and one.

The [sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-strauss-largeness/AUDIT.md) give the exact published questions and the scope of the independent internal readings. **Lean status:** full. Lean [verifies both classifications](FORMALIZATION.md) and their consequences for Schur pairs.
