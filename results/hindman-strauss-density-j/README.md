# Hindman–Strauss on images in dense sets and J-sets

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

For which finite systems of rational linear forms does every set of positive upper Banach density contain all the outputs at a single positive integer input? If every such set admits one input, **the successful inputs for each set have positive upper Banach density**. We characterize these systems of forms. We also construct a J-set missing every image of a system that meets the density criterion.

This resolves [Question 5.7 of Hindman and Strauss](http://www.nhindman.us/research/largeiprpost.pdf#page=16), comparing the two properties with condition (h) in their Theorem 5.6.

## The criterion

Write $`\mathbb N=\{1,2,\ldots\}`$. For a rational $`u\times v`$ matrix $`A`$ put
```math
 S_A(C)=\{x\in\mathbb N^v:Ax\in C^u\}.
```

Condition (h) requires both of the following.

1. **Image partition regularity.** In every finite coloring of $`\mathbb N`$, some positive integer input has all its outputs in one color class.
2. **An integral preimage of one.** There is a $`z\in\mathbb Z^v`$ with $`Az=\mathbf1`$. Its coordinates may have either sign or vanish.

A B-set is a set of positive upper Banach density. A J-set contains a common translate of the sums of any finite list of sequences over some common nonempty finite index set. For example, when the sequences are constant, this asks for a translated dilation of their set of values.

| Class of $`C`$ | Does (h) characterize $`S_A(C)\ne\varnothing`$ for every such $`C`$? | Does (h) characterize preservation of the class? |
| --- | --- | --- |
| B-sets | Yes | Yes |
| J-sets | No | No |

## Why the answers differ

The [density proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-strauss-density-j/PROOF.md) finds one $`n\in C`$ for which $`C-n`$ contains all the nonempty subsums of many tuples, simultaneously for a finite list of tuple lengths. A density Hales–Jewett argument then gives many positive inputs for $`C-n`$. At that point one can translate the inputs by $`nz`$. Even if this costs some positive inputs near the boundary, a positive proportion survives in arbitrarily large boxes.

The [J-set counterexample](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-strauss-density-j/JSETS.md) uses one matrix of twelve rows in four variables satisfying (h). It asks for four progressions of three terms with the same step. A J-set made from widely separated finite blocks forces each progression into one block. The power of two dividing the step limits the sizes of all those blocks. A condition on differences then rules out the required relation between the last two progressions. In this example $`S_A(C)`$ is empty.

A [note on translates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-strauss-density-j/SIGN.md) explains the comparison with the piecewise syndetic and strong classes. It distinguishes the sign in Definition 5.3 of the posted manuscript from the sign used in its proof of Theorem 5.4. Neither of the two answers above uses the disputed implication.

The [sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hindman-strauss-density-j/AUDIT.md) record the statement, related results, proof reviews and verification limits. 

**Lean status:** full. The density theorem, the J-set counterexample and the results on translates are [formalized in Lean](FORMALIZATION.md).
