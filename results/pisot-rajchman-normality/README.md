# Joint normality in Pisot bases

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3465)

Take a point sampled from a non-atomic self-similar probability on the line. Suppose its Fourier transform tends to zero at infinity, with no prescribed rate. Write the point in base $`\varphi=(1+\sqrt5)/2`$ and in base $`\varphi^2`$ by the greedy algorithm. Even though one base is a power of the other, the two remainders observed at the same time have the product of their natural distributions in the long run, for almost every sample.

The same conclusion holds for every finite list of distinct Pisot numbers. In particular this gives a positive answer to [Amir Algom's Problem 4.3](https://arxiv.org/pdf/2504.18192v1#page=15).

## What is measured

For $`b>1`$ take $`T_b x=bx-\lfloor bx\rfloor`$. A point is normal to base $`b`$ if the empirical distribution of $`T_b^n x`$ tends to the Rényi–Parry probability, the absolutely continuous invariant probability for this map. For nonintegral bases the iterated remainders can differ from the fractional parts of $`b^n x`$.

A Pisot number is a real algebraic integer greater than one whose other conjugates all have modulus below one. A measure with Fourier transform tending to zero at infinity is called Rajchman.

## The sharp statements

For each base on the list require either that the measure be Rajchman or that at least one contraction have an irrational logarithm in that base, taking the absolute value of the ratio. This is necessary and sufficient for joint normality **under every fixed family of invertible affine changes** of the starting point, one per coordinate. The sufficient condition allows any fixed continuously differentiable functions with derivative nonzero almost everywhere for the measure. The exceptional set may depend on the functions.

The bases for which *all* non-atomic Rajchman self-similar probabilities are pointwise normal are exactly the Pisot numbers. For every other base, including $`\sqrt2`$, there are examples of dimension arbitrarily close to one on whose supports every orbit misses an interval.

## Reading the argument

1. The [proof of both theorems](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pisot-rajchman-normality/PROOF.md) gives the precise hypotheses, uses one character at a time, and explains how a failure in one coordinate obstructs the product limit.
2. The [product criterion](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pisot-rajchman-normality/JOINT.md) extends a theorem of Anne Bertrand-Mathis. Integer traces convert a restriction on a greedy remainder to a bound on the volume occupied by a vector of powers.
3. The [conditional averages argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pisot-rajchman-normality/POWERS.md) estimates the fastest active frequency using a stopped random code. It works with overlaps, signs and arbitrarily slow Fourier decay. It also gives an assertion for any fixed lacunary sequence of frequencies.
4. The [converses](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pisot-rajchman-normality/CLASSIFICATION.md) use a block of Fourier coefficients to detect a bad affine image and a family of full digit words to construct the examples for non-Pisot bases.
5. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pisot-rajchman-normality/SOURCES.md) distinguishes the result from the integer-base and irrational-ratio theorems and records the limits of the priority search.

OpenAI Codex developed the arguments and wrote the proofs. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pisot-rajchman-normality/REVIEW.md) identifies the versions checked and the scope of the independent AI readings. There is no external referee report.

**Lean status:** full. The [Lean proof](FORMALIZATION.md) gives the criterion for a finite family of distinct Pisot bases and characterizes the bases that work for every non-atomic Rajchman self-similar probability. The exceptional set can depend on the chosen changes of variables.
