# Fast binary embedding with ordinary Hamming distance

**Written proof, 12 December 2026.** [Question and source audit](audit.md) · [Proof](proof.md) · [Issue 1829](https://github.com/1337isnot1337/solved-conjectures/issues/1829)

**Theorem.** Let $`N\ge2`$, $`d\ge1`$ and $`0\lt\delta\lt1`$. There is a data-oblivious random real matrix $A$ with

```math
 m=O(\delta^{-2}\log N)
```

rows for which $`f(x)=\mathrm{sign}(Ax)`$ takes $`O((d+m)\log(2m))`$ arithmetic operations and comparisons per vector. For each prescribed set of $N$ unit vectors in $`\mathbb R^d`$, with probability at least $`0.99`$ the same matrix satisfies

```math
 \left|\frac{1}{m}\#\{i:f(x)_i\ne f(y)_i\}
         -\frac{\angle(x,y)}{\pi}\right|\le\delta
 \qquad\text{for all pairs }x,y.
```

The output is a string of signs. Count the differing bits and divide by the string length. The construction works for all relations between the input dimension, number of points and accuracy. In particular, when $`m\le d`$ the time is $`O(d\log(2m))`$.

This answers the unrestricted finite-set fast embedding question in [Yi, Caramanis and Price, Section 2, question (ii)](https://arxiv.org/pdf/1502.05746v2#page=4) with their Definition 2.1 metric. This is also the angular target in [Dirksen, Mendelson and Stollenwerk, (1.12)](https://arxiv.org/pdf/2204.04109#page=8). The bit scale matches the Gaussian hyperplane construction. We make no instance-by-instance bit lower bound claim.

## Construction

1. Pad the input in consecutive blocks of $m$ coordinates, with $m$ a power of two. Apply one independently signed fast orthogonal transform per block and add the outputs. The transforms share a circuit from the [fast Johnson–Lindenstrauss result](https://github.com/1337isnot1337/solved-conjectures/tree/cf3305acf5d9b7d4652dccac7c29dd9014e266a9/research/fast-johnson-lindenstrauss).
2. Make a fixed absolute number $L$ of copies. On each copy apply a fresh diagonal matrix of independent uniforms on $`[-\sqrt3,\sqrt3]`$ followed by an unnormalized Walsh transform.
3. At each of the $m$ positions take a fresh Gaussian linear combination of the $L$ values at that position and emit its sign. All random choices are shared across the input points.

The Walsh outputs in different positions are dependent. The [proof](proof.md) controls how many positions can be close to zero at each scale. It then treats the larger input coordinates in decreasing order, exploiting cancellation of the first derivative of a Gaussian average at the origin. The coordinate classes are only used in the proof.

## Probability and checks

The sampler needs no test of the shared circuit. Its one exceptional probability tends to zero and can be made smaller than any prescribed constant by increasing the dimension constant. Conditional on any good circuit, the failure probability for the set is at most $`C N^2\exp(-c\delta^2m)`$. Equivalently one can fix such a circuit at each size for that stronger tail. This last statement is existential. The proof does not give a fast deterministic procedure for selecting the circuit.

The [audit](audit.md) gives source comparisons, assumptions, proof checks and the scope of the [exact circuit checks](check.py). This is a written argument with no independent mathematical review, external refereeing or Lean verification.
