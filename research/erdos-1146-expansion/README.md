# Binary digit changes and the Erdős essential-component conjecture

**Partial theorem.** For any odd positive integer $a$, count changes between adjacent bits in each of $`a,3a,\ldots,3^{m-1}a`$, with a zero at either end. For every fixed $\epsilon\gt0$ the total is at least $`c_\epsilon m^{2-\epsilon}`$, with $c_\epsilon\gt0$ independent of $a$. It suffices to count changes in the lowest $m$ positions. For $a=1$ the total is therefore $`m^{2-o(1)}`$.

**Lean status:** none. These are written proofs with exact finite cross-checks. They have not received independent mathematical review. [Sources, checks and scope](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/73)

## Two bounds

- [Elementary proof](cube-sections.md). A constant run of digits persists over a triangle in the array of powers. Lifting the triangles to disjoint cubes gives an explicit lower bound of order $`m^{\log_2 3}`$ without a hypothesis on the digits.
- [Near-quadratic proof](subspace.md). The rational numbers attached to the triangles have different denominators along a vertical line. Schlickewei's Subspace Theorem limits the sum of the side lengths on that line. The stronger exponent follows by integrating over lines and scales. Its constant is ineffective.

Both proofs establish a residue estimate for every pair of coprime integer bases greater than one. For binary changes in powers of three, [Jessica Liu, Theorem 8](https://aixiv.online/abs/2612.03224) obtained the exponent $3/2$ at $a=1$. Her analysis of constant runs motivated this approach.

## Application to 3-smooth numbers

Let $`A=\{0\}\cup\{2^i3^j:i,j\ge0\}`$. If $B$ has Schnirelmann density $`0\lt\alpha\lt1`$, then for each fixed $\epsilon\gt0$ and all sufficiently large $N$,

```math
\frac{|(A+(B\cup\{0\}))\cap[1,N]|}{N}
\ge\alpha+c'_\epsilon\alpha(1-\alpha)(\log N)^{-\epsilon}.
```

The gain can tend to zero. [Erdős #1146](https://www.erdosproblems.com/1146) asks for a strictly larger **infimum** of the prefix densities. The [equivalent expansion question](https://github.com/1337isnot1337/solved-conjectures/blob/c68431b525b20a8c3e3fe25e4a73da8c35b051bf/docs/erdos-essential-component-research.md) needs a positive constant at half density modulo $2^k$. Here the lower bound is $`\gg_\epsilon k^{-\epsilon}`$. The problem remains open.

If you use this result, please credit the authors and cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/b901e4aff884b93d350daf83656b02f6b2f3863a/research/erdos-1146-expansion/subspace.md) or source you used.
