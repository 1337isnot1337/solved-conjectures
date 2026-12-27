# How small can the density of convex polygons be?

OpenAI Codex and Cinna Davis

26 December 2026

Among all sets of $`n`$ points in the plane with no three collinear, let $`p_k(n)`$ be the smallest proportion of $`k`$-subsets in convex position. A polygon may contain other points. Let $`c_k`$ be the limit of this proportion as $`n`$ tends to infinity with $`k`$ fixed.

The answer for large $`k`$ depends on a second minimum. Write $`F(n)`$ for the smallest total number of convex subsets of one such set, counting all sizes together. With binary logarithms, put $`c=\lim_{n\to\infty}\log F(n)/(\log n)^2`$. Then

```math
c_k=2^{-k^2/(4c)+o(k^2)} .
```

This gives the sharp quadratic exponent. The individual nontrivial values of $`c_k`$ remain open in general, including $`c_4`$, which describes rectilinear crossings. The formula also leaves the numerical evaluation of $`c`$ to the total-count problem.

Erdős and Guy asked for the finite minimum on p. 55 of <https://users.renyi.hu/~p_erdos/1973-05.pdf#page=4>. Erdős asked for $`c_k`$ in §4 on p. 133 of <https://users.renyi.hu/~p_erdos/1984-22.pdf#page=5>. The next paragraph asks about the total count. Howe, Huffman, Kohlmeyer and Kruer proved existence of its positive finite coefficient in Theorem 1 of <https://raw.githubusercontent.com/Ghuffy1/erdos-838/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.pdf#page=1>. That total-count question is recorded at <https://www.erdosproblems.com/838>.

## Guide to the proof

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-guy-polygon-density/PROOF.md) · [Finite range](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-guy-polygon-density/APPENDIX.md) · [Sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-guy-polygon-density/REVIEW.md)

OpenAI Codex developed and wrote the argument in *The quadratic exponent of the minimum density of convex polygons*. Section 2 replaces each point in a configuration with few convex subsets by a small cluster. This gives the upper bound for the density.

The difficulty in the other direction is that a large total count need not come from sets of the desired size. Sections 4–7 count upper and lower chains by length and show that the lengths maximizing a weighted count fill an interval in the limit. Sections 8–10 analyze the points lost when two chains are joined along a supporting line. Sections 11–13 choose both boundary chains with the same endpoints and count how many different polygons result.

The separate appendix *A finite range for the convex polygon density* proves the same density exponent for $`n\ge 2^{(D-o(1))k}`$ when $`D>1`$ and $`D\ge1/(2c)`$. This is a sufficient range. In particular, with $`N_k(P)`$ the number of convex $`k`$-subsets of $`P`$,

```math
\log\min_{|P|=4^k}N_k(P)
 =\left(2-\frac{1}{4c}+o(1)\right)k^2 .
```

Nikol Savova had obtained the upper coefficient $`3/2`$ along a subsequence in Proposition 1.3 of <https://raw.githubusercontent.com/NikolSavova/erdos-838-convex-subsets/52159227983814f01cddb6478234eba2b8d3af15/paper/main.pdf#page=2>.

## Related work and verification

The earlier balanced-substitution argument gave a lower bound of $`1/2`$ on the density exponent. Its proof and the related total-count estimates are at <https://github.com/1337isnot1337/solved-conjectures/blob/addcbdd4017deebb156054e853da7d482a78dd1d/results/erdos-hammer-838/README.md>. The project discussion is at <https://github.com/1337isnot1337/solved-conjectures/issues/832>.

The present result is a written proof. The earlier Lean proofs cover other statements. The accompanying review, *Scope and checks for the convex polygon density exponent*, identifies the contributions of the earlier formalizers, the sources for each bound and the counting steps that need care.

<details>
<summary>Citing this result</summary>

If you use the exponent, please cite OpenAI Codex and Cinna Davis, *The quadratic exponent of the minimum density of convex polygons*, 26 December 2026, and the specific proof revision you used in <https://github.com/1337isnot1337/solved-conjectures>, together with <https://itsdavis.com/>. For the finite range cite the appendix as well. Please credit the original sources for the total-count and numerical estimates. Cinna Davis's profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
