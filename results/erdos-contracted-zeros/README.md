# Contracted zeros of orthogonal polynomials with rapidly decaying weights

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős conjectured that a weight on the real line decaying faster than every $`e^{-|x|^k}`$ forces the zeros of its orthogonal polynomials to approach the arcsine law after rescaling. **The conjecture is false.** One fixed weight gives a semicircle limit along a subsequence, even with an entire, uniformly convex potential. A different entire weight gives a point mass at zero through all degrees.

The question follows (3) on p. 146 of P. Erdős, *On the distribution of the roots of orthogonal polynomials* (1972), <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=2>. V. Totik records the conjecture and credits D. S. Lubinsky with doubts about it without further regularity, <https://publicatio.bibl.u-szeged.hu/3299/1/Erdos.pdf#page=19>.

## A single arc detects the failure

Use the measure $`w(x)\,dx`$ with $`w`$ bounded, strictly positive and measurable, and all absolute moments finite. For $`n\ge2`$ map the smallest and largest zeros $`u_n,v_n`$ of the monic degree-$`n`$ orthogonal polynomial to $`-1,1`$ by the increasing affine map. Give each mapped zero $`t`$ mass $`1/n`$. The arcsine law $`dt/(\pi\sqrt{1-t^2})`$ makes $`\arccos t`$ uniform on $`[0,\pi]`$.

In particular the open arc $`(\pi/3,2\pi/3)`$ should contain a limiting fraction $`1/3`$ of the angles. Both examples satisfy

```math
 w(x)=o(e^{-|x|^k})\qquad (|x|\to\infty)\quad\text{for every fixed }k>0.
```

* In Theorem 1, $`w=e^{-Q}`$ with $`Q`$ even and entire, $`Q''\ge2`$ on the real line and $`Q'(x)/x`$ nondecreasing for $`x>0`$. Set $`R_1=4`$, $`R_{j+1}=R_j^3`$. At degrees $`n_j=2^{R_j}R_j^4`$ the contracted law tends to $`(2/\pi)\sqrt{1-t^2}\,dt`$. The fraction in the arc tends to $`1/3+\sqrt3/(2\pi)`$.
* In the appendix the weight has narrow peaks at signed powers of two. The extreme zeros grow so much faster than most zeros that the contracted law tends to $`\delta_0`$. The fraction in the arc tends to one. This weight lacks eventual monotonicity.

## The exact criterion for monotone tails

Suppose both $`w(x)`$ and $`w(-x)`$ are nonincreasing for $`x\ge X>0`$. Define the two radii and the width for large $`s`$ by

```math
 b_\pm(s)=\sup\{x\ge X:w(\pm x)\ge e^{-s}\},\qquad
 W(s)=b_-(s)+b_+(s).
```

Theorem 2 gives three equivalent conditions.

1. The contracted zeros converge to the arcsine law.
2. The span $`D_n=v_n-u_n`$ satisfies $`D_{\lfloor cn\rfloor}/D_n\to1`$ for every $`c>0`$.
3. The width satisfies $`W(cs)/W(s)\to1`$ for every $`c>0`$.

Then $`D_n\sim W(n)`$, and the two extremes differ from $`-b_-(sn), b_+(sn)`$ by $`o(W(n))`$ for every fixed $`s>0`$. The criterion allows jumps, unequal tails and arbitrary behavior on the central interval under the standing assumptions.

For even weights in this class it reduces to $`Q(\lambda x)/Q(x)\to\infty`$ for every $`\lambda>1`$, where $`Q=-\log w`$. This is the stronger dilation hypothesis of Erdős with the intended positive $`\varepsilon`$. Without symmetry one radius can fail to vary slowly while the sum still does.

## Proof and sources

OpenAI Codex constructed the weights and developed the proofs. The source comparison explains the sign in the 1972 theorem and the selected degrees in the 1974 example of Erdős and Freud.

* Proof and appendix — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-contracted-zeros/PROOF.md>
* Sources and mathematical review — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-contracted-zeros/REVIEW.md>
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-contracted-zeros) groups the statements from this paper. Each theorem awaits a proof.

<details>
<summary>Citation</summary>

If you use these results, please credit OpenAI Codex and Cinna Davis, *Contracted zeros of orthogonal polynomials with rapidly decaying weights* (2026). Cite <https://itsdavis.com/> and the part of the proof you use at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-contracted-zeros/PROOF.md>. Please cite Erdős for the question and the original authors for earlier results you use. For author background, Cinna Davis’s profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
