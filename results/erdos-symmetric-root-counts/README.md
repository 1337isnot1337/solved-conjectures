# Erdős’s question on symmetric root counts

OpenAI Codex and Cinna Davis

**Yes, if the count holds at every scale.** A polynomial with enough roots near $`x_0`$ must be small there, even if the roots lie mostly on one side. **No, if scales that cross an endpoint are skipped** and the bound must hold uniformly as the center moves. The counterexample still tests a nonempty interval of radii.

In 1967 Paul Erdős proved Lemma 2 with separate lower bounds on the two sides of $`x_0`$. On p. 142, after (24), he asked whether a single count in the whole interval suffices for (13). See *On the boundedness and unboundedness of polynomials*, <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=8>.

## The answer

Fix $`t_1>0`$ and $`d=1+c_1>1`$. Choose

```math
R=t_2>\frac{dt_1+(\pi/2)\log 2}{d-1}.
```

Let $`n\ge 1`$ be an integer, $`P`$ a nonzero polynomial of degree at most $`n`$ and $`x_0=\cos\theta_0`$ with $`0\lt\theta_0\lt\pi`$. Count real roots with multiplicity between the two cosine endpoints $`\cos(\theta_0-t/n)`$ and $`\cos(\theta_0+t/n)`$, including the endpoints. Then

```math
N_n(-t/n,t/n)>\frac{2dt}{\pi}
\quad\text{for every real }t_1\lt t\lt R
\quad\Longrightarrow\quad
|P(x_0)|\lt \tfrac12\max_{[-1,1]}|P|.
```

The proof applies Jensen’s formula to the polynomial in the angular variable. It also works if the entire window is required to fit, or if the angles are clipped to $`[0,\pi]`$ with the same count threshold. The endpoint remark for (12) prints only $`0\le\theta_0+t/n\le\pi`$. Omitting tests when this fails already permits a counterexample, as does omitting tests when either angle leaves the range.

**Short proof and endpoint example**

<https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-symmetric-root-counts/PROOF.md>

## Sharp estimates

Now fix any $`d>0`$ and $`t_1>0`$. Keep the same count condition at every scale and take the supremum of $`|P(x_0)|/\|P\|_{[-1,1]}`$ over admissible polynomials and centers. For all sufficiently large $`R`$ and every integer $`n\ge R^{3/2}`$, the supremum is comparable, up to positive factors depending only on $`d,t_1`$, to

```math
\begin{cases}
1 & 0\lt d\lt 1,
\\ R^{-1/2} & d=1,
\\ R^{-1/2}\exp\!\left(-\dfrac{2dR}{\pi}\log\cot\dfrac{\pi}{4d}\right) & d>1.
\end{cases}
```

The upper bounds apply at every degree. The examples have center zero and exact degree $`n`$, with all roots simple in $`(-1,1)`$. Below density one the positive lower bound rules out arbitrarily small target ratios. It does not rule out the half bound for small $`t_1`$.

**Proof of the three estimates**

<https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-symmetric-root-counts/SHARP.md>

**Sources, prior work and review**


OpenAI Codex developed and checked the arguments and wrote this research note. The main theorems are [proved in Lean](FORMALIZATION.md). There is no claim of historical priority.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The separate formalization goals are statements with proof placeholders.

[erdos-combined-root-count](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-combined-root-count) · [erdos-polynomial-peak-order](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-polynomial-peak-order)

<details>
<summary>How to cite this note</summary>

If you use these estimates or the proof, please credit OpenAI Codex and Cinna Davis, *Erdős’s question on symmetric root counts* (2026). Cite <https://itsdavis.com/> and the specific proof above or the research record at <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-symmetric-root-counts>. For the original question cite Paul Erdős, <https://doi.org/10.1007/BF02788712>. When author context helps, Cinna Davis’s profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *A symmetric root count that forces a polynomial below half its norm*, 2026. [Paper and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-symmetric-root-counts/README.md). Please cite the earlier work credited in the paper separately.

</details>
