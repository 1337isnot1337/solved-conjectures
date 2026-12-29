# Simplices that fit the cube exactly in even dimensions

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**For every even $`n\ge8`$ there is a simplex $`S`$ in the cube $`Q_n=[-1,1]^n`$ such that $`Q_n\subset nS`$, where $`nS`$ is $`S`$ enlarged $`n`$ times about its centroid. This answers a question of Nevskii and Ukhalov, who asked whether this is possible in any even dimension.**

No simplex in the cube can do better: a factor below $`n`$ is never enough. Here is an example in dimension 8. The columns are the nine vertices.

| | $`v_1`$ | $`v_2`$ | $`v_3`$ | $`v_4`$ | $`v_5`$ | $`v_6`$ | $`v_7`$ | $`v_8`$ | $`v_9`$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $`z_1`$ | 1 | 1 | −1 | −1 | 1 | −1 | 1 | −1 | 0 |
| $`z_2`$ | −1 | −1 | −1/9 | −1/9 | 1 | −1/9 | 1 | −1/9 | 4/9 |
| $`z_3`$ | 1/9 | 1/9 | 1 | 1 | 1/9 | −1 | 1/9 | −1 | −4/9 |
| $`z_4`$ | 1/4 | 1/4 | 1/4 | 1/4 | −1 | −1 | 1 | 1 | −1 |
| $`z_5`$ | 1/36 | 1/36 | 1/36 | 1/36 | 1 | 1 | −5/9 | −5/9 | −1 |
| $`z_6`$ | 1/4 | 1/4 | −1/4 | −1/4 | −1 | 1 | 1 | −1 | 0 |
| $`z_7`$ | 1 | −1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $`z_8`$ | 0 | 0 | 1 | −1 | 0 | 0 | 0 | 0 | 0 |

## What was known

Let $`\xi_n`$ be the smallest factor that works for some simplex in the cube. It appears in estimates for polynomial interpolation. Always $`\xi_n\ge n`$.

- $`\xi_n=n`$ if there is a Hadamard matrix of order $`n+1`$ (Nevskii), and for $`n=5`$ and $`n=9`$ (Nevskii and Ukhalov, 2017).
- $`\xi_n=n`$ for all odd $`n`$ (Yitzchak Shmalo, 1 December 2026).
- $`\xi_2=1+\frac{3\sqrt5}5=2.34\ldots`$. For other even $`n`$ only upper bounds above $`n`$ were known, for example $`\xi_8\le\frac{225}{28}=8.03\ldots`$. Whether $`\xi_n=n`$ for some even $`n`$ was [listed as unknown in 2017](https://arxiv.org/pdf/1709.06068v3.pdf#page=5), [2021](https://arxiv.org/pdf/2108.00880v1.pdf#page=24), [2024](https://arxiv.org/pdf/2402.11611v1.pdf#page=12) and in Shmalo's papers of December 2026.

With the new result, $`\xi_n=n`$ holds for every $`n`$ except possibly 2, 4 and 6. For $`n=2`$ it fails.

## How the proof works

Give the vertices positive weights so that the weighted mean is the centre of the cube. Call the simplex tight if every vertex is, among all points of the cube, as far as possible from the opposite face. A tight simplex with equal weights satisfies $`Q_n\subset nS`$.

1. **Splitting.** A vertex of weight $`\beta`$ can be replaced by two vertices whose weights are any two positive numbers with sum $`\beta`$. The dimension goes up by one and the simplex stays tight.
2. **Odd dimensions.** Start with the segment $`[-1,1]`$, whose ends have weight $`\frac12`$. If $`n+1`$ is even, splitting leads to $`n+1`$ equal weights.
3. **Even dimensions.** Now $`N=n+1`$ is odd, and the segment is useless. We need a tight simplex whose weights are multiples of $`\frac1N`$. We found a family of seven points in the six-dimensional cube with weights $`\frac{N-5}{2N},\frac{N-5}{2N}`$ and five times $`\frac1N`$. It is tight when $`N^2-10N+20\ge0`$ and $`N\ge6`$, so for every odd $`N\ge9`$.

## A question on Hadamard matrices

A recent survey of Lassak and Szarek on the Banach–Mazur distance asks whether equality in a certain distance between a simplex and a cube with common centre characterizes the orders of Hadamard matrices ([Problem 25](https://arxiv.org/pdf/2611.21947v1.pdf#page=47)). Equality there means exactly $`\xi_n=n`$. So the answer is no. This already follows from $`\xi_5=5`$, but now all dimensions with equality are known except for the two cases 4 and 6.

## Scope

- We do not decide whether $`\xi_4=4`$ or $`\xi_6=6`$. Numerical searches suggest that both are false.
- Our simplices are not perfect in the sense of Nevskii and Ukhalov. Whether perfect simplices exist in some even dimension remains open.
- The odd case in step 2 is Shmalo's theorem. We include a short proof because the same lemma is needed for even $`n`$.

## Files

- [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/simplices-cube-even-dimensions/PROOF.md): the complete proof.
- [SOURCES.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/simplices-cube-even-dimensions/SOURCES.md): the sources and the search for earlier work.
- [check.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/simplices-cube-even-dimensions/check.py): checks the seven points for odd $`N`$ from 9 to 201 and builds and checks the full simplices in small dimensions, in exact rational arithmetic. The proof does not depend on it.

There is no Lean formalization.
