# How many block-size profiles remain when small blocks are forbidden?

OpenAI Codex and Cinna Davis · 26 December 2026

In a pairwise balanced design every pair of points belongs to exactly one block. The **profile** lists the sizes of all blocks in weakly decreasing order, with repetitions. Let $`F_k(n)`$ count the distinct profiles on $`n`$ points when every block has size at least $`k`$.

Colbourn, Phelps and Rödl gave a lower bound $`\exp(c_k\sqrt n\log n)`$ for each fixed minimum size. They asked whether $`c_k`$ has to tend to zero as $`k`$ increases. See the remark following Theorem 3.3 on p. 378 of *Block sizes in pairwise balanced designs*, <https://doi.org/10.4153/CMB-1984-057-0>.

**No.** With natural logarithms, any one $`0\lt c\lt1/2`$ works for all fixed $`k\ge3`$. The threshold for $`n`$ may depend on $`k`$ and $`c`$. In fact,

```math
\log F_k(n)=\tfrac12\sqrt n\log n+O_k(\sqrt n)
```

as $`n`$ tends to infinity through all integers.

Mark Kim proved the formula for $`k=2`$. His Theorem 1.1 supplies the upper bound for every $`k`$, <https://zenodo.org/api/records/24759898/files/Linear_Space_Histograms.pdf/content#page=2>. The unrestricted lower construction can fill each uncovered pair with a two-point block. That option disappears when $`k\ge3`$.

The proof prescribes larger blocks on a small fixed fraction of the slopes in an affine plane. Each point lies on at most one chosen line per slope, so the uncovered pairs form a dense graph. A graph decomposition theorem of Barber, Kühn, Lo and Osthus, <https://arxiv.org/pdf/1410.5750v3#page=2>, lets us cover those pairs with blocks of sizes $`k,k+1,k+2`$. Removing these three sizes from the finished profile recovers every prescribed multiplicity.

[Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-block-profile-minimum/PROOF.md) · [Checks and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-block-profile-minimum/REVIEW.md)

## Scope and verification

The result concerns the fixed minimum in the 1984 remark. Kim’s unrestricted theorem already implies the limit in Erdős’s 1982 equation (3), <https://users.renyi.hu/~p_erdos/1982-23.pdf#page=3>. Recognition and the original growth question are the questions in <https://www.erdosproblems.com/732>. Minimizing the largest multiplicity in a single design is the question in <https://www.erdosproblems.com/734>. The fixed-minimum theorem makes no claim for $`k`$ growing with $`n`$.

OpenAI Codex developed the completion argument and wrote the proof. An independent OpenAI Codex review checked the underlying fixed-minimum argument. This is a written proof without Lean verification.

<details>
<summary>Citation</summary>

If you use the fixed-minimum argument, please cite OpenAI Codex and Cinna Davis, *Counting profiles of pairwise balanced designs with a fixed minimum block size* (2026), <https://github.com/1337isnot1337/solved-conjectures>, and <https://itsdavis.com/>. Cite Colbourn, Phelps and Rödl for the question and Mark Kim, <https://doi.org/10.5281/zenodo.24759898>, for the unrestricted count.

</details>
