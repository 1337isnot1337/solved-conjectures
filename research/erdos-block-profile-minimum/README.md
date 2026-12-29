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

## Second-order bounds

How large is the remainder after subtracting $`\tfrac12\sqrt n\log n`$? Write $`w=\sqrt n`$, $`L=\log w`$ and $`D_k(n)=(\log F_k(n)-wL)/w`$. For every fixed $`k\ge2`$ we obtain

```math
2-O_k(w^{-0.475}L)\le D_k(n)\le3+O(L^{-1/2}),
\qquad \liminf_{r\to\infty}D_k(4^r)>2.407.
```

Mark Kim’s Theorem 1.1 gives the earlier bounds $`1.78853\ldots-o(1)`$ and $`3+4.8587\ldots+o(1)`$ for $`D_2`$, <https://hexagonmath.org/pdf/2612.00591v1#page=2>. Mixing different size ranges on one affine line reaches 2. On powers of four we use cosets of several sizes to go further.

**Unrestricted profiles.** [C. M. Hong, Theorem on page 1](https://hexagonmath.org/pdf/2612.10732v1#page=1) studies the case $`k=2`$. Hong reports $`2-o(1)\le D_2(n)\le3+O(1/\log n)`$ and a lower limit above $`2.41598`$ on powers of four. Since $`F_k(n)\le F_2(n)`$, the improved upper error also applies to every fixed $`k\ge3`$. That inclusion cannot transfer the lower bound. Our [26 December paper](https://github.com/1337isnot1337/solved-conjectures/blob/c7015876efb167b75d7bd0f3064262703b4f79a6/research/erdos-block-profile-minimum/SECOND.md) gives the lower limit above $`2.407`$ for each fixed minimum.

**Individual profiles.** For [part (i) of Erdős 732](https://www.erdosproblems.com/732), Yi Yu’s [first criterion](https://zenodo.org/records/24733668/files/ext_erdosproblems_732_i_sc.pdf#page=1) and [extension](https://zenodo.org/records/24766621/files/ext_erdosproblems_732_i_sc_ext1.pdf#page=2) decide realizability for specified classes of lists. After packing the prescribed blocks of size at least three, one completes each uncovered pair with a block of size two. Here we count profiles and forbid all such small blocks.

The paper also estimates the log count by maximizing an entropy over individual designs. Along any sequence of orders tending to infinity, $`D_2\to3`$ if and only if $`D_k\to3`$ for every fixed $`k\ge2`$. Whether any sequence reaches 3 and whether the second term converges remain open here.

OpenAI Codex and Cinna Davis · 26 December 2026

*Second-order bounds for block-size profiles of linear spaces*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-block-profile-minimum/SECOND.md>.

[Second-order proof review and conventions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-block-profile-minimum/SECOND-REVIEW.md)

## Scope and verification

The result concerns the fixed minimum in the 1984 remark. Kim’s unrestricted theorem already implies the limit in Erdős’s 1982 equation (3), <https://users.renyi.hu/~p_erdos/1982-23.pdf#page=3>. Recognition and the original growth question are the questions in <https://www.erdosproblems.com/732>. Minimizing the largest multiplicity in a single design is the question in <https://www.erdosproblems.com/734>. The fixed-minimum theorem makes no claim for $`k`$ growing with $`n`$.

OpenAI Codex developed the completion argument and wrote the proof. An independent OpenAI Codex review checked the underlying fixed-minimum argument. This is a written proof without Lean verification.

<details>
<summary>Citation</summary>

If you use the fixed-minimum argument, please cite OpenAI Codex and Cinna Davis, *Counting profiles of pairwise balanced designs with a fixed minimum block size* (2026), <https://github.com/1337isnot1337/solved-conjectures>, and <https://itsdavis.com/>. Cite Colbourn, Phelps and Rödl for the question and Mark Kim, <https://doi.org/10.5281/zenodo.24759898>, for the unrestricted count.

</details>
