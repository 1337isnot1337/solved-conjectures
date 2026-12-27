# Harmonic measure on spheres of hyperbolic groups

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3597)

**Question.** Gábor Pete, [*Probability and Geometry on Groups*](https://math.bme.hu/~gabor/PGG.pdf) (version of 3 April 2024), Exercise 9.20, marked `***`:

> Does every finitely generated group have a generating set in which the harmonic measures $`\nu_n^o`$ on the spheres $`L_n:=\partial_V^{\rm in}B_n(o)`$ are roughly uniform in the sense that there exist $`0<c,C<\infty`$ such that for each $`n`$ there is $`U_n\subset L_n`$ with $`\nu_n^o(U_n)>c`$ and $`c<\nu_n^o(x)/\nu_n^o(y)<C`$ for all $`x,y\in U_n`$?

**Answer.** No. In a hyperbolic group that is not virtually free, such as the fundamental group of a closed surface of genus 2, no finite symmetric generating set works. A set $`U\subseteq L_n`$ on which the harmonic measure varies by at most a factor $`C`$ has harmonic measure $`O_C(n^{-1/2})`$.

For every non-elementary hyperbolic group and every generating set, the property holds exactly when the Green distance is within a bounded distance of a multiple of the word distance. See [PROOF.md](PROOF.md).

**What is used.** Ancona's inequality, the theorem of Blachère, Haïssinsky and Mathieu on the equality $`h=\ell v`$, and the theorem of Gouëzel, Mathéus and Maucourant that $`h<\ell v`$ if the group is not virtually free. The remaining step is that the logarithm of the harmonic measure has unbounded fluctuations. The proof exchanges blocks of steps along the walk and applies Sperner's theorem.

**Earlier work on the same quantities.** We found no earlier statement of this answer. These papers come closest.

- Tanaka, [*Hausdorff spectrum of harmonic measure*](https://arxiv.org/abs/1411.2312). Theorem 6.1 gives $`-\frac1n\log\nu(x)\to h/\ell`$ for the hitting distribution on thickened spheres. This is the first-order size, and it allows rough uniformity on an exponentially small set. The proof of Theorem 5.8 goes further. It codes the harmonic measure by a Gibbs measure in which $`\log G(e,\xi_n)`$ is a Hölder ergodic sum, and shows that this sum is cohomologous to a constant if $`h=\ell v`$. With the converse and the standard central limit theorem for such sums, this should give a second proof of the unbounded fluctuations. The paper does not state that consequence, and we have not written it out. The proof here uses no coding.
- Cantrell and Tanaka, [*The Manhattan curve, ergodic theory of topological flows and rigidity*](https://arxiv.org/abs/2104.13451), and Cantrell and Pollicott, [*Central limit theorems for Green metrics on hyperbolic groups*](https://arxiv.org/abs/2404.11512). They prove central limit theorems with a zero-variance criterion for two metrics. Elements are counted uniformly, on word spheres for two word metrics or in balls of a strongly hyperbolic metric. They are not sampled from harmonic measure on word spheres.
- Björklund, [*Central limit theorems for Gromov hyperbolic groups*](https://arxiv.org/abs/0905.1297). A central limit theorem for the Green distance at time $`n`$ of the walk, not at the hitting point of a word sphere.
- Blachère, Haïssinsky and Mathieu, [Proposition 3.10](https://arxiv.org/abs/0806.3915), shows that harmonic measure is well spread on spheres of the Green distance. The question here is about spheres of the word distance.

**Status.** Written proof, read in full by one independent reader ([review record](REVIEW.md)). A separate search for earlier answers is still open.
