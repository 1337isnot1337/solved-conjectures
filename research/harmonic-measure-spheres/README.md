# Harmonic measure on spheres of hyperbolic groups

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3597)

**Question.** Gábor Pete, [*Probability and Geometry on Groups*](https://math.bme.hu/~gabor/PGG.pdf) (version of 3 April 2024), Exercise 9.20, marked `***`:

> Does every finitely generated group have a generating set in which the harmonic measures $`\nu_n^o`$ on the spheres $`L_n:=\partial_V^{\rm in}B_n(o)`$ are roughly uniform in the sense that there exist $`0<c,C<\infty`$ such that for each $`n`$ there is $`U_n\subset L_n`$ with $`\nu_n^o(U_n)>c`$ and $`c<\nu_n^o(x)/\nu_n^o(y)<C`$ for all $`x,y\in U_n`$?

**Answer.** No. In a hyperbolic group that is not virtually free, such as the fundamental group of a closed surface of genus 2, no finite symmetric generating set works. A set $`U\subseteq L_n`$ on which the harmonic measure varies by at most a factor $`C`$ has harmonic measure $`O_C(n^{-1/2})`$.

For every non-elementary hyperbolic group and every generating set, the property holds exactly when the Green distance is within a bounded distance of a multiple of the word distance. See [PROOF.md](PROOF.md).

**What is used.** Ancona's inequality, the theorem of Blachère, Haïssinsky and Mathieu on the equality $`h=\ell v`$, and the theorem of Gouëzel, Mathéus and Maucourant that $`h<\ell v`$ if the group is not virtually free. The new part shows that the logarithm of the harmonic measure has unbounded fluctuations. It exchanges blocks of steps along the walk and applies Sperner's theorem.

**Status.** Written proof, checked by the author only. An independent proof review and a separate search for earlier answers are requested.
