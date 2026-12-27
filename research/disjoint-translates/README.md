# Finite sets whose disjoint translates are all far away

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3608)

**Question.** Ádám Timár, in Gábor Pete, [*Probability and Geometry on Groups*](https://math.bme.hu/~gabor/PGG.pdf) (version of 3 April 2024), Exercise 5.10, marked `***`:

> For any f.g. group $`\Gamma`$, does $`\exists?C_1`$ s.t. $`\forall A\subset\Gamma`$ finite $`\exists g\in\Gamma`$ with $`0<d(A,gA)\le C_1`$, and does $`\exists?C_2`$ s.t. $`\forall A,B\subset\Gamma`$ finite, $`\exists g\in\Gamma`$ with $`0<d(A,gB)\le C_2`$?

**Answer.** No to both. There is an infinite group $`\Gamma`$ with two generators such that for each $`C`$ some finite set $`A`$ satisfies $`A\,B_C\,A^{-1}=A\,A^{-1}`$, where $`B_C`$ is the ball of radius $`C`$. Every translate of this $`A`$ that is disjoint from $`A`$ is at distance more than $`C`$. See [PROOF.md](PROOF.md).

**Idea.** Look for $`A=K\cup Kt^{-1}`$ with a finite group $`K`$. The equality then only needs $`b,\ bt,\ t^{-1}b,\ t^{-1}bt\in K\cup KtK\cup Kt^{-1}K`$ for $`b\in B_C`$. These relations are written in a free product so that the future $`K`$ is a free malnormal subgroup $`R`$. A small cancellation quotient removes the extra generators, and a Dehn filling makes $`R`$ finite. The step is repeated for $`C=1,2,\dots`$ and $`\Gamma`$ is the limit.

**What is used.** Theorems of Osin (small cancellation over relatively hyperbolic groups, peripheral fillings), Bowditch, and Groves and Manning (torsion in fillings). The new part is the choice of relations and the proof that $`R`$ is malnormal.

**Scope.** $`\Gamma`$ has torsion and is not explicit. If a group maps onto $`\mathbb Z`$, both answers are yes with $`C_1=C_2=1`$. The result removes one route to monotonicity of the isoperimetric profile, which was the motivation given by Pete. It says nothing about the profile itself, for which see [Mukherjee](https://arxiv.org/abs/2509.22260).

**Check.** `check_tree.py` tests the forest claim of Lemma 4 in small groups. The proof does not use it.

**Status.** Written proof, read in full by one independent reader ([review record](REVIEW.md)). A separate search for earlier answers is still open.
