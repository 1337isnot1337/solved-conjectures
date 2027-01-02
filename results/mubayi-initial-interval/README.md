# Mubayi’s non-jump interval question

**Partial theorem, 11 December 2026.** For every uniformity $`r\ge5`$ there is an interval of non-jumps starting at the first possible positive Turán density $`\alpha_r=r!/r^r`$. Its relative length can be chosen independently of $`r`$.

The new cases are **five through nine**. [Gu](https://zenodo.org/records/22667633) had shown that the endpoint is a non-jump. [Li and Liu](https://arxiv.org/abs/2610.07049v2) give the full interval for sufficiently large uniformities and credit Li, Liu and Mubayi for the initial interval from ten onward. Above selected triples of Gu’s construction we exchange two vertices of a bipartite graph. These exchanges force nearly equal coefficients in Li and Liu’s family of cubic polynomials.

Mubayi asked whether **every** number from the threshold up to one is a non-jump for each uniformity at least five. The argument rules out a return of jumps arbitrarily close to the threshold. It leaves intermediate densities in small uniformities open.

- [Proof and exact statement](PROOF.md)
- [Sources, prior results and verification limits](REVIEW.md)
- [Rational arithmetic and finite examples](interval_check.py)
- [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1413)

**Lean status:** full for the initial interval theorem. Written proof with finite arithmetic checks. The [Lean formalization](FORMALIZATION.md) proves the theorem without assuming a published result. There is no independent mathematical review or external refereeing.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4038](https://github.com/1337isnot1337/solved-conjectures/pull/4038).

## Citation

If you use this result, please credit the authors of the cited constructions and cite [Cinna Davis](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mubayi-initial-interval/PROOF.md). For author context, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
