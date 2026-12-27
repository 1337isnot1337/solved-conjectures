# Ackelsberg–Richter’s Freiman theorem for density

**A set with small doubling and positive natural density fits in a Bohr set with boundedly many frequencies if the widths may vary. A single common radius can require logarithmically many frequencies.**

[Question 16.10 of Ethan Ackelsberg and Florian K. Richter](https://arxiv.org/pdf/2604.12864v1#page=114) asks whether a set of positive integers of density $`\alpha`$ whose pairwise sums have density at most $`K\alpha\lt1`$ lies in a Bohr set of dimension $`O_K(1)`$ and density $`O_K(\alpha)`$. Each condition of a Bohr set tests how close a multiple of a frequency is to an integer. The question leaves the higher-dimensional width convention unspecified.

- With one tolerance per frequency, the answer is **yes**. The container includes every element. The proof also works with a bound on the lower density of the sumset.
- With one common tolerance, the answer is **no**. The sharp worst-case dimension has order $`\log(2/\alpha)`$ at fixed doubling, even at doubling one for centered sets. If integer translates are allowed, the threshold is $`3/2`$. Below it a single residue class suffices. At it two residue classes already force logarithmic dimension.

The key step in the positive direction concerns a sequence of finite approximations. A short relation among the limiting frequencies would force the original set to miss intervals $`[x,2x]`$ for arbitrarily large $`x`$, contradicting positive natural density. This keeps the density bound valid even when the limiting frequencies have other rational relations.

[Written proof](PROOF.md) · [Source search and self-audit](REVIEW.md) · [Exact finite checks](check.py) · [Issue 1375](https://github.com/1337isnot1337/solved-conjectures/issues/1375)

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project. The proof has been self-checked. It has no independent review or external refereeing. The common-radius obstruction has a [Lean proof](FORMALIZATION.md); the rest of the result does not.

**Lean status:** partial. [`AckelsbergRichterBohr.lean`](../../lean/Conjectures/AckelsbergRichterBohr.lean) formalizes the lower bound on the dimension of a common-radius Bohr set, using only the standard axioms. The finite checks do not enter the proof.

If you use this result, please credit the authors of the original question and cite [Cinna Davis](https://itsdavis.com/) and the [proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ackelsberg-richter-density-freiman/PROOF.md). For author context, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
