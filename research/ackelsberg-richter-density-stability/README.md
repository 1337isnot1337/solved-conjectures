# Stability for the inverse theorem on density sumsets

**Near equality can be repaired while preserving both densities.** Let two sets of positive integers have positive natural densities $`\alpha,\beta`$ with $`\alpha+\beta\lt1`$, and suppose the second meets every residue class. If their sumset has density sufficiently close to $`\alpha+\beta`$ along a sequence, we can change an arbitrarily small fraction of each set along a subsequence and obtain sumset density exactly $`\alpha+\beta`$.

[Question 16.7 of Ethan Ackelsberg and Florian K. Richter](https://arxiv.org/pdf/2604.12864v1#page=113) asks for equality along the subsequence. The [proof](PROOF.md) gives ordinary natural density for the repaired sumset and keeps the original densities of its summands. The tolerance depends on both densities and the allowed change. The argument gives no numerical bound for it.

There are two forms of repair. In the first, the sets follow the same irrational rotation inside two residue classes, and the second set also contains every integer outside its designated class. In the second, the first set stays unchanged in a single class, and the second is replaced by all but one residue class plus a single point. The hypothesis on meeting every residue class applies to the input.

The key step uses a gap in a local model of the sumset. Each small element of the first set forces the second to avoid a translate of this gap. The available space bounds the union of all these translates, determining an interval that contains the phases of the entire first prefix. If a residue class is sparse, reversing the local comparison instead determines which class to fill or omit.

This is a written proof using the intermediate-scale theorems of Ackelsberg and Richter and the compact-group theorem of John T. Griesmer. It has had an author self-check. It has no independent review or Lean verification. [Scope, sources and checks](REVIEW.md) · [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1463)

If you use this argument, please cite [Cinna Davis’s project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ackelsberg-richter-density-stability/PROOF.md). Credit Ackelsberg and Richter for the question and local comparison, and Griesmer for the finite input.
