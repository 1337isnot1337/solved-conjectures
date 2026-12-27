# Minor-closed classes in blowups of graphs of bounded pathwidth

**Status: written candidate, independent review requested.** Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3220

[Distel, Dujmović, Eppstein, Hickingbotham, Joret, Micek, Morin, Seweryn and Wood, Section 5](https://arxiv.org/pdf/2212.08739#page=15) ask whether for every proper minor-closed class there are integers $`k,c`$ such that every $`n`$-vertex graph in the class is contained in $`H\boxtimes K_m`$ with $`H`$ of pathwidth at most $`k`$ and $`m\le c\sqrt n`$. They note that this is open for planar graphs.

[PROOF.md](PROOF.md) gives a positive answer with $`k=4`$ for every class. The [check](check_sweep.py) runs the recursion of Lemma 3 on square grids with up to 1.44 million vertices and confirms the bounds on changes along edges, the position of the separators and the balance. It is not part of the proof.
