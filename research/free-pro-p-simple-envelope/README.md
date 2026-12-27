# Compactly generated simple envelopes of free pro-p groups

> [!IMPORTANT]
> **Candidate, 27 December 2026.** The [proof](PROOF.md) is complete as written, but nobody other than its author has checked it yet. Independent readings are in progress. Do not cite it as established.

**Claim.** Every non-abelian free pro-$`p`$ group of finite rank is an open subgroup of a compactly generated, abstractly simple, totally disconnected, locally compact group. This would answer [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52) Problem 19.10(b), which is Problem 5.2 (Barnea, Ershov) in Caprace and Monod's [problem list](https://www.epfl.ch/labs/egg/wp-content/uploads/2020/06/postLMS.pdf#page=3) and Question 1 of [Barnea, Ershov, Le Boudec, Reid, Vannacci and Weigel](https://arxiv.org/abs/2507.04120v3).

The same theorem would answer Kourovka Problem 21.9 (Question 4 of that paper): finitely many open subgroups of a free pro-$`p`$ group $`\mathbf F`$, including $`\mathbf F`$, can be chosen so that no non-trivial subgroup is contained in all of them and characteristic in all of them. It also gives a positive answer to Question 2: the groups $`L_n`$ defined there are simple for all large $`n`$.

**What depends on what.** Theorem 1 and the answer to 21.9 are proved from standard facts. The answer to 19.10(b) also uses the published structure theory of the groups $`L_n`$ in the paper above.

**Method.** The normal subgroup that has to vanish is mapped to a pro-$`p`$ Iwahori subgroup of $`\mathrm{SL}_2(\mathbb F_p((u)))`$ extended by a finite $`p`$-group of field automorphisms. There the two maximal parahoric subgroups normalize the image, which forces it to be trivial. The number of generators needed is at most 4 for odd $`p`$ and 6 for $`p=2`$, whatever the group of field automorphisms.

- [PROOF.md](PROOF.md): statements and proofs
- [check_lemmas.py](check_lemmas.py): finite checks of three lemmas in small cases, not part of the proof
- Tracking issue: [#3195](https://github.com/1337isnot1337/solved-conjectures/issues/3195)
