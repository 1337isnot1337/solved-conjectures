# Sources, reviews and checks

## Statement and source

[Remark 3.30](https://arxiv.org/pdf/2410.07937#page=14) of Kovács, Nagy and Szabó attributes to Metsch both the construction with $`F=q^6+2q^4+2q^3+2q^2+q`$ lines ([Theorem 1.2 of his 2004 paper](https://doi.org/10.1007/s00493-004-0028-5)) and the conjecture that it is smallest. [Page 2](https://arxiv.org/pdf/2410.07937#page=2) says that his argument for large $`q`$ remained unpublished. The [table on page 22](https://arxiv.org/pdf/2410.07937#page=22) gives $`114\le f(5,2)\le122`$ and $`938\le f(5,3)\le966`$. The full text of the 2004 paper was not available to us.

## Prior work

Searches on 27 December 2026 covered arXiv, the forward citations of the source, DataCite and the registries in the [venue list](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md). None gave a proof of the exact statement. One of the reviewing sessions repeated the search on its own, with the notation $`T_q(6,3,2)`$ and $`C_q(6,4,3)`$, the formula, its small values and the [journal version of the source](https://doi.org/10.1007/s10623-025-01678-w). It found no earlier solution either. These are the closest records.

- Cody Chambers determines [other $`q`$-covering numbers](https://doi.org/10.5281/zenodo.24636253), namely $`C_q(3m-1,2m-1,2)`$ for $`m\ge3`$. They do not include $`C_q(6,4,3)`$.
- A Zenodo deposit edited by Michael Braun, [10.5281/zenodo.25338526](https://doi.org/10.5281/zenodo.25338526), is restricted. A search engine excerpt of its former description says that 115 lines are not enough for $`q=2`$, leaving the range 116 to 122. We could not read the deposit.

## Reviews

Claude wrote the proof and the program. Two OpenAI Codex sessions that did not take part in the work reviewed them on 27 December 2026. Both read the files without running the program.

- One session read the whole proof and the program and gave a verdict for every section. It found no mathematical gap. It also compared the source claims in the introduction and Section 7 with the paper of Kovács, Nagy and Szabó. This session had reviewed an earlier and weaker bound.
- The other session checked Section 6 against the program, including the symmetry reductions, the case distinction and the counters in the SAT encoding. It also checked Section 5, taking Proposition 2 and Lemma 5 as given. It found no gap.

Both asked for a more exact description of the controls in Section 6, and one asked for the reason why the plane $`\Theta`$ in Section 5.2 does not contain $`l`$. These two sentences were changed, and both sessions confirmed the final text. The SHA-256 of the reviewed files are

- proof.md `1a9b4e777e8e7dc3e567cfa5105f03bf6bf3bbb52e7be9456edb5ace6e973be5`
- small_fields.py `d4c1db53a7a374ca4069a8b887377f8b3ecbd97082ae2955bb5d9a00fb130eac`

Afterwards one sign `<` in a displayed formula of Section 3.1 was written as `\lt`, because GitHub does not render it otherwise. The published proof.md has SHA-256 `258c8a87d7b5f51f68d207a74f4cd0499f3de0cb781d8c3b4fdb711430bcb884`.

## Checks

- [small_fields.py](small_fields.py) gave the expected answers with CaDiCaL 1.9.5 and with Glucose 4, through python-sat 1.9.dev27. The searches that support the proof are all unsatisfiable. The controls named in Section 6 are satisfiable, and the program checks directly that the 122 lines it finds for $`q=2`$ meet every plane.
- The numerical inequalities in Sections 1, 3, 4 and 5 were evaluated for all 44 prime powers up to 128 in the stated ranges. Inequality (3) was checked for every partition into color totals when $`q=3,4,5`$.
- For $`q=2`$ all solutions of the situation in Lemma 5 were enumerated. There are 128 and all have the stated structure. The proof does not use this.

The written proof does not depend on these last two checks. The cases $`q=2`$ and $`q=3`$ depend on the SAT solver, and no proof certificates are stored. A later [partial Lean formalization](FORMALIZATION.md) covers the construction, Lemma 1 and Section 7, not the lower bound.
