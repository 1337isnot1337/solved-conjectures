# Review record for Murai’s question on Hadamard gap series

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

The claim was announced in [issue #3335](https://github.com/1337isnot1337/solved-conjectures/issues/3335).

[Problem 5.71 in arXiv:1809.07200v2, page 111 of the text](https://arxiv.org/pdf/1809.07200v2#page=112) takes an analytic function $`f(z)=\sum_{k\ge1}a_kz^{n_k}`$ in the unit disc with $`n_{k+1}/n_k\ge q\gt1`$ and $`T(r,f)\to\infty`$ as $`r\to1`$. It asks: “Does $`\delta(w,f)=0`$ hold for every (finite) complex number $`w`$?” The theorem here answers yes.

## Mathematical readings

* A second Codex session of the campaign read the whole proof and compared the statement with the source. Verdict: no gap.
* A second Claude session read the whole proof and rederived each step by hand. Verdict: no gap. It did not check the remarks on earlier results.

Both readings used the file with SHA-256 `96690a2f7a5902c3379547f7c563b9b8686e1cd141fe99a971b3a5986df60f5e`. The published file has SHA-256 `3c352335dde3229467dec3a3681c1d647d7aff4c805048abb73cad2b5a7bb148`. It differs only in formatting that GitHub needs. 2 operator names were rewritten, and one display formula inside a list was moved into the text line. A script undid these changes and recovered the reviewed file byte for byte.

These are internal readings of the mathematics. They do not judge priority.

## Numerical check

The bound of Theorem 1 was tried on 18 lacunary sums with ratios about 2, 1.5 and 1.25 and with six types of coefficients, each with 110 values of the constant $`A`$. The largest mean found was 0.65. Four sums that are flat to high order at one point gave at most 1.75. This is a check for errors in the statement. The proof does not use it.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer in general.

* **The source.** The 2018 edition says that no progress has been reported.
* **Earlier theorems.** Murai (*J. London Math. Soc.* 21, 1980) settled the case in which the coefficients do not tend to 0. [Tsuboi](https://doi.org/10.3836/tjm/1502179223) (*Tokyo J. Math.*, 2017) gives a sufficient condition when they tend to 0 and calls the general case a natural question. The version of this paper in his thesis was read. The descriptions of Murai’s work here follow it.
* **Citing papers.** The papers that Semantic Scholar lists as citing Fuchs (1967), Murai (1982 and 1983) and Tsuboi (2017) were judged by title. None treats this question.
* **Related work.** [Nazarov, Nishry and Sodin](https://arxiv.org/abs/1301.0529) bound logarithmic integrals of Fourier series with random signs. Fuchs’s conjecture, which [Eremenko](https://arxiv.org/abs/2609.28443) disproved in 2026, concerns logarithmic derivatives of entire functions and is a different question.
* **Databases.** zbMATH, arXiv, DataCite, web searches and the issues of this repository contain no answer.
