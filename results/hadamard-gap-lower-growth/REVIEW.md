# Review record for the lower radial growth of Hadamard gap series

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

The claim was announced in [issue #3322](https://github.com/1337isnot1337/solved-conjectures/issues/3322).

[Problem 5.67 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=110) takes an analytic function in the unit disc with Hadamard gaps whose largest term $`m_0(r)`$ tends to infinity. It asks whether the set of $`\theta`$ for which $`|f(re^{i\theta})|/m_0(r)`$ has a positive lower limit as $`r\to1`$ must have measure 0. The theorem here answers yes.

## Mathematical readings

* A second Codex session of the campaign read the whole proof and compared the statement with the source. Verdict: no gap.
* A second Claude session read the whole proof and rederived each step by hand. Verdict: no gap. It did not check the remark about the earlier theorem of Gnuschke and Pommerenke.

Both readings used the file with SHA-256 `b9ccb202d5fb3c8af93859cd38dcad586b080fe7f6b645b639dbe83c33ae72b8`. The published file has SHA-256 `9687cad36167423478a4e34a9bc3466e9c0878e73dc9184d72727f2710b4f794`. It differs only in formatting that GitHub needs. 10 operator names were rewritten, and one display formula inside a list was moved into the text line. A script undid these changes and recovered the reviewed file byte for byte.

These are internal readings of the mathematics. They do not judge priority.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Citing papers.** The papers that Semantic Scholar lists as citing the two papers of Gnuschke and Pommerenke from 1985 and 1986 were judged by title. None treats this question. The zbMATH review of the 1987 paper “On dominance in Hadamard gap series” describes bounds for coefficients, which is a different subject.
* **Databases.** arXiv, DataCite, GitHub issues and code, two public collections of proofs and web searches contain no answer.
