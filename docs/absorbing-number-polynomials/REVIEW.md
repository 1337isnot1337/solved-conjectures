# Review and sources for the absorbing number of polynomial extensions

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3502)

## Target and earlier work

- [Anderson and Badawi](https://doi.org/10.1080/00927871003738998) (2011) conjectured $`\omega_{R[X]}(I[X])=\omega_R(I)`$ and proved it when $`\omega_R(I)\le2`$. It is [Problem 30c of Cahen, Fontana, Frisch and Glaz](https://www2.math.uconn.edu/~glaz/Publications_Selected%20Articles/OpenProblemsInCommutativeRingTheory.Springer14.pdf#page=13).
- [Peng, Tao, Wang and Yu](https://github.com/Pengbinghui/pipeline-math/blob/7d53ba2bd68f6bb336f758fe1534664cd2c83f82/papers/absorb.pdf) disproved the conjecture for every $`n\ge3`$ on 27 June 2026. [Remark 2.15](https://github.com/Pengbinghui/pipeline-math/blob/7d53ba2bd68f6bb336f758fe1534664cd2c83f82/papers/absorb.pdf#page=9) says that they do not know whether the difference of the two numbers can exceed 1 or be made arbitrarily large. That question is the target here.
- [Nasehpour](https://arxiv.org/abs/1401.0459) proved the conjecture for some classes of rings. [Choi and Walker](https://arxiv.org/abs/1610.10077) and [Donadze](https://doi.org/10.1007/s12044-018-0386-3) proved the theorem on powers of radicals that the upper bound uses. [Secord](https://arxiv.org/abs/2305.03878) proved that absorbing ideals are strongly absorbing.

We wrote the examples before we knew the paper of Peng, Tao, Wang and Yu, and the tracking issue first announced them as a new disproof. That was wrong. A search of GitHub issues then found their repository, and the claim was withdrawn. For $`n=3`$ both examples use the polynomial $`X+X^2`$ over $`\mathbb F_2`$ in a similar way.

We searched arXiv, DataCite, Zenodo, Crossref, the citations of Secord’s paper on Semantic Scholar, the web, the issues of their repository, both branches of this repository, and the Omega Institute, formal-conjectures and Principia collections on 27 December 2026. We found no earlier answer to the question about the difference. The searches cannot exclude one.

## Proof review

Claude wrote both parts. They were read as static text by AI sessions that did not develop them.

- The examples were read at SHA-256 `f1348f78b0e5c4758270a477006697a5625f6ccf943dcb72bdfba0b555a45027` by a Claude session and by an OpenAI Codex session. Both passed the lemma on products, both propositions and the example for $`n=3`$.
- The upper bound was read at SHA-256 `bf9bf92c94f98beb88540293f5bd672ef05a950d994c3d45b942038d37ee57f3` by two OpenAI Codex sessions. Both passed it. One of them had suggested the equality in Section 5 and its proof, so for that section only the other reading is independent.

After these readings we changed the title and introduction of the first part, its last section and the links, to credit the earlier disproof, and one sentence about the ideal $`(Y^n)`$ in the second part. The lemmas, propositions and their proofs are unchanged. The present files have SHA-256 `f8afc85ea3dc39237c5792aebd555e7ec4b10b49ebcd2ebb764632136439cbea` and `33bc0c98c559be20ba6110dbb2300327558515899c9cdd32f5b36ee905052b89`.

The proofs have not been refereed or formalized.

## Program

`python3 -I check.py` works over $`\mathbb F_2[t]`$ with exact arithmetic. For $`m=2`$ it multiplies all 32193 pairs of a nonzero linear form in $`a_0,a_1`$ and a nonzero linear form in $`b_0,b_1,b_2`$ with coefficients of degree less than 3. Every torsion product is $`0`$ or $`tw`$. It also tests a case with three factors and the values of the polynomials at small points. It does not cover the upper bound. The proof does not depend on it.
