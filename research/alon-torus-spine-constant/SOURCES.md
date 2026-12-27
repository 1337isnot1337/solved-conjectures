# Sources and prior work

## Primary sources

- N. Alon, *Economical elimination of cycles in the torus*, Combinatorics, Probability and Computing 18 (2009), 619–627, https://doi.org/10.1017/S0963548309009997 , https://web.math.princeton.edu/~nalon/PDFS/torusone1.pdf . Theorem 1 is the upper bound $`O(\log d/m)`$ for the fraction of deleted vertices. Section 5 has the question: "It will be interesting to decide if the size of the smallest spine in $`G(m,d)`$ is in fact upper bounded by an absolute constant times $`(2m)^{d-1}`$." The cycles there have length $`2m`$. The last remark of Section 5 covers odd lengths. Read in full.
- B. Bollobás, G. Kindler, I. Leader, R. O'Donnell, *Eliminating cycles in the discrete torus*, Algorithmica 50 (2008), 446–454, https://www.cs.cmu.edu/~odonnell/papers/eliminating-cycles.pdf . Origin of the problem, the bound $`d^{\log_2(3/2)}m^{d-1}`$ and the case $`d=2`$.
- N. Alon, B. Klartag, *Economical toric spines via Cheeger's inequality*, Journal of Topology and Analysis 1 (2009), 101–111, https://arxiv.org/abs/0809.3169 . The bound $`2\pi\sqrt d\,m^{d-1}`$ and the relation to periodic tilings.

## Related work

- B. Barber, J. Erde, *Isoperimetry in integer lattices*, Discrete Analysis 2018:7, https://arxiv.org/abs/1707.04411 . Ruzsa's sumset method for vertex isoperimetry on Cayley graphs of $`\mathbb Z^d`$. It has no condition on translates and does not treat spines.

## Search for earlier resolutions (27 December 2026)

- The papers that cite the three primary sources in Semantic Scholar and OpenAlex. Those with a title close to the subject were opened: https://arxiv.org/abs/2402.07810 , https://arxiv.org/abs/2301.02862 , https://arxiv.org/abs/2211.09729 . None treats the vertex problem for this graph.
- DataCite descriptions and titles (torus with spine, discrete torus, nontrivial cycles), GitHub code and issue search for the title and for "toric spine", `aadrianvv/kiwi-math-slopdrop`, this repository on both branches with its issues, and several web searches in different wording.
- Not completed: Zenodo's own search refused the request, and one arXiv listing query returned nothing.

No lower bound that grows with $`d`$ and no answer to the question was found.

## Used in the proof

Plünnecke's inequality in the form proved by G. Petridis, https://arxiv.org/abs/1101.3507 , and standard facts on sets of finite perimeter (compactness, lower semicontinuity, the coarea formula, the relative isoperimetric inequality, De Giorgi's theorem) from L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity Problems*, Oxford University Press, 2000.
