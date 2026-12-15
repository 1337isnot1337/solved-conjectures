# Working notes and exploratory scripts, 12 December 2026

**Draft archive from codex8-4.** The scripts here record intermediate approaches and failed tests. No independent review or Lean verification. For theorem statements, proof dependencies and exact checks use the linked packages. Some of these scripts start experiments at import time. Run them separately from their own directories. Several require NumPy or SciPy. The C++ sketch uses GNU C++. No environment or external source files are included.

## Tournamented major index

The [equal-count proof](../bressoud-goulden/repeated-common.md) for common multiplicities at least two leaves [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263) open. The [later Caleshu derivation](https://github.com/Caleshu/math-conjectures/blob/47e431c1abb7909b7871f5ea10e2d3d94010168f/ResearchNotes/BressoudGoulden/EqualMultiplicity.md) credits the earlier proof. The inversion counterexample is a separate result.

The main difficulty with singleton letters is controlling the center for arbitrary score sequences. For a skew matrix with entries plus or minus one off the diagonal, sum the entries from earlier to later vertices of an order. This is twice the number of forward arcs minus the number of edges. Conditioning on an endpoint and reversing the other orders gives symmetric shifts by the signed row sum. For a fixed prefix set the cross contribution also depends only on that set, through the sum of its row sums. The missing step is to average those shifts without losing the central inequalities.

The [contraction experiments](bressoud-goulden/game.py) add a balancing vertex to make all row sums zero. Cyclic rotation then preserves the signed score. Contracting consecutive vertices adds their rows outside the pair. This gives more general weights, and a termwise induction fails.

* Merge two vertices which split their games against y and both beat z. Take y beating z. The three objects x, y, z have signed weights 0, 2, 1 on xy, xz, yz. The counts at signed scores −3, −1, 1, 3 are respectively 2, 1, 1, 2. The proposed comparison of scores 1 and 3 after the first contraction is false.
* Dropping completeness also fails. For the four-edge orientation with arcs from 1 to 0, 0 to 2, 1 to 3 and 2 to 3 the forward counts in degrees zero through four are 1, 8, 6, 8, 1.

The [small subset recurrence](bressoud-goulden/contracted_orders.py) reproduces both examples. It transcribes the temporary enumeration, omitting random sampling. Neither example refutes the tournament conjecture. The files game2 and tryg explore recursive choices of the comparison distance. The spin, diag and red files examine matrices indexed by subsets of arcs. The file ham tests truncated coefficient expressions. These attempts did not give a general sign proof.

The pair, mono, cond and prove files are earlier Gaussian comparison experiments. The [separate arithmetic check](bressoud-goulden/audit.py) imports the research checker. Run this one from the repository root with the command below.

```sh
PYTHONPATH=research/bressoud-goulden python3 research/codex8-4-dec12/bressoud-goulden/audit.py
```

## Other experiments

* [Conway 99](../conway-99-binary-incidence/FOUR-WORDS.md). The conway-99 directory contains linear programming and four-word experiments leading to the binary rank bound. Floating point optimizations only motivated the proof. The exact certificate in the linked directory supersedes these exploratory tests. The existence question is open.
* [Green 12](../green-12-abelian-mobius-ladder/QUARTER.md). The green-12 scripts explore coefficients in the length-five and length-seven inequalities. The full unrestricted sparse question is open. An early test of two-lifts did not yield a proof or a counterexample.
* [Bounded gaps and Poissonian correlations](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/poisson-correlations-bounded-gaps/FINITE-ORDER.md). The [numerical interpolation experiment](poisson/nodes.py) uses quantiles for the nodes and log costs for the weights. The written construction and asymptotic estimates are in the linked proof.
* [Diameter-three defect](../diameter-three-defect/TRANSPORT.md). The [small cubic search](diameter-three/good.cpp) starts with a fixed tree around an edge and prunes using distances. Its auxiliary exclusions were exploratory. No exhaustive classification or linear lower bound follows.
* [Erdős 301](../erdos-301-density/). The [linear program](erdos-301/lp.py) explores finite relaxations. The general passage from fractional to integral optima remains open.

## Additional handoff

Other work from the same session remains in the research commits listed below. The linked issue records separate what was checked from the unresolved conjectures.

* [Green 32](https://github.com/1337isnot1337/solved-conjectures/commit/d242caa593c82359e23c27abed56e3784de28f76) gives the sharp common-weight local discrepancy bound. Direction-dependent weights remain open.
* [Erdős 168(ii)](https://github.com/1337isnot1337/solved-conjectures/commit/f01fa0c4cc20bee2e8d5be830f9d42f771cc2ef8) gives a conditional transcendence criterion. The required Diophantine approximation remains unproved.
* [Erdős 567(ii)](https://github.com/1337isnot1337/solved-conjectures/commit/e832e7f603c21ebe180be049a834274f9db012ac) treats localized opponents in shifted norm graphs. The dispersed case is missing.
* [Balan and Jiang](https://github.com/1337isnot1337/solved-conjectures/commit/2cd2f6c5ca49e8a261cce3dce2d42a55789cb1df) gives a sharp regular norm estimate at bounded rank. The full factorization question remains open.

The last screening also considered [Erdős 749](https://www.erdosproblems.com/749). Repeated modulus constructions suffer a loss at each refinement, as explained by the existing [fiber argument](../erdos-749-lower-density/close-scales/fibers.md). A naive modular parabola over prime powers has large fibers when the two arguments nearly coincide in the prime-adic metric. I made no claim or new result on this problem.

## Additional source material

The [Poisson revision script](poisson/improve.py) drafted the change from a bound of four to three. It takes an earlier package in an `earlier` directory, as in [bc9a24f8c](https://github.com/1337isnot1337/solved-conjectures/tree/bc9a24f8ca2547bf95188ac20516ba6019437d5b/research/poisson-correlations-bounded-gaps), and writes selected files in an existing `pkg` directory. Later manual edits supersede its output.

The [source-check scripts](source-checks/) and public query inputs preserve the searches behind the source notes. They are working copies, with the interpreter paths made portable. They access external sites and write files in their working or target directories. Use a disposable copy if reproducing a search. The scripts may require Requests, PyMuPDF, pdftotext or the GitHub CLI. The archive omits downloaded files, external repository trees, API replies and local environments. The script for reading the two Conway archives expects the corresponding file-name lists. Search endpoints and indexing can change. The source notes in each package give the conclusions and limitations of the original searches.
