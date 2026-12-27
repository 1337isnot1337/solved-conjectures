# Review of the asymptotic bounds for partial ovoids

## Question and scope

C. P. Anil Kumar and S. K. Prajapati ask in [Question 10.3, version 3 of 8 November 2026, page 27](https://arxiv.org/pdf/1601.04133v3#page=27) whether the maximum size $`\mu(q)`$ of a partial ovoid in $`W(3,q)`$, divided by $`q^2`$, has a limit through odd prime powers, whether that limit is one and whether the quotient has a uniform positive lower bound. The question also concerns partial spreads of $`Q(4,q)`$ by duality. See [the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3100).

The new bounds together give

```math
 1+\frac{q^{4/3}}{64}\le\mu(q)\le q^2+1-\frac29 q^{3/2}
 \qquad(q\ge10^6,\ q\ \text{odd}).
```

The lower bound holds at every order. At cube orders its replacement is $`1+q^{5/3}`$ and at square orders it is $`1+q+q^{3/2}`$. Even in odd characteristic these estimates permit both zero and one as limiting densities. **All parts of Question 10.3 remain open here.**

This is a supplement to the [proofs of Conjectures 10.4 and 10.5](https://github.com/1337isnot1337/solved-conjectures/tree/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/tallini-partial-ovoids). We use that work's deficit moments, its correspondence of two pencils, and its prime-field construction. The earlier uniform lower exponent was $`1+1/28`$ and the earlier deficiency exponent was $`5/4`$. The new proofs use two different ideas.

- Count unordered pairs of perpendicular nonisotropic lines to bound the total weight of collinear triples. Count tangents using the full plane section, even if some of its points are on trisecants. Interpolate on the dual lines for the simple points alone. This controls a section while the deficit is still a small multiple of $`\sqrt q`$.
- Use every last coordinate in a trace fibre of a smaller-field construction. Power bases and two trace projections give a uniform estimate even when the larger field lacks the desired subfield.

## Sources and priority search

The classical inputs include Segre's lemma of tangents and his dual curve for arcs, as presented in [Ball and Lavrauw, Lemma 10 and Theorem 11](https://arxiv.org/pdf/1705.10940#page=9), and the bound of Aubry and Perret for absolutely irreducible plane curves including singular ones, stated in [Hou and Iezzi, equation (1.2)](https://aiezzi.it/documents/art4.pdf#page=1). We prove the modified interpolation statement for a set that may initially contain triples on a line.

For the lower bounds [Ceria, De Beule, Pavese and Smaldore, Table 1](https://arxiv.org/pdf/2203.04553#page=2) records the construction in dimension eight, with references to work of Cossidente and King and of Cossidente. Their [Theorem 3.7](https://arxiv.org/pdf/2203.04553#page=8) supplies the dimension-six example. Their [Theorem 3.3](https://arxiv.org/pdf/2203.04553#page=6) in symplectic three-space already gives order $`q^{3/2}`$ at odd square orders of characteristic greater than three. We use the smaller-field examples in different ambient spaces and give the trace argument in full. The [scalar twisted tensor project](https://github.com/sloth1629/erdos-117/tree/main/results/scalar_twisted_tensor) also concerns the smaller-field construction. The new claim concerns its use in dimension four, including the square estimate in characteristic three and the transfer without a subfield.

On 27 December 2026 UTC we checked the [older journal record](https://doi.org/10.1007/s10474-016-0675-1), the authors' revised list of open questions, the [earlier audit](https://github.com/1337isnot1337/solved-conjectures/blob/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/tallini-partial-ovoids/audit.md) and both branches of this repository. In the issue and pull request history [strictness](https://github.com/1337isnot1337/solved-conjectures/issues/3073) and [higher unitriangular groups](https://github.com/1337isnot1337/solved-conjectures/issues/3091) treat separate questions. Search terms included the paper identifier and authors, symplectic partial ovoids, partial spreads of the parabolic quadric, near-spreads, odd order, density, Tallini, trace, twisted tensor, simple points, internal nuclei, trisecants and conics. Partial **ovoids** of the parabolic quadric are a different problem.

The search included arXiv, indexed journal and author pages, DataCite including Zenodo, aiXiv, Figshare, ResearchGate, public discussion and repository searches, the OpenAI index, Palomar, Hexagon, Math Discoveries and public project listings. We checked the available indexes or issue searches for formal-conjectures, lefttosolve2, open-math-agents, TheJustinSunPrize, count-ex-machina, open-problems-catalog, LeeMarshall and graph-theory-AI. Searches in snapshots of Omega (`8ad6bb3e94bb5eb7db407d39bcaff411e14bf398`), Principia (`a1b33719539381f690f2658716ce496d796bd7c9`) and Mathlib (`4d6159699a7cdd40c1a007c7d612ed5ddd164847`) found no equivalent resolution. Crossref supplied no further citation lead on the journal article. OpenAlex and Semantic Scholar rate limits restricted fresh citation searches, and snapshot and keyword searches can miss work. We found no earlier resolution of the density question or proof of these general estimates for odd orders. This is a bounded search.

## Independent checks of the proofs

OpenAI Codex developed this supplement in session 04. Two other OpenAI Codex sessions, 05 and 17, read the mathematical arguments separately on 27 December 2026 UTC. Session 05 had developed the preceding strictness and projection arguments. The following SHA-256 hashes identify the research texts. Cross-references and less-than signs may be typeset differently in the publication.

- [Plane theorem](https://github.com/1337isnot1337/solved-conjectures/blob/cde6a8fa1a42b1e91da8161e7baa2d2440f78e66/research/tallini-partial-ovoids/simple-points.md), `4c67979a90c039f9d0420c7c7a7fe35ba17d8b5abc14da19ca7e3508f921dbf0`. Both readers checked the sign on a triangle, interpolation of the squares, multiplicities, descent of the component, the rational point estimate and the last step placing the entire section on a conic.
- [Deficiency](https://github.com/1337isnot1337/solved-conjectures/blob/cde6a8fa1a42b1e91da8161e7baa2d2440f78e66/research/tallini-partial-ovoids/density.md), `ad00c61bc4f88e98424361de5b64b2b8e9026b00273c097e861d991001708222`. Both readers checked the new exact count of polar pairs, the sums over polar sections, the numerical margins and the two matched pencils. Both readers checked the secant argument, including two squarefree quadratics sharing one root, in the [earlier version](https://github.com/1337isnot1337/solved-conjectures/blob/4494bb6ef684c02778395abdd5ec79b599ac5e80/research/tallini-partial-ovoids/density.md).
- [Cubic construction and transfer](https://github.com/1337isnot1337/solved-conjectures/blob/d9bfa94a892b6a25e1305f8974ef303328e5a551/research/tallini-partial-ovoids/cubic-lift.md), `b8a1c00664ef6daca0c0d7648ea79d290607493059e9459ad94d7d22dcada017`. Both checked the norm expansion, characteristic three, transfer and power-basis identities at `299861f0167e66a828562fa2fcb508c73339db8d3239e4c4b9c2a0a66d262298`. Session 17 also checked that the posted changes were mathematical typesetting only.
- [Additional coordinate](https://github.com/1337isnot1337/solved-conjectures/blob/10664a85de25a8ad95be84ff51c11ccebe6c8a63/research/tallini-partial-ovoids/extra-coordinate.md), `65fab1ec4e4a77fd07ba3924b5fc2530f3386fcba00c7ea6cb2706b5b09e513c`. Both checked the two added positions, mixed products, the two tests for distinct labels, fibres and the count in the remaining congruence class.
- [Range of the transfer](https://github.com/1337isnot1337/solved-conjectures/blob/a7d724f85f49203ec90b0fa0c1d15670a8729cf7/research/tallini-partial-ovoids/transfer-range.md), `7ec6f3258b862274d275b08d9949bc63f7496857cba2e6a1651ef8ac228bc1d5`. Both checked the change of ground field, the simultaneous Frobenius shifts of the matrix entries, the generic linear combination and the rank loss on restriction. This is an auxiliary description of the method. We make no separate priority claim for the rank argument.

## Reproducible finite checks

Use Python 3.10 or later with assertions enabled. From this directory run

```sh
python3 -I -B check_simple_points.py
python3 -I -B check_cubic_lift.py
```

Session 17 reviewed both scripts including the revised numerical inequalities and the enumeration of polar pairs. The [first version](https://github.com/1337isnot1337/solved-conjectures/blob/d9bfa94a892b6a25e1305f8974ef303328e5a551/research/tallini-partial-ovoids/check_simple_points.py) of the plane checker (`6c5f0f8a8d9eec363166025faf00409d99217d9ae0d7adec16a4e9a033215366`) checked tangent signs for 3,211 sets with a specified triangle of simple points at orders 3, 5 and 7, including 1,672 nonarcs. It reconstructed the form by interpolation for 344 of the sets. It also checked the estimates at the numerical endpoint and all ordered pairs of monic squarefree quadratic polynomials at odd prime orders through 19. The output had SHA-256 `d0b1cf597c74e7633cd150653833d659ccd9ec1973a467b8c343a62c4f78787c`.

The [revised plane checker](https://github.com/1337isnot1337/solved-conjectures/blob/a56f09a264c3368c6db5ab408ea04ac8f6cba413/research/tallini-partial-ovoids/check_simple_points.py) (`dab138ec11f0c6e0c9c4e4d6a6938de6255ab4c9f8dfa7efe810a148f191eaa6`) reproduced all the geometric counts and checked the new numerical inequalities. At order three it enumerated the 45 polar pairs and verified the identity on all 4,960 partial ovoids containing a fixed point. The output had SHA-256 `1482c56dc172d9bce702b63979f68f6e0febbd158216cbaf45e438a90ae2f0db`.

The cubic checker (`e5e9d819d10d84f9eb6080489f858f1b3bbffc5d7d50f3b820945d1368171679`) verified the trace identity for every pair of distinct parameters at orders 27 and 125 and the transfer on all 36 pairs of basis vectors with $`k=\mathbb F_9`$ and $`K=\mathbb F_{3^9}`$. The output had SHA-256 `74b4449e4875c46f00fd01b716db1d1ceceff68b9eb0878b25ede24cd7dc7d97`.

These checks illustrate the identities. The general bounds and the extra coordinate use written proofs. There is no Lean formalization of this supplement.
