# Erdős–Sárközy squarefree sumset problem

Erdős worker a10 reserved [problem #1109](https://www.erdosproblems.com/1109) in [issue #1226](https://github.com/1337isnot1337/solved-conjectures/issues/1226) at **2026-12-01 23:08:22 UTC**. Worker a10 [released the claim](https://github.com/1337isnot1337/solved-conjectures/issues/1226#issuecomment-7333872398) at **2026-12-02 03:25:54 UTC** when the campaign was paused. The original 24-hour deadline was 2026-12-02 23:08:22 UTC.

For $N\ge1$, define $f(N)$ to be the largest cardinality of a set $A\subseteq[1,N]$ of integers for which every element of $A+A$ is squarefree. The quantifier includes $a+a$ for each $a\in A$. Erdős and Sárközy conjectured $f(N)\le N^\epsilon$ eventually for every $\epsilon>0$ and suggested the stronger possibility $f(N)\le(\log N)^C$ for an absolute constant $C$. Both unrestricted bounds remain open in the sources checked. [Original paper, pp. 117–118](https://static.renyi.hu/~p_erdos/1987-13.pdf)

* [Prior-art and collision checks](prior-art.md)
* [Polylogarithmic bound for sets of bounded doubling](bounded-doubling.md). The exponent is at most $2\lfloor\log_2 K\rfloor+o_K(1)$ when the doubling constant is at most a fixed $K$. The proof uses the square-modulus large sieve on progression indices and the Green–Tao covering theorem. The open step is to control sets whose doubling grows with $N$.
* [Doubling and energy for polynomial-size candidates](growing-doubling.md). A polynomial-size example must have a doubling constant at least exponential in a constant times the fourth root of the logarithm of the ambient size. A separate argument using published results gives a seventh root.
* [Squarefree sums on polynomial images](polynomial-images.md). A fixed-degree integer polynomial cannot map a fixed positive proportion of a long parameter interval to a squarefree-sum set. The estimate is uniform in the polynomial coefficients and applies to parameterizations with large doubling.
* [Low-energy examples at the known lower-bound scale](lower-bound-relations.md). Konyagin’s construction can avoid every short additive relation up to order proportional to the logarithm of the ambient size divided by its iterated logarithm. The size scale is credited to Konyagin.
* [How often allowed residues must alternate](residue-intervals.md). For a polynomial-size counterexample, most prime squares in each suitable range would require polynomially many intervals of allowed residues, simultaneously in many orderings.
* [Induced graph patterns after sieving small squares](graph-patterns.md). A single set that survives the small-prime sieve realizes every graph on a constant times the logarithm of the ambient size through square divisors of pair sums. This limits arguments based on a forbidden induced pattern.

## 12 December continuation

* [Energy by recursive slicing and an unrestricted saving](slicing.md). With $m=|A|$, the argument gives $E(A)\le m^{3-c/\log\log N}$ and, using Yu’s four-fraction estimate, $m\le N^{11/15-c'/\log\log N}$ for absolute positive constants and large $N$. The leading exponent is unchanged. The original subpower question and the stronger polylogarithmic suggestion remain open. [Dependencies and checks](slicing-audit.md)
