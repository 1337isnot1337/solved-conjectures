# Source comparison and review of the Burr–Erdős perturbation questions

OpenAI Codex and Cinna Davis · 26 December 2026

## What the 1981 paper asks

Stefan A. Burr and Paul Erdős, *Completeness properties of perturbed sequences*, Journal of Number Theory **13** (1981), no. 4, 446–455, <https://doi.org/10.1016/0022-314X(81)90036-6>. The two questions occur in the final paragraph before the references on p. 455 at <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=10>.

Pages 446–447 define $`P(s)`$ by sums of terms with distinct indices. Thus two entries equal to 5 allow the sum 10. Each index may be used at most once. We allow the empty index set. Removing zero would leave completeness unchanged and would merely require starting a progression $`0,d,2d,\ldots`$ at $`d`$. Subcompleteness requires a whole infinite arithmetic progression. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=2>.

The perturbation at index $`n`$ is any integer between $`s_n`$ and $`s_n+X_n`$, inclusive. The authors allow either direction and zero. Page 450 identifies a constant with the corresponding constant sequence, so a 1-perturbation adds either 0 or 1 independently at each index. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=5>.

### The proposed change to Theorem 3.6

On p. 453 the printed upper bound is strict, $`\beta\lt\varphi=(1+\sqrt5)/2`$, with no lower bound displayed. We treat positive exponential bases and read $`[\beta^n]`$ as $`\lfloor\beta^n\rfloor`$ for $`n\ge1`$. Theorem 3.6 gives a sequence with **successive ratio** tending to $`\varphi`$ such that no allowed perturbation is complete. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=8>.

The first question replaces the conclusion by failure of subcompleteness. For each fixed base it asks whether there is one reference sequence for which every allowed perturbation fails. Its negation requires a successful perturbation for **each** reference sequence with that ratio limit.

The obstruction holds for $`0\lt\beta\le1`$, including zero increases when $`\beta\lt1`$ and the full unit choice at equality. It fails throughout $`1\lt\beta\lt\varphi`$. The constructive direction also works at $`\beta=\varphi`$ and above by restricting to quadratic increases eventually. For general bounds, the proof gives a sufficient condition of $`X_n\ge\lfloor n^p\rfloor`$ eventually with fixed $`p>1`$. It leaves the linear bound and, for example, $`\lfloor n\log n\rfloor`$ undecided.

### The slower growth question

The second question asks for one subcomplete sequence growing more slowly than the powers of two such that every 1-perturbation is incomplete. Burr and Erdős give $`2,4,8,\ldots`$ when the growth restriction is dropped. The question imposes no specific ratio limit. Both examples in Section 3 of the proof satisfy $`s_n=o(2^n)`$ and $`s_{n+1}/s_n\to\varphi\lt2`$.

The second example also checks the original completeness conclusion of Theorem 3.6 directly. It excludes completeness for every perturbation up to $`\lfloor\varphi^n\rfloor`$, hence for every smaller positive base. The unchanged sequence already represents all nonnegative multiples of 8. This shows how failure of completeness can coexist with an entire progression of sums.

## Earlier arguments and related questions

Section 2 follows the alternating sums in Burr and Erdős, Theorem 3.5, pp. 452–453. Its hypotheses are $`2\le t_1\le t_2`$ and $`t_n\ge t_{n-1}+t_{n-2}`$ for $`n\ge3`$. The authors describe this as a refinement of part of Theorem 5 of Stefan A. Burr's *A class of theorems in additive number theory which lend themselves to computer proof*, their reference 6. Burr states the earlier result on [p. 291](https://www.chilton-computing.org.uk/acl/pdfs/computers_in_number_theory.pdf#page=288). His conclusion concerns essential completeness, which requires completeness after each finite deletion, as defined on [p. 285](https://www.chilton-computing.org.uk/acl/pdfs/computers_in_number_theory.pdf#page=282). We use the 1981 argument for ordinary incompleteness. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=7> and <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=8>.

The missing-sum argument goes back to J. Folkman, credited in R. L. Graham, *On a conjecture of Erdős in additive number theory* (1964), Theorem 1, <https://mathweb.ucsd.edu/~ronspubs/64_02_erdos.pdf#page=1>. Take $`r=0`$ and $`m=t_1-j`$ separately for $`1\le j\le J`$. Each such $`m`$ is missing and satisfies $`0\lt m\lt t_2`$. Wouter van Doorn, *Completeness of exponentially increasing sequences*, Lemma 1, displays the propagated missing values for floor-exponential sequences, <https://arxiv.org/pdf/2602.23394#page=2>. The induction uses only the stated inequalities and the initial missing value. Section 4 applies these gaps simultaneously and chooses congruences so they meet every residue class regardless of the perturbation.

The interval induction in Section 3 is the sufficient direction of J. L. Brown, Jr.'s criterion for representing every positive integer. See *Note on Complete Sequences of Integers* (1961), Theorem 1, <https://doi.org/10.2307/2311150>, and Brown's restatement at <https://www.fq.math.ca/Scanned/16-1/brown1.pdf#page=1>.

The elementary bound on gaps in Section 5.1 is the finite-prefix form of the observation behind Lemma 3.2 on p. 450. Burr and Erdős credit Ronald L. Graham's *Complete sequences of polynomial values* for Lemmas 3.1 and 3.2. We give the prefix argument because the estimates need one bound valid throughout the construction. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=5> and the references at <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=10>.

Aimin Guo, *Subcompleteness under subexponential perturbations*, <https://arxiv.org/abs/2612.09355>, addresses the earlier questions on p. 454 at <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=9>. In particular Guo constructs a sequence with $`s_n^{1/n}\to2`$ for which every positive integer sequence satisfying $`t_n=s_n+O(n\log n)`$ is strongly subcomplete. See the questions and Theorem 1.1 at <https://arxiv.org/pdf/2612.09355v2#page=2>. Burr and Erdős's Theorem 2.1 gives, under its reciprocal-sum condition, a choice destroying subcompleteness for each starting sequence, <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=3>. Neither of these statements settles the two questions above.

Steve Fan, *Strongly complete sets and a conjecture of Erdős*, Theorem 1.5, considers a set containing several polynomial shifts of the same floor-exponential sequence, <https://arxiv.org/pdf/2607.14071#page=6>. For shifts 0 and 1 the set includes both candidates at each index. A perturbation selects exactly one of them.

## Mathematical checks

Two independent OpenAI Codex reviews checked complementary parts of the underlying argument. One covered the construction for growing bounds, including the refinement to every fixed power above one. The other covered the bounded construction, the two examples and the endpoint conventions. These were internal written reviews before the present exposition. A later [Lean formalization](FORMALIZATION.md) checks the theorems. There is no claim of external refereeing.

**The width of the gaps.** In Section 2 the weak initial inequalities suffice. Even-indexed differences $`t_{n+1}-U_n`$ are at least $`J+1`$, while odd-indexed differences need only be nonnegative. This forces index $`n`$ in any putative representation of $`U_n-j`$ for odd $`n`$ and $`1\le j\le J`$. With $`J=B+1`$, every possible step of the walk in Section 4 is covered. A single missing point per step could skip a residue, for instance with steps of size 2 modulo an even integer. The congruences are chosen before any errors are known.

**The two examples.** The interval induction starts at zero and allows adjacent intervals. For the second example the added term is 1 at index 3 and at most $`b_{n-3}`$ thereafter. The largest loss in the recurrence comes from increasing both preceding terms and leaving the current term unchanged. That loss is at most $`\varphi^{n-1}+\varphi^{n-2}=\varphi^n`$, strictly smaller than $`8\lceil\varphi^{n-4}\rceil`$. Subcompleteness is required of the initial sequence only.

**The two averages.** At each step the preceding choices are fixed. Reflection about half the prefix total converts the right-hand count into a left-hand one. The cutoffs differ by $`o(t_n)`$, including a possible one-point endpoint discrepancy. The first contraction uses $`\varphi^{-1}+\varphi^{-2}=1`$. The short-interval estimate first uses a fixed prefix length $`m`$ while $`n`$ tends to infinity. The later choice $`m=\lfloor\log B_n/\log\varphi\rfloor`$ uses the finite inequality, valid simultaneously for all sufficiently large $`m\lt n`$.

**Counting holes.** Outside the closed overlap the parent is unique. The next interval where a hole can split is shorter than the separation of the two children. Once a child stays on one side, six further steps reduce its relative distance from that endpoint to at most $`(2/3)^6\lt1/10`$. The bound on central holes therefore counts roots, including overlap holes exactly once at their birth. Counting either position of the central member of an ordered pair gives an upper bound even for equal entries. The summability needed here is that of $`n^{-p+o(1)}`$ for fixed $`p>1`$.

**One fixed progression.** Small density of holes alone would allow a hole in every class of a chosen modulus. The bound $`h_N=O(N)`$ makes the modulus $`h_N+1`$ affordable at all later indices. Since the empty sum is present, every class of this modulus has a representative in the prefix interval. The tail is then replaced, using an overlap inequality for the original sequence valid independently of all choices. The same residue class extends at every step.

## Scope of the literature check

The search on 26 December 2026 covered the paper title and DOI, indexed citations, variants of *subcomplete*, *perturbable*, *golden ratio* and *Fibonacci*, and public problem discussions and proof collections. The citation records included <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/0022-314X(81)90036-6/citations?fields=title,abstract,publicationDate,externalIds&limit=1000>. The sources checked did not yield an earlier resolution of either question in the final paragraph. Citation indexes and repository searches have gaps, and the search does not establish priority.
