# Ordinary-card cofactor square matching and response observability

1 January 2027. Research checkpoint for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). **Restricted sufficient criterion, not a solution of the general conjecture.** No equitable quotient, named fiber, marker, labelled full graph, simple spectrum or bound on walk corank is assumed. The argument is self-audited; no independent review or Lean verification. No priority claim.

## Data and criterion

Let G be any finite simple graph of order n≥3, and choose one ordinary card C=G−v. Give C arbitrary coordinates 1,…,m, m=n−1, with adjacency M. Let p=det(zI−A) for G; q=det(zI−M) for C; q_i=det(zI−M_{−i}) for C−i. The ordinary deck gives p (classical Tutte characteristic-polynomial reconstruction) and the multiset of n original deletion polynomials. Remove **one occurrence** of q from that multiset, leaving indexed occurrences p_j, j=1,…,m. No identification of survivors with occurrences is assumed.

For each pair i,j form
```text
D_ij = p_j q − q_i p.
```
Allow i→j only if D_ij is a square in Q[z], including zero. All its coefficients are integers, so a rational polynomial square root, if it exists, is integral by Gauss's lemma. Choose the nonzero root s_ij with positive leading coefficient, or zero for D_ij=0. Keep the edge only when F_ij=s_ij/q is O(z^−1) and b_ij=[z^−1]F_ij belongs to {0,1}. Additional necessary tests include nonnegative Laurent coefficients (any finite tested prefix), and the degree consistency b_ij=deg_G(j)−deg_C(i), where deg_G(j)=|E(G)|−|E(card j)| can be read from p_j because characteristic coefficients give edge counts. These are exact polynomial or coefficient tests.

**Theorem A.** A perfect matching in this bipartite relation exists. Let E* be precisely the edges lying in at least one perfect matching (test an edge by fixing it and matching the rest). If for every i the b_ij on E* are constant in j, then G is reconstructible from its ordinary deck. It suffices to find one card satisfying this criterion. Repeated original polynomials are distinct occurrences for matching purposes, but give identical functions in a fixed row.

**Proof.** In C coordinates the unknown border of G is the binary column u, with zero new diagonal. With T=(zI−M)^−1, f=Tu and h=q/p, the Schur/block inverse identity gives
```text
h^−1 = z−uᵀTu,
(zI−A)^−1_{v,i}=h f_i,
(zI−A)^−1_{i,i}=T_ii + h f_i².
```
Diagonal cofactors are q_i/q and p_j/p. For the actual occurrence j belonging to survivor i we obtain
```text
f_i²=(p_j q−q_i p)/q².
```
Indeed q f_i=(adj(zI−M)u)_i is a polynomial. The Laurent series f_i=Σ_{k≥0}(M^k u)_i z^−k−1 has nonnegative integer coefficients, so if nonzero it selects exactly the positive-leading square root; q is monic. Its z^−1 coefficient is u_i. If f_i=0 then u_i=0. Thus the actual bijection of survivors to occurrences is a perfect matching of allowed edges, including when degree or Laurent tests are applied. Any deck mate can be relabelled so its selected card equals this very M, and the same necessity holds. If all possible matching edges in every row give the same bit, that bit is the unique border entry in every mate. Therefore all mates are isomorphic to G. ∎

## B. Forced full responses, rather than just the neighbor bits

Let S be the rows in which every edge of E* has the same rational function F_ij (not necessarily the same occurrence). Let T_0 be the rows in which the bits b_ij disagree. The coordinates of u outside T_0 are already forced. For i∈S and 0≤k<m the coefficient [z^−k−1]F_i is a known linear equation (M^k u)_i.

**Theorem B.** Form the integer matrix L with rows (e_iᵀM^k)|_{T_0}, i∈S, 0≤k<m, after subtracting the contributions from the already known coordinates. If L has full column rank, or more generally if ker L contains no nonzero vector in {−1,0,1}^{T_0}, the graph is reconstructible. More generally uniqueness of a compatible binary solution of the inhomogeneous system suffices.

Two possible borders have identical forced entries and identical forced responses. Their difference is a ternary vector supported on T_0 and belongs to ker L. Under the stated condition it vanishes. Existence is guaranteed by the actual graph; no claim is made that rank suffices when S is empty and T_0 is nonempty. Cayley–Hamilton for M shows that the first m coefficients suffice for these full-response linear equations. In particular, if just one survivor i has a forced response and e_i is cyclic for M, the corresponding m rows span the full card space, so all bits are forced by its response alone. This is an observability condition, not an assumption that arbitrary card vertices can be aligned with the full deck.

There is also a two-sided version. From every actual card the complement is available, so use paired occurrences (p_j, pbar_j) from the same original ordinary card. Remove one paired occurrence (q,qbar) rather than independently removing polynomials. Repeat the square test for the complement, with card matrix Mbar=J−I−M and border e−u. Require both tests and bbar_ij=1−b_ij. For rows with forced complement responses, [z^−k−1]Fbar_i=e_iᵀ Mbar^k(e−u), giving additional linear constraints on u. Stack these rows (negating for u) with L. The same ternary-kernel or full-rank proof applies, without assuming the two matrices have the same observable spaces. All data come from actual ordinary cards, not a polynomial reconstruction hypothesis.

## C. Exact spectral-border feasibility

For any perfect matching π, form the rational column F with F_i=F_{i,π(i)}. A matching is realizable as a simple extension of C with full characteristic polynomial p and the stated multiset of original deletion polynomials if and only if both
```text
(zI−M)F = constant binary column u,
z−uᵀF = p/q.
```
Necessity is the block formula above. Conversely these conditions give F=(zI−M)^−1u, determinant q(z−uᵀF)=p, and the diagonal cofactor formula makes its survivor deletion polynomial exactly p_{π(i)}; the new vertex deletion polynomial is q by construction. For a paired complement test the analogous full response and Schur consistency must also hold, with e−u. This equivalence is about spectral data and one ordinary card, not sufficiency for equality of ordinary decks. To certify an ordinary deck mate, compute its actual cards and compare the multisets of graph isomorphism types. To certify reconstructibility it is enough that the algebraic tests leave only one border up to automorphisms of C; they need not distinguish permutations of identical occurrences.

A useful divisibility check across **rows for one occurrence**: if i and i' are both allowed for j, then
```text
(s_ij−s_i'j)(s_ij+s_i'j) = p(q_i'−q_i).
```
If p has an irreducible factor of degree > n−2, then both roots have degree≤n−2 (including zero), so one factor on the left must vanish. The positive-leading convention implies s_ij=s_i'j, and hence q_i=q_i'. Consequently if all the q_i of C are distinct, each occurrence has at most one allowed row, and Theorem A applies. This observation is only a sufficient algebraic criterion; high-degree spectral factor cases may already fall under classical controllability results. In general, a reducible p can split its prime factors between the sum and difference, so this argument cannot force equality. No division by p at an individual eigenvalue is used.

## D. Exact illustrative calculation

The seven-vertex example has vertex set 0,…,6 and edge list 01,02,06,13,16,24,35,36,45. Take C=G−0 and use survivor order 1,…,6. The arrays below give integer polynomial coefficients in **ascending** powers of z. The occurrence order in the calculation is the actual survivor order for diagnostic comparison, but the algorithm only uses the multiset.

```text
p = [-8,-11,12,19,-4,-9,0,1]
q = [-1,4,8,-2,-6,0,1]
p_j =
[-4,0,9,0,-6,0,1]
[0,6,8,-4,-7,0,1]
[-1,4,8,-2,-6,0,1]
[-1,4,7,-4,-7,0,1]
[0,6,8,-4,-7,0,1]
[-4,0,9,0,-6,0,1]
q_i =
[0,3,0,-4,0,1]
[2,4,-2,-5,0,1]
[0,2,0,-3,0,1]
[0,1,-2,-4,0,1]
[2,3,-2,-4,0,1]
[0,3,0,-4,0,1]
```

Degree-only matching allows both neighbor bits in rows 1,4,5,6, even after restricting to edges in perfect matchings. Exact square testing leaves the following complete allowed columns (each is in a perfect matching):
```text
row | columns | bit
1   | 1,6     | 1
2   | 2,5     | 1
3   | 3       | 0
4   | 4       | 0
5   | 2,5     | 0
6   | 1,6     | 1
```
The six diagonal square roots, again ascending coefficients, are
```text
[2,2,-3,-3,1,1]
[4,6,-2,-5,0,1]
[-1,-4,-3,2,2]
[1,0,-2,0,1]
[-4,-5,2,3]
[2,2,-3,-3,1,1]
```
Hence the unique border is (1,1,0,0,0,1), even though different matchings remain. Reproduction: for each adjacency matrix (full, card and deletions) run Faddeev–LeVerrier with B_0=I, c_k=−tr(MB_{k−1})/k, B_k=MB_{k−1}+c_k I. For every D_ij, cancel zero leading coefficients, check even degree and integer-square leading coefficient, and recursively solve descending coefficients of the root from its top coefficient. Square the completed root and compare every coefficient exactly. Fix each edge and enumerate matchings of this small example to verify support. The arrays and all 36 tests were obtained by direct integer arithmetic; this example is an illustration of the arbitrary-order criterion, not a new finite-order reconstruction result.

## E. Audit and prior work

- The p reconstruction is classical, not an assumption of the open polynomial reconstruction problem. Hagos, [EJC 7 (2000), R12](https://doi.org/10.37236/1490), establishes reconstruction of p from both deletion-polynomial multiset and its complement; ordinary decks contain both. Tutte's full-card result is also classical. Both apply at n≥3.
- Jacobi's cofactor identity, the Schur inverse and positive Laurent normalization are standard ingredients; see Godsil and Smith, [Strongly Cospectral Vertices, arXiv:1709.07975](https://arxiv.org/abs/1709.07975), Theorem 8.1 for the two-vertex resolvent minor. Matching feasibility and matrix observability are also classical.
- Sciriha and Borg, [Reconstruction from one labelled card and more, LAA 693 (2024), 271–287](https://doi.org/10.1016/j.laa.2023.08.009), is close prior work on how spectral/eigenspace data can supplement a feasible card. Read the authors' abstract and publisher's theorem excerpts; [institutional full text](https://www.um.edu.mt/library/oar/handle/123456789/116150) is restricted. Do not claim that square matching or the sufficient conditions above are first in the literature without a full comparison. Sciriha's [Graphs with a common eigenvalue deck](https://doi.org/10.1016/j.laa.2008.06.033) likewise supplies earlier spectral reconstruction results in specific classes. Hagos's theorem and these papers are not unrestricted graph reconstruction.
- Contemporary status: [FormalConjectures' reconstruction statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Wikipedia/ReconstructionConjecture/) still lists the universal ordinary-vertex statement as open. [Rutz 2612.12018](https://aixiv.online/abs/2612.12018) addresses distinct walk sequences, a restricted claim. Existing research has examined the primary paper's weighted-count argument; it is not a universal proof. The live catalogue's [non-main-width partial](https://itsdavis.com/solved-conjectures/results/kelly-ulam-nonmain-spectral-width/proof/) has narrower explicitly stated Lean scope. Earlier venue checks and caveats remain in #1643; fresh bounded search on one-card reconstruction, square cofactors, polynomial decks and spectral extension found the sources above, not an unrestricted resolution. Full-paper access and exhaustive priority remain limitations.
- Audit: all signs are fixed using actual nonnegative adjacency before any hypothetical signed transformations. Every deck mate has C up to relabelling; matched deletion polynomials need not be unique. Complement occurrence pairing is justified by actual graph cards. The tests are necessary, not proven sufficient for universal uniqueness; exact spectral feasibility alone does not imply equality of ordinary decks. Square matching can leave multiple candidate bits, rank can fail, and the divisibility condition may be unavailable. These are precise remaining gaps. No independent reviewer or separate task was used.

Next: combine both spectral response tables with the deck-reconstructible total walk generating function to derive additional linear constraints on candidate functions and row sums. Seek an actual graph where adjacency-only square matching leaves a binary ambiguity but combined response constraints eliminate it; do not mistake failure to find a small example for a universal theorem.
