# An ordinary card modular degree certificate beyond walk-space neighborhoods

31 December 2026. Partial research for Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This is a different, scalar polynomial route from the singleton/pair signed-block program: it places **no restrictions on full response class sizes, equitability, walk rank or spectrum multiplicities**, and uses a single actual card together with ordinary-deck invariants. The coprime special case is equivalent to the known card-walk-space neighborhood criterion, which is not claimed as new. The more general noncoprime residue-degree certificate is the proposed extension. General Kelly–Ulam remains open; historical priority unverified.

## 1. Deck-visible scalar data

Let G be a finite simple graph of order n>=3, with A its adjacency. Let

    p(z)=det(zI−A),
    x(z)=(zI−A)^(-1)1.

The ordinary deck determines p and the full response functions x_i associated with the corresponding omitted card occurrences. The latter is the rooted walk reconstruction of Godsil–McKay (1981), Theorem 2.4, also derived in Rutz's later [pinned manuscript Section 2](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex). The full degree of each occurrence is the second Laurent coefficient of x_i at infinity.

Let P(z) be the monic least common denominator of all x_i. It is the product of the distinct main eigenvalue factors, lies in Q[z], and has degree the full walk rank w. Define f_i=P x_i, monic polynomials of degree w−1 (all have leading coefficient one because x_i=z^(-1)+O(z^(-2))). The full multiset of these polynomials, their degrees of vertices, and their association to omitted card occurrences are intrinsic to the ordinary deck.

Choose one actual unlabelled card omitting vertex v, with adjacency A0 in any fixed order of its n−1 surviving vertices. The omitted occurrence's f_v is known. Write p0=det(zI−A0) and

    y=(zI−A0)^(-1)1.

Every card vertex j has its own computable function y_j and card degree, with no correspondence to the full vertex labels assumed. Let b be the actual unknown binary neighbor column of v in this card. Schur complement and the walk equation give

    p = p0 [z−b^T(zI−A0)^(-1)b],
    x_surviving = y + x_v (zI−A0)^(-1)b.

Define the monic polynomial

    Q_b = p0 / gcd(p,p0).

This is the reduced denominator of b^T(zI−A0)^(-1)b, since that rational function equals z−p/p0. Moreover it is the **common reduced denominator of the vector** (zI−A0)^(-1)b. Indeed in the real symmetric spectral decomposition the scalar residues at distinct card eigenvalues lambda are squared norms ||E_lambda b||². A pole is absent exactly when E_lambda b=0, the same condition for the vector's pole to be absent. All poles are simple and no scalar cancellation between these squared norms can hide a vector pole. Thus the vector multiplied by Q_b is polynomial. Q_b is deck-visible without knowing b, even for a card with repeated eigenvalues or many invisible directions.

Multiplying the second walk equation by P Q_b gives the exact polynomial congruence, for each actual surviving card vertex j corresponding to some full occurrence i,

    P Q_b y_j ≡ Q_b f_i  (mod f_v).                         (1)

The left side is polynomial: the displayed equality differs from Q_b f_i by f_v times the polynomial vector Q_b (zI−A0)^(-1)b. This also follows without assuming that y individually has denominator Q_b; the identity is the reason the product is polynomial.

Put

    D_v=gcd(f_v,Q_b),  H_v=f_v/D_v,  Q_1=Q_b/D_v.

Then Q_1 and H_v are coprime by the Euclidean factor multiplicities. Divide (1) by D_v, which divides its left polynomial, and invert Q_1 modulo H_v. We obtain a deck-computable label for each actual card vertex:

    label(j) = Q_1^(-1) [P Q_b y_j / D_v] mod H_v
             = f_i mod H_v.                                (2)

If H_v=1, use the unique zero residue. This calculation is over Q[z] and is valid with repeated roots or zeros of x_v overlapping other spectral polynomials. It does not evaluate a rational function at a pole, nor assume any assignment of the full occurrence to the card vertex. Only the polynomial residue label is recovered.

## 2. Reconstruction certificates

**Degree separation.** If for this card the full response polynomials of different degrees of vertices have different residues modulo H_v, then the label in (2) determines every surviving vertex's full degree. Subtract its card degree: the difference (0 or 1) is exactly its incidence with the omitted vertex. Adding that vertex with these determined incidences reconstructs the graph. The same algorithm applies to any mate's identical ordinary deck; an isomorphism of the chosen unlabelled card preserves all its computed labels and extends by the forced incidence.

A stronger than necessary hypothesis is that all distinct f_i have distinct residues. In particular the coprime case D_v=1 ensures this when w>1, since different monic degree-(w−1) polynomials differ in degree at most w−2, smaller than degree H_v=w−1. When w=1 all full degrees agree and regular graph reconstruction is already classical.

**Weaker degree-gap separation.** It actually suffices that no two possible full degrees in the same residue class are consecutive integers: on an actual card vertex of degree d, only full degree d or d+1 is possible. If at most one of those belongs to its residue's full inventory, incidence is again determined. Distinct remote full degrees may share the residue without difficulty.

**Multiplicity saturation, still weaker.** Remove exactly the omitted occurrence from the known full polynomial inventory. For each residue class R let a_d count survivors in the full inventory with degree d and residue R; let c_d count actual card vertices of degree d and label R. Let B_d count neighbors of the omitted vertex amongst survivors of full degree d in R. Then

    c_d=a_d−B_d+B_(d+1).

Starting above the maximum possible degree with B=0 and descending determines every B_d. The number of card vertices in the label/degree cell (R,d) that must receive a new edge is exactly B_(d+1). If for every such cell this number is zero or c_d, all incidences are forced at once, proving reconstruction even when residue classes contain consecutive degrees. As a further sufficient case, if the actual card's automorphism group acts transitively on all simultaneous choices of these prescribed subset sizes within the cells, any feasible completion is isomorphic to any other. Feasibility exists because the card came from G. No claim that arbitrary choices satisfy all spectral constraints is needed.

All three tests are intrinsic to the ordinary deck and an actual card, without class extraction hypotheses. They can be applied to any omitted occurrence. In particular no rank condition is imposed on the full graph or on the card, and no correspondence among surviving vertices of different cards is assumed.

## 3. Exact meaning of the coprime special case and earlier overlap

This section prevents overclaiming the coprime observation. The 2025 primary paper of [Wang, Wen and Guo, EJC 32(4) P4.33](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/), Theorem 3, characterizes generalized cospectral rooted comparisons by an orthogonal transformation of the card fixing ones and intertwining A0 and the neighbor vector. Hence if b lies in the card walk space, every such transformation fixes b, giving ordinary reconstructibility. This includes Hong's controllable-card result and does not require a separate new proof from us.

In fact the coprime condition D_v=1 above is **equivalent** to b belonging to the card walk space. Here is the exact spectral explanation. For each distinct card eigenvalue lambda with E_lambda b nonzero, the factor (z−lambda) occurs once in Q_b. The full response at the omitted vertex satisfies

    x_v(z) = [1+b^T(zI−A0)^(-1)1] /
               [z−b^T(zI−A0)^(-1)b].

At such a lambda the denominator has a simple pole of nonzero residue. The numerator either has a simple pole with residue <E_lambda b,E_lambda 1>, or is analytic. Thus x_v is finite there, nonzero exactly when this inner product is nonzero (and otherwise zero).

In the full graph, an eigenvector at lambda has root coordinate zero whenever E_lambda b nonzero: projecting the card block eigenvector equation into E_lambda forces the root coordinate times E_lambda b to vanish. The card part of those full eigenvectors consists precisely of vectors in E_lambda orthogonal to b. Hence lambda is a main eigenvalue of the full graph iff E_lambda 1 has a nonzero component orthogonal to E_lambda b. Equivalently lambda is a root of P iff that component is nonzero.

Since f_v=P x_v, if E_lambda 1 is a nonzero scalar multiple of E_lambda b, then x_v(lambda) is finite nonzero and P(lambda) is nonzero, so f_v(lambda)!=0. Otherwise, either E_lambda 1=0 (then x_v(lambda)=0) or it has a nonzero component orthogonal to E_lambda b (then P(lambda)=0 while x_v finite). In either case f_v(lambda)=0. Therefore Q_b, which is square-free, shares exactly those factors with f_v for which the nonzero E_lambda b is **not** in the span of E_lambda 1.

A vector belongs to the card walk space precisely when each of its eigenspace projections belongs to the corresponding one-dimensional span of the projected ones (zero span for non-main eigenvalues). Thus gcd(f_v,Q_b)=1 exactly when b belongs to that space. The noncoprime modulus in (2) retains all remaining polynomial information even if that known criterion fails. The degree-gap and multiplicity-saturation tests are the proposed generalization; we do not count the coprime case as a new discovery.

## 4. Source and audit

- Godsil and McKay, [Spectral conditions for the reconstructibility of a graph](https://users.cecs.anu.edu.au/~bdm/papers/SpectralReconstructibility.pdf), JCTB 30 (1981), 285–289, Theorem 2.4; the original scanned pages 286–288 were directly read this checkpoint. Their walk reconstruction is the dependency here. Their Theorems 3.5–3.7 concern recovering eigenspaces and related spectral criteria, not the polynomial residue test above.
- Wang–Wen–Guo, [A Characterization of Generalized Cospectrality of Rooted Graphs with Applications in Graph Reconstruction](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/), DOI 10.37236/13610 (published 2025); primary Theorems 3–5 and Schur complement Lemma 6 checked directly. This subsumes the no-obstruction coprime case as explained.
- Rutz's exact 28 Dec pinned primary TeX, blob be4301331e2039ca670d3583ca0d61d9cea0cfc0, Section 2 also supplies the full response alignment; its distinct-row theorem is not relied upon and no distinct-only novelty is claimed. The new scalar residue test explicitly covers arbitrary repeated rows.
- Fresh targeted searches for graph reconstruction coprime characteristic/vertex response polynomial criteria and existing own campaign file headings located classical spectral criteria; no identical noncoprime residue-degree test verified. This is bounded prior review, not a priority certification.

The modular identity uses the binary incidence only at the completion step; no generic spectral condition substitutes for actual graph isomorphism. The polynomial product in (1) is justified by the exact card walk equation and the reduced b-transfer denominator (not assumed from the card's ones denominator). Divide only by a known gcd that divides the left side, and invert only Q_1 which really is coprime to H_v. The full polynomial inventory is a multiset, with one omitted occurrence removed even if its response repeats. Cell counts use full degrees on surviving vertices, not the total counts including the omitted vertex. Actual card isomorphisms preserve all computed card quantities, so a forced incidence gives a graph isomorphism, not just equality of spectra.

This is a self-audited conditional ordinary reconstruction criterion, no general resolution, independent review or formal verification. It may be useful for repeated-response graphs beyond the signed-pair lane. Keep on research.