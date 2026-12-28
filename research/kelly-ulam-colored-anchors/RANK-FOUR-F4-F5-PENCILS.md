# Resolvent-pencil reductions for the other two maximal eight-type signed cores

28 December 2026. **Partial, not a reconstruction theorem**, for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At full walk corank four with a rank-four aligned adjacency discrepancy, derive exact low-degree rational pencils and restrictions for arbitrary signed blowups of Stanić's maximal cores F4 and F5. In particular the F5 pencil cannot have both of its two mixed coefficients nonzero. Both cores reduce to an orthogonal two-shore switch whenever there are at least three invisible eigenvalues. The two-eigenvalue alternatives have a common scalar resolvent pencil. **Correction (later Dec 28):** the original checkpoint incorrectly inferred that D^2 is scalar from this alone. The erroneous scalar Gram deductions below have been removed. The nonscalar deductions are unaffected. The scalar-pencil identity only gives anticommutation of the centered midpoint with D and a scalar sum of their squares. This is not a graph-order computation, and there is no restriction on the exterior. No independent review or priority claim.

## Setup

Use the ordinary-deck alignment in [ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md). Put D=A'-A, K the common invisible space, dim K=rank D=4, E=(zI-A)^(-1), E' likewise. Then A=A' on K^perp, range D=K, and T=E'-E supported on K has zero full diagonal and leading term z^-2 D. The two restrictions to K are isospectral. All poles of T are simple and real.

Write f,h,k,g for the columns of an n-by-4 matrix Z of signed row evaluations, with exterior rows zero. The row for each member of a type is the listed row or its negative, according to that member's sign in D. Each of the eight types is nonempty. Define u odot v = uv^T+vu^T. We use unsigned type sizes for inner products of columns: equal signs multiply to +1, opposite signs to -1. No sign switches are performed on the original simple graphs.

Every symmetric operator supported on K has unique coordinates Z H Z^T, H symmetric. Since Z is an isomorphism onto K,

    H(z)^(-1) = Z^T (zI-A) D|_K^(-1) (zI-A') Z.

This identity follows from T=E' D E on K. The right side is a matrix polynomial of degree at most two, including at all coordinates where the entries of H^-1 are nontrivial rational expressions. All comparisons below are rational-function identities, not pointwise inversion at poles.

If H includes coefficients u,w with leading z^-2 and their reciprocals are polynomial, write u=1/p,w=1/q with monic quadratics p,q. A simple pole of a nonzero isolated entry of H cannot be hidden by Z because Z has full column rank. Therefore every root of p or q is real and simple.

## F4: triangular two-shore pencil

For F4 take the row list, in f,h,k,g order,

    (0,0,0,1)
    (0,0,1,0)
    (0,1,-1,0)
    (0,1,0,0)
    (0,1,0,1)
    (0,1,1,0)
    (1,0,0,0)
    (1,0,1,0).

Then D=f odot h - f odot g + k odot g. To verify the exact signed core against Figure 1 of [Stanić](https://amc-journal.eu/index.php/amc/article/download/3666/2272), label figure positions in order top, upper left, upper right, middle left, middle right, lower left, lower right, bottom by 0,...,7. The row list corresponds to figure positions (1,0,3,7,2,4,6,5) and switching signs (+,+,-,+,+,+,-,+). The adjacency between two row vectors a,b is a^T M b, where M has exchanges 12 and 34 positive, 14 negative, and all other entries zero. This explicitly identifies the core, independently of matching only its spectrum. This representation is from the published classification, not a novelty claim about signed graph classification.

The four singly supported axes force all H diagonal entries zero. The mixed rows force H13=H23=H24=0. Thus the exact quadratic kernel consists of

    H = [0 u 0 v; u 0 0 0; 0 0 0 w; v 0 w 0].

The coordinate matrix is invertible over the rational field, and its inverse has nonzero entries only 12=1/u, 34=1/w, 23=-v/(uw), and their transposes. Hence

    T = f odot h / p + k odot g / q + R(z) (f odot g) / (p q),

where p,q monic quadratics and R is a quadratic with leading coefficient -1. Each p,q has two distinct real roots. If p=q, the absence of double poles forces R=-p and T=D/p. If p,q have one common root, R vanishes there. A root of just p or just q has rank-two residue (because its other principal exchange coefficient is nonzero); a common root has rank-four residue (both exchanges nonzero, irrespective of the mixed coefficient). Thus:

* disjoint roots: four simple invisible eigenvalues;
* one common root: three invisible eigenvalues, common root multiplicity two and other two simple;
* p=q: scalar-pencil two eigenvalues, each multiplicity two, by [ONE-DIMENSIONAL-QUADRATIC-PENCIL.md](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md), which applies to T=D/p even though the quadratic kernel has dimension three.

These multiplicity assertions use the rank bound 2m for a difference of two rank-m spectral projections, the common four-dimensional spectrum, and the nonzero residues.

### Forced equal sizes and orthogonal structure

Let a=f^Tf,b=h^Th,c=k^Tk,d=g^Tg,e=f^Tk,j=h^Tg,t=h^Tk. Other cross products are zero. In particular e,j>0 and t is the size of the H+K class minus the size of H-K. The Gram matrix is

    G = [a 0 e 0; 0 b t j; e t c 0; 0 j 0 d].

We show t=0 when p!=q.

If p!=q, choose any p-only root alpha and q-only root beta. Each is simple. The first residue is a nonzero multiple of f odot (h+rho g) and the second of g odot (k+tau f), where rho=R(alpha)/q(alpha) and tau=R(beta)/p(beta). In each pair the two displayed factors are perpendicular and independent. We repeatedly use the following elementary fact: a nonzero rank-two difference of rank-one orthogonal projections of the form c (x odot y), x perpendicular y, has both vectors in span(x,y) and unit eigenvectors for the unprimed and primed projections of the form a x+b y and a x-b y, with nonzero a,b (possibly after global sign choices). Indeed the difference of squared coefficients on each axis vanishes, and the off-diagonal changes, so the relative sign must reverse. No assertion that a and b have equal magnitude is needed.

Consequently write unprimed eigenvectors at alpha,beta as a1 f+b1(h+rho g), a2 g+b2(k+tau f), and the primed ones with b1,b2 negated. The two unprimed eigenvectors are orthogonal and so are the two primed. Adding the two equations cancels mixed terms and gives 2 b1 b2 t=0. Thus t=0.

If p=q, the valid conclusion is T=D/p and the two doubled invisible eigenvalues. No scalar-D^2 or unconditional Gram-size conclusion is drawn here. See the later scalar F4 analysis.

In the nonscalar case with t=0, the two planes L=span(f,k), R0=span(h,g) are perpendicular. Every T is purely off-diagonal for this splitting. If p!=q, all simple eigenvectors in both graphs are related by the orthogonal involution Q which acts as -I on L and +I on R0 (up to an irrelevant sign of each eigenvector): this follows at *each* simple residue from the two perpendicular factors, one in each plane. For four simple eigenvalues this gives A'=Q A Q on K; for three distinct eigenvalues, the one doubled eigenspace is the orthogonal complement of the two simple ones, and is also carried to its primed counterpart. Extend Q by identity on K^perp. In particular the cross block of A on L x R0 is exactly -D/2 and the primed cross block is D/2. We do not infer graph isomorphism from a real orthogonal switch.

## F5: a leaf forces a single mixed direction

For F5 choose the row list

    (0,0,0,1)
    (0,0,1,0)
    (0,1,-1,0)
    (0,1,0,-1)
    (0,1,0,0)
    (0,1,0,1)
    (0,1,1,0)
    (1,0,0,0).

The core is D=f odot h + k odot g. Against the same Figure 1 positioning convention, the rows correspond to figure positions (1,2,3,4,0,5,6,7) and signs (-,-,+,+,+,-,-,+). The bilinear form has positive exchanges 12 and 34. Thus this is F5 (with its one leaf), not the eight-cell deletion of F6. The four axes and mixed rows force H diagonal zero, H23=H24=0; precisely four entries are available:

    H = [0 u v w; u 0 0 0; v 0 0 x; w 0 x 0].

Here f is supported on the one leaf type and is orthogonal to h,k,g. Also k perpendicular g; only h^Tk and h^Tg can be nonzero among different columns. The leading terms are u,x=z^-2+O(z^-3), v,w=O(z^-3). Solving H y=b directly gives the following inverse entries:

    H^-1_12=1/u, H^-1_34=1/x,
    H^-1_23=-w/(ux), H^-1_24=-v/(ux),
    H^-1_22=2vw/(u^2 x),

with the other entries zero except transposes. In particular

    u=1/p, x=1/q, v=R/(pq), w=S/(pq),

where p,q monic quadratics, deg R,deg S<=1 (zero polynomials allowed), and q divides R S because H^-1_22=2RS/q is polynomial. As before p,q have distinct real roots within each polynomial. If there is a common root, both R and S vanish there by the simple-pole requirement.

**At least one of R,S is identically zero.** Suppose instead both nonzero. Since q has two distinct roots and q divides R S, the polynomials R,S must each be a nonzero multiple of a different linear factor of q. A common root of p and q would have to be a zero of both, impossible. Thus p,q have disjoint root sets, four simple invisible eigenvalues. At the q root alpha where R(alpha)=0 the residue is a nonzero multiple of g odot (k+rho f), rho=S(alpha)/p(alpha)!=0. At the other q root beta where S(beta)=0 it is a nonzero multiple of k odot (g+tau f), tau=R(beta)/p(beta)!=0. Both pairs consist of perpendicular vectors. Apply the rank-two projection fact above to unprimed and primed eigenvectors at alpha,beta. Adding their two orthogonality equations, as above, yields

    0 = 2 b1 b2 (k+rho f)^T(g+tau f)
      = 2 b1 b2 rho tau ||f||^2,

impossible since all factors are nonzero. This proves the single-mixed-direction obstruction for all sizes.

### Consequences

If p=q, the absence of double poles and the degree bound force R=S=0, so T=D/p. The general scalar-pencil lemma yields the two doubled eigenvalues but does not force D^2 scalar. The subsequent [F5 decoupling theorem](RANK-FOUR-F5-DECOUPLING.md) excludes this scalar case using actual card cycles, independently of the removed Gram claims.

If p!=q, every exclusive pole has rank two and every common pole rank four: det H equals u^2 x^2, and a common-pole residue has the same form with nonzero principal exchanges, regardless of mixed entries. This gives the same multiplicity classification as F4.

Without loss of generality S=0 (interchange k,g if necessary). At p-only alpha and q-only beta the residue pairs are f, h+rho k and k, g+tau f, respectively. Applying the projection fact and adding the two orthogonality equations gives h^Tg=0. If R=0 too, subtracting those equations also gives h^Tk=0, since the only remaining product is the nonzero eigenvector coefficients times h^Tk. With S=0 and h^Tg=0 set L=span(f,g), R0=span(h,k); these planes are perpendicular. All nonzero coordinate exchanges cross the two planes. As for F4, each simple eigenvector is carried to its primed counterpart by the sign reflection Q on L, and a doubled eigenvalue follows by orthogonal complement. Hence A'=Q A Q and the cross block is -D/2. If instead R=0 and S!=0, use the interchange k,g to obtain the analogous conclusion with the other splitting. No equivalence of the original graph adjacency under a permutation has been established by this.

## Scope, audit, and next work

The F4 and F5 signed cores are those in [Stanić, Characterization of signed graphs with rank at most four using star complements](https://doi.org/10.26493/1855-3974.3666.43a), accepted July 31, 2026, Figure 1 and Theorem 4.3. Figure position/sign maps above can be checked by direct multiplication; they are not a new classification. The other eight-type branch (one cell removed from F6) was already closed in [RANK-FOUR-EIGHT-GRID-EXCLUSION.md](RANK-FOUR-EIGHT-GRID-EXCLUSION.md). The [ProofAtlas research record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) already describes the deck-to-quadratic-frame and low-corank routes and audit-sensitive finite-core obligations; credit that direction and retain uncertainty about its inaccessible full argument. Direct renewed primary-source queries on December 28 found no accepted full resolution or these exact pencil restrictions, which is a bounded search and not a priority guarantee.

Audit: the four axes in each row list prove full column rank; the mixed rows exactly enforce the indicated zero entries, independent of multiplicities. The inverse identity is only on K and its coordinate form handles the nonorthonormal Z. Pole claims use individual coordinate coefficients whose simple real poles follow from the symmetric spectral decomposition and injectivity of H -> ZHZ^T. Common-pole rank follows from the respective inverse exchange pattern, not from counting individual terms. The eigenprojection argument does not assume equal magnitudes on the two axes. In F5, the polynomial-divisibility constraint forces different zeros when both polynomials are nonzero, ruling out a shared root before using the four-simple-spectrum orthogonality. The scalar-pencil step does not assert that D^2 is scalar; its original unjustified Gram-size deductions were removed after audit. No assumption of distinct full walk responses was imposed: several sparse column supports may permit repeated responses. The reflection does not by itself imply permutation conjugacy.

Next: exploit the two-shore switch and actual matched card permutations, treating repeated walk responses in sparse columns explicitly. For nonscalar F4, t=0 equates the two opposite mixed class sizes. For nonscalar F5, at most one mixed coefficient remains and at least one arm balance follows. The scalar branches require separate card arguments, not scalar-D^2 assumptions. The full F4/F5 core exclusions, smaller proper cores, rank-two ambiguity at corank four, and unrestricted Kelly–Ulam remain open. Keep this checkpoint on research; independent mathematical review has not occurred.
