# Kelly–Ulam: the card-symmetry quotient of missing-row candidates

**2026-12-15.** Restricted fixed-card spectral reconstruction certificate. Direct written self-audit only; no general solution, independent review, formal verification, or priority claim.

## 1. Exact sign description of the card automorphisms

Use the Seidel card C, color-indicator matrix Y, observable Krylov space U and hidden space K from the [factor classification](MISSING-ROW-FACTOR-SIGNS.md). Assume the spectrum on K is simple, not necessarily the whole spectrum of C. For **every** rational irreducible factor on K, including inactive factors, let P_f be the orthogonal projector onto its factor space in the full card coordinates. These are rational matrices and vanish on U.

If a colored card automorphism is represented by a permutation matrix, it commutes with C and fixes Y. Hence it fixes U pointwise and acts orthogonally and rationally on every hidden factor. On that factor it is a sign: simple hidden spectrum makes it scalar on each eigenline; polynomial representation in the irreducible cyclic factor and the field identity q^2=1 force one common sign throughout the factor. Consequently all color-preserving automorphisms of the card arise as

    Q_z = I - 2 sum_f z_f P_f,    z_f in F_2,

with exactly those choices for which Q_z is integral. Conversely Q_z is orthogonal, commutes with C, and fixes all columns of Y. If integral it is a signed permutation, and it fixes ones (the sum of the color columns), so all signs on its nonzero entries are positive. This is a color-preserving card automorphism. No enumeration of graph isomorphisms is needed for this criterion: it is an exact integrality test on the sign matrices.

## 2. Quarter-integral projectors give two linear codes

Now assume every 4P_f is integral. Put D_f=(4P_f) mod 2 and V=span{D_f}, a space of symmetric matrices over F_2. The card automorphism choices are the kernel of z -> sum_f z_f D_f, since Q_z is integral exactly when 2 sum_f z_f P_f is integral.

Choose any binary row a satisfying the fixed-card spectral data, and put b=(a-1)/2 mod 2. Such a row exists from the actual parent and can be obtained by the affine congruences in [the arithmetic checkpoint](MISSING-ROW-ARITHMETIC.md). Indeed quarter-integral projectors already imply half-integral row projections for every binary row: with a=1+2b_int and P_f 1=0, we have 2P_f a=(4P_f)b_int. Thus the exact test for a flipped row to be binary is

    (sum_f z_f D_f) b = 0.

Let I be the inactive factors for this row and V_I=span{D_f:f in I}. Inactive means P_f a=0, so V_I annihilates b. The **number of binary incidence-row orbits under card automorphisms** is exactly

    2^dim((V intersect Ann(b)) / V_I),

where Ann(b) denotes the matrices annihilating b. For the proof, all spectral solutions are sign choices relative to a, and the binary choices are the preimage of V intersect Ann(b). Distinct choices describe the same row precisely when their difference uses only inactive factors. Card automorphisms give translations by the kernel of the map to V. Quotienting by both identifies precisely the displayed vector-space quotient. The answer is the same from any binary spectral base row, since switching its hidden components changes neither activity nor their residues 2P_f a modulo two.

If V intersect Ann(b)=V_I, all binary completions agree up to a card automorphism, so the graph is reconstructible from its actual deck. Otherwise the count classifies remaining spectral candidates only. Some of them may fail other deck invariants, and the count is not asserted to enumerate nonisomorphic full graphs if a full-graph isomorphism can move the added vertex.

## 3. Compress the matrix calculation to a doubly-even code

Put W=sum_f im(D_f) and d=dim W. The common image code W is doubly even and self-orthogonal. Indeed integral A_f=4P_f satisfy A_f A_g=0 for f different from g and A_f^2=4 A_f. Thus every D_f D_g is zero, including f=g, so all their rows are mutually orthogonal across the entire collection. Also the squared norm of an integer row of A_f equals four times its diagonal entry. Modulo four this is the row weight of D_f, proving divisibility by four. The binary span retains weight divisible by four because intersections of its generators and their sums are even. Symmetry identifies row and column spans.

Let B have basis columns spanning W. Every matrix in V has a unique representation B S B^transpose for a symmetric d-by-d matrix S over F_2. To see this, let T be any left inverse of B. Because both the row and column spaces are in W, one can take S=T D T^transpose; multiplication by B and B^transpose recovers D, and applying T shows uniqueness. In these coordinates annihilating b is precisely S p=0 for p=B^transpose b. Thus the residual dimension is at most d(d+1)/2 if p=0, and at most d(d-1)/2 otherwise, before the inactive quotient. For the second bound, the evaluation map S -> S p on all symmetric matrices surjects onto F_2^d: change basis to put p in the first coordinate, then prescribe the first column of a symmetric matrix freely.

For example, when d=1 with p nonzero the bound gives uniqueness without solving further equations. When d=2 with p nonzero, at most two spectral row orbits survive. For the P5 example from the arithmetic note, both quarter-integral projectors reduce to the same matrix w w^transpose, where w is the indicator of the four noncentral vertices. The given binary row has w dot b=1. The sum of the two signs lies in the automorphism code and is the path reflection; the nonzero matrix direction cannot supply another row orbit.

## Audit and source context

- The automorphism test includes inactive factors. Ignoring them would wrongly discard card automorphisms that change active and inactive signs together, or count distinct choices that yield the same missing row.
- The simple hidden spectrum only controls maps on K. Fixing Y forces the entire U pointwise even when there are repeated eigenvalues in U or an eigenvalue shared by U and K.
- Inner products of distinct factor projectors vanish as matrix products, not merely as scalar traces. This allows the common row code to be compressed using one W for all factors. An image of a symmetric matrix here is not assumed nondegenerate over F_2; the proof only uses a left inverse of a basis matrix and so permits a totally isotropic W.
- [Lv, Wang, Wang and Zhang](https://doi.org/10.1016/j.laa.2025.09.020) and [Wang, Liu and Wang](https://arxiv.org/abs/2010.15888) provide direct prior context for rational orthogonal commutants and almost-controllable spectral reconstruction. The result here is a quotient for binary border rows relative to a fixed observed card, including an explicit inactive-factor quotient. No priority is claimed over the classical commutant or lattice methods.
- The unrestricted status described by [Dufresne et al.](https://arxiv.org/html/2604.16567v1#S3) remains open. This criterion resolves a conditional missing-row inverse problem only.

**Next test.** Use non-spectral deck data, such as proper motifs through the added vertex, as functions on the compressed residual space when it has positive dimension.
