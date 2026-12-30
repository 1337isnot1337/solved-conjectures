# Scalar 5g signed bowtie reconstructed

30 December 2026. Restricted research theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For ordinary walk corank four and rank-four aligned discrepancy F4:02467 (5g), the scalar-quadratic-resolvent branch reconstructs, with arbitrary signed multiplicities, order and unchanged exterior. The nonscalar branch remains open. Written self-audit, no independent review or formal verification, no priority claim.

## 1. A five-type circuit

Use the [F4 row coordinates](RANK-FOUR-F4-F5-PENCILS.md) and [proper core ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md). Name the five signed indicator columns a,b,c,d,e for types g,h-k,-(h+g),-f,f+k, respectively, incorporating those displayed sign flips into the individual site signs. The five row evaluations have their unique linear dependence with all coefficients +1; any four are independent. Accordingly the common invisible space is exactly

    K = { x_a a + x_b b + x_c c + x_d d + x_e e : sum x_i=0 }.

The signed type matrix of D is

    [ 0 -1  0  1  0 ]
    [-1  0  1 -1  1 ]
    [ 0  1  0  0 -1 ]
    [ 1 -1  0  0  0 ]
    [ 0  1 -1  0  0 ].

This follows directly from D=f odot h-f odot g+k odot g in the original coordinate basis. The core is two triangles, a-b-d and c-b-e, joined at b, with opposite triangle products. Denote positive type sizes A,B,C,D_0,E; D_0 is the size of type d, not the matrix.

Since K annihilates ones, each signed type sum equals the same integer S; in particular all five multiplicities have the same parity. Their signed full-response sums are also all equal, as are their signed degree sums.

Assume T(z)=(zI-A')^(-1)-(zI-A)^(-1)=kappa(z) D, where kappa=1/p for a monic quadratic p. The [scalar pencil lemma](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md) gives two distinct invisible eigenvalues, each doubled. The scalar identity gives symmetric spectrum of D, as in [6f section 2](RANK-FOUR-SIX-TYPE-F4-6F-PENCIL-DICHOTOMY.md), hence

    0=tr(D^3)=6B(A D_0-C E),    A D_0=C E.

At every active matched omission v all invisible eigenspaces of the old card are simple and actual card permutation U has skew rank <=4. Moreover the [two-conjugator saturation lemma](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, gives

    K_v = {x in K : x_v=0} ⊆ range(U-U^T) if rank(U-U^T)=4.

Each actual cycle's signed restriction of D e_v belongs to K, by summing the exact paired-point second-coordinate changes and expanding the full ones responses. This applies even when responses repeat: unchanged points on actual cycles contribute zero discrepancy. For any type where D e_v is nonzero, such a restriction is either zero or the entire signed type column. Its coefficients must sum to zero because it belongs to K.

## 2. Uniform size bound and odd cases

At an outer type omission (a,d,c,e), the changed support is b together with its unique partner in the same triangle. The two coefficients are opposite signs. Every actual cycle meeting that support contains both entire changed types, by the restriction rule. Thus their combined cardinality is at most six under skew rank <=4. It is even by common parity. If it equals six, the cycle has length exactly six (a seven-cycle already contributes skew rank six), consumes the entire skew rank four, and the skew range is supported on the six changed sites. But saturation includes K_v, whose support meets every type other than the omitted type, including the two other nonempty outer types. This is impossible. Therefore

    B+A≤4, B+D_0≤4, B+C≤4, B+E≤4.

If sizes are even, all are exactly two. In the odd case B=3 forces all other sizes one, while B=1 allows each other size one or three. The triangle-product equality means the number of three-site types in {a,d} equals that in {c,e}.

Suppose B=1 and all four outer types have size three. At a b omission, a nonempty changed-cycle restriction must contain an equal number of types from the two signed sides {a,d} and {c,e}. Either all four are together (length at least 12), or two cycles each contain two triples (length at least six each). Both exceed the skew budget four.

Suppose B=1 and exactly one outer type on each side has size three. At b omission any changed cycle meeting one of the triples contains at least four sites; if the same cycle meets both triples it has length at least six. Thus skew rank four is forced. Saturation includes all eight other-type sites and the skew cycle bound forces precisely two actual four-cycles, no other sites. For opposite sites i,j on either cycle every element of K_v satisfies x_i+x_j=0. Thus the sum of their signed evaluations on K is proportional to the b evaluation. By independence of any three distinct type evaluations, this is possible only when the opposite sites belong to the same type with opposite signs. A three-site type cannot be paired this way. Contradiction.

It remains in the odd case that all four outer sites are singleton and B=1 or 3. The common signed sum S is ±1; negate all columns to make it +1. All singleton sites therefore have identical full responses and hence full degree. They have identical adjacency to each outside vertex not in the five type supports, because A preserves K, and the outside row has zero projection on K (equivalently its five signed sums are equal). In the old graph both a,d have hub incidence (1+b_i)/2 and both c,e have (1-b_i)/2. Also a-d is absent and c-e present. Since the hub's signed sum is +1, the old degrees contributed by the hub and the within-pair edge are equal on all four singletons. Their full degrees and exterior contributions agree, so the 2-by-2 old cross adjacency matrix between {a,d} and {c,e} has the same row and column sums, each constant. Any such binary 2-by-2 matrix is symmetric. The literal swap a↔c,d↔e, fixing the hub sites and exterior, therefore preserves its cross entries, reverses the within-pair edges and reverses the hub incidences. Those are exactly the changes in the displayed D matrix. It conjugates A to A'. All odd cases are resolved (arbitrary exterior).

## 3. Even case: five balanced pairs and common degree band

All five sizes are two. The common signed sum S can only be -2,0,2. At a b omission, all eight outer sites change. Every nonempty changed cycle contains an equal number of types from each of {a,d} and {c,e}. If one cycle contains all four types its length is at least eight, impossible. The two cycles each have at least four sites, hence each has exactly four and skew rank four. Saturation gives K_v in their skew range. As in section 2, opposite sites must have the same type and opposite signs. Thus each outer type is a balanced signed pair, forcing S=0, so the b pair is balanced too.

Write lambda_i for the full ones-response and alpha_i for the diagonal resolvent. Every active site has a globally unique response: e_i-e_j cannot be in K, because any nonzero coefficient on a type has both its sites nonzero and a vector on only one type cannot satisfy the zero coefficient sum. Every type has the identical nonzero signed response difference

    Delta=lambda_(t+)-lambda_(t-).

The sign of each site refers to its signed type indicator. On either actual b-omission four-cycle let s_i be the discrepancy row's signed entry at site i. Opposite sites have opposite s signs. The exact local degree transition at old-to-new successor U i is

    deg(i)-deg(U i)=-(s_i+s_(U i))/2.

Applying twice yields deg(i)-deg(U² i)=-s_(U i)=±1. Since U² i is the other site of its own type, the signed degree difference on each outer type is ±1. The signed degree sums are common to all types, so all five have the same nonzero difference. Globally negate the signed columns if necessary so that the positive sign site always has degree one above its negative partner. This also puts the first nonconstant coefficient of Delta at +1.

At an outer omission the changed b and partner types form one actual cycle containing all four affected sites, by the cycle restriction argument. Rank two gives length four. Rank four saturation includes all eight sites other than the omitted type, hence again exactly two actual four-cycles and in particular the changed cycle has length four. The local degree multisets of this changed cycle agree old versus new. Because the two types' D-row coefficients have opposite signs, the signed-degree histogram balance forces their two adjacent degree bands to be identical: if the lower endpoints differed, the smallest degree represented would have an unbalanced changed sign. For completeness, equality of the deletion-degree histograms implies the signed row is balanced at each full degree by comparing the coefficient of each power of an indeterminate in the difference of the two degree histograms, which factors as (t-1) times the signed full-degree polynomial, up to a harmless monomial. Thus each outer type and the hub share the same two adjacent degrees. The identical normalization applies to each of the b omission's four-cycles.

Factor out the omitted site's own sign; write w_i for the resulting changed signed row entry on a four-cycle (so w_i is ±1). Its two types have opposite row coefficients. Old-to-new cycle orientation normalized by inverting when the omitted sign is negative is uniquely prescribed by degree: in the notation L-,L+,H+,H- with signs of w, the cycle is (L-,L+,H+,H-). This is the unique four-cycle preserving old-to-new local degrees and avoiding a two-cycle. Since high degree is the positive signed type site for every type, the cycle's neighbor functions satisfy the exact identities

    L_i=lambda_(rho i)-lambda_(rho^-1 i)=Delta*w_i,
    N_i=lambda_(rho i)+lambda_(rho^-1 i)=N_t,

where t is the OTHER type in that cycle and N_t=lambda_(t+)+lambda_(t-). In particular normalization does not depend on the omitted sign. The N_t are all distinct, since equality of two sums together with the common Delta would give equal responses site by site.

## 4. Reciprocal paired-point secants

Use the exact [paired-point reciprocity formulas](RANK-FOUR-F5-SPARSE-LEAF-EXCLUSION.md), section 4. For clarity let v be an omitted vertex of an outer type q, and let i belong to its changed four-cycle. Set theta_v=alpha_v/lambda_v² and secant D_ij=(alpha_i-alpha_j)/(lambda_i-lambda_j). All denominators are nonzero by the distinct full responses. The fixed-line intersection identity and summing old/new differences on the normalized cycle give

    theta_v L_i-(D_(i,rho i)-D_(i,rho^-1 i))=2kappa*w_i/lambda_v.

With L_i=Delta*w_i, the forward-minus-backward adjusted secants vanish for the constant C_q=theta_v-2kappa/(Delta*lambda_v). Since both sites of q have the same normalized changed cycle, C_q is independent of which site is omitted. Put beta=2kappa/Delta !=0. We obtain

    alpha_v=beta*lambda_v+C_q*lambda_v²   (v in q).

On the changed four-cycle, integrating the constant adjusted edge secant B_q gives

    alpha_i=A_q+B_q*lambda_i+C_q*lambda_i².

As in the cited paired-point proof, averaging the two fixed-line intersection abscissae yields the symmetric midpoint resolvent entry M_vi=(E_vi+E'_vi)/2:

    M_vi=C_q*lambda_v*lambda_i
         + B_q*lambda_v/2 + beta*(2lambda_i-N_i)/4.

Apply this first to q=a, i in d, and then in reverse q=d, v in a. Their neighbor type is b in both directions. Symmetry therefore gives

    (C_a-C_d)lambda_v lambda_i
      +(B_a-beta)lambda_v/2+(beta-B_d)lambda_i/2=0

for both choices of v in a and both choices of i in d. Taking the mixed finite difference forces C_a=C_d, then the separate differences force B_a=B_d=beta. Since the diagonal identity for d already has no constant term, the integrated constant A_a vanishes. The same holds for A_d and for the two types c,e by their mutual reciprocity. Both triangle arms include the b pair, so comparing its diagonal formulas (lambda_b not zero) gives C_a=C_c. Write the common function C_*.

Consequently for every site in the five types,

    alpha_i=beta*lambda_i+C_*lambda_i².

This also fixes all adjusted edge secants at C_* to beta on every b-omission four-cycle, whatever the pairing of its type classes is. We may therefore apply the midpoint formula at either b omission directly with C_*, beta and the corresponding cycle neighbor sums. No common matching between the two b omissions is required.

Finally take a fixed b vertex and a site v in type a. At the a omission its changed four-cycle includes b,d, so the midpoint at (v,b) is

    C_* lambda_v lambda_b + beta*(lambda_v+lambda_b)/2 - beta*N_d/4.

At the b omission the changed cycle containing a must pair it with c or e, whose discrepancy coefficient has opposite sign. Let this partner be t. The same midpoint formula in the reverse direction gives the identical expression except that N_d is replaced by N_t. Symmetry and beta !=0 force N_d=N_t. This is impossible because N_t are distinct and t is c or e, not d. Thus the even scalar branch cannot occur.

## 5. Audit and boundary

The five-type signed circuit and matrix come from direct coordinate multiplication, and the scalar trace identity uses opposite triangle products rather than assuming D² scalar. The size bounds use actual cycles and their signed restrictions, not compressed cycles or response uniqueness; hence singleton repeats are allowed. In the odd singleton argument only those four literal sites are swapped; exterior equality follows from A preserving K. The even argument derives pair signs from saturated actual cycles before invoking response uniqueness and neighbor formulas. Degree balance is used on those exact changed cycles, not a hypothetical full isomorphism. All secant identities are rational-function identities, and the final reciprocity uses distinctness of pair sums that follows from the common response difference, not a numerical claim about equal degrees. No assumption of a common b-omission pairing is needed.

Attribution: [Stanić rank-four signed classification](https://amc-journal.eu/index.php/amc/article/download/3666/2272), Theorem 4.3 and Figure 1; [ProofAtlas low-corank research](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited (retained proof inaccessible). Renewed Dec 30 primary-source search reconfirmed [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), a proposed distinct-response theorem with full text not accessible here. Distinct cases may overlap; the literal odd case permits repeated responses. No validity or priority conclusion. Nonscalar 5g and other small cores remain open; do not promote to main without independent review.
