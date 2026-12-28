# The seven-type F5 core without its pure h type is impossible

28 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At full ordinary walk corank four and rank-four aligned adjacency difference, the connected signed projective core obtained by removing the pure h type of maximal F5 is impossible, with arbitrary sizes on its seven remaining nonempty signed types and arbitrary unchanged exterior. A simpler nonscalar decoupling argument also applies to the full F5 core. This is a self-audited restricted theorem, not general corank-four reconstruction or a resolution of Kelly–Ulam. No independent review, formal verification or priority claim.

## 1. The exact subcore and pencil

In the coordinate conventions of [F4/F5 pencils](RANK-FOUR-F4-F5-PENCILS.md), the present projective row types are

    g,k,h-k,h-g,h+g,h+k,f.

Only the pure h type is absent. This is the seven-type F5 subset with original indices 0,1,2,3,5,6,7, using zero-based row indices from the pencil file. Let A,A' be adjacency matrices aligned by actual matched card occurrences, K their common four-dimensional walk-invisible space, and f,h,k,g the four independent signed columns from these row types. The discrepancy D=A'-A=f odot h+k odot g is invertible on K, where odot is the symmetric dyad. Put T=(zI-A')^(-1)-(zI-A)^(-1). The leading term of T is D/z², its diagonal is zero, and it vanishes on K-perpendicular.

The missing h axis does not enlarge the diagonal-zero quadratic kernel: the f,g,k axes force their three quadratic diagonal coefficients zero; the two h±k evaluations then force the h diagonal and hk coefficient zero; and h±g force the hg coefficient zero. Therefore precisely the same rational inverse calculation as in the maximal F5 pencil file applies, with

    T=f odot h/p+k odot g/q+R(f odot k)/(p q)+S(f odot g)/(p q),

where p,q are monic quadratics with two distinct real roots each, deg R,deg S<=1, and q divides R S. Each coordinate pole is simple. The preceding pencil proof that at least one mixed polynomial is zero uses only f perpendicular to h,k,g, k perpendicular to g, and this inverse relationship; all hold here. Indeed if both R,S were nonzero, divisibility forces each to vanish at a different root of q, p and q disjoint, and the two q-root residue lines have mutually orthogonal unprimed and primed generators in span(g,k+rho f) and span(k,g+tau f), with rho,tau nonzero. Adding the two orthogonality equations would force rho tau ||f||²=0. Thus after interchanging k,g if needed S=0.

If p=q, the two mixed numerators vanish by absence of double poles, leaving T=D/p. Otherwise there is a p-only root and a q-only root; every exclusive pole has rank-two residue, and a common pole has rank-four residue on K. The multiplicities are one at each exclusive pole and two at a shared pole. The existing two-shore argument gives h perpendicular to g and a conjugating orthogonal reflection negating span(h,k) and fixing span(f,g) and K-perpendicular. Briefly, rank-two projection difference at each exclusive pole gives generators a f±b(h+rho k) or a' k±b'(g+tau f), with nonzero coefficients (the paired factors are perpendicular). Adding the orthogonality equations for one exclusive root from each polynomial gives h perpendicular g. The reflection then transports all simple eigenspaces, and a shared doubled eigenspace follows by taking the orthogonal complement. All these arguments remain valid when the h axis is missing; the four mixed evaluations are still present.

Full walk responses can repeat only in a two-site leaf f class. A vector in K with nonzero h coefficient and k/g coefficients arbitrary has at least four nonzero types: for each pair h±k, making either evaluation zero requires a nonzero k coefficient (and hence the pure k evaluation nonzero), otherwise both mixed evaluations are nonzero; the same holds for h±g. If the h coefficient is zero but k or g is nonzero, it has at least three nonzero types. Thus only a multiple of f can have support size two. Such a leaf has two opposite signed sites since f is balanced. All signed columns are perpendicular to ones, so their supports have even sizes. In particular h,k,g have at least four sites each.

## 2. A simpler elimination of the nonscalar mixed polynomial

This subsection works unchanged for the full F5 core as well as this seven-type subcore. Assume p!=q and S=0. Write F=(A+A')/2. At any of the four nonempty mixed h±k,h±g types, every entry of D from that site to the f support equals its signed h evaluation times the f column, hence is ±1. Their midpoint entries are all 1/2. Since f sums to zero, Ff vanishes at all four mixed types. It belongs to K, because F preserves K. Vanishing at the independent plus/minus h,k and h,g evaluations forces its h,k,g coefficients zero. Therefore Ff=r_f f.

The nonscalar two-shore reflection from section 1 commutes with F, so F preserves span(f,g). Since F is symmetric, f perpendicular g and Ff scalar, also Fg=r_g g. In particular

    A g=r_g g-(||g||²/2)k,

using h perpendicular g and the discrepancy formula.

For any p-only root alpha, write its unprimed invisible eigenvector as x=a f+b(h+rho k) with rho=R(alpha)/q(alpha) and a,b nonzero, by the rank-two residue argument. It is perpendicular to g. Taking the inner product of A x=alpha x with g and using the preceding equation forces

    h^T k+rho ||k||²=0.

Consequently rho is a constant c independent of the p-only root. If p and q are disjoint, the degree at most two polynomial R-c q vanishes at both p roots and has leading coefficient -c, so R=c(q-p). If they share a root gamma, R vanishes there and q-p also vanishes there. The degree at most one polynomial R-c(q-p) vanishes at gamma and at the exclusive p root, hence again R=c(q-p).

At a q-only root beta the corresponding unprimed generator is y=a' k+b'(g-c f) with both coefficients nonzero. The earlier relation h+c k perpendicular to k, the four orthogonality relations f perpendicular h,k,g and h perpendicular g, and k perpendicular g give

    0=x^T y=-a b' c ||f||².

Thus c=0, hence R=0. The same proof after interchanging k,g covers the other possible mixed polynomial. This argument does not use graph-order, Gram-scalar assumptions or any card-cycle size restriction. It also gives h perpendicular k. The two perpendicular planes span(f,h), span(k,g) are invariant for A,A', as in the decoupled F5 proof (use the two simple roots or, at a shared root, their orthogonal complement).

## 3. The scalar pencil p=q

The [scalar-pencil lemma](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md) gives two distinct invisible eigenvalues of multiplicity two each, simple invisible card eigenspaces at active omissions, and a proper rank-two orthogonal conjugator fixing each omitted coordinate. The [double-conjugator saturation lemma](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, gives rank(U-U^T)<=4 for any actual matched permutation U and, if equality holds, K_v={w in K:w_v=0} contained in its skew range.

Omit any f site. Its changed paired support is Y=supp h. Every response there is distinct by section 1. Exactly as in scalar maximal F5 decoupling, the common scalar resolvent factor implies no compressed one/two-cycle, even sign sum per cycle, and the restriction of h to each compressed cycle belongs to K. The subspace of K supported in Y is just span(h), by vanishing of the pure f,k,g evaluations. Thus one even compressed cycle contains all Y. If |Y|>=6, the actual cycle must have length six, exhaust rank skew four and contain the entire skew range. But the support union of K_v includes every h site and the pure k,g sites (at least two further sites). That contradicts six-site saturation. Therefore |supp h|=4: its four mixed types are all singleton.

If |supp f|>=4, all responses are distinct. At an omission in h±k, the row of D is a signed sum of f and ±g, with changed support their disjoint union of at least eight sites. All those sites must be in actual non-involutory cycles, so rank skew four is attained and their total support at most eight. Yet K_v is supported across every other type, in particular f and g supports plus the pure k sites and the other mixed k singleton, exceeding eight. Contradiction. It follows that |supp f|=2.

We may safely remove this first switch by a literal leaf transposition. The midpoint argument at the four mixed types from section 2 (which used no nonscalar hypothesis) gives Ff scalar. Let Q_f be the reflection negating f and fixing f-perpendicular, which now is precisely the permutation transposing the two opposite-sign leaves. It commutes with F. Put A''=Q_f A' Q_f. Then

    A''-A=k odot g.

On K all of A,A',A'' have the same two eigenvalues, the roots of p=z²-s z+t, because Q_f preserves K. For any such restriction the inverse is ((z-s)I+A)/p, with A replaced by the respective adjacency. On K-perpendicular all three agree. Thus their full resolvent difference is exactly (k odot g)/p, with zero diagonal and common full ones responses. The relabeling retains actual matched card permutations at every nonleaf omission, since Q_f fixes those labels. It makes no assertion about the matching at the two leaves.

There is a rank-one reflection conjugating A to A'' and fixing any omitted site outside its movement support. To see this, write C=A-sI/2 on K and D_2=A''-A, range W=span(k,g). Because C and C+D_2 have the same squared scalar operator (two opposite shifted eigenvalues), C D_2+D_2 C+D_2²=0. Taking its W-perpendicular by W block and using invertibility of D_2 on W gives that C preserves W. The centered midpoint on W anticommutes with D_2; in the normalized perpendicular k,g basis the latter is a nonzero exchange matrix, so the midpoint is diagonal. The reflection on g (or on k) therefore commutes with that midpoint and reverses D_2, conjugating the two full adjacencies. This does not assume D² scalar in the original four-dimensional space.

At a mixed h±k omission, the original A card has simple invisible eigenspaces by the scalar lemma, so after realignment reflection on g has rank one and the skew bound is two. The only changed paired support is supp g, with distinct full responses, common scalar coefficient 1/p and even compressed cycle lengths. Since |supp g|>=4, the bound forces exactly four sites and one actual four-cycle, with no other non-involutory cycles. Its skew range contains g by rank saturation. Symmetrically |supp k|=4, and each support has one positive and one negative at each of two adjacent degrees by the local degree computation in [sparse-leaf exclusion](RANK-FOUR-F5-SPARSE-LEAF-EXCLUSION.md), section 2. That proof's sections 3–4 now apply literally: for every omitted site on either support actual matching was retained; each changed four-site support has distinct full response lines; the compressed four-cycle orientation is fixed by degree and omitted sign; both directions have common coefficient 1/p. The reciprocity contradiction there uses exactly these facts, not simplicity at pure omissions or any h-only type. Hence the scalar branch is excluded.

## 4. The decoupled nonscalar pencil

By section 2 the four columns are now pairwise perpendicular, with distinct p,q and the two invariant planes. Each mixed type still has nonzero projection onto both simple-root directions when exclusive, and nonzero projection at the shared doubled root if present (invertible rank-four projection difference plus equality of projected diagonal weights). All invisible card eigenspaces at these mixed omissions are simple, by the same apex zero-extension argument as [active-core bound](RANK-FOUR-F5-ACTIVE-CORE-BOUND.md), section 2.

If |supp f|>=4, that section's skew bound at h±k and h±g omissions forces |supp f|=|supp k|=|supp g|=4, since the respective changed supports are disjoint unions of two even supports each of size at least four. If |supp f|=2, relabel by the leaf transposition to undo the f,h switch; the remaining difference is k odot g/q on all full resolvents. At mixed omissions the same rank-one card reflection and distinct changed response lines force |supp k|=|supp g|=4, simple four-cycles and adjacent degree bands. The reciprocity proof of sparse-leaf exclusion then excludes this case as in section 3. If one needs the support-subspace check of the earlier active-core bound despite the absent h axis, a vector supported in supp g vanishes at pure f,k and both h±k types, so it is a multiple of g, with the symmetric statement for k.

In the residual f=4 case, orthogonality of h with k,g and the sizes four of k,g force each opposite mixed type singleton and the pure k,g types to have size two. Since the pure h type is absent, H=|supp h|=4. The arm synchronization theorem [here](RANK-FOUR-F5-ARM-SYNCHRONIZATION.md), sections 1–4, applies with H=4: each of its changed sets is X=f4 plus Z=g4, or X plus J=k4; its degree, opposite pairing, identical mixed-column obstruction, pure/mixed dichotomy and sign/degree contrast arguments only use the mixed singletons and pure k/g pairs, not the absent pure h type. The values of r_h in the full coupling formulas also remain integral if needed, by evaluating A h at any nonzero h site where f=0. In particular the same actual permutation identities and support sizes as in [maximal F5 closure](RANK-FOUR-F5-RECONSTRUCTION.md), section 1, hold except H=4.

If both arms are mixed, use the maximal F5 closure's section 3. Its common extension and spectral contradiction need only the common three-site c outside X,Z,J, the binary b, preserved added q-plane, and P_v extension isomorphisms. These are the identities in sections 1–3, the added-plane part of section 4, and the isomorphism construction of section 5 of [common extension](RANK-FOUR-F5-COMMON-VERTEX-EXTENSION.md). None requires a pure h site or H>=6. We do **not** import the separate corank-ten conclusion about that auxiliary extension, which used a pure h site. The resulting p-space dimension obstruction is unchanged: h is nonzero at the two mixed g sites and zero at pure g, yet four independent signed columns supported respectively on X,Z,J,C union {o} span the entire common p-space.

If both arms are pure, use sections 5–6 of the maximal F5 closure. With H=4, the same extension duplicating the p-plane holds because U_v² h_{-v}=h_{-v} follows from the equal h signs on opposite mixed sites and involutory collar. The two ext eigenvalues of that plane are the roots of p=(z-r_f)(z-r_h)-H. The common q-space perpendicular to the two p-planes has dimension at most four; g,k and their degree contrasts are independent in it and zero at o; P_v k at a mixed k omission has nonzero o-coordinate in that same space. Contradiction. These identities only require the four mixed and pure k/g site configuration, not the absent pure h type. Shared roots are included in the precise dimension bound.

It remains to adapt the mixed/pure case, since the former support-count distinction H-1 versus 3 no longer works. Suppose the k arm is mixed and g arm pure. Exactly as in maximal F5 closure section 4, the full identity from a mixed k omission v is

    A' u_f=r_g u_f-2c,  c=k_v U_v k_{-v},

while a pure g omission w gives

    A' u_f=r_f u_f-2d,  d=h_w U_w h_{-w}.

Zero-extended full identities at omitted vertices hold by the row to X being a checkerboard orthogonal to u_f. The contrast eigenline conclusion forces r_f=r_g and hence c=d. Also u_f perpendicular to K means c=d perpendicular to K, so the old and new quadratic forms on it agree. Actual card isomorphism at v gives

    c^T A c = c^T A' c = k_{-v}^T A_v k_{-v}=2r_k,

because k^T A k=4r_k and the incident contribution 2k_v(Ak)_v=2r_k. The corresponding identity at w gives

    d^T A d=h_{-w}^T A_w h_{-w}=(H-2)r_h=2r_h.

Thus r_k=r_h. With H=4 and r_f=r_g, the two invariant polynomials p=(z-r_f)(z-r_h)-4 and q=(z-r_g)(z-r_k)-4 coincide, contrary to the nonscalar hypothesis. The other order of arms is symmetric. This closes all possibilities for the seven-type subcore.

## 5. Scope and audit

The argument reduces the exact projective row type structure, not finite parent graph orders. The scalar case preserves full resolvent equality under the leaf transposition using the genuine two-eigenvalue inverse formula; it never presumes scalar D². Its rank-one conjugator after realignment is proved separately, with only surviving matched card occurrences used. For the nonscalar pencil, the new mixed-polynomial elimination uses midpoint invariance and orthogonality of actual invisible eigenvectors at different roots, with common roots treated explicitly. The old arm-synchronization proof is imported only where the required mixed singleton and pure k/g structure persists; the mixed/pure H=4 case is closed by a new quadratic-form equality rather than an invalid support distinction. Neither extension argument imports any auxiliary dimension lower bound needing the missing pure h type. No assumption of simple full adjacency spectrum, independent separation of two rational weighted sums or inherited deck equivalence for an individual switch.

The core classification is from [Stanić's accepted manuscript](https://amc-journal.eu/index.php/amc/article/download/3666/2272), Theorem 4.3 and Figure 1 (DOI 10.26493/1855-3974.3666.43a). [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records prior spectral-frame and audit-sensitive low-corank routes; full retained proof inaccessible. Fresh December 28 searches of primary sources and indexed registries including Epoch/Plasma found no exact prior seven-type theorem or accepted general resolution; [Farrugia's recent preprint](https://arxiv.org/abs/2612.33579) is on walk-matrix equivalence at corank two, not ordinary decks in this branch. Priority remains uncertain. All other proper signed cores and general Kelly–Ulam remain open; keep on research pending independent review.
