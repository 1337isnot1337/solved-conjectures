# Mixed exterior moments force full midpoint decoupling in double-four F4 cores

30 December 2026. Structural progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the corank-four/rank-four F4 reflection cores 6e and 5f with pure leaves of size four each, **every high mixed type is excluded**. Any remaining double-four candidate has both mixed types low, equally many mixed plus and minus sites, orthogonal opposite-shore vectors, and diagonal midpoint on both shores. Hence the four-dimensional invisible adjacency is an orthogonal sum of two explicit two-by-two coupled planes with distinct quadratic pencils. This completes the coupled closure and excludes the previously surviving both-high zero-coupling 6e case. It does not yet reconstruct the remaining decoupled cases or unequal leaves. Self-audited, no independent review or priority claim.

## 1. A common mixed-card moment lemma

Keep [the mixed-cycle saturation](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-CYCLE-BOUND.md), [the high integral trace gap](RANK-FOUR-F4-HIGH-MIXED-TRACE-IDENTITY.md), and [the both-high cycle obstruction](RANK-FOUR-F4-DOUBLE-FOUR-BOTH-HIGH-CLOSURE.md). The disjoint invisible shores are L=span(f,g), R=span(l,k), each pure leaf signed on four sites, S their eight-site union, and midpoint F preserves the two shores with D=f odot l+g odot k. Write

    H_S f=a f+j g, H_S g=j f+c g,
    F_R l=alpha l+beta k, F_R k=gamma l+delta k.

The H_S here is adjacency induced on S, unchanged by D. In this section suppose that for each mixed row type (l,k)=(1,±1) up to the site sign there is a matched card permutation with two actual four-cycles on S, involutory exterior and symmetric residual B=qU. This hypothesis holds whenever that type is low (at most one unseen simple full invisible root). It also holds at both high mixed types by the previously proved both-high cycle theorem.

Write C_v for the permutation on S and P_v for the exterior involution. By skew saturation and B symmetry, C_v either preserves each leaf with a pure four-cycle or the two cycles both alternate between the leaves. At a mixed site v put sigma_f=l_v, sigma_g=k_v, both ±1. The mixed degree equation from the previous theorem gives two adjacent full degrees per leaf and fixed normalized balanced degree contrasts z_f,z_g, independent of v. In a pure pattern C_v f=sigma_f z_f, C_v g=sigma_g z_g; in an alternating pattern C_v f=sigma_f z_g, C_v g=sigma_g z_f. The alternating-pattern constants agree by full signed degree-class balance, as proved in the mixed-cycle theorem. In either pattern the g-block projection of H_S z_f is j sigma_f sigma_g z_g by commutation of H_S and C_v. Opposite mixed sign products force j=0.

Now let H be adjacency on the exterior (complement of S); it is identical between A,A'. Since A preserves K=L+R, H preserves R, and its restriction there is exactly F_R (the cross discrepancy vanishes on the exterior). Every outside column on f is constant or one of its three balanced binary lines; the original f-line occurs precisely for l_i nonzero and then its column is (ones-l_i f)/2. The z_f-line columns define a signed exterior vector p_f=(A z_f)_ext/2, with entries ±1 on that line and zero elsewhere. Define p_g analogously. These two vectors are fixed, not chosen separately at omissions, and are perpendicular to R since z_f,z_g lie in K-perpendicular. At a mixed omission p_f(v)=p_g(v)=0.

Every mixed C_v/P_v pair sends the old line pair (f,g), except omitted v, bijectively to the line pair (z_f,z_g). This is true also when the leaf roles are exchanged, because C_v transforms the binary incidence columns and flips only their original line signs in the new graph. The resulting two degree-line signs have product (l_i k_i)(l_v k_v), whether or not their positions are exchanged. If M_+,M_- are the cardinalities of the two original mixed row types, the fixed degree-line pair pool has respectively M_+-1 and M_- sites of positive/negative sign product from a plus omission, and M_--1 and M_+ from a minus omission. Consequently

    M_+=M_-,  h=l^T k=0.

Both R directions are thus orthogonal. Write L0=||l||², K0=||k||². In both templates these are at least four in the unresolved branches: 6e has both mixed and both pure R types; 5f with l support two was already closed.

## 2. A mixed cross moment forces the off-diagonal midpoint to vanish

The exact binary column action gives more than counts. On all exterior survivor coordinates, the old signed l-line vector l_-v is sent by P_v to -l_v p_f or -l_v p_g depending on whether the pattern is pure or alternating. The old k-line vector k_-v goes to -k_v times the other vector. To verify this, an old f-line column (ones-l_i f)/2 is rotated to the degree-line column with sign -l_i l_v in the appropriate destination leaf, and no other old line can map to that degree line. The same argument applies to g. These identities include sites with only one original line (pure R sites) rather than only those on the mixed pair pool.

The exterior involution preserves H-v. Put sigma=l_v k_v. Since both p_f and p_g vanish at v and H is symmetric, the two possible patterns give the same scalar cross pairing,

    l_-v^T (H-v) k_-v = sigma p_f^T H p_g.

Expand the deletion on the left, keeping the two omitted incidence contributions. The diagonal of H is zero, and H l=alpha l+beta k, H k=gamma l+delta k. Thus

    sigma p_f^T H p_g
      = l^T H k - l_v(Hk)_v - k_v(Hl)_v
      = l^T H k - gamma - beta - sigma(alpha+delta).

The full quantities on the right and left are independent of the mixed omission. Compare sigma=1 and sigma=-1 to conclude

    l^T H k = beta+gamma.

But l and k are orthogonal by section 1, and H is symmetric, so

    l^T H k = gamma L0 = beta K0.

Therefore beta=(L0-1)gamma and gamma=(K0-1)beta. Since L0,K0>=4, their product factor (L0-1)(K0-1) exceeds one; necessarily

    beta=gamma=0.

This short exact moment calculation is valid even when the two mixed types use different pure/alternating cycle patterns. It needs neither a numerical enumeration nor equal opposite-shore sizes nor any bound on unchanged exterior.

Under the mixed-card hypothesis of section 1, we have proved j=0, h=0, beta=gamma=0. Both midpoint blocks are diagonal in their respective signed bases.

## 3. Any high type with two leaf four-cycles is now impossible

In the resulting diagonal situation, A preserves the orthogonal planes span(f,l) and span(g,k), with nonzero cross terms in each. A mixed projected omitted vector has nonzero R components in both planes, and within each plane that R component sees both distinct eigenvalues (the cross term is nonzero, so it cannot be an eigenvector).

A high mixed omission would have four distinct simple invisible roots and see only two of them. The two plane spectra would then be disjoint, and the mixed direction would see all four, contradiction. Even if the plane spectra shared roots, that could not yield the high hypothesis of two unseen simple roots, which already implies all four invisible roots simple. Hence in a configuration satisfying the mixed-card hypothesis no mixed type can be high.

This immediately excludes the entire previously remaining both-high 6e case, since its cycles were shown to have the hypothesis at both mixed types. It also handles any proposed one-high/one-low configuration in which the high type has just the two exact leaf four-cycles and symmetric residual.

## 4. Excluding the unique high alternative without a coupling assumption

It remains to ensure that a unique high type could not avoid the mixed-card hypothesis using long cycles. We give the reduction explicitly; the cycle geometry and finite certificate are those of [the unequal-diagonal coupled exclusion](RANK-FOUR-F4-DOUBLE-FOUR-COUPLED-HIGH-CLOSURE.md), with section 3 here replacing its earlier nonzero-coupling comparison.

Suppose exactly one mixed type is high, the other low. Then a!=c. Indeed if a=c, the integral high trace identity (a-c)(tau-tr F_R)=K0-L0 implies equal R norms, and the high L equation gives (l-sigma k)^T F_R u=0. As in the both-high invariant-plane proof, F_R preserves both orthogonal mixed-direction lines, F_L preserves f±g, and the cross block pairs them into two orthogonal invariant planes. High at one then forces high at the other, contrary to uniqueness. This argument does not use j!=0.

Fix an actual U at the high mixed omission. The high resolvent row is scalar times f+sigma g, so the signed actual-cycle restriction forces any cycle meeting a leaf to contain that complete leaf. The original unseen plane projects surjectively onto L, because (l-sigma k)^T F_Ru=-(a-c) is nonzero. Both original unseen eigenvectors have nonzero R components, each supported on at least three R sites. These facts are identical to those verified in sections 1–2 of the preceding unequal-diagonal closure.

If there are two exact pure leaf four-cycles, their residual B skew range is perpendicular to L even if another exterior cycle occurs. Since any nonzero such range contains an original unseen eigenvector with nonzero L projection, B is symmetric; the exterior is involutory. Thus both mixed types satisfy the hypothesis of section 1 (the other is low), contradicting section 3. This eliminates the two-exact-four configuration without using j.

All remaining cycle arrangements are excluded by precisely the following rank and parity steps:

- At skew rank six, either one eight-cycle contains both leaves or two cycles of lengths 4 and 5/6 contain them separately. Their union contains at most two extra sites outside S, but the nonzero residual skew range is supported there and contains an original unseen eigenvector with at least three R sites. Impossible.
- At skew rank eight, equality in the bound 4+4 implies N contains L and the full rank-four residual skew range, which contains both unseen eigenvectors and projects surjectively onto L. No separate exact four-cycle can occur because its residual skew projection onto that leaf line is zero. Two distinct leaf cycles must then be of lengths 5/6 each. The R projection of an unseen vector belongs to N, sums to zero in each actual cycle and has at least three sites, so both cycles must have length six with opposite nonzero values on each pair of extra sites. Orthogonality to the alternating sign vector forces each extra pair into the same parity class, leaving an odd number of signed leaf sites in each class; impossible since the leaf vectors belong to N.
- A single cycle containing both leaves at rank eight has length nine/ten alone (too few extra R sites), or length eight on S with one extra three/four-cycle outside. In the latter case the eight-cycle automorphism C of H_S satisfies that qC has skew rank two on S and its skew range projects onto all L. The exact signed-placement certificate in section 5 of the preceding closure (64 placements, zero nonconsecutive, independently checked by exact minors) forces the leaf blocks to be contiguous. Their signs alternate in each parity class, hence are (u,w,-u,-w) on each contiguous four-block. The induced eight-circulant adjacency at the second position of either block gives eigenvalue minus its distance-two edge bit, so a=c, contradiction.

This excludes every unique high configuration. The rank arguments use only a!=c, the whole-leaf cycle restriction, original unseen support, and exclusion of the exact-two-four arrangement. Their earlier j!=0 hypothesis was used solely to obtain the latter exclusion and establish a unique high case; both are supplied here by the moment lemma and the assumption of unique high.

## 5. Remaining exact decoupled pencils

Combining sections 1–4, neither mixed type can be high. The mixed-cycle saturation theorem hence supplies the mixed-card hypothesis for both types. The necessary remaining structure is

    f,g,l,k mutually perpendicular,
    Ff=a f, Fg=c g, Fl=alpha l, Fk=delta k,
    A|span(f,l)=[[a,-sqrt(L0)],[-sqrt(L0),alpha]],
    A|span(g,k)=[[c,-sqrt(K0)],[-sqrt(K0),delta]]

in the corresponding normalized bases (both pure leaf norms equal two). The two monic quadratics are

    p_f(Z)=(Z-a)(Z-alpha)-L0,
    p_g(Z)=(Z-c)(Z-delta)-K0.

They are distinct in any unresolved branch: if equal, the full resolvent difference is D/p_f, the already closed scalar case. The mixed resolvent row therefore has the exact two separate rational components l_v f/p_f and k_v g/p_g. Arbitrary exterior and all allowed orders remain covered. This is a sharper structural reduction, not a claim of reconstruction for every decoupled plane.

## 6. Audit and prior art

The signed pool comparison uses both mixed types and is valid with different exchange patterns; sign products do not depend on leaf ordering. The two exterior signed transfer identities hold for whole original line pools, including pure sites and sites outside the other line. The cross moment keeps the two separate deleted incidence terms and uses p_f(v)=p_g(v)=0. The positive factor argument uses actual norms L0,K0>=4 rather than treating the signed columns as normalized. The high case distinction explicitly removes the sole use of nonzero coupling in the earlier cycle closure. All reuse of the finite certificate retains its exact rank and surjectivity hypotheses. No independent audit or formal verification is claimed.

In addition to [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable) and [Dufresne et al. arXiv:2604.16567](https://arxiv.org/abs/2604.16567), a renewed search located Mudassir Shabbir's [August 2026 author working note on reconstructability versus Godsil–McKay switching](https://amessbee.github.io/reconstruct/). The accessible primary author summary gives several one-cell GM deck-separation criteria and explicitly leaves the general GM-deck assertion open; its linked LaTeX repository could not be read via direct web or connected GitHub fetch. Credit that independent closely related direction. Our signed two-shore reduction and exact mixed-card permutations are not asserted novel over the unavailable source. [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed all-distinct-response claim still has inaccessible full proof; possible overlap and priority uncertainty retained. No complete earlier resolution or identical argument located in bounded review. The unrestricted conjecture, remaining decoupled double-four cases and unequal-leaf branches remain open. Retain on research pending independent review.
