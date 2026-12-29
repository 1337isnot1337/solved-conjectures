# Closure of the nonscalar repeated-pair path subbranch of 5f

29 December 2026. Restricted ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At ordinary walk corank four and full-rank discrepancy of F4 type 5f, the entire case in which both l and g have support two reconstructs, without a scalar-pencil assumption. Graph order and unchanged exterior are arbitrary. Other nonscalar 5f branches remain open. Self-audited; no independent review, formal verification, or priority claim.

## 1. Both mixed omissions require an unseen invisible root

Use [mixed-singleton closure](RANK-FOUR-F4-MIXED-SINGLETON-CLOSURE.md) and [repeated-pair path reduction](RANK-FOUR-F4-REPEATED-PAIR-PATH-REDUCTION.md) including its section 3a. The only remaining possible discrepancy in this subbranch has f4, g2, l2, k of even size at least four, and a nonzero f-g midpoint coefficient ±1/2. The two mixed singleton sites are exactly the support of l, with opposite l signs and equal k signs. The midpoint on span(l,k) is diagonal.

Use the same realignment A''=Q_g A' Q_g=Q_f A Q_f, where Q_g is the literal swap of g and Q_f reflects f, and D''=f odot h, h=l±g. Let H=supp h, four sites. The orthogonal invisible basis is (l,f,g,k). The preceding path proof gives four simple invisible eigenvalues, all visible at pure k omissions. At every pure k omission an actual four-cycle on f forces the following global attachment counts: among the two balanced sign lines perpendicular to the signed four-vector f, each line has equal numbers of its plus and minus binary checkerboard columns from outside f and H. One line has exactly two of each. Pure k columns are constant, so the global counts are balanced before deletion. Every column on H itself is (1±f)/2, and no other column has this form.

Take either mixed singleton v. It is fixed by the literal g swap, so the original matched card gives an actual permutation U between A-v and A''-v. Suppose every full invisible eigenvalue were visible at v. The rank-one conjugator Q_f fixes v, and the same apex argument as at pure k implies skew rank U at most two. The aligned full resolvent difference row at v is a scalar multiple of f, nonzero already at the leading adjacency moment because h_v is ±1. Full diagonal resolvents and walk responses still agree under realignment, as proved in the path reduction. The four f sites have distinct full responses and all change their paired points. Thus U has an actual four-cycle C on precisely the four f sites and an involution P on all other surviving sites. Saturation puts f in the skew range, so C f is one of the two balanced sign lines perpendicular to f, up to sign.

The actual card equation for attachment columns a''_{P(w)}=C a_w implies that P bijects the surviving H vertices with the surviving C f checkerboard vertices. This is the same elementary argument as in section 3 of the path reduction: C takes the ±f line to ±C f and takes C f back to −f; the only ±f columns are on H. But this deletion removes one H site and no C f column. There are exactly three surviving H sites, whereas each perpendicular sign line has an even global size. Contradiction.

Therefore at **each** mixed singleton omission at least one of the four simple invisible eigenvectors vanishes at the omitted vertex. We will show algebraically that both omissions cannot have this property.

## 2. The exact Jacobi matrix parameters

In the normalized basis (l,f,g,k), after changing basis signs only (not switching the actual graph), the invisible restriction of A is

    J = [ a   sqrt(2)   0       0       ]
        [ sqrt(2) b     sqrt(2) 0       ]
        [ 0   sqrt(2)   c       sqrt(m) ]
        [ 0      0      sqrt(m) d       ]

with m=|supp k|/2 an integer >=2. Indeed the norm squares of l,f,g are 2,4,2, and each nonzero off-diagonal coefficient in the unnormalized signed columns has magnitude 1/2.

Here a,b,c are each 0 or -1. For l and g this follows by applying the adjacency matrix to their two-site signed vectors at the two sites themselves: their diagonal coefficient is minus the internal edge. For f the induced four-site graph is invariant under a four-cycle C at a pure k omission; its adjacency is circulant with equal two nearest-neighbor entries and an opposite entry e in {0,1}. Since opposite f signs are negatives, the sum of the two neighboring signs is zero and the f diagonal coefficient is -e. These computations concern the actual graph, irrespective of the harmless normalized basis sign choices. Finally d is an integer: at any pure k vertex v the entry of A k equals d k_v, since the midpoint preserves shores, its R block is diagonal, and the cross term maps k into g. The entry of A k is integral and k_v=±1.

Each eigenvector x of J has both endpoints nonzero by the tridiagonal recurrence. At the two mixed vertices, the projection coordinates along the l and k basis vectors are respectively (±1/sqrt(2), ±1/sqrt(2m)), with the ratio of these two signs opposite for the two vertices. Consequently the two unseen-eigenvector requirements are precisely the existence of an eigenvector with x_4/x_1=+sqrt(m) and one with x_4/x_1=-sqrt(m), possibly at different eigenvalues. Changing basis signs can exchange which omission requires which sign but cannot remove either requirement.

## 3. Two quadratic constraints cannot coexist

Fix a sign sigma in {+1,-1}, and let z be an eigenvalue with x_4/x_1=sigma sqrt(m). Write

    P2(z)=(z-a)(z-b)-2,
    P3(z)=(z-c)P2(z)-2(z-a).

The first three rows of J give x_2/x_1=(z-a)/sqrt(2), x_3/x_1=P2(z)/2, x_4/x_1=P3(z)/(2sqrt(m)). The final row gives x_3/x_1=sigma(z-d). Hence P2(z)=2sigma(z-d) and P3(z)=2sigma m. Substitution gives the two monic integer quadratics

    p_sigma(z)=(z-a)(z-b)-2-2sigma(z-d)=0,
    R_sigma(z)=(z-c)(z-d)-sigma(z-a)-m=0.

If both signs admit a real common root, both p_sigma must have nonnegative discriminant. Their discriminants are

    (a-b)^2+12+4sigma(a+b-2d).

Thus |a+b-2d|<=3, because this expression is integral and (a-b)^2<=1. Since a,b in {-1,0} and d integer, d belongs to {-2,-1,0,1}. This finite parameter reduction does not bound graph order, exterior cardinality, or even m by hypothesis.

For completeness the remaining algebra is an exact elementary check. Set B=-a-b-2sigma, C=ab-2+2sigma d, L=-c-d-sigma-B, J0=cd+sigma a-C. Then p_sigma=z²+Bz+C and R_sigma-p_sigma=Lz+J0-m.

* If L=0, a common root requires m=J0 and p_sigma must have real roots.
* If L!=0, any common root is rational since m is integral, hence is an integer by the monicity of p_sigma. The bound |z|<=1+max(|B|,|C|)<=7 exhausts it. For each integer root one computes m=J0+Lz and retains m>=2.

All nonempty outputs are tabulated below; every omitted quadruple has neither sign. The two columns list the admissible m from these necessary conditions without assuming any further graph structure.

| a | b | c | d | sigma + | sigma - |
|---:|---:|---:|---:|---|---|
| -1 | -1 | 0 | -1 | 2 | |
| -1 | 0 | -1 | -2 | 16 | |
| -1 | 0 | -1 | -1 | | 2 |
| -1 | 0 | -1 | 0 | 3 | |
| -1 | 0 | -1 | 1 | | 2,12 |
| -1 | 0 | 0 | -2 | 11 | |
| -1 | 0 | 0 | -1 | | 4 |
| -1 | 0 | 0 | 1 | | 2,17 |
| 0 | -1 | -1 | -2 | 2,17 | |
| 0 | -1 | -1 | 0 | 4 | |
| 0 | -1 | -1 | 1 | | 11 |
| 0 | -1 | 0 | -2 | 2,12 | |
| 0 | -1 | 0 | -1 | | 3 |
| 0 | -1 | 0 | 0 | 2 | |
| 0 | -1 | 0 | 1 | | 16 |
| 0 | 0 | -1 | 0 | | 2 |

In particular there is no quadruple with both sign columns nonempty, much less with the same m. The exact check was also run directly using integer arithmetic; here is self-contained pseudocode in Python for the whole table.

```python
from itertools import product
for a,b,c,d in product((-1,0),(-1,0),(-1,0),(-2,-1,0,1)):
    out = []
    for s in (1,-1):
        B = -a-b-2*s
        C = a*b-2+2*s*d
        L = -c-d-s-B
        J0 = c*d+s*a-C
        M = set()
        if L == 0:
            if B*B-4*C >= 0 and J0 >= 2:
                M.add(J0)
        else:
            for z in range(-7,8):
                m = J0+L*z
                if z*z+B*z+C == 0 and m >= 2:
                    M.add(m)
        out.append(M)
    assert not (out[0] and out[1])
    if out[0] or out[1]:
        print(a,b,c,d,*map(sorted,out))
```

The elementary check exhausts structural integer coefficients of the four-dimensional invisible operator, not any range of parent graph orders. Section 1 forces both signs, contradicting this table. This closes the whole l2,g2 branch of 5f: the cases with zero midpoint coupling or f2 were already literally isomorphic, and the nonzero case was reduced to f4 before this argument.

## 4. Audit and sources

The key parity obstruction uses actual card permutations at the mixed omissions after a transposition fixing those omissions. It does not assume the same permutation or same perpendicular sign line at different omitted vertices. Both sign lines have balanced global counts from a pure k omission because the pure k attachment itself is constant. It is only the odd surviving H size, not exact partner identities or their walk labels, that is used. With all invisible roots visible, the residual is symmetric under the apex dimension bound, and the four changed unique f responses force the actual four-cycle. If a mixed omission has an unseen root no claim about its card permutation is required beyond the necessity of that root. The endpoint signs of the two mixed evaluations are opposite after any simultaneous basis sign changes; endpoint coordinates of eigenvectors never vanish. The f diagonal parameter uses circulant adjacency and the opposite-sign property; the k diagonal integrality is evaluated on a pure k vertex, which exists by the type. All polynomial equations and root bounds are exact, including the case of an irrational common root when L=0. 

The underlying rank-four signed classification is [Stanić, Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). Earlier [ProofAtlas low-corank research](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) is credited; full retained proof inaccessible. The new [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), [Zenodo 25721868](https://zenodo.org/records/25721868) proposes all-distinct-walk reconstruction, with only indexed abstract examined, manuscript not located through renewed searches. This branch contains two repeated full-walk pairs, outside that stated scope. No proof validation or priority conclusion about Rutz. General Kelly–Ulam and remaining nonscalar 5f branches remain open; retain this restricted result on research pending independent review. 
