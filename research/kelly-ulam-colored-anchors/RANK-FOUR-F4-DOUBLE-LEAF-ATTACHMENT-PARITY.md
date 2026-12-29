# Attachment-count rigidity leaves twelve active sites in the coupled double-leaf 5f branch

29 December 2026. Restricted ordinary-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At common walk corank four and full-rank discrepancy of F4 type 5f, with two mixed singleton sites, both leaves of size four, and nonzero midpoint coupling, all pure k omissions must have alternating four-cycles. Moreover k has support exactly four; at least one mixed omission also has alternating four-cycles, and the global attachment-count profile is fixed below. Arbitrary graph order and exterior. Not a full closure; self-audited, no independent review, formal verification, or priority claim.

## 1. Every fully visible right-shore omission has the two-cycle structure

Use the [double-four-leaf path restriction](RANK-FOUR-F4-DOUBLE-FOUR-LEAF-PATH.md). In its notation the signed f,g leaves each have four sites, l is supported on the two mixed singleton sites, and k includes the two mixed sites and the nonempty pure k type. The four signed columns are orthogonal, the midpoint is diagonal on R=span(l,k) and has nonzero coupling beta=±1/4 on L=span(f,g). Put n=|supp k|=2m>=4. The original aligned discrepancy is D=f odot l+g odot k. Let S=supp f union supp g.

All four invisible roots are simple. At a pure k omission v, all roots are visible by the Jacobi endpoint recurrence, both leaves have changed rational paired points and unique full responses, and the actual matched card permutation U has exactly two four-cycles on S and is involutory outside S. This same conclusion holds at a mixed singleton v **if** every invisible root is visible there: for that omission both leaf rows change already at the adjacency term of the full resolvent difference, and the same rank-two shore conjugator fixing v has symmetric commuting residual. The eight unique changed sites force skew rank four and saturation. The proof that both cycles are pure (one within each leaf) or both alternate (each goes back and forth between the leaves, with opposite positions of the same type and opposite signs) is the same. In either case the restriction C of U to S sends the two signed leaf directions to perpendicular balanced sign directions, separately on the same leaf in the pure case or on opposite leaves in the alternating case.

## 2. At least one mixed omission sees every root

In the normalized invisible basis (l,f,g,k), after basis sign changes only, A on K has tridiagonal form with off-diagonal entries sqrt(2),1,sqrt(n) and diagonal entries a,b,c,d. We have a in {0,-1} from the tiny l pair. By the preceding double-leaf proof, for a pure cycle the leaf-diagonal entries b,c lie in {0,-1}, and for alternating cycles each leaf is a regular graph on four vertices, so b,c both belong to {-2,-1,0,1} by the balanced spectra of the empty graph, matching, four-cycle and complete graph. These cover every possibility since a pure k site exists. The fourth diagonal d is integral because A k at a pure k site is d times the signed k entry.

The two mixed sites have opposite l signs and equal k signs. Thus if both omitted vertices had an unseen invisible eigenvector, there would be eigenvectors with endpoint ratios x_4/x_1=+sqrt(m) and -sqrt(m) (possibly different roots). The normalized endpoint x_1 never vanishes. For a fixed sign sigma let z be such a root and define

    P2=(z-a)(z-b)-2,
    P3=(z-c)P2-(z-a).

The tridiagonal recurrence gives x_3/x_1=P2/sqrt(2) and x_4/x_1=P3/(2 sqrt(m)). The final row gives x_3/x_1=sigma(z-d)/sqrt(2). Therefore the following two monic integer quadratics have a common real root:

    p_sigma=(z-a)(z-b)-2-sigma(z-d),
    R_sigma=(z-c)(z-d)-sigma(z-a)-2m.

If both signs occur, both discriminants of p_sigma are nonnegative. They are (a-b)^2+9+2sigma(a+b-2d), hence |a+b-2d|<=6 since |a-b|<=2 and the expression inside the absolute value is integral. Thus d in {-4,-3,-2,-1,0,1,2,3}.

For completeness the resulting exact structural check is as follows. Write B=-a-b-sigma, C0=ab-2+sigma d, L=-c-d-sigma-B, J0=cd+sigma a-C0. Then R_sigma-p_sigma=Lz+J0-2m. If L=0, common roots require 2m=J0 and nonnegative discriminant. Otherwise any common root is rational and hence integral by monicity, with |z|<=1+max(|B|,|C0|)<=8. Check these finitely many roots and retain integral m>=2. Across the 256 coefficient quadruples (allowing even more b,c combinations than the four-site graphs), only these six give a nonempty candidate set for both signs:

| a | b | c | d | m for + | m for - |
|---:|---:|---:|---:|---:|---:|
| -1 | -1 | 1 | -1 | 2 | 3 |
| -1 | 0 | 1 | 1 | 2 | 7 |
| -1 | 1 | -1 | -3 | 10 | 2 |
| 0 | -2 | 0 | 2 | 2 | 10 |
| 0 | -1 | -2 | -2 | 7 | 2 |
| 0 | 0 | -2 | 0 | 3 | 2 |

In every row the sets are disjoint, so no common m can realize both signs. The table was directly checked in exact integer arithmetic. Reproducible full test:

```python
from itertools import product
for a,b,c,d in product((-1,0),(-2,-1,0,1),(-2,-1,0,1),range(-4,4)):
    out = []
    for s in (1,-1):
        B = -a-b-s
        C0 = a*b-2+s*d
        L = -c-d-s-B
        J0 = c*d+s*a-C0
        M = set()
        if L == 0:
            if B*B-4*C0 >= 0 and J0 >= 4 and J0 % 2 == 0:
                M.add(J0//2)
        else:
            for z in range(-8,9):
                N = L*z+J0
                if z*z+B*z+C0 == 0 and N >= 4 and N % 2 == 0:
                    M.add(N//2)
        out.append(M)
    assert not (out[0] & out[1])
    if out[0] and out[1]:
        print(a,b,c,d,*map(sorted,out))
```

Thus at least one mixed site w sees all invisible roots and has the actual two-cycle structure of section 1. No parent graph-order bound is used.

## 3. Exact attachment line counts

For each four-site leaf, there are exactly three unoriented balanced sign lines: the original leaf vector's line and the two perpendicular balanced sign lines. A column of binary adjacencies from an outside vertex y to the f leaf has signed inner product -2 l_y against f, since A f has cross-shore component -2l. Similarly the signed inner product against g is -2 k_y. (The norm squares of f,g are four.) If a signed inner product is ±2, the entire column is the corresponding signed checkerboard (1±f)/2 or (1±g)/2. If zero, the binary column is constant or one of the two perpendicular checkerboard lines; indeed it must have equal numbers of ones among the two positive and two negative sites. No other columns are possible.

Count each line over all vertices outside S, without choosing a sign for the line. Let the counts of the original f and g lines be F0=2 and G0=n respectively. Denote the two remaining counts on f by F1,F2, and on g by G1,G2. Their names are freely interchangeable within each leaf. These counts refer to the full old parent A; the new parent A' has the same line counts label by label, because the discrepancy only complements the original line on any column that changes.

At a fully visible right-shore omission v, remove its two columns from the count. The actual matching C on S turns the old remaining columns into new remaining columns up to the outside permutation. Therefore their line counts must be matched under the permutation of the lines induced by C.

* If the two cycles are pure, C exchanges the original line with one perpendicular line on each leaf, and maps the other perpendicular sign vector to its negative (it is alternating on that four-cycle). Hence on each leaf the original and chosen perpendicular surviving counts are equal. On the third line the two signed checkerboard counts are equal, because these columns are unchanged by the switch and C negates their signs. Its total surviving count is even.
* If the cycles alternate, C exchanges the leaves. It maps the original f line to a perpendicular g line and the original g line to a perpendicular f line. Since C² negates the original vectors, it swaps these line pairs, and maps the remaining perpendicular f line to the remaining perpendicular g line. Thus the three pairs of surviving line counts are equal. In this case no separate sign-balance assertion for the remaining line is needed.

These arguments count actual attachment columns and do not require the same C at different omissions. Constant columns do not contribute to any sign line.

## 4. Exclude pure cycles at all pure k omissions

At a pure k omission v, the surviving original-line counts are 2 (f) and n-1 (g). Its g column is on the original g line, so neither perpendicular g count changes when it is removed. Its f column is constant or on a perpendicular line.

Suppose for some such v the cycles are pure. Rename its selected perpendicular lines as F1,G1. The rules of section 3 give G1=n-1 (odd, at least three), and G2 even. F1 is 2 or 3 globally, while F2 is even after removing v. Now use the fully visible mixed omission w from section 2. Both its leaf columns are on original lines, so the surviving original counts are 1 and n-1, and **all four perpendicular counts are unchanged**.

If w has alternating cycles, its original f count 1 must equal a global perpendicular g count. This is impossible since G1>=3 and G2 is even. Thus w has pure cycles, so one perpendicular f count equals 1. F1>=2, therefore F2=1. Since the surviving F2 count at v is even, v's f column belongs to F2 and F1=2 globally. These are now the fixed global f perpendicular counts {2,1}.

No pure k omission can have alternating cycles: its surviving original g count n-1>=3 would have to equal a surviving perpendicular f count, both of which are at most two. Hence all pure k omissions must have pure cycles. At each the selected f line must be F1 (the only line attaining surviving count two), and F2 must have even surviving count. Every pure k vertex would therefore have its f column on the single global F2 column. But there are at least two pure k sites because the two mixed sites have equal k signs and k is balanced. Contradiction.

We conclude that at **every** pure k omission the two cycles alternate.

## 5. The unique global count profile and k4

Fix any pure k omission v and call its selected perpendicular lines F1,G1. The alternating count equations give

    G1=2,
    F1=n-1 or n (according as v's f column is not or is on F1),
    F2 - delta = G2,

where delta=1 if v's f column is on F2 and zero otherwise. Recall F1>=3.

Again let w be a fully visible mixed omission. Suppose w has pure cycles. Then one perpendicular g count equals n-1 (since w is on both original lines). As G1=2<n-1, this forces G2=n-1. But then F2>=n-1 and F1>=n-1, so neither can equal the surviving f original count 1. Contradiction. Therefore w has alternating cycles.

At w, the surviving f original count 1 must equal a perpendicular g count, hence G2=1. Therefore F2 is 1 or 2, and w's surviving g original count n-1 must equal F1 (the only perpendicular f line reaching at least three). Thus F1=n-1. The remaining pair of perpendicular lines at w is F2 and G1, so F2=G1=2.

Consequently the full global count profile, up to names of perpendicular lines, is

    (F0,F1,F2)=(2,n-1,2),
    (G0,G1,G2)=(n,2,1).

At every pure k omission the cycles alternate by section 4. The unique g perpendicular count equal to its f original surviving count two is G1. Its g original surviving count n-1>=3 must match F1. The remaining pair F2,G2 has global counts 2 and 1, and only the f column at this omission may be removed from either. Hence the f column of every pure k vertex must belong to F2. Since F2 has only two global columns, the number n-2 of pure k sites is at most two. It is at least two, so n=4.

This leaves exactly twelve active sites: f4,g4,k4 including l2, and all pure k f columns lie on the same perpendicular F2 sign line. They are complementary checkerboards: their k signs are opposite to the common mixed sign alpha, and the two mixed f columns sum to the constant vector. The equality A k|f=0 then forces the two pure k f columns to sum to the constant vector as well. The final count profile is (2,3,2) for f and (4,2,1) for g. At least one mixed omission is fully visible and must have alternating cycles using the exchanged perpendicular g choice. These are strong necessary conditions, not reconstruction of the remaining twelve-site pattern or of the full core.

## 6. Audit and source boundary

The visibility check covers both sign requirements with the same m, not merely existence of some root for each sign at different m. The bounds on b,c follow from actual induced graphs on the leaves, d is integral at a pure k site, and the whole arithmetic table includes the identical-quadratic irrational-root possibility. The attachment counts are for full columns outside both leaves, including every unchanged exterior vertex. At a pure k deletion the f perpendicular count may decrease by one; the proof tracks this explicitly rather than asserting global parity without that correction. At a mixed deletion neither perpendicular count decreases. We do not assume matching permutations or their selected line names agree between omissions, except where the fixed count profile forces those choices. No graph-order enumeration or numeric case is involved. 

Primary classification [Stanić Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a); [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) prior low-corank research credited and retained proof inaccessible. Rutz's [aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) abstract only, no full proof inspected; mixed repeat lies outside advertised all-distinct scope. The main prior-art venue list now explicitly adds the [World Research State archive](https://github.com/eli3360593302-hue/published-preprints); bounded default-branch code and indexed searches of that archive by author and exact conjecture returned no candidate, and indexed World Research State and certXiv searches found no exact new resolution. Full history/branch and PDF contents not exhaustively inspected, so this is not a priority guarantee. General Kelly–Ulam remains open. Retain on research pending independent review.
