# Exterior moment constraints for unequal-leaf F4 quarter-turns

30 December 2026. Structural partial progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining nonscalar unequal-leaf 6e/5f branches, the forced quarter-turns imply one exact signed exterior correspondence for every qualifying deletion. Its first two moments give a common signed midpoint ratio, a constraint on the invisible midpoint block, and at most two possible full degrees per qualifying row type, independent of graph order and exterior. The pair of degree values, if distinct, has a common odd sum. No complete reconstruction or priority claim. Self-audited only.

## 1. Fixed signed lines on the four-site leaf

Use [the unequal-leaf quarter-turn theorem](RANK-FOUR-F4-TINY-LEAF-QUARTER-TURN.md). Write x for the four-site leaf, y for the tiny two-site leaf, r=l or k for the R direction coupled to x, and r_other for the other direction. After literal y realignment,

    A_2=Q_x A Q_x,
    A_2-A=x odot s,
    s=r+epsilon y, epsilon in {-1,0,1}.

Here x and s have disjoint supports, each is perpendicular to ones, and s has entries 0 or ±1. Let X=supp x, let H be the induced adjacency on its complement, and identify s,y,l,k with their restrictions to that complement. The original common invisible space is the orthogonal direct sum of span(x) and K_ext=span(y,l,k). Since A preserves K and the whole K_ext is supported outside X, H preserves K_ext. Thus it also preserves K_ext-perpendicular. In particular s is in K_ext and H ones is perpendicular to K_ext.

There is at least one qualifying omission: a site v in R with r_v nonzero and at most one unseen simple invisible root of A. At every such omission, an actual old-to-new card permutation has a four-cycle C_v precisely on X and an involution P_v outside X and v. The full degree restriction d_X has two adjacent values, each balanced by x signs. Define

    z=2(d_X-t ones),  t=mean(d_X),

so z is a balanced sign vector orthogonal to x, supported on X. The previous degree equation, applied with old omitted incidence (ones-s_v x)/2, gives

    C_v x=s_v z,    C_v z=-s_v x.

Both x and z belong to the skew plane of C_v. Choose the remaining balanced line w on X perpendicular to ones, x and z. Every outside incidence column on X is either constant or is (ones+eta b)/2, where eta is ±1 and b=x,z or w. This exhausts the possibilities: if s_i is nonzero the column is forced by the simple discrepancy, and if s_i is zero the column is perpendicular to x, since Q_x fixes it. A binary column perpendicular to a balanced two-plus/two-minus vector is either constant or has one entry 1 on each sign class, yielding the other two balanced lines.

Define the exterior vector

    p_i = (A z)_i / 2   for i outside X.

Then p_i is ±1 precisely at outside z-line columns (the sign eta there), zero otherwise. In particular p and s have disjoint supports. Also z as a full vector is perpendicular to K (it is perpendicular to x and all K_ext vectors vanish on X). Since A preserves K-perpendicular, p is perpendicular to K_ext. Thus s and p are on opposite invariant shores of H, in the sense of its K_ext and K_ext-perpendicular, and s^T H^j p=0 for all j>=0.

## 2. An exact common signed correspondence

At qualifying v the full projected column s_v is ±1 and p_v=0. The literal quarter-turn sends an old x-line incidence (ones-s_i x)/2, for i outside X and v, to (ones-s_v s_i z)/2. This is the new column at P_v(i); the new adjacency differs from old only on x-line columns, so its z sign is also the old sign p at P_v(i). Conversely C_v sends an old z-line to the x-line and preserves the remaining line up to sign. Consequently, with subscripts -v denoting deletion,

    P_v s_-v = -s_v p_-v,
    P_v p_-v = -s_v s_-v.

The second identity uses that P_v is involutory. Since H is identical in A and A_2, P_v is an automorphism of H-v. It also fixes ones. These are exact identities for an actual permutation, not an assumption that the exterior has any corresponding automorphism before deletion.

Taking norms and sums in the first identity gives

    ||p||²=||s||²-1,     p^T ones=1.

In particular the z-line column count is one less than the x-line count and is odd. The positive z-line count exceeds the negative count by one, with z oriented by the larger degree as above. Since s is balanced, its support has even size. This conclusion does not constrain the number of constant or w-line columns.

## 3. First moment forces a single invisible ratio

Write H_v=H-v. The conjugacy P_v implies

    s_-v^T H_v s_-v = p_-v^T H_v p_-v.

Since p_v=0 and H has zero diagonal, expanding the principal deletion gives

    s^T H s - 2 s_v (H s)_v = p^T H p.

Thus the integer

    alpha = (s^T H s - p^T H p)/2

is independent of the qualifying v and satisfies

    (H s)_v=alpha s_v.

Its integrality follows also directly from any one qualifying v. The identity compares the same fixed s,p,H for every qualifying type, not a newly chosen z contrast.

Whenever at least two independent R row types qualify, the R projection of Hs is alpha r. Indeed it lies in span(l,k), and the two evaluations determine its coefficients uniquely. The preceding quarter-turn theorem guarantees this in both unequal-size 6e cases, and in 5f when r=k. The 5f r=l case may have just one qualifying mixed type.

Since the R part of Ay equals -r_other (the cross block is -D/2 and ||y||²=2), while the R part of Ar is F_R r for the original midpoint F, it follows that

    F_R r = alpha r + epsilon r_other.

In particular if epsilon=0 in this situation, r is a genuine eigenvector of the midpoint R block. More generally Hs=alpha s+delta y for a real coefficient delta, and H²s has R projection alpha² r-delta r_other. This gives a fixed linear constraint on the remaining invisible block even when epsilon is nonzero and l,k are not orthogonal.

## 4. Mixed first moment and the second moment force a degree quadratic

Let d_i^H be degree in H, C_0=p^T H ones, and C=C_0-alpha (all integers). Because P_v fixes ones and preserves H_v,

    p_-v^T H_v ones = -s_v s_-v^T H_v ones.

On the left p_v=0, giving C_0-(Hp)_v. On the right s^T H ones=0 because H preserves K_ext and ones is orthogonal to it; expanding the deletion gives d_v^H+s_v(Hs)_v=d_v^H+alpha. Hence

    (Hp)_v=C-d_v^H.

The squared moment from the same permutation is

    ||H_v s_-v||² = ||H_v p_-v||².

Let a_v be the full H column at v (zero at v). The latter norm is ||Hp||²-(Hp)_v², since p_v=0. The former equals

    ||Hs-s_v a_v||² - ((Hs)_v)²
    = ||Hs||² - 2s_v(H²s)_v + d_v^H - alpha²,

using a_v^T a_v=d_v^H for simple adjacency. Thus every qualifying v obeys the exact quadratic identity

    d_v^H + (C-d_v^H)²
      = ||Hp||²-||Hs||² + alpha² + 2s_v(H²s)_v.

The vector H²s belongs to K_ext, so on R it is a linear combination of l,k. At sites of a fixed R row type the evaluation s_v(H²s)_v is constant because both factors carry the same harmless row sign. The RHS therefore depends only on the row type. It follows that the qualifying omissions of any single type have at most two possible degrees in H. If two distinct degrees d_1,d_2 occur on that type, factor the difference of the left sides to obtain

    d_1+d_2=2C-1.

This sum is the same odd integer for every two-degree qualifying type. Since the omitted incidence column on X has exactly two ones, the corresponding full graph degree values are d_i^H+2, so their sum is 2C+3, likewise an odd constant shared across types. When there are two independent qualifying types and Hs=alpha s+delta y as in section 3, the term s_v(H²s)_v is alpha²-delta(r_other)_v/r_v. Its possible ratios are zero and ±1 on the active R row types. Thus the constants in these degree quadratics differ by fixed multiples of 2delta.

## 5. Audit and remaining boundary

The degree contrast z was fixed by the original full degrees, not chosen separately for different omissions. The incidence classification follows from exact binary columns and the literal orthogonal reflection; p is perpendicular to K_ext by original A invariance, while H preserves that entire space. The two signed correspondence identities use actual exterior involutions in the deleted graph, never a hypothetical extension before deletion. All moment identities expand a principal deletion and retain the missing coordinate's contribution; they do not equate full and deleted degrees. The R block relation requires two independent qualifying types and is not claimed for every 5f r=l branch. The degree quadratic remains true for every qualifying type in either branch regardless of that extra hypothesis. All statements allow arbitrary unchanged exterior and do not enumerate graph orders. They do not yet rule out the finite signed-core patterns or close Kelly–Ulam.

Attribution retained: [Stanić rank-four signed classification](https://doi.org/10.26493/1855-3974.3666.43a), prior [ProofAtlas low-corank route](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable), and original ordinary-deck spectral alignment cited in preceding papers. Renewed primary search included [Sciriha et al., Graphs Having Most of Their Eigenvalues Shared by a Vertex Deleted Subgraph](https://www.mdpi.com/2073-8994/13/9/1663) and [Oliveira–Thatte](https://arxiv.org/abs/1301.4121); no earlier exact signed exterior moment constraints located in bounded search. [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed abstract still claims distinct-response reconstruction without rank restriction, full proof unavailable, and this branch contains a repeated pair. No priority guarantee or independent review. Retain on research.
