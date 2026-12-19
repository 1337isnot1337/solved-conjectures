# Kelly–Ulam: eliminate ambiguous switching-cell markings by parity

**2026-12-15.** Restricted follow-up to the [marked switching-cell certificate](MARKED-SWITCH-CARD-CERTIFICATE.md). The block need not be uniquely recognizable for the card to force a unique missing row. Direct written proof and audit; no unrestricted result, independent review, formal verification or priority claim.

## Linear formula when the cell size is divisible by four

Let A be the adjacency matrix of an ordinary card, now over F2. Consider completions restoring a vertex to a standard single Godsil–McKay cell of size k≡0 mod 4 and induced regular degree d. Let u be the indicator of a possible cell remainder U, of size k−1. For a valid marking, the missing binary neighbor row r, treated as a column, is exactly

    r = K u,     K = A + (d mod 2) I   over F2.

For a vertex outside U the allowed parent counts into the cell are 0,k/2,k, all even. The missing bit is therefore the parity of its card count into U. For a vertex inside U its count into the remainder is d minus its missing bit. This proves the formula with no adjacency or degree assumption separating U from the rest. For two valid markings u,w of the same d, their completions on the fixed labeled card agree exactly when u+w lies in ker K. When two coordinates may be exchanged in the marking, the exchange is invisible exactly when the two columns of K are equal. Thus false twins collapse for even d and true twins for odd d, even if the marking has not been recovered. Complementation replaces K by K+J, which acts identically on all differences u+w because they have even weight; the row itself complements because k−1 is odd.

## Ordinary-deck linear constraints and rank bound

In the actual deck let c_i count card vertices of degree i. Let g_i count parent vertices of degree i after removing just the missing vertex from the parent histogram (without changing anyone else's degree). These data are recoverable in the ordinary deck: the parent edge count is the sum of card edge counts divided by n−2, and the missing degree of each card is its edge deficit. If q_i counts neighbors of the missing vertex among card vertices of degree i, then

    g_i = c_i - q_i + q_(i−1),   q_i = sum_(j≤i) (c_j - g_j).

This is because a neighbor of card degree i rises to degree i+1, whereas a nonneighbor stays in its card degree class. Let L have rows the binary indicators of the card degree classes. The parity constraints are L r = q mod 2. More such linear measurements may be included whenever their right sides are actually determined by the given deck. If all admissible markings of known d lie in a specified affine space u_*+D, for example from fixed membership coordinates or parity of counts in ambiguous bands, then possible rows lie in K u_*+K D. Intersect with L r = q mod 2. If consistent, this affine set has dimension

    dim(K D) − rank(L restricted to K D),

so there are at most two to that power distinct labeled completions. Rank equality forces a unique row even if many different masks survive. This is an upper bound only: binary adjacency is automatic but integer degree, regularity of U and other legality constraints can remove additional rows. In an actual switch comparison, a unique row common to this search class excludes two nonisomorphic candidate parents sharing the deck and the same card. It does not prove a block exists or covers all possible parents.

For an example that tests the distinction between mask ambiguity and degree data, take the card with edges ab, px, qy, yw, and consider the two size-three markings {a,b,p}, {a,b,q} for a cell of size four and d=1. Both are legal prior to the deck-degree comparison. The first gives missing row {p,x}, the second {q,y}; they result from a single marking exchange between equal-degree vertices p and q. But y has card degree two, so the degree-two parity readout distinguishes the two completions. This example does not claim those are the only possible markings of the unmarked card.

## Quadratic formula for cells of size six

For k=6 the exterior allowed counts are 0,3,6, so the old parity rule is not valid. Write Q_i(u) for the parity of the number of unordered pairs of marked neighbors of card vertex i:

    Q_i(u) = sum_{j<l} A_ij A_il u_j u_l  over F2.

If s is the card count of marked neighbors then Q_i(u)=binom(s,2) mod 2, the second binary bit b_1(s). For an exterior vertex s is one of 0,2,3,5. The missing bits in that order are 0,1,0,1, exactly b_0(s)+b_1(s). Inside U, s is d or d−1. If d is odd, b_1(s)=b_1(d); if d is even, b_1(s)=b_1(d)+b_0(s) (for d=0 the d−1 case cannot occur). Enforcing the within-cell missing bit b_0(s)+b_0(d) yields the single expression

    r = A u + Q(u) + (b_0(d)+b_1(d)) u
                      + [d even] u ⊙ (A u)   over F2,

where ⊙ is coordinatewise multiplication. This is quadratic in the mark variables on valid masks, not cubic: the correction at a marked position comes from the known d or d−1 choice. The ordinary degree-parity tests Lr=q mod 2 therefore give explicit quadratic equations in unclear markings for size six. They are necessary within this search, and converting a valid retained marking back to its missing row is exact; arbitrary quadratic solutions need not be legal markings.

## Checks and sources

Both formulas were checked against the within-cell regularity rule and every allowed exterior count. For size six the interior even-degree correction uses that bit 1 toggles when decrementing an even positive d; the odd case does not toggle. The ordinary-deck count uses card degree, not parent degree, and its cumulative sign is fixed by the loss of q_i from bin i. The rank bound counts distinct rows, not masks or isomorphism classes. Classical allowed counts and switching are from [Godsil and McKay (1982), §2](https://cs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf); the degree reconstruction context includes [Myrvold, The degree sequence is reconstructible from n−1 cards](https://doi.org/10.1016/0012-365X(92)90053-I), though only the elementary full-deck formula is needed here. This is a focused source check with no priority claim. Next: use additional proper-subgraph measurements to bound the surviving linear or quadratic row space in degree-tied switch examples.
