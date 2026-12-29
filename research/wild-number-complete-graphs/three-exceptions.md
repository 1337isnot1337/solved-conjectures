# Three exceptional colours in two homes

**Claim.** Under the conventions of [three teams of seven](three-teams.md), suppose at least 18 colours are regular and the exceptional colours have at most two different homes. The home of a colour is the team of its unmatched point. There are at least 8,451 winning partitions into triples. In particular the wild number is 14 at order 21, and at order 22 when deleting some vertex gives such a colouring.

The two-exception proof already covers fewer than three exceptions. All three exceptions cannot share a single home, since then the other two homes already exhaust all edges outside that home's prescribed types. Assume the exceptional colours are $`e,g`$ of home $`A`$ and $`f`$ of home $`B`$.

The seven colours of home $`C`$ exhaust $`AB`$ and $`CC`$. The remaining regular colours exhaust all but the following incidences. In the three exceptional matchings together, a point of $`A`$ has one partner in $`C`$ and two in $`A`$, counting a miss as a partner within its own team. A point of $`B`$ has two partners in $`C`$ and one within $`B`$, with the same convention. Each point of $`C`$ has one partner in $`A`$ and two in $`B`$.

Let $`i\le j`$ be the numbers of $`AA`$ pairs in $`e,g`$ respectively, and $`k`$ the number of $`BB`$ pairs in $`f`$. All are at most two since the colours are exceptional. No exceptional matching has an $`AB`$ or $`CC`$ edge, so it has seven edges incident to $`C`$ and three internal pairs. Thus $`f`$ has $`3-k`$ pairs within $`A`$. Since the five regular colours in $`A`$ use 15 of the 21 internal edges, $`i+j+(3-k)=6`$. This leaves $`(i,j,k)=(1,2,0)`$ or $`(2,2,1)`$.

In the following, a signature lists the partner teams in $`e,g,f`$ in that order, with a dash for a miss. Choose a clean seed $`a,b,c`$ with no exceptional seed edge.

* **Case $`(1,2,0)`$.** Choose $`a`$ of signature $`ACA`$. The two points of $`A`$ matched to $`C`$ in $`g`$ can include at most one missed by $`e`$, so this is possible. Take $`b`$ missed by $`f`$, of signature $`CC-`$. Four choices of $`c`$ have signature $`ABB`$ since $`e`$ has four $`AC`$ edges. Discard the $`g`$-partner of $`b`$ if present. There is no other possible exceptional seed edge and closure with $`b`$ unmatched is impossible. At most two more choices of $`c`$ are forbidden, leaving at least one. Use two rows of each of $`AAB,BBC,CCA`$.
* **Case $`(2,2,1)`$.** Choose $`a`$ of signature $`CAA`$ by the same argument with $`e,g`$ exchanged. Of the two possible $`c`$ of signature $`ABB`$, omit the $`e`$-partner of $`a`$. Choose $`b`$ among the six points not missed by $`f`$, excluding the $`g`$- and $`f`$-partners of $`c`$. This avoids every exceptional seed edge. At most three choices of $`b`$ are forbidden by closure, leaving at least one. Its signature is $`BCC, CBC`$ or $`CCB`$. Use two rows of each of $`AAC,ABB,BCC`$.

The three seed edges always have regular colours. The regular cost is $`19w`$ in the first case and $`18w`$ in the second, where $`w=19/450`$. Applying the closed-side formula of [the two-exception proof](three-teams.md) after removing the indicated seed incidences gives the following [exact counts](check_three_teams.py).

| $`(i,j,k)`$ | Signature of $`b`$ | $`D(L_e)`$ | $`D(L_g)`$ | $`D(L_f)`$ | Guaranteed winning completions |
| --- | --- | ---: | ---: | ---: | ---: |
| $`(1,2,0)`$ | $`CC-`$ | $`148/3375`$ | $`103/1500`$ | $`2/45`$ | 29,754 |
| $`(2,2,1)`$ | $`BCC`$ | $`19/450`$ | $`341/3375`$ | $`397/6750`$ | 27,648 |
| $`(2,2,1)`$ | $`CBC`$ | $`197/3375`$ | $`607/6750`$ | $`397/6750`$ | 23,976 |
| $`(2,2,1)`$ | $`CCB`$ | $`197/3375`$ | $`341/3375`$ | $`69/1000`$ | 8,451 |

The minimum gives the claimed lower bound. The [separate three-home calculation](distinct-homes.md) gives a smaller uniform count when all homes are distinct.

## Lean verification

The three modules [WildEighteenIncidence.lean](WildEighteenIncidence.lean), [WildEighteenSeed.lean](WildEighteenSeed.lean) and [WildEighteen.lean](WildEighteen.lean) build on [WildThree.lean](WildThree.lean). They use the same completed factorization with a designated root. Label a home containing no exception as the third team. With at most three nonregular colours, `WildFour.Factorization.ThreeTeams.many18` gives at least 8,451 surviving partitions after deleting the root. Under the same hypotheses `ThreeTeams.fourteen18` gives fourteen wild edges in the odd cut formulation and the corresponding full cut result after restoring the root. The four exceptional-profile computations use Lean kernel reduction. The proof needs no assumption about a separate finite test.

The [ordinary colouring theorems](WildThreeExact.lean) include the [completion](WildComplete.lean) and [lower bounds](WildThreeLower.lean). The [extension to three distinct exceptional homes](distinct-homes.md) uses a [finite certificate checked in Lean](WildProjectionCertificate.lean). The [four-row arithmetic check](check_three_teams.py) runs with `python3 -I -B check_three_teams.py`.
