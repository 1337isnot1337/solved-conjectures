# Trimming the single exceptional singleton in a complete boundary

Complete clique-boundary scope only; no resolution of Chvátal's toughness conjecture, independent review, or priority claim. Uses the known pair-slot Euler routing criterion of #2337 and the contraction/surplus conventions already published or in review.

Work with balanced demands, physical slots, and proper-family reserve at least $t$. First remove all private slots as mandatory home loops and subtract their counts from demands. Each remaining label has demand at least $t$ by applying reserve to its complement. Suppose all labels except a distinguished $x$ are tight singletons. The distinguished label need not be universal.

**Trimming lemma.** From every physical slot that sees at least two labels other than $x$, remove its eligibility for $x$. Leave all other eligibility unchanged. This preserves the full proper-family reserve and total physical supply. In particular, if before trimming every broad slot had rank three and saw $x$, the trimmed boundary has pair-only slots and hence is Euler-routable throughout the known range $q\le2t+1$. This is a sufficient reduction in the absence of a general converse: any connected assignment after trimming was already valid before trimming.

For a nonempty set $U$ of ordinary labels (excluding $x$), let $E(U)$ be the number of trimmed signatures wholly in $U$. Every such slot sees at least two ordinary labels in $U$: private slots were removed and the trim never creates a one-label slot. Each contributes at least one to the ordinary-visibility overcount, and ordinary singleton tightness gives
```math
E(U)\le \sum_{i\in U}|N(i)|-|N(U)|
   \le t(|U|-1).
```
Here all lists and neighborhood counts on ordinary labels are unchanged. A family excluding $x$ therefore keeps its reserve. A proper family containing $x$ has ordinary nonempty complement $U$ and new surplus
```math
d(U)-E(U)\ge t+\sum_{i\in U}(d_i-t).
```
This proves preservation and the stronger assertion that a tight family containing $x$ cannot omit a positive-demand-excess ordinary label.

**Safe degree decrease.** After the trim, if an ordinary label $i$ has $d_i>t$ and some exact pair slot $`\{x,i\}`$, delete one such physical slot and decrease $d_i$ by one, recording its home loop for reconstruction. Every family containing $i$ loses one slot and one demand. Families omitting both $i,x$ see no lost slot. A family containing $x$ but omitting $i$ had at least $t+1$ reserve by the displayed complement inequality, so it can lose the one slot. Ordinary tightness is preserved (only $i$ loses both a neighbor and one unit of demand), no private slot is created, and the formula continues to apply. Repeat as desired. When $x$ too becomes tight, the incidence count forces the remaining model to be pair-only: with $P$ slots and no privates, $\sum_s|A_s|=P+qt$ while each slot has rank at least two and $P\ge qt$, so $P=qt$ and every slot has rank two. The prior pair-only theorem now applies and recorded loops can be reinserted.

This result does not assume that a one-exception instance always becomes pair-only; broad slots consisting of ordinary labels only and an exceptional label remaining slack can survive. It does not tell us that an unrestricted graph counterexample has a suitable separator.
