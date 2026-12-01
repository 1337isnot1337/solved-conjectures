# Consecutive ternary choices lose their dependence on the path

Use the live-prefix model of [the changing-state test](prefix-automata.md) in base three. Beyond an arbitrary finite leading cutoff, suppose the live state graph is strongly connected and every state permits precisely two consecutive digits: either zero and one, or one and two. The two digits may lead to different states. Suppose the selected integers form a normalized finite-seed Stanley sequence.

**Theorem.** From each live state, the pair of allowed digits at every future position depends only on the initial state and on that position. It is periodic in position. In particular an aperiodic strongly connected graph has the same pair at every state. These assertions require no bound on the number of states or on the leading cutoff.

Write $`C_k`$ for the numbers below $`B=3^k`$ with only zero and one as ternary digits, and $`L=(B-1)/2=\max C_k`$. We prove that all $`k`$-digit continuations of each state $`s`$ have values exactly $`e_{s,k}+C_k`$ for some $`e_{s,k}\in C_k`$. The leading digit is included in the length, so initial zero digits of a continuation are retained. The hypothesis gives the assertion for $`k=1`$.

**Spacing of the starts.** Assume the assertion at depth $`k`$. For every sufficiently large live prefix $`i`$ let $`p_i=Bi+e_{s(i),k}`$. Its group of selected descendants is $`p_i+C_k`$ and lies entirely in $`[Bi,B(i+1))`$. We have

```math
C_k+C_k=[0,B-1]\cap\mathbb Z,\qquad
C_k+C_k-2C_k=[-(B-1),B-1]\cap\mathbb Z .
```

In the second expression $`2C_k`$ means dilation. The first equality follows digitwise. For the second it suffices to subtract the two dilates $`0`$ and $`2L=B-1`$; no difference can leave the stated interval. It follows by three-freeness that for any three of these starts, unless they are all the same,

```math
|2p_j-p_i-p_t|\ge B .
```

Indeed, a smaller absolute discrepancy could be canceled using three allowed offsets, giving an arithmetic progression. Groups from distinct high indices are disjoint, so that progression would be nonconstant. In particular adjacent live prefixes $`t-1,t`$ have $`p_t-p_{t-1}\ge B`$, by using the first start twice. Thus their offsets satisfy $`e_{s(t-1),k}\le e_{s(t),k}`$.

**The missing predecessor.** Fix a state and choose a large prefix $`W`$ in it with arbitrarily large distance from $`2S`$. Such prefixes exist in every state by strong connectivity and the [separation lemma](prefix-automata.md). Its two children $`t-1,t`$ are consecutive. The distance of $`t`$ from $`2S`$ can also be made arbitrarily large by the same truncation argument. Write $`u,v`$ for the left and right child states. Suppose the ordered offsets differ, so $`e_{v,k}>e_{u,k}\ge0`$. The integer $`p_t-1`$ then lies in the group interval of $`t`$, just before its first selected term. It is absent and exceeds the last omission, so has an ordered cover.

Both high indices of its witnesses lie above the leading cutoff $`M`$. To verify this, write the witnesses as $`x=Bi+a`$ and $`y=Bj+c`$ with digit values in $`[0,B)`$. Then $`2j-i`$ differs from $`t`$ by at most one. The middle index $`j`$ is large and selected since its descendant $`y`$ is selected. If $`i<M`$, this would put $`t`$ within $`M+1`$ of $`2S`$. The choice of $`W`$ excludes that possibility. Consequently both witnesses belong to groups of the form used in the spacing argument.

Their low offsets relative to their starts lie in $`C_k`$, so the equality $`p_t-1=2y-x`$ gives

```math
-B\le 2p_j-p_i-p_t\le L-1 .
```

Both witnesses cannot be in the group starting at $`p_t`$, since the target precedes it. Spacing therefore forces the discrepancy to equal $`-B`$. Substituting the formulas for the starts gives

```math
B\big(2j-i-(t-1)\big)=
e_{s(i),k}+e_{v,k}-2e_{s(j),k}.
```

The right side has absolute value at most $`2L=B-1`$. Hence $`2j-i=t-1`$. Three-freeness of the selected high integers, one of which is $`t-1`$, forces $`i=j=t-1`$. The offset equality now says $`e_{u,k}=e_{v,k}`$, a contradiction. Thus the two children of every state have the same continuation offset at depth $`k`$.

Let the first allowed digit at the parent be $`a\in\{0,1\}`$. Concatenating the two child groups gives exactly $`(Ba+e_{u,k})+C_{k+1}`$, since $`C_{k+1}=C_k+\{0,B\}`$. The new offset lies in $`C_{k+1}`$. This completes the induction.

Adding this offset to a ternary word from $`C_k`$ never produces a carry. The continuation language is therefore a Cartesian product, at each position choosing between one offset digit and its successor. The allowed pair at a given depth is the same along every path from that state. A return path of positive length $`h`$ to the initial state now gives period $`h`$ at every position. If the graph is aperiodic, return lengths have gcd one, so the sequence of pairs is constant. Connectivity makes the constant common to all states. ∎

These sequences have counting growth of order $`X^{\log_3 2}`$, since each live prefix has two children. The argument determines the tail language. It does not determine the sharper factor-two oscillation in the conjecture for all possible leading configurations, nor does it handle a state admitting the nonconsecutive pair zero and two.
