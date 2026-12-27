# Contracting a set with two unused slots

This is a further reduction for <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Use the three-slot notation of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/THREE-SLOTS.md>. Fix a feasible choice with $|Z|$ maximum, so $f(W)=3$ and every nonempty subset of $W$ has positive slack. In particular any new choice of signs on $W$ with the same total and nonnegative slacks there has **positive** slacks on nonempty sets. A zero would enlarge $Z$.

Let $C\subset W$ have $f(C)=2$. A local choice is a reassignment of signs on $C$ retaining this total and giving positive slack on all nonempty subsets of $C$. For an endpoint $p$ in $C$ of an edge to $W\setminus C$, say this choice exposes $p$ if all subsets of $C$ containing $p$ have slack at least two. Assume that every such endpoint can be exposed, allowing different choices.

For instance every core $A_q$ in the three-slot argument has this property. A boundary vertex other than $q$ must be positive, since deleting a negative other than $q$ would have to increase the slack by at least one, requiring all its neighbors in $W$ to be internal. A positive endpoint can be exposed by exchanging it with $q$.

Replace $C$ by one vertex $c$ of fixed weight two. Discard its internal edges and retain all others. On the remaining vertices use the weights $b(v)-e(v,Z)$ as before. The slack $\bar f$ in the resulting graph is the sum of weights minus the number of internal edges. Sets containing $c$ represent sets containing all of $C$.

## Lifting one prescribed vertex

**Proposition.** Change the signs outside $C$ in any way retaining total slack three and positive slacks on nonempty sets of the contracted graph. Every local choice on $C$ gives positive slacks in the original graph. For any one vertex $x$ outside $C$ a local choice can be made so that its minimum slack over sets containing it is exactly the minimum in the contracted graph.

Write $g$ for the lifted slack. It agrees with $\bar f$ on the sets disjoint from $C$ and the sets containing all of $C$ under the identification above. For $X$ meeting $C$ the identity gives

```math
g(X)=g(X\cup C)+g(X\cap C)-2+e(X\setminus C,C\setminus X)\ge0.
```

Maximality of $|Z|$ now gives strict positivity.

Let $t$ be the minimum for $x$ in the contracted graph. The original minimum cannot exceed $t$. It is enough to treat $t\ge2$. A set $X$ through $x$ with $g(X)<t$ must meet $C$ and have

```math
g(X\cup C)=t,\qquad g(X\cap C)=1,\qquad e(X\setminus C,C\setminus X)=0 .
```

If no contracted minimizer through $x$ contains $c$, this is impossible. Otherwise let $R\cup\{c\}$ be the smallest minimizer containing both $x,c$. Intersections preserve minimal value by submodularity. We have $R\subseteq X\setminus C$ in any failure. Also

```math
t=\bar f(R)+2-e(R,C),\qquad \bar f(R)\ge t .
```

Thus there are at least two edges from $R$ to $C$. Choose a local assignment exposing the endpoint $p$ in $C$ of any one. For a failure $X$, the zero edge count requires $p\in X$ while exposure rules out $g(X\cap C)=1$. This proves the proposition.

## Simultaneous contraction and the remaining question

The rule that nonnegative slacks at total three force positive slacks on nonempty sets descends through the contraction. Indeed suppose a choice on the contracted graph has nonnegative slacks, total three and some nonempty set of value zero. If no zero set contains $c$, every local choice lifts to nonnegative slacks by the identity above. Otherwise intersect all zero sets through $c$ to get $R\cup\{c\}$ of value zero. Again $e(R,C)=\bar f(R)+2\ge2$. Expose an endpoint in $C$ of an edge from $R$. Any set with negative lifted slack would have $g(X\cup C)=0$, $g(X\cap C)=1$ and no edge between the two differences. As before this contradicts exposure. In either case the lift has nonnegative slacks and retains the nonempty zero set, which is impossible.

One may therefore contract any disjoint family of sets satisfying the hypothesis, one at a time. Previously contracted vertices retain their weights and are excluded from further sign changes. The internal choices and the boundary endpoints of each remaining set are unaffected. The argument just given preserves the rule at each step. Expanding in reverse order can then preserve the minimum at any one original vertex left outside the family. In particular a minimum of three there gives a solution in the original graph.

The question is whether a family of such sets can always be chosen to leave only sets of slack one to handle. In particular this argument does not assert that the new fixed vertex has the sign choices of an original vertex.
