# A sparse set of unresolved adjacent pairs would suffice

Let $h(n)=n+\tau(n)$, and write $E$ for the set of positive $b$ such that the orbits from $b$ and $b+1$ never meet. Li's adjacent-pair reduction says that the full conjecture holds exactly when $E$ is empty. The following strengthens the density requirement in that reduction. [Li, Lemma 2.2](https://arxiv.org/abs/2606.17926)

**Gap bound.** If $b\in E$, then there is a subsequent member of $E$ strictly below $h(b)$. Otherwise $b+1,b+2,\ldots,h(b)$ all belong to one component. Since $b$ lies in the component of $h(b)$, this contradicts $b\in E$. Thus if $E$ is nonempty it is infinite and consecutive members $b<b'$ satisfy $b'-b\le\tau(b)-1$.

**Local dichotomy.** For every fixed $0<\delta<1$, either the full coalescence conjecture holds, or for every sufficiently large $a$ and every integer length $a^\delta\le H\le a$,

```math
\#(E\cap[a,a+H))\gg_\delta H/(\log a)^B,
\qquad B=\min_{q>1}(2^q-1)/(q-1).
```

The implicit constant is independent of the first obstruction. The threshold for $a$ may depend on that first obstruction.

Suppose $E$ is nonempty and $a$ exceeds its first member. The divisor bound gives $\max_{n\le 2a}\tau(n)<H/4$ for large $a$. Let $b_0$ be the first boundary at or after $a$. The gap bound gives $b_0<a+H/4$ (also if $b_0=a$). List the boundaries in $[a,a+H)$ as $b_0,\ldots,b_{L-1}$ and denote the next one by $b_L$. Since $b_L\ge a+H$, the gap bound and Hölder's inequality imply, for every fixed $q>1$,

```math
(3H/4)^q\le (b_L-b_0)^q
\le L^{q-1}\sum_{i=0}^{L-1}\tau(b_i)^q
\le L^{q-1}\sum_{a\le n\lt a+H}\tau(n)^q.
```

The [short-interval divisor estimate](orbit-passage.md) bounds the last sum by a constant times $H(\log a)^{2^q-1}$. Choose the minimizing $q$ to obtain the assertion.

**Route to the full problem.** It would suffice to find *some* fixed $\delta>0$ and intervals $[a,a+H)$ tending to infinity in that range on which all but $o(H/(\log a)^B)$ of the adjacent pairs have a proved merger. Different pairs may merge at different heights. A single finite interval or an unquantified density-one statement cannot give this conclusion by the bound alone.

For constructing a counterexample there is also an exact parity formulation. A nonconstant invariant binary coloring is equivalent to a nonempty set $S$ such that every half-open integer interval $[n,h(n))$ contains an even number of members of $S$. From a coloring, use its sites of color change. Conversely, color $n$ by the parity of the number of elements of $S$ strictly below $n$. The interval condition gives invariance and nonemptiness gives two colors. This formulation concerns the boundaries of a chosen binary coloring. If there are more than two components, the full set $E$ of all adjacent component changes need not itself satisfy this parity condition.
