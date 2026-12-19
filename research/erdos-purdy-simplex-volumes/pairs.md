# Completing a fixed set by two factors

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. Written structural partial result for [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373), building on the [exchange bounds](exchange.md). Author check only. No Lean verification.

## The four-dimensional space

Take a finite [lifted or unpinned pattern](links.md) of order $r\ge2$ with pairwise trivially intersecting direction planes. In particular this holds on a pair-covered support. Fix any set $C$ of $r-2$ vertices. Consider all pairs outside $C$ completing it to an edge.

**Theorem.** These pairs form a matching. If there are at least two pairs we can label them $`\{x_j,y_j\}`$ and find one four-dimensional linear subspace $L$ in the original ambient space such that

```math
 U_{x_j}\subseteq L,\qquad
 \dim(U_{y_j}\cap L)\ge1
 \quad\text{for every }j .
```

This applies at zero as well as positive height, with possibly different positive volume constants on different edges. Only the four-dimensional space and the intersections are asserted in the original coordinates. Some of the proof takes place after a common projection and a change of metric.

**Marginal bound.** Let $t_v$ be the probability that $v$ occurs in an edge drawn from *any* distribution on the full pattern. Then

```math
 \sum_j t_{x_j}t_{y_j}\le 1 .
```

It is strict for at least two completions if every pair of vertices is covered by an edge of positive probability. Thus at a minimum maximizing support the polynomial in the two missing factors has the one-edge bound, simultaneously for every choice of $C$. Here the normalization is $\sum_v t_v=r$, as in the [weight calculation](links.md#the-weight-calculation).

## Removing common sinks

Distinct edges cannot agree on $r-1$ vertices. The [deletion argument](deletion.md#geometric-facts) proves this for lifted patterns. In the unpinned case at least one sink of the first edge would be shared. By the [sink comparison](exchange.md#proof-of-the-sink-comparison) it is also a sink of the second. The [link projection](links.md#the-link-at-a-sink) reduces to the lifted case. At order one two disjoint direction planes cannot fit in dimension two. This proves the matching assertion.

Assume there are at least two completions. Work with just the edges containing $C$. Whenever a member of $C$ is a sink in every such edge, remove it by the link projection, replacing $C$ by its remainder. At each step the map is common and injective on the affine space of the remaining factors. Its linear part identifies the direction space of this affine space with the new ambient space. Hence all pairwise intersections remain trivial. A four-space obtained at the end pulls back to a four-space containing the same specified planes and lines in the original coordinates.

We show that after these removals **each completion has a sink in its private pair**. At positive height and unpinned this follows immediately from the sink comparison. Any sink in the common set would have stayed a sink across every two-factor change.

## Private sinks at zero height

Use the [structure order](structure.md) on each edge $E$. Draw an arrow $u\to v$ when the expansion of $c_v$ in the direct sum of the planes on $E$ has a nonzero component in $U_u$. These arrows point strictly forward. Every vertex with no outgoing arrow is a sink. Indeed $A_u^T T_E^{-1}$ kills every center by the [dual basis identity](centers.md#the-dual-basis). Multiplication by $T_E=I+\sum b_v c_vc_v^T$ gives $A_u^T=A_u^T T_E^{-1}$. Thus the plane is perpendicular to every center and every other plane, and the ellipse is circular.

Let $i\in C$ be a sink in $E$. There is a completion $F$ on which $i$ is a nonsink, by the stopping rule. All common centers project to zero on $U_i$. The two private centers of $F$ must each project nontrivially onto $U_i$, since together they span it after projection by the [rank calculation](exchange.md#proof-of-the-sink-comparison). In the order on $F$ the first private vertex is therefore preceded by $i$. Among the common planes only $U_i$ can supply any such projection.

Consequently the prefix of the order on $F$ ending at $i$ uses only common vertices. The center of each vertex of this prefix is a sum of vectors from preceding planes in that prefix. These same expansions are valid and unique on $E$. In particular **no private vertex on $E$ can reach $i$ by arrows**. This holds for every common sink on $E$. Following arrows from a private vertex must end at a vertex with no outgoing arrow, so it ends at a private sink. This proves the assertion also when a common sink can change.

## Recovering a line in the second plane

In the final coordinates write $W=\sum_{v\in C}U_v$ and $L=W^\perp$. Since $C$ has size two less than the current order, $L$ has dimension four. Choose a private sink $x_j$ from each pair. Its plane belongs to $L$, and any two of these planes span $L$.

In the lifted case each common center is perpendicular to all the chosen planes, so lies in $W$. In the unpinned case translate by the center of any one common vertex if there is one. All common centers now lie in $W$, since a sink sees all centers of its edge at the same projection. If $C$ is empty the two private planes of each pair already lie in $L$, so assume it is nonempty.

Take one completion $x,y$ with chosen sink $x$. Let $P$ project onto $L$ and $Q$ onto $W$. The map $PA_y$ has rank two because $W,U_x,U_y$ form a direct sum. The projections $Pc_x,Pc_y$ lie in $L\cap U_x^\perp$ by the sink condition. They are collinear. To see this, let $m$ be the mean on this edge. The expansion of $c_y-m$ in earlier planes involves only common planes and possibly $U_x$, so $P(c_y-m)$ belongs to $U_x$. It is also perpendicular to $U_x$. Hence $Pc_y=Pm$. At zero height this is zero. With a free mean we get

```math
 (B-b_y)Pc_y=b_xPc_x ,
```

where $B$ is the total weight, including the fixed origin if present. The auxiliary plane for positive height has zero projection to the original coordinates.

In the $L$ by $W$ block of the matrix identity for $T_E$, the direction side is just $b_y(PA_y)(QA_y)^T$. The scatter side has rank at most one by collinearity of the projected centers and mean. Since $PA_y$ is injective we obtain $\mathop{\mathrm{rank}}(QA_y)\le1$. Thus $U_y$ contains a line in $L$, as required.

## From dimension to the marginal bound

With zero or one completion the inequality is immediate. Otherwise let $X$ count the chosen $x_j$ in a random edge of the full pattern and $Y$ count the partners $y_j$. Its direction planes are in direct sum. Their intersections with $L$ supply at least $2X+Y$ dimensions there. In particular

```math
 2X+Y\le4 .
```

Set $a=\mathbb E X=\sum_j t_{x_j}$. Every $y_j$ is absent when $X=2$, so $t_{y_j}\le1-\Pr(X=2)$. Since $a\le1+\Pr(X=2)$,

```math
 \sum_j t_{x_j}t_{y_j}
 \le a\big(1-\Pr(X=2)\big)
 \le a(2-a)\le1 .
```

Equality requires $a=1$ and $\Pr(X=2)=0$, impossible when every pair is covered with positive probability.

### Two different distributions

There is a useful strengthening. For two edges $G,H$ of the full pattern, there are at most two ordered pairs $(u,v)$ with $u\in G$, $v\in H$ and $`\{u,v\}`$ completing $C$. Indeed if both edges have $X\le1$, at most one pair can use the chosen member from each side, since the completions form a matching. If either side has $X=2$, that side has no partner vertices and only its two chosen members are available. The case of a unique completion is immediate.

For any two marginal vectors $t,s$ arising from possibly different distributions, draw $G,H$ independently to get

```math
 \sum_j (t_{x_j}s_{y_j}+s_{x_j}t_{y_j})\le2 .
```

This is a local bound on completions. Summing over all common sets still incurs a potentially large factor from the weights of the $(r-2)$-sets. The unrestricted [Erdős–Purdy question](README.md#the-question) remains open in this argument.
