# Sharp order of the number of lines at aspect ratio at most two

A partial result for the [Chen–Chvátal problem, issue 304](https://github.com/1337isnot1337/solved-conjectures/issues/304). The [repository’s Theorem B](README.md#6-superlinear-unconditional-bound-theorem-b) gives $\Omega(n^{8/7})$ for this class. [Chiniforooshan and Chvátal, Theorem 3](https://arxiv.org/pdf/0906.0123#page=6) give the sharp order $n^{4/3}$ for the binary case. The matching argument and upper construction below follow that paper. The additional argument controls intermediate distances without passing to a large binary subspace.

**Theorem.** The minimum number of distinct lines in an $n$-point metric space of aspect ratio at most two is $\Theta(n^{4/3})$. This includes spaces with a universal line. The claim concerns the order, with no assertion about the optimal leading constant.

Scale the minimum distance to one. Label pairs short, middle or long according as the distance is $1$, strictly between $1$ and $2$, or $2$. Since the two smaller distances sum to at least two, a triple of distinct points is collinear exactly when it has two short pairs and one long pair. The line $L(u,v)$ consists of the endpoints and all points collinear with them. Write $\ell$ for the number of distinct sets so obtained. Middle pairs give distinct two-point lines. A long pair has exactly its common short neighbours as additional points.

## Preliminary counts

Suppose $s$ pairwise disjoint pairs of the same type generate one line. Then $\binom{s}{2}\le\ell$. For long pairs all distances across any two pairs must be short. For two selected pairs take the line through one point of each. It contains both mates and excludes every endpoint of each other pair. For short pairs the four cross labels consist of one short and one long in each row and column, since each endpoint belongs to the other line. Take a long cross pair. Its line contains both mates, while each endpoint of the cross pair is short to only one endpoint of any third pair. Thus the selected pairs are exactly the members of the matching contained in full, so the cross lines distinguish every two-element choice. Middle pairs cannot repeat.

Long pairs generating the same line are always disjoint. For short pairs call $au,aw$ a fork when $u\ne w$ and $L(a,u)=L(a,w)$. Then $uw$ is long. Write $M(v)$ for the middle neighbours of $v$.

**Observation.** For a fork $au,aw$ and a point $x$ short to $u$ but not short to $w$, with $x$ distinct from $u,w$, one has $x\in M(a)\cup M(w)$. Indeed $x\ne a$, and if $xw$ is long, either extreme label on $ax$ places $x$ on exactly one of the two fork lines.

## Reduction to bounded nonshort degrees

Suppose towards a contradiction that $\ell=o(n^{4/3})$ along a sequence with $n\to\infty$, and put $r=n^{1/3}$. Discard vertices with more than $r$ middle neighbours. The remaining set $U$ has size $n-o(n)$, since there are at most $\ell$ middle pairs. Throughout, equality of lines means equality in the original space.

Let $F$ consist of all points $u\in U$ for which there is a fork $au,aw$ entirely in $U$. In $U\setminus F$, the short pairs generating any given line form a matching, as do the long pairs. By the preliminary count there are at most $1+\sqrt{2\ell}$ of each type per line, and at most one middle pair. Thus

```math
\binom{|U\setminus F|}{2}\le(3+2\sqrt{2\ell})\ell=o(n^2),
```

so $|F|=n-o(n)$.

Fix a witnessing fork for every $u\in F$. Consider a long pair $uv$ in $F$ with $v\ne w$ for the chosen fork. For any other long generator $xy$ of $L(u,v)$ in $F$, both $x$ and $y$ are short to $u$. Since $uw$ is long, $w$ is absent from $L(u,v)$. Hence at least one of $x,y$ fails to be short to $w$. By the observation the pair meets $M(a)\cup M(w)$. The other long generators are disjoint. Each must use a different member of the same set of at most $2r$ exceptional points, so there are at most $2r$ of them. The chosen exceptions $uw$ account for at most $n$ pairs in total. Therefore the number of long pairs in $F$ is at most $n+(2r+1)\ell=o(nr^2)$.

Discard from $F$ every point with more than $r^2$ nonshort neighbours in $F$. The set $W$ left has size $n-o(n)$. Let $B(u)$ for $u\in W$ consist of $u$ and its nonshort neighbours in $W$. Then $|B(u)|\le r^2+1$.

## Controlling repeated short generators

Split $W$ according as $u$ does or does not have a witness

```math
uv,\ xy\text{ long pairs in }W,\qquad L(u,v)=L(x,y),\qquad \{u,v\}\ne\{x,y\}.
```

For a point without a witness every incident long pair in $W$ is the sole long generator of its line in $W$. The sum of the long degrees over such points is at most $2\ell$. Discard those with more than $r$ incident long pairs. This costs $o(n)$ points. For the remaining points without a witness, $|B(u)|\le 2r+1$. Keep $B$ defined on the original $W$.

For each point with a witness, fix a single witness before testing any edges. Put

```math
K_u=(M(x)\cup M(y)\cup\{v\})\cap W,\qquad D_u=B(x)\cup B(y).
```

Retain short edges on the remaining points subject to the following tests at **each** endpoint $u$ with a witness. For the opposite endpoint $a$ require

```math
a\notin K_u\cup D_u,\qquad |B(a)\cap D_u|\le 32r.
```

There are still $\Omega(n^2)$ retained edges. Indeed $|K_u|\le2r+1$ and $|D_u|\le2(r^2+1)$. By symmetry of nonshort adjacency,

```math
\sum_{a\in W}|B(a)\cap D_u|=\sum_{b\in D_u}|B(b)|
 \le 2(r^2+1)^2\le8r^4.
```

So the last test excludes at most $n/4$ choices per endpoint. Summing over endpoints deletes at most $n^2/4$ edges this way. All other exclusions together cost $o(n^2)$ edges, including nonshort pairs.

Fix one line generated by retained short edges and consider the graph of these generators.

**Degree bound.** At a vertex $a$ take a retained generator $au$. Every other incident generator $aw$ gives a fork, with $uw$ long. If $u$ lacks a witness then $w\in B(u)$, allowing at most $2r+1$ choices. Otherwise take its fixed witness. If $w\ne v$, the long line through $u,v$ excludes $w$, so at least one of $x,y$ is short to $u$ and fails to be short to $w$. The observation and $a\notin K_u$ give $w\in K_u$. This includes $w=v$ as well. The maximum degree is at most $2r+2$.

**Vertex cover bound.** Fix a retained generator $ua$. For each disjoint generator $zw$, order its endpoints so that $uz$ and $aw$ are long, using the cross labels above. If $u$ lacks a witness then $z\in B(u)$, providing a cover of size at most $2r+3$ after including $u,a$. Otherwise, every such pair has

```math
z\in K_u\qquad\text{or}\qquad w\in B(a)\cap D_u.
```

To prove this suppose both fail. Then $w$ is short to $x,y$, and $z\ne v$ has no middle pair to $x,y$. It is distinct from $x,y$ because $uz$ is long. The long line through $u,v$ excludes $z$, so at least one of $x,y$ is long to $z$. That point lies on $L(z,w)$ and is short to both $u,a$ by the witness and $a\notin D_u$. This contradicts $L(z,w)=L(u,a)$. It follows that the union of $K_u$, $B(a)\cap D_u$ and the two endpoints of our chosen generator meets every edge. This vertex cover has size at most $34r+3$, counting $u,a$.

Since the sum of degrees on a vertex cover counts every edge at least once, each line accounts for at most $(2r+2)(34r+3)$ retained edges. Since there are $\Omega(n^2)$ retained edges, $\ell=\Omega(n^2/r^2)=\Omega(n^{4/3})$, contradicting our assumption.

## Upper bound and checks

Take $\lceil n^{2/3}\rceil$ nearly equal parts, with distance two within parts and one across parts. A short line is the union of its two parts. The number of short lines is $O(n^{4/3})$, as is the number of long pairs. This proves the matching upper order.

Run `python3 -I -B check_sharp_order.py`. The [checker](check_sharp_order.py) tests the local assertions with scaled distances $2,3,4$. It covers all 59,808 labelled assignments of orders two through five, ten special examples and 5,000 seeded larger cases. For distinct named points it also enumerates all 729 completions of the fork pattern with a repeated long line and all 2,187 completions of the disjoint-edge pattern after fixing the forced cross labels. These tests recompute line equality and check the implications only when their premises hold. It uses triangle equalities to compute the lines directly. The finite tests exercise both repeated-generator arguments. The asymptotic proof is written and has no Lean verification or independent review. It does not settle the unrestricted Chen–Chvátal conjecture.
