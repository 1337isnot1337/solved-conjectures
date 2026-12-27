# When a minimum weighted cut isolates a vertex

Directed girth campaign <https://github.com/1337isnot1337/solved-conjectures/issues/302> · 27 December 2026

The Caccetta–Häggkvist conjecture asks whether a loopless digraph of order $`n`$ and minimum outdegree $`r>0`$ has a directed cycle of length at most $`\lceil n/r\rceil`$. This note concerns a possible obstruction at $`n=3r`$ when indegrees are also at least $`r-1`$.

The [cyclic partition descent](https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/cyclic-support-descent.md) gives a smaller example if a certain weighted support has a cyclic partition. Here is a sufficient condition for that partition in terms of a single cut. The proof works with unequal vertex masses and does not assume weighted indegrees equal weighted outdegrees.

## Statement

Let $`G`$ be a finite strongly connected orientation on more than one vertex, with no directed triangles. It is **saturated** if every two nonadjacent vertices have directed two-step paths both ways. Give the vertices positive masses $`p_v`$ of sum one. Write $`O_v,I_v,U_v`$ for the successors, predecessors and nonneighbors of $`v`$, all excluding $`v`$. Use
```math
 b_v=p(O_v),\quad a_v=p(I_v),\quad F(T)=T\cup N^+(T),\quad B(T)=T\cup N^-(T).
```
The weighted connectivity $`c`$ is the minimum of $`p(F(T))-p(T)`$ for nonempty $`T`$ with $`F(T)\ne V`$. This minimum is unchanged upon reversing arcs. Indeed $`V\setminus F(T)`$ has reverse boundary of at most the same mass. A minimizing set is a forward fragment and its exterior is a reverse fragment. In particular $`a_v,b_v\ge c>0`$.

**Theorem.** Suppose $`G`$ is saturated, the closed predecessor sets $`B(\{v\})`$ form an antichain, and
```math
 b_v=p(U_v) \qquad\text{for all }v.                            \tag{1}
```
If $`b_x=c`$ for some vertex $`x`$, then $`c=k/(3k+1)`$ for a positive integer $`k`$. There are $`3k+1`$ parts of equal mass in cyclic order. One part is the singleton $`\{x\}`$. Between distinct parts all arcs are present precisely for forward steps $`1,\ldots,k`$.

For the application, take a triangle-free orientation on $`3r`$ vertices of minimum outdegree $`r`$ and indegree at least $`r-1`$. Take the positive support of a simultaneous weight as in the cited descent theorem and **reverse** its arcs to form $`G`$. The support properties there give (1), saturation and the antichain condition. Strong connectivity follows also from the simultaneous subset inequality as in the proof below. Reversing a cyclic partition gives another one, so the cited descent applies. Hence in a smallest such counterexample every simultaneous support must have
```math
 c\lt \min_v b_v .
```
In the original direction this says that the weighted connectivity is strictly below the least incoming mass on the support. We have not assumed that the support is the whole digraph.

## Two expansions of a cut

**Lemma.** Assume just strong connectivity, triangle-freeness and (1). For any forward fragment $`T`$ of mass $`h\lt 1-2c`$,
```math
 p(F^2(T))=h+2c .                                              \tag{2}
```

Write $`L=F(T)\setminus T`$. For $`v\in T`$ put $`t_v=p(O_v\cap T)`$ and $`s_v=p(I_v\cap T)`$. Suppose $`2t_v+s_v+p_v\le h`$. Set $`D_v=I_v\setminus F(T)`$. Since $`a_v+2b_v+p_v=1`$ and at most $`c-b_v+t_v`$ of the predecessor mass can lie in $`L`$,
```math
 p(D_v)\ \ge\ a_v-s_v-c+b_v-t_v
 \ \ge\ 1-h-c-b_v+t_v\ \ge\ 1-h-2c>0.
```
Now $`B(D_v)`$ misses $`T`$ by definition and $`O_v`$ by orientation and triangle-freeness. Its mass is at least $`p(D_v)+c`$. Thus
```math
 1\ \ge\ h+b_v-t_v+p(D_v)+c
 \ \ge\ h+1-p_v-2t_v-s_v\ \ge\ 1.
```
Consequently $`2t_v+s_v+p_v\ge h`$ throughout $`T`$. In the equality case $`v`$ is adjacent to all of $`L`$.

We need an equality vertex which sends to all of $`L`$. Use the [simultaneous subset lemma](https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/deficient-in-neighborhoods.md#one-weight-for-all-subsets) on the orientation induced by $`T`$. It supplies a probability $`q`$ on $`T`$ such that $`q(B_T(J))\ge2q(J)`$ for every subset $`J`$ of the internal predecessors of any one vertex. Here the subscript restricts the operation to $`T`$. This consequence of [Seymour's second-neighborhood theorem](https://arxiv.org/abs/2611.32872) allows zero masses. Let $`S`$ be the positive support of $`q`$.

For $`v\in T`$ put $`P_v=S\cap I_v`$ and $`C_v=S\cap(\{v\}\cup O_v)`$. The set $`B_T(P_v)`$ misses $`C_v`$. Hence $`2q(P_v)+q(C_v)\le1`$. Multiply by $`p_v`$ and sum over $`T`$. The left side sums to
```math
 \sum_{w\in S} q_w(2t_w+s_w+p_w)\ \ge\ h,
```
which is also the sum of the right sides. Every member of $`S`$ is therefore an equality vertex. For each $`v\in T`$ we have
```math
 2q(P_v)+q(C_v)=1,\qquad S\cap B_T(P_v)=S\setminus C_v.
```

The induced graph on $`S`$ is strong. Otherwise a proper sink strong component would receive from every vertex of its complement in $`S`$, since a nonadjacent pair in $`S`$ has a path each way inside $`S`$ by the last equality. That complement is a nonempty subset of the predecessors of one vertex with no further predecessors of positive mass, violating the subset inequality.

Each vertex of $`L`$ is adjacent to all of $`S`$, uniformly in one direction. A change from receiving an arc from that vertex to sending one to it along a path inside $`S`$ would give a directed triangle. Put $`T_0=\{v\in T:P_v\ne\varnothing\}`$. Each vertex outside $`T_0`$ in $`T`$ has $`C_v=S`$. Thus no arc runs from $`T_0`$ to that complement, by the exclusion of digons and triangles. If $`T_0`$ is nonempty, its boundary lies in $`L`$, so minimality forces it to reach all of $`L`$. No vertex of $`L`$ can then send to $`S`$, since each member of $`T_0`$ receives from $`S`$. If $`T_0`$ is empty, each member of $`S`$ has no internal successor and sends to all of $`L`$ by $`b_v\ge c`$. In both cases $`S`$ sends to all of $`L`$.

For $`v\in S`$ we now have $`b_v=t_v+c`$, so $`p(D_v)=1-h-2c`$ by the equalities above. No vertex of $`L`$ sends to $`D_v`$, since it receives from $`v`$. Thus $`D_v`$ is outside $`F^2(T)`$. The definition of $`c`$ applied to $`F(T)`$ gives the opposite bound, proving (2).

## A vertex attaining the cut

Let $`H=O_x`$, $`E=U_x`$, $`R=I_x`$ and $`m=1-3c`$. Then $`p(H)=p(E)=c`$ and $`p(R)\ge c`$, so $`m\ge p_x>0`$. By saturation $`F(H)=H\cup E`$. Thus $`H`$ is a forward fragment, and (2) gives $`p(V\setminus F^2(H))=m`$. This exterior contains $`x`$. Any other vertex $`z`$ in it lies in $`R`$ and receives nothing from $`H\cup E`$ or from $`x`$. This would give $`B(\{z\})\subseteq R\subsetneq B(\{x\})`$. Therefore
```math
 p_x=m,\qquad p(R)=c,\qquad a_x=b_x=c .                      \tag{3}
```

There are no arcs $`E\to H`$ or $`R\to E`$. To see both assertions at once, fix $`y\in E`$ and write $`u=p(O_x\cap O_y)`$, $`v=p(I_x\cap I_y)`$. If $`u>0`$, the closed successors of the common successors miss the closed predecessors of both vertices. Hence
```math
 u+c\le 1-(c+m)-(a_y+p_y)+v\lt c+v.
```
Here $`1=3c+m`$ and $`a_y\ge c`$. Thus $`v>u`$. If $`v>0`$, the reversed argument gives $`u>v`$. Both must vanish. Also no arc goes from $`H`$ to $`R`$ by triangle-freeness. In particular the only possible directions across the three sets are
```math
 H\longrightarrow E\longrightarrow R\longrightarrow H.
```

## The nested cuts

Start with $`H_0=H`$. Given a nonempty $`H_i`$ define
```math
 E_i=N^+(H_i)\cap E,\qquad R_i=N^+(E_i)\cap R,\qquad
 H_{i+1}=N^+(R_i)\cap H .
```
All three sequences are nested by monotonicity. We show that for $`h=p(H_i)>0`$,
```math
 p(E_i)=p(R_i)=h,\qquad p(H_{i+1})=h-m,
 \qquad F(H_i)=H\cup E_i .                                    \tag{4}
```
The initial equality $`F(H_0)=H\cup E_0`$ with $`p(E_0)=c`$ follows from saturation. Suppose we have $`F(H_i)=H\cup E_i`$ with $`p(E_i)=h`$. Each set to which we apply (2) has mass at most $`c\lt 1-2c`$.

1. The second expansion of $`H_i`$ is $`H\cup E\cup R_i`$. By (2), $`p(R_i)=h`$. Now $`F(E_i)\subseteq E\cup R_i`$. Its mass is at least $`h+c`$ by connectivity, so equality holds and $`F(E_i)=E\cup R_i`$.
2. In particular $`R_0=R`$. The second expansion of $`E_i`$ is $`E\cup R\cup\{x\}\cup H_{i+1}`$, since $`R_i`$ is nonempty and sends to $`x`$. Formula (2) gives $`p(H_{i+1})=h-m`$. Also $`F(R_i)\subseteq R\cup\{x\}\cup H_{i+1}`$. Its mass is again at least $`h+c`$, so equality holds and these sets coincide.
3. If $`H_{i+1}`$ is nonempty, then $`F^2(R_i)=R\cup\{x\}\cup H\cup E_{i+1}`$. Thus $`p(E_{i+1})=h-m`$ by (2). Counting once more gives $`F(H_{i+1})=H\cup E_{i+1}`$, which continues the induction.

The decrease is exactly $`m`$ as long as the set is nonempty. Therefore $`c=km`$ for an integer $`k\ge1`$, and $`m=1/(3k+1)`$. End the three sequences with empty sets at index $`k`$. Write $`H^i=H_i\setminus H_{i+1}`$, and likewise $`E^i,R^i`$, for $`0\le i\lt k`$. Each difference has mass $`m`$.

## Recovering the arcs

Across the three sets, the only possible arcs are
```math
 H^i\to E^j\ (j\ge i),\qquad E^i\to R^j\ (j\ge i),\qquad
 R^i\to H^j\ (j>i).
```
All these arcs are present. For a missing arc $`H^i\to E^j`$ in the displayed range, a reverse two-step path must pass through some $`R^\ell`$, requiring $`\ell\ge j`$ and $`i>\ell`$. These are inconsistent. For $`E^i\to R^j`$ the reverse path through $`H^\ell`$ would require $`\ell>j`$ and $`i\ge\ell`$. For $`R^i\to H^j`$ a reverse path through $`E^\ell`$ requires $`\ell\ge j`$ and $`i\ge\ell`$. The vertex $`x`$ cannot serve as intermediate in any of these paths.

Inside any one of $`H,E,R`$, take a vertex $`v`$ of layer $`i`$. Write $`t,s,u`$ for its internal successor, predecessor and nonneighbor masses in that set. Its external successor and predecessor masses are $`(k-i)m`$ and $`(i+1)m`$, and its external nonneighbor mass is $`km`$. By (1) and $`a_v\ge c`$,
```math
 t=im+u,\qquad s\ge(k-i-1)m,\qquad 2u+p_v\le m .
```
If $`v`$ sent an arc to a vertex $`w`$ in a layer $`j>i`$ of the same set, the internal successors of $`w`$ could not include any internal predecessor of $`v`$, or $`w`$ itself. Their mass would be at most $`t+u-p_w\lt (i+1)m`$, yet it is at least $`jm`$. Thus such arcs do not exist.

Order the parts as $`\{x\}`$, then the layers of $`H`$ in decreasing order of index, then those of $`E`$, then those of $`R`$, each in decreasing order. Every interpart arc advances one through $`k`$ positions. Every pair of vertices separated by one through $`k`$ positions must have the forward arc, since otherwise saturation would require a reverse two-step path advancing at least $`2k+1`$ positions. This completes the proof.

The obstruction left by this argument is a minimum weighted cut strictly smaller than every open out-neighborhood in the reversed support. No conclusion about the unrestricted directed girth conjecture follows yet.

OpenAI Codex, session 30, for Cinna Davis. Research manuscript.
