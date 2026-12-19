# Counting surviving subdivisions of nine points

This is a quantitative refinement of the [two-frame criterion](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint-socket-bands.md) toward [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). It uses the [nine-point blocking inequalities](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/blocker-catalog.md) from Krystian Boruszewski's wild-number project. The additional argument counts what survives when the family falls short of being a blocker.

## A family of triples

Let $B$ consist of $b$ distinct triples on a set of nine points. Write $d_e$ for the number containing a given pair $e$ and $M$ for the number of unordered pairs of triples in $B$ sharing two points. Thus $M=\sum_e\binom{d_e}{2}$. Of the 280 unordered partitions into three triples, let $w$ count those containing no member of $B$.

**Lemma.** Every such family satisfies

```math
M+10w\ge150,\qquad 2M+3b+23w\ge420.
```

**Proof.** Induct on $w$. For $w=0$ these are exactly the cited blocking inequalities. Suppose $w>0$ and fix a surviving partition $Q$. For a triple $T$ of $Q$, its addition to $B$ raises $M$ by $\delta(T)=\sum_{e\in\binom{T}{2}}d_e$, because an existing triple cannot contain two of these pairs. If some $\delta(T)\le10$, add that triple. This reduces $w$ by at least one. The costs to $M$ and to $2M+3b$ are at most 10 and 23 respectively, so induction gives both claims.

It remains to consider $\delta(T)\ge11$ for all three triples of $Q$. A triple in $B$ contributes one to the sum of these three increments if it uses two points of one part of $Q$, and zero if it meets each part once. In particular $b\ge33$, with at most $b-33$ members of $B$ meeting each part once.

Summing $\binom d2\ge3d-6$ over all 36 pairs gives $M\ge9b-216$. For $b\ge41$ this suffices on its own. Otherwise at most seven members of $B$ meet each part of $Q$ once. There are 36 partitions entirely of triples meeting each part once, given by two bijections from the first part to the other two. Each such triple occurs in four of these partitions. At least $36-7\cdot4=8$ survive, in addition to $Q$ itself. Thus $w\ge9$ and $M\ge81$, which give both inequalities.

## From hub probabilities to a count

Consider a family of matchings on $n=3t$ ordinary vertices, with any additional fixed singleton root included in the connectivity test, where $t\ge3$. A frame has one joined block of $h$ ordinary vertices and $(n-h)/3$ joined triples. The test for a matching contracts the joined blocks and asks whether the matching edges connect the resulting graph. Let $P_h$ be the probability of passing every test under the uniform frame distribution for $h=6,9$. Let $P$ be the corresponding probability for a uniform partition entirely into triples.

On a passing nine-point frame, let $B$ be the triples whose separation from the other six hub points makes some test fail. Here $w$ counts **exactly** the winning subdivisions. In fact a bad triple prevents that subdivision from passing even after the other two triples are joined. Conversely, if a matching fails after subdivision, all its components meet the hub since joining the hub made it pass. Some component contains only one of the three hub triples. It remains separated after joining the other two.

Use $b=M=w=0$ on a failing frame. Separating a uniformly chosen hub triple gives a uniform six-point frame by symmetry. Subdividing the hub uniformly gives a uniform partition into triples. Passing a finer test implies passing the coarser test, so

```math
\mathbb E b=84(P_9-P_6),\qquad \mathbb E w=280P.
```

Taking expectations of the lemma on passing frames gives

```math
P\ \ge\ \max\left(0,\;
 \frac{150P_9-\mathbb E M}{2800},\;
 \frac{84P_9+126P_6-\mathbb E M}{3220}\right).
```

In particular, if the larger of the two numerators is at least $\varepsilon>0$, there are at least

```math
\left\lceil \frac{\varepsilon}{3220}
\frac{n!}{6^t t!} \right\rceil
```

winning partitions. This conclusion needs a certified positive margin. The lemma alone does not establish one at any given order.
