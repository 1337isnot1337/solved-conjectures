# A uniform gap above twice the covering number

OpenAI Codex and Cinna Davis · 27 December 2026

Let $H$ be an ideal minimally nonpacking clutter on $n$ elements, with covering number $t$ and real incidence rank $r$. A member is one of its sets. A cover meets every member. Nonpacking means that there are no $t$ pairwise disjoint members. All proper minors pack. Ideality means that the nonnegative real vectors summing to at least one on each member form a polyhedron with integral vertices.

**Theorem.** If $t\ge3$, then

```math
 2t\le 13(2r-n-t)+3(n-3t).
```

In particular $13r\ge 27t$. This separates the ratio $r/t$ from two by a constant. The hypothesis matters, since the [four stars on six edges](https://github.com/1337isnot1337/solved-conjectures/blob/659344433aa1bc32023997569ba7ef9dad20daf6/research/conforti-cornuejols/minimal-rank.md) give $r=2t$ at $t=2$. The question whether $t$ can ever be at least three remains open.

The proof uses the [label and rank lemma](https://github.com/1337isnot1337/solved-conjectures/blob/659344433aa1bc32023997569ba7ef9dad20daf6/research/conforti-cornuejols/rank-order.md). We recall its inputs, then compare the partitions that different minimum covers induce on one optimal fractional packing.

## Labels and two ranks

Label each element by the collection of minimum covers containing it. Each label is nonempty. Group elements with the same label into a class $i$ of size $a_i$. A minimum cover is a union of whole classes. Choose a minimum cover $M$ with as few singleton classes as possible. Call classes in $M$ inside and the others outside. There are $m$ inside classes. Among the outside classes write

```math
 S=\#\{i:a_i=1\},\qquad q=\#\{i:a_i=2\},\qquad
 b=\#\{i:a_i\ge3\},\qquad P=\sum_{a_i\ge3}(a_i-2).
```

In particular $b\le P$ and $n-t=S+2q+2b+P$.

Project each member vector to its sums on the classes. Write $m+s$ for the dimension of the span of these projected rows. The label lemma gives two facts. First, the member span contains every difference of coordinates in a class, by perturbing the unit capacities without changing the minimum covers. Thus projection lowers its dimension by $n-(m+S+q+b)$. Second, $r\ge n-q-b$, by the triangular contraction lifts of outside singleton classes. Consequently

```math
 r=n-S-q-b+s,\qquad s\ge S,\qquad
 \delta:=2r-n-t=2s+P-S\ge s+P.
 \tag{1}
```

Use an optimal fractional packing of value $t$ at unit capacities. Such a packing exists by ideality and linear programming duality. Give each member in its positive support $\Omega$ its packing weight as mass. Every element is saturated, and every member of $\Omega$ meets each minimum cover once. These facts and the lower bound of three on the size of a supported member are proved in the label lemma. In particular $d:=n-3t\ge0$, and $d$ is the integral of member size minus three on $\Omega$.

For a class $i$, let $E_i$ be the event in $\Omega$ that a member uses that class. Each supported row uses at most one element of the class, by a minimum cover through it. Thus $E_i$ has mass $a_i$. For any minimum cover the events of its classes partition $\Omega$.

Let $m+s_0$ be the dimension of the span of the event indicators. This is also the rank of the projected rows restricted to $\Omega$. Since the inside events partition $\Omega$ into $m$ nonempty parts, we have $0\le s_0\le s$.

## Which inside parts can vary?

Call an inside class $i$ split if some outside event meets $E_i$ without containing it. Call the unsplit inside singletons good, and all other inside classes bad. Write $K$ for the total mass of the bad inside events. We construct a set $T$ of outside classes such that

- every supported row in a bad inside event meets at least one class in $T$,
- at most $2s_0$ classes in $T$ have size two,
- the sum of the sizes of the classes in $T$ is at most $4s_0+3P$.

Begin with the partition from $M$. Adjoin the partitions of the other minimum covers in any order. At a step, take the inside parts split for the first time, and restrict to their union. The span of the previous indicators restricts to the functions constant on each of these parts.

Form the bipartite graph of intersections of the newly split parts with the parts of the new partition that meet them. If the latter have number $h$ and the graph has $c$ components, the increment of dimension on the restricted space is $h-c$. Indeed, the spaces of functions constant on the respective partitions have intersection of dimension $c$, one value per component. Every newly split part meets at least two new parts, so $h-c\ge h/2$. The increment before restriction is at least as large.

Include the $h$ classes of these new parts in $T$. They are outside classes, since an inside class touching an inside part would coincide with it. Summing the increments gives at most $2s_0$ selected classes. They cover every split event.

Now include in $T$ all outside classes of size at least three. For an unsplit inside class $i$ of size at least two, every outside event touching $E_i$ contains $E_i$ and has mass at least $a_i$. There is at least one such outside event because every supported member has at least three elements. If none has size at least three, then $a_i=2$ and all events touching it coincide with it. All supported members in that part then use elements disjoint from those used by the other supported members. The two parts have positive integral masses $2$ and $t-2$. Restricting to their respective elements gives two proper deletion minors, each with covering number at least the corresponding mass by the fractional packings. Their packings together contradict nonpacking.

This proves the first two properties of $T$. The size sum is at most $4s_0+3P$, by counting at most two per initially selected class of size at most two and using $a\le3(a-2)$ for $a\ge3$. Consequently

```math
 K\le4s_0+3P. \tag{2}
```

## Outside pairs and a perturbation of the cover

Write $d_B,d_G$ for the integrals of member size minus three on the bad and good parts of $\Omega$. Thus $d_B+d_G=d$.

Begin with the outside classes of size two. Discard any that occur in a supported row from a bad part. At most $2s_0$ of the discarded pairs are in $T$. In the bad parts the total mass of outside incidences is $2K+d_B$, of which at least $K$ goes to $T$. Each outside class touched by bad parts gets at least one unit of mass from them. Indeed its total mass is an integer, and each good part contributes either zero or one because it is unsplit. Hence at most

```math
 2s_0+K+d_B \tag{3}
```

pairs were discarded. Denote the remaining pairs by $J$.

For each good singleton $i$, all rows of its part have the same set $L_i$ of outside classes. In particular $|L_i|\ge2$ and

```math
 \sum_{i\ \mathrm{good}} (|L_i|-2)=d_G .
```

For a member $A$ of $H$, form a vector indexed by $j\in J$ with entries

```math
 D_j(A)=|A\cap j|-\sum_{i\ \mathrm{good}} |A\cap i|\,1_{\{j\in L_i\}} .
```

Here a class denotes its set of elements. This is a linear transformation of the projected member rows. It vanishes on every row of $\Omega$, by the definition of $J$ and the choice of the good parts. Its rank is therefore at most $s-s_0$.

Start with all pairs of $J$ active. If a member $A$ meeting $M$ once has negative sum of $D_j(A)$ over the active pairs, let $i$ be the inside class it meets. This must be a good singleton, since otherwise all entries are nonnegative. Deactivate every active pair in $L_i$ and every active pair meeting $A$. Continue while possible.

There are at most $s-s_0$ steps. The successive vectors are independent, since each new vector is nonzero on the remaining coordinates where every earlier one vanishes. At a step let $h$ be the number of active pairs in $L_i$. There are fewer than $h$ incidences of $A$ with active pairs. Hence at most $2h-1$ pairs are deactivated. The same $i$ cannot be used twice, since all its pairs have been deactivated. As $2h-1\le3+2(|L_i|-2)$, the total number deactivated is at most

```math
 3(s-s_0)+2d_G. \tag{4}
```

No pair can remain active at termination. Otherwise, starting at the cover vector of $M$, increase both coordinates of every active pair by $\epsilon$ and decrease each good singleton $i$ by $\epsilon$ times the number of active pairs in $L_i$. Each active pair receives exactly two units of mass from good parts, so the total weight stays $t$. On a member meeting $M$ once the change in coverage is nonnegative by termination. For the other members and for nonnegativity, take $\epsilon>0$ sufficiently small.

This is a minimum fractional cover. It is a convex combination of minimum covers by ideality, since the optimal face is bounded. Its weight on singleton classes has decreased strictly. This contradicts the choice of $M$.

## Counting all classes

By (2), (3) and (4),

```math
 q\le 2s_0+K+d_B+3(s-s_0)+2d_G
 \le 6s+3P+2d.
```

Finally $2t+d=S+2q+2b+P$, so (1) gives

```math
 2t\le 12s+S+9P+3d
 \le 13\delta+3d.
```

This proves the displayed theorem. Since $\delta+d=2r-4t$ and $d\ge0$, we obtain $2t\le13(2r-4t)$, as claimed. ∎

## Scope and review

A second Codex session checked the argument above on 27 December 2026, using the two rank facts and the support facts of the label lemma. The reviewer checked the restricted dimension increments, the two proper minors in the unsplit case, the integral residual masses, the successive independent rows and the final fractional cover. No gap was reported in the text before this note, SHA-256
`039be8b42ec73a217533454b59a89a90b8082db40ac14952b82e5908d2ec40ab`.

This concerns the real rank in [Theorem 19(b) of Abdi and Schwarcz](https://arxiv.org/pdf/2606.16543v2#page=28). The rank-three results in [Fischetti's manuscript](https://doi.org/10.5281/zenodo.25509188) concern a bound on the **sizes** of members. Here we impose no bound on those sizes. We also checked [Kashiwabara and Sakuma on the exact members](https://arxiv.org/abs/1210.4753), [the known constructions](https://ahmadabdi.com/papers/mnp.pdf), and searches for incidence rank, covering number and ideal minimally nonpacking clutters. This was a bounded search. No priority or formal verification claim is intended. The [replication conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/2448) is still open.
