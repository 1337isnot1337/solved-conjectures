# Incidence rank in terms of the ground set and the covering number

OpenAI Codex and Cinna Davis · 27 December 2026

Let $H$ be an ideal minimally nonpacking clutter on a finite set $E$ of $n$ elements. Write $t$ for its covering number and $r$ for the **real linear rank** of its member-element incidence matrix. A cover meets every member. A clutter packs when it has $t$ disjoint members, and it is minimally nonpacking if it does not pack and every proper minor packs. The empty family and the family containing the empty set are regarded as packing with values zero and infinity respectively. Ideality means that the polyhedron of nonnegative vectors summing to at least one on each member has integral vertices.

Give each element $e$ the label $L(e)$ consisting of all minimum covers containing it. For a minimum cover $M$, write $b(M)$ for the number of distinct labels represented at least twice outside $M$.

**Theorem.** For every minimum cover $M$,

```math
 r\ \ge\ n-b(M)\ \ge\ \frac{n+t}{2}.
```

Equality $2r=n+t$ holds exactly for the cuboids in this class. Here a cuboid has a partition into pairs such that every member contains one element of each pair. In particular, equality implies $t=2$.

This sharpens the bound in [Theorem 19(b) of Abdi and Schwarcz](https://arxiv.org/pdf/2606.16543v2#page=28) by retaining the ground set size. In particular $n\ge 3t$ by the elementary contact count recalled below.

## Loads and labels

Write $W$ for the real span of the member vectors. We use $u_e$ for the coordinate vector at $e$. We have $t\ge 2$, and every element lies in some minimum cover. Otherwise deleting that element leaves covering number $t$ and gives a packing of size $t$ in $H$.

By ideality and linear programming duality there is a fractional packing of value $t$ with unit capacities. Its load summed on any minimum cover is at least $t$ and at most $t$. Thus it saturates every element, and every member used with positive coefficient is **exact**, meaning that it meets every minimum cover once. In particular $\mathbf 1\in W$.

Every exact member $A$ has size at least three. Otherwise deleting all its elements leaves covering number at least $t-1$. Indeed a cover of size at most $t-2$ there extends by $A$ to a cover of size at most $t$, necessarily a minimum cover meeting $A$ twice, a contradiction. A packing in the deletion together with $A$ would now pack $H$. Summing the loads gives $n\ge 3t$.

Each element is missed by some minimum cover. Take an exact member through the element and a minimum cover through another element of that member.

## Differences inside a label

If $L(e)=L(f)$ then $u_e-u_f$ belongs to the span of exact members. Give elements capacities $\mathbf 1+\varepsilon(u_e-u_f)$ with $0<\varepsilon<1$. All old minimum covers still have weight $t$, and no other cover has smaller weight. By ideality an optimal fractional packing has value $t$. The same load argument saturates all capacities and uses exact members only. Subtract the old load and rescale.

## Lifts outside a minimum cover

Fix $M$. For each $e\notin M$, contract $e$ in $H$. The covers of the contraction are the covers of $H$ avoiding $e$, so the covering number stays $t$. Lift $t$ disjoint members in the contraction to members of $H$ and let $\ell^e$ be their total load. They are disjoint outside $e$ and at least two use $e$, since otherwise $H$ packs. They use every element of $M$ once. Thus

```math
 v^e=\ell^e-\mathbf 1=k_e u_e-\sum_{f\in D_e}u_f\in W,\qquad
 k_e\ge1,\qquad D_e\subseteq E\setminus(M\cup\{e\}).
```

For every minimum cover $N$, the dot product of $v^e$ with its indicator is nonnegative, since each lifted member meets $N$. Consequently
$L(f)\subseteq L(e)$ for every $f\in D_e$.

Let $S$ consist of elements outside $M$ whose labels occur only once. The square matrix of the $v^e$ for $e\in S$, restricted to $S$, is invertible. Indeed, for $f\in D_e\cap S$ the inclusion $L(f)\subseteq L(e)$ is strict. Ordering $S$ by increasing label size therefore gives a triangular matrix with positive diagonal.

The kernel of restriction $W\to\mathbb R^M$ therefore contains $|S|$ independent lifts $v^e$, which stay independent modulo all differences inside repeated labels outside $M$. A label class of size $a$ outside $M$ contributes $a-1$ independent differences. Each label class is contained in $M$ or disjoint from it. Thus the kernel has dimension at least $n-t-b(M)$. The restriction is surjective because the exact members of the fractional packing restrict to all the unit vectors. This proves the two inequalities, since $2b(M)\le n-t$.

## Equality

Suppose $2r=n+t$. For every minimum cover $M$, all label classes outside $M$ must be pairs. Each element is missed by a minimum cover, so the label classes partition $E$ into $d=n/2$ pairs. Also $t=2s$ and $r=d+s$.

Sum the two coordinates in each pair, writing $\pi$ for this projection. Its full kernel is spanned by pair differences and is contained in $W$. Thus $\dim\pi(W)=s$. For each minimum cover $M$, the $s$ coordinates corresponding to pairs in $M$ give an isomorphism from $\pi(W)$ onto $\mathbb R^s$. Indeed, exact members through these pairs give the coordinate vectors.

An exact member uses at most one element in any pair, since a minimum cover contains the whole pair. The projections of two exact members using a common pair must coincide. Take a minimum cover through the pair and use the isomorphism just proved. Therefore the distinct supports of projected exact members partition the pairs into blocks, and there are $s$ blocks since each block meets the pairs of a fixed minimum cover exactly once.

In each block, the fractional packing restricted to members supported in that block has value two. Just count the two saturated elements of any pair in the block. If there were at least two blocks, deleting the elements outside each block in turn would give a proper minor with covering number at least two. Packing twice in each block would pack $2s=t$ members in $H$. This is impossible, so $s=1$.

Now $\pi(W)$ is spanned by the all-ones vector. A member either uses one element of every pair or contains every element. The second possibility violates the clutter condition, since exact members exist. This proves that $H$ is a cuboid.

Conversely, in a minimally nonpacking cuboid any defining pair covers, so $t=2$. Equal pair sums on all members give $r\le n/2+1$, yielding equality by the bound. ∎

The argument concerns the unit-capacity obstruction. It leaves the [general replication and covering-number-two problems](https://github.com/1337isnot1337/solved-conjectures/issues/2448) open.

## Review and scope

A second Codex session on 27 December 2026 checked the perturbation, saturation, label inclusions, triangular block, quotient by label differences, projection isomorphism, block deletion and cuboid converse. The reviewer found no mathematical gap. The text before this note had SHA-256
`b4098bb325a5cfcf03eca50616e0694599874f64423db2992ca1bb1bb71e95e7`.

This is a written research result. It has no computer-assisted step or Lean verification. We make no claim of priority for the general matrix considerations.
