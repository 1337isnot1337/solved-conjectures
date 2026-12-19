# Induced combs in Hasse diagrams and caterpillars in shift-colorable graphs

[Gyárfás–Sumner, ProofAtlas rank 372](https://www.proofatlas.ai/open-problems/#problem-gyarfas-sumner-conjecture) · [Issue 320](https://github.com/1337isnot1337/solved-conjectures/issues/320) · [Coloring lemma](COLORING.md) · [Scope and checks](README.md)

Write $T_{n,k}$ for a path on $n$ vertices with $k$ new leaves attached to each vertex, including both ends. We use $n\ge2$ and $k\ge1$. A comb is $T_{n,1}$. All graphs here are finite and simple.

**Theorem 1.** Hasse diagrams excluding an induced $T_{n,1}$ have chromatic number bounded in terms of $n$. Equivalently, sufficiently high chromatic number forces the full comb, including all consecutive leaf attachments.

**Theorem 2.** Graphs admitting a homomorphism to a shift graph and excluding an induced $T_{n,k}$ have chromatic number bounded in terms of $n,k$. Thus the Gyárfás–Sumner assertion holds for every caterpillar on these hosts. No bound on the fibers of the homomorphism is needed.

**Theorem 3.** The same bound up to a change of constant holds for $T_{n,k}$-free graphs with an orientation in which every closed walk of length at most $n+3$ has the same number of forward and backward steps. A walk here may traverse edges in either direction.

Indeed every caterpillar is induced in some $T_{n,k}$, by taking its spine and retaining just the required leaves. Every caterpillar of maximum degree at most three is induced in some comb, extending the spine at the ends to provide the extra end leaves if needed.

All three results use the [two-sided coloring lemma](COLORING.md). We construct its families for successors. Reversing all arcs gives the families for predecessors. The first family will contain every successor set and the last will consist of sets of size at most $k$. Thus we start the lemma with cover bound one.

## Hasse diagrams

Use the upward orientation of the cover relations of a finite poset. The orientation is acyclic and has no bypass, meaning an arc cannot have the same endpoints as a longer directed path. In particular the graph is triangle-free. Assume there is no induced $T_{n,1}$.

### Partial combs

A witness of length $\ell$ consists of a directed path $v_0,\ldots,v_\ell$ and vertices $w_1,\ldots,w_\ell$ with arcs $v_{i-1}\to w_i$. Require all vertices distinct and the indicated arcs to be all edges on them. Allow $\ell=0$. A set $Y$ of candidates lies outside the witness and consists of successors of $v_\ell$ with no other neighbors on the witness. All successors of $v_0$ qualify at length zero.

Mark each fork $i$ with either 1 or 2. A mark 2 requires the following extra condition. For every $z\in Y$, neither $z$ nor any directed descendant of $z$ is adjacent to $w_i$. There is no extra requirement for a mark 1.

There is no witness of length $n$, since deleting $v_n$ gives $T_{n,1}$. Order the words of length $n$ consisting of marks followed by zeros lexicographically with $0\lt1\lt2$. At index $j$ allow every candidate set with some witness whose padded word is at least the $`j`$th word, and also all empty sets and singletons. At the last index only the latter are possible.

### A difference advances the word

Let $x,y$ be distinct members of a candidate set. Consider

```math
 Z=N^+(x)\setminus N^+(y).
```

Both $x$ and $y$ are successors of $v_\ell$. They are independent. Every $z\in Z$ is new and has no edge to $y$, by acyclicity and the absence of bypasses. Indeed $y\to z$ is excluded in the difference, and $z\to y$ would bypass $v_\ell\to y$ via $x,z$. A coincidence with an old path vertex would give a cycle, and a coincidence with an old leaf would bypass its attachment. No old path vertex has an edge to $z$ by the same two properties, using the path through $x$. An arc from $z$ to an old leaf would again bypass that leaf's attachment.

Partition $Z$ by the first old leaf sending an arc to $z$, with a separate part for none. This gives at most $\ell+1\le n$ parts. Ignore empty parts.

* **No contact.** Append $x$ as path vertex and $y$ as leaf, with mark 1. This gives the required induced witness for the whole part. Old marks 2 remain valid because $z$ is a descendant of $x$. The first new position changes from 0 to 1.
* **First contact at $i$.** Retain the forks before $i$. At $v_{i-1}$ make $w_i$ the new tip and $v_i$ its sibling leaf. Discard the later forks. The retained vertices still induce the required tree. Each $z$ in this part sees the new tip and no other retained vertex, by the first-contact choice and the preceding exclusions. Mark this fork 2. There is a directed path of length at least two from $v_i$ to $z$ along the old spine and then through $x$. Consequently $v_i$ cannot see $z$ or any of its descendants. Earlier marks 2 persist as before. The former mark at $i$ had to be 1, since $w_i$ sees a descendant of $x$. Thus the first changed digit increases from 1 to 2 even if a long suffix is discarded.

In both cases the new word is strictly larger and the piece therefore belongs to the next family. This proves the lemma's difference hypothesis with $k=1$ and $a=n$. There are at most $2^{n+1}-1$ words. The reverse orientation has the same properties. The lemma proves Theorem 1.

## Several leaves when the levels are consistent

For the next two results define $\mathcal F_0$ to consist of all successor sets and sets of size at most $k$. For $0\le i\lt n$ form $\mathcal F_{i+1}$ from the sets of size at most $k$ and all

```math
 N^+(x)\setminus\bigcup_{j=1}^{k} N^+(y_j)
 \qquad(x,y_1,\ldots,y_k\text{ distinct in some }Y\in\mathcal F_i).
```

The difference hypothesis has $a=1$. If a set at index $n$ has more than $k$ members, tracing the choices back gives a root $v_0$ and $n$ successive groups of $k+1$ distinct choices. Each group $i$ consists of a continuing vertex $v_i$ and $k$ leaves, all successors of $v_{i-1}$. From group two on, none is a successor of a leaf in the preceding group. The initial set must have been a full successor set because sets of size at most $k$ cannot support a step.

It suffices that positions in different groups are distinct and any arc on the choices, including the root at depth zero, goes exactly one level forward. Then all possible extra arcs have already been excluded by the differences. Deleting $v_n$ yields an induced $T_{n,k}$.

In Theorem 3 the abstract tree of choices has a walk of length at most $n+1$ between any two positions at depths $i,j$, with signed sum $j-i$ from the first to the second. If their images coincided this would be a closed walk, giving $i=j$, impossible for distinct choices at a common depth. An arc from the first to the second would close the walk by a backward step, giving $j=i+1$. This also works in the reverse orientation. The walk hypothesis excludes triangles, so the lemma proves Theorem 3.

## Arbitrary fibers of shift labels

In Theorem 2 give each vertex two labels $I(x)\lt O(x)$ from a linear order, with each edge oriented $x\to y$ so that $O(x)=I(y)$. Such an orientation is acyclic and triangle-free, since input labels increase strictly along a path and an arc cannot shortcut two or more steps.

Call an arc $x\to y$ exceptional if at least $k$ distinct successors of $x$ have output strictly smaller than $O(y)$. A directed path $v_0,\ldots,v_n$ of exceptional arcs gives an induced $T_{n,k}$. Indeed, at each step choose $k$ such successors $w$ instead of $v_i$ as leaves. Then

```math
 I(w)=I(v_i)=O(v_{i-1}),\qquad I(v_i)\lt O(w)\lt O(v_i).
```

The output of $w$ lies strictly between consecutive labels, so cannot equal any selected input. Only its parent among the selected vertices has output $I(w)$. The labels also separate different groups and distinguish the leaves from the continuing vertex. Use the first $n$ vertices of the path for the spine.

With no induced $T_{n,k}$, color vertices by the length of a longest exceptional path ending there, using at most $n$ colors. In a color class at a given tail $x$, every remaining successor has fewer than $k$ successors of $x$ with strictly smaller output. Keep the largest remaining output value at that tail. The arcs to smaller values number at most $k-1$ there. Separate those arcs by a coloring with at most $2k-1$ colors using the outdegree bound. Sinks need no choice.

Within each resulting class all successors of any vertex have the same pair of labels. Repeat inside each class after reversing the arcs, swapping input and output and reversing the label order. In at most $n^2(2k-1)^2$ classes both orientations now have the equal-label property for successors.

For the successive groups constructed above within one class, every group has a common input and a common output. Inputs strictly increase with depth, and outputs are the next inputs. Thus positions are distinct and arcs can go only one level forward. This works in both directions. As in Theorem 3 the last families have only sets of size at most $k$, so the lemma proves Theorem 2.
