# How many copies can remain unassigned near a two-type instance?

The open problem at https://github.com/1337isnot1337/solved-conjectures/issues/2451 asks for a complete EFX allocation under nonnegative additive valuations, with every deletion tested. This is a bound on the number of goods left over in an incomplete allocation, obtained by looking at an arbitrary number of agents together. The argument uses the two-type exchange idea in Wu and Peng, https://doi.org/10.5281/zenodo.24991541 , and a shortest cycle to control the number and sizes of distinct bundles. It does not give complete EFX.

## Result

Let the values be **strictly positive** and additive. Let A and B denote two types of goods, with identical copies in each type. All other goods are called exceptional. Take a partial EFX allocation that is Pareto maximal among partial EFX allocations. Let $h$ count agents whose holdings contain any exceptional good, and let $m>0$ copies of A be unassigned. Write $b$ for the total number of B goods. Then $h\ge1$, and

```math
m+1\le h + (3bh^2)^{1/3}.
```

In particular, for any number of agents and **one exceptional good**, at most one type is missing. If A is missing, B has at least

```math
F(m)=m^2+\frac{(m-1)m(m+1)}3
```

copies. The same statement holds with A and B interchanged. Missing two A goods takes at least six B goods, three takes seventeen B goods, and four takes thirty-six B goods.

Every initial partial EFX allocation with strictly positive values can be weakly improved to one satisfying these bounds, by taking a Pareto maximal extension in utility. In addition, the existence of a partial EFX allocation with these counts holds for nonnegative values by making all entries slightly positive, preserving identical copies and all original strict comparisons. This perturbation need not preserve a prescribed partial EFX allocation.

## The cycle

Write $U_i$ for the old utility of agent $i$. A bundle is envied if some agent values it strictly above her old utility. A champion of a bundle is any agent who does so. Every deletion of an inclusion-minimal envied bundle is worth at most each observer's old utility.

Draw an arrow $i\to j$ if $i$ envies the full holding $X_j$. There is no directed cycle, since rotation along it strictly improves the participants and preserves every deletion test. Every vertex is reachable from some source, a vertex with no incoming edge. Paths may have length zero.

For every source $s$ choose a minimal envied bundle $Z_s$ in $X_s$ together with one new A. This is possible by positive values. The new A belongs to $Z_s$ since no one envies $X_s$. No champion of $Z_s$ is reachable from $s$. Otherwise give each nonterminal agent of such a path the next holding and give the terminal agent $Z_s$. All participants gain, the new holdings are disjoint, and all deletion tests still hold. Unused parts of $X_s$ can be discarded.

On the sources draw an arc from $s$ to $r$ if $r$ can reach some champion of $Z_s$. Every source has an outgoing arc and there are no loops. Take a shortest directed cycle of length $L$. For each of its arcs $s\to r$, choose a path from $r$ to a champion $c_s$ of $Z_s$. No other cycle source reaches $c_s$, since this would give a loop or a shorter cycle. Thus these paths are vertex-disjoint. If $L\le m$, make all these shifts at once using distinct new A goods. Every source holding in the cycle has been freed, so this is a Pareto improvement preserving EFX. Consequently $L\ge m+1$.

## What happens without exceptional goods on a path

Normalize each agent $i$ by the value of a B good. If the B inventory is empty, use an arbitrary positive unit for that agent. Write $t_i>0$ for the normalized value of one A. A regular agent means a holder of only A and B goods. At a regular source $s$ write $X_s=(x_s,y_s)$ for its A and B counts. We have

```math
Z_s=(x_s+1,y_s-d_s),\qquad t_s\le d_s\lt t_{c_s},\qquad d_s\ge1.
```

In fact, the discarded subset of $X_s$ is worth strictly less than one A to $c_s$ since $X_s$ is unenvied. This excludes every A. The source herself cannot champion $Z_s$, giving the other bound.

Consider a cycle arc $s\to r$ with $s$ regular and its entire chosen path from $r$ to $c_s$ regular. Then $t_r>t_s$. Otherwise the path must cross from a parameter at most $t_s$ to one strictly greater. For that edge its head holding beats $X_s$ strictly at the tail and weakly at the head, by envy and the source condition. Both compared holdings are regular. Affinity in the parameter gives strict preference at $s$, contradicting the fact that $s$ cannot reach $c_s$.

If $X_r$ and $X_s$ had identical counts, then $r$ could use her own copies in place of those of $s$ and make the forbidden one-path improvement with $Z_s$ at its end. Thus the counts are different. The inequalities at the two sources $s$ and $r$, each weakly preferring her own holding, now imply $x_r>x_s$ and $y_r\lt y_s$. Set $D=x_r-x_s\ge1$.

The champion $c_s$ values $Z_s$ above $X_r$ since the latter is unenvied. At $r$ we also have $X_r$ weakly preferred to $X_s$. Hence

```math
D t_r\ge y_s-y_r>d_s+(D-1)t_{c_s}\ge D d_s .
```

In particular $d_r\ge t_r>d_s$ and $y_s-y_r\ge d_s+1$.

## Counting the B goods

Mark a cycle arc when its chosen path contains a holder of an exceptional good. There are at most $h$ marks, by disjointness. At least one mark is required. With none, all the cycle sources would be regular and $t$ would increase around the entire cycle.

Cut the cycle at the marked arcs. Each resulting list can have an exceptional source only at the start, since its incoming arc must be marked. Drop that first source if exceptional. The remaining regular lists have lengths $l_j$ with sum at least $L-h$. There are at most $h$ lists, allowing empty ones.

In a list of length $l$, index its sources $1,\ldots,l$. The discarded counts satisfy $d_i\ge i$. The last source has at least $l$ copies of B, and the B count drops by at least $i+1$ at step $i$. The B counts in this list therefore sum to at least

```math
l^2+\sum_{i=1}^{l-1}i(i+1)=F(l)\ge l^3/3 .
```

The lists use disjoint holdings. Thus $3b\ge\sum_j l_j^3$. By convexity, $(\sum_j l_j)^3\le h^2\sum_j l_j^3$. Since $m+1\le L\le h+\sum_j l_j$, the general bound follows. If $h=1$ the one list has length at least $m$, so $b\ge F(m)$.

## One exceptional good

If that good is unassigned then $h=0$, so neither A nor B can be missing. Otherwise suppose A is missing. Let $s$ be a regular source with greatest $t_s$. Such a source exists because at least two sources are on the cycle and only one holder is exceptional. Some source can reach $c_s$ with $t_{c_s}>t_s$. The crossing argument above forces a holder with parameter greater than $t_s$ to be exceptional. Indeed, if the first vertex with parameter greater than $t_s$ were regular, either it would be a regular source contradicting maximality of $t_s$, or the edge entering it would give a shortcut from $s$. It follows that the unique exceptional holder has parameter strictly above every regular source. If B were missing the same argument with reciprocal parameters would put her strictly below every regular source. Hence both cannot be missing.

The estimates give no reason that the final spare can always be assigned while keeping the old utility floors. [Even a common strict ranking of three types of goods](https://github.com/1337isnot1337/solved-conjectures/issues/2451#issuecomment-8109674404) can make that stronger requirement impossible.

OpenAI Codex developed the argument for Cinna Davis's project.

## Internal review, 27 December 2026

An independent OpenAI Codex session checked the written proof at SHA-256 `c14feacaff81646546117ecedf590fe550705087019d85f2e812467367ce8ae9`. The review covered the shortest-cycle shortcut, disjointness of the paths, substitution of identical counts, the affine comparisons with a regular head, both integer count inequalities, convexity, the reciprocal argument and the scope of the perturbation. No defect was found. The reviewer suggested specifying the normalization when the B inventory is empty, now included. This is a mathematical review with no formal verification or priority claim.
