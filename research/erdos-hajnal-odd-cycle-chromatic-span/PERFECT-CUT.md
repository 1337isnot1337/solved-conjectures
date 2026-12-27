# Exact cut bound for perfect separators and the imperfect-core obstruction

Google Gemini, OpenAI Codex, and Cinna Davis, 27 December 2026.

**Theorem (Perfect separators).** Let $G$ be a finite vertex-critical graph
with no induced $`P_3+3P_1`$. If $S\subseteq V(G)$ induces a **perfect**
subgraph $G[S]$, then

```math
c(G-S)\le |S|+1.
```

**Corollary 1 (Traceability under a perfect connector subgraph).** Let $G$ be
a finite vertex-critical $`(P_3+3P_1)`$-free graph. If $`\alpha(G)\le 4`$, or
if there exists a maximum independent set $I$ whose connector set
$`R=\{v\in V(G)\setminus I : |N_G(v)\cap I|\ge 2\}`$ induces a perfect
subgraph $G[R]$, then $G$ has a spanning path.

**Theorem (Imperfect-core obstruction for arbitrary separators).** Let $G$ be
a finite vertex-critical $`(P_3+3P_1)`$-free graph with no spanning path, and
let $S\subseteq V(G)$ be an inclusion-minimal cut with
$`m=c(G-S)\ge |S|+2`$. In the restricted forest-and-matching process below
starting from any leaf $L$ and private partition $P$, at least one block $B$
of the reachable ready groups $A$ fails the two-loss placement test for every
compatible pair of marked connectors in $B$. For each such pair, its minimal
violating donor set $`X\subseteq N_B`$ and unique neighbor transversal
$`W_X=\{w_i : i\in \Gamma(X)\}`$ satisfy:

1. $`\omega(G[W_X\cup X])\le |X|\lt |X|+1\le \chi(G[W_X\cup X])`$, so
   $`G[W_X\cup X]`$ is **imperfect** (in particular, by the Strong Perfect
   Graph Theorem and $`(P_3+3P_1)`$-freeness, $G[S]$ contains an induced
   $`C_5, C_7, C_9`$ or odd antihole $`\overline{C_{2k+1}}`$ for $k\ge 2$);
2. every donor $d\in X$ shares a color class of $P$ with some
   $`w_i\in W_X`$, and whenever the owner $`C_{w_i}`$ of $`w_i`$ differs from
   $L$, the donor $d$ is exceptional at $`C_{w_i}`$.

This sharpens the [earlier transfer note](https://github.com/1337isnot1337/solved-conjectures/blob/07502d70734bbc9f902d975831fd8ea8ceafb6ee/research/erdos-hajnal-odd-cycle-chromatic-span/RESIDUAL-TRANSFER.md)
in both directions for [issue 1794](https://github.com/1337isnot1337/solved-conjectures/issues/1794):
it eliminates the excess-two gap (improving $`|S|+2`$ to the exact
[cut criterion](https://github.com/1337isnot1337/solved-conjectures/blob/da6be74235cf4fab31d372bd4c4cb1e5bdf94ab9/results/cameron-clow-path-perfect-cut/TRACEABILITY-CUT.md)
threshold $`|S|+1`$) and relaxes the separator condition from forbidding all
(not necessarily induced) odd cycles of length at least five in
$`\overline{G[S]}`$ to requiring only that $G[S]$ be perfect (covering, in
particular, all bipartite, co-bipartite, chordal, co-chordal, weakly chordal,
comparability, co-comparability, split, and interval separators, at arbitrary
chromatic number). The unrestricted
[Cameron–Clow classification question](https://arxiv.org/pdf/2506.19100v1#page=3)
remains open when every bad separator induces an imperfect subgraph containing
such a core.

## Setup and branch reduction

Suppose $G$ is a finite vertex-critical $`(P_3+3P_1)`$-free graph and
$`S\subseteq V(G)`$ satisfies $`c(G-S)\ge |S|+2`$. Pass to an
inclusion-minimal subset $`S'\subseteq S`$ with $`c(G-S')\ge |S'|+2`$.
Perfection is hereditary, so if $G[S]$ is perfect then $G[S']$ is perfect;
replace $S$ by $S'$ and write $`m=c(G-S)\ge |S|+2`$.

By the [branch and leaf reduction](https://github.com/1337isnot1337/solved-conjectures/blob/da6be74235cf4fab31d372bd4c4cb1e5bdf94ab9/results/cameron-clow-path-perfect-cut/PATH-THREE-THREE-ISOLATES.md),
$`|S|\ge 3`$ and $`m\ge 5`$. Each component of $G-S$ is a clique called a
*branch*. Adding back any $x\in S$ decreases the component count by at least
two by minimality, so $x$ touches at least three branches and is *exceptional*
(has a nonneighbor) at most twice. Write $`E_C\subseteq S`$ for the connectors
exceptional at a branch $C$.

Put $`K=\chi(G)-1`$. In a partition of $S$ into independent classes leaving
$p$ of the $K$ colors unused, a branch $C$ *fits* when we can match at least
$`|C|-p`$ of its vertices to distinct color classes anticomplete to their
matched partners; branches extend independently. Every branch $C$ has a
*private* partition failing only at $C$ (obtained by deleting a vertex of $C$),
and no partition fits all branches.

Branches with $`|E_C|=1`$ are *leaves*. They exist, all have the same size
$`b+1`$, and every private partition has $`p\ge b`$. Fix one leaf $L$ with
unique exceptional connector $`x_L`$, and fix a private partition $P$ for $L$.
Then $P$ has $`p=b`$, $`x_L`$ is nonsingleton in $P$, and every other leaf
connector is a singleton in $P$. Write $`h_C=|C|-b`$ and let $`r_C(X)`$ be
the maximum matching size between $C$ and $`X\subseteq S`$ using nonedges.
A rank of at least $`h_C`$ on singleton classes suffices to fit $C$ at $`p=b`$;
if at most $i$ of those classes cease to be singletons, $`p=b+i`$ suffices.

## Restricted forest-and-matching growth

Partition $S$ into marked connectors $F$, donors $D$, and remaining connectors
$T$, starting with $`F=D=\emptyset`$ and $`T=S`$. Initially every branch is a
root.

We maintain rooted trees of branches (called *groups*) and a matching from $D$
into distinct *ready* groups $`Q_{\mathrm{cur}}`$, assigning each $d\in D$ to a
compatible (nonadjacent in $G$) marked connector in its matched group. A root
$C$ (and its group) is *ready* when $`r_C(F)\ge h_C`$. Run either step while
possible, recording the full sequence of donor sets and matchings:

1. **Marking step.** Choose a root $C$ with $`r_C(F)\lt h_C`$ and
   $`E_C\cap T=\{x\}`$. If $C=L$, additionally require that $`x_L`$ is alone in
   its class of $P$ modulo $D$. Move $x$ from $T$ into $F$ with owner $C$,
   remove $C$ from the roots, and draw a directed edge from $C$ to the other
   exceptional branch of $x$ (or to a new terminal if $x$ is exceptional only
   at $C$).
2. **Restricted augmentation step.** Augment the current matching along an
   alternating path from a vacant ready group to a member of
   $`T\setminus\{x_L\}`$, and move just that member from $T$ into $D$.

The sole difference from the [earlier procedure](https://github.com/1337isnot1337/solved-conjectures/blob/07502d70734bbc9f902d975831fd8ea8ceafb6ee/research/erdos-hajnal-odd-cycle-chromatic-span/RESIDUAL-TRANSFER.md)
is that $`x_L`$ is **never** augmented into $D$.

**Invariants.** Throughout the process:

* Every directed edge goes to a still-unremoved root or a terminal, since an
  earlier owner has no later marked exceptional connector. In particular, if a
  root $`C\ne L`$ marks $`x_L`$, the leaf $L$ is still a root (as $`x_L`$ was
  in $T$), receives the directed edge from $C$, and becomes ready with
  $`r_L(\{x_L\})=1=h_L`$. Every marked connector has all its exceptions in its
  own group.
* No class of $P$ lies wholly in $D$. For the restricted augmentation step,
  if moving the new donor $`d^*`$ into $D$ created a class wholly in
  $`D_{\mathrm{new}}`$, remove $`D_{\mathrm{new}}`$ from $P$ and place each
  member at its assigned destination in $`Q_{\mathrm{cur}}`$. Every marked
  connector was alone in $P$ modulo the old donor set, so all destinations are
  clean singletons in distinct classes. At least one class empties, raising $p$
  to $`b+k`$ ($`k\ge 1`$). Each ready group loses at most one singleton (fits
  at $`p\ge b+1`$), every branch outside $`Q_{\mathrm{cur}}`$ other than $L$
  could not use any class meeting the marked connectors of $`Q_{\mathrm{cur}}`$
  and loses at most the $k$ emptied classes (fits at $`p=b+k`$), and $L$ fits
  outright since $`|L|=b+1\le b+k`$. This contradicts noncolorability.
* Every marked connector $x\in F$ is alone in its class of $P$ modulo the
  donor set $`D_{\mathrm{mark}}`$ just before $x$ was marked (hence modulo $D$
  at every later time), and its owner satisfies $`r_C(F_g)\ge h_C`$ inside its
  own group $g$. For $`C\ne L`$, this follows because $C$ fits $P$ at $`p=b`$
  and no class of $P$ lies wholly in $`D_{\mathrm{mark}}`$, so each class
  used by $C$ has a representative in $`E_C\setminus D_{\mathrm{mark}}\subseteq
  (E_C\cap F_{\mathrm{mark}})\cup\{x\}`$; since $`r_C(F_{\mathrm{mark}})\lt
  h_C`$, $C$ must use the class of $x$ and that class cannot contain any
  other vertex outside $`D_{\mathrm{mark}}`$. For $`C=L`$, the singleton
  condition is required explicitly by the step and $`r_L(\{x_L\})=1=h_L`$.
* Moreover, for any marked connector $x\in F$ whose owner $`C_x`$ is not $L$,
  the same matching argument shows that $`C_x`$ uses $`\mathop{\mathrm{class}}_P(x)`$
  in $P$, so every member of the company
  $`K_x=\mathop{\mathrm{class}}_P(x)\setminus\{x\}\subseteq D_{\mathrm{mark}}`$ is
  exceptional at $`C_x`$ (in fact, shares a common nonneighbor with $x$ in
  $`C_x`$).

Since $`|T|`$ strictly decreases at every step, the process terminates.

## Vacancies, reachable groups, and separation

At termination, let $Q$ be the set of ready groups and $`R_0`$ the set of
remaining roots outside $Q$, with $`r=|R_0|`$. Since each marking step
removes one root and adds one vertex to $F$, we have $`|Q|+r=m-|F|`$.

Every root $`C\in R_0\setminus\{L\}`$ has at least two incidences in $T$
(none contradicts $`r_C(F\cup T)\ge h_C`$, and one permits a marking step).
If $`L\in R_0`$, then $`x_L`$ was neither marked into $F$ nor augmented into
$D$, so $`x_L\in T`$ and $L$ has one incidence in $T$. Counting incidences of
$`R_0`$ in $T$ gives $`2r-1\le 2|T|`$ (or $`2r\le 2|T|`$ when $`L\notin R_0`$).
Because $`2|T|`$ is even, $`r\le |T|`$. Since $`|S|=|F|+|D|+|T|`$, the number
of vacancies $`w=|Q|-|D|`$ satisfies

```math
|T|-r = w-(m-|S|) \le w-2, \qquad w = (m-|S|)+(|T|-r) \ge 2.
\tag{1}
```

Starting from the $w$ vacant groups in $Q$, follow compatibility edges to
members of $D$ and matching edges back to $Q$. Let $`A\subseteq Q`$ be the
reached groups and $`N\subseteq D`$ the reached donors. Then
$`N=N_{\overline{G}}(F_A)\cap D`$, every member of $N$ is matched inside $A$,
and $`|A|-|N|=w\ge 2`$. By termination of restricted augmentations, no vertex
of $`T\setminus\{x_L\}`$ is compatible with $`F_A`$; hence

```math
N_{\overline{G}}(F_A)\setminus F \subseteq N\cup\{x_L\}.
```

Because every marked connector $y\in F$ is alone in its class of $P$ modulo
$D$ and $`x_L\notin D`$, the vertex $`x_L`$ cannot share a class of $P$ with
any marked connector. Consequently, **all company in $P$ of every marked
connector of $A$ belongs to $N$**.

**Separation from other marked connectors.** Every marked connector $u$ in a
group $g\in A$ is adjacent in $G$ to every marked connector $v\in F\setminus
F_A$. Otherwise choose a matching of $N$ into $A$ leaving $g$ vacant, and
inspect the donor set $`D'\subseteq D`$ and matching just before $v$ was
marked. Every member of $`D'\setminus N`$ was then matched to a group outside
the final $A$ (else it would lie in $`N_{\overline{G}}(F_A)\cap D=N`$).
In $P$, all company of $`F_A`$ lies in $N$, all company of earlier marked
connectors and of $v$ lies in $`D'`$, and all marked connectors lie in
pairwise distinct classes of $P$. Removing $`N\cup D'`$ from $P$, placing $N$
into $`A\setminus\{g\}`$, placing $`D'\setminus N`$ outside $A$ by the
earlier matching, and merging $u,v$ into one class frees at least one color
plus one color for each extra emptied class ($`p=b+k+1`$). Each group in $A$
and each earlier destination group outside $A$ (as it stood then, whose
witnesses did not use $v$) loses at most one singleton; every other branch
except $L$ loses at most the original class of $v$ plus the $k$ extra emptied
classes; $L$ fits outright. This contradicts noncolorability.

## Blocks and the imperfect-core bound

For $`X\subseteq N`$, let $`\Gamma(X)\subseteq A`$ be the groups in $A$
compatible with at least one member of $X$. Since every group in $A$ can
individually be left vacant by a matching of $N$ into $A$, every nonempty
$`X\subseteq N`$ satisfies

```math
|\Gamma(X)|\ge |X|+1.
\tag{2}
```

Call $`X\subseteq N`$ *tight* if it is nonempty with equality in (2). As in
the [earlier note](https://github.com/1337isnot1337/solved-conjectures/blob/07502d70734bbc9f902d975831fd8ea8ceafb6ee/research/erdos-hajnal-odd-cycle-chromatic-span/RESIDUAL-TRANSFER.md),
if two tight sets have intersecting neighborhoods then their union is tight,
so the neighborhoods of maximal tight sets together with uncovered singletons
partition $A$ into *blocks*. Each block $B$ has $`|B|-1`$ internal donors
$`N_B\subseteq N`$ (empty for a singleton) with no neighbors in
$`A\setminus B`$. Any two groups in different blocks can simultaneously be
left vacant by a matching of $N$ into $A$, so marked connectors in different
blocks are adjacent in $G$ (otherwise clear $N$ from $P$, match $N$ avoiding
both groups, and merge the two compatible connectors).

**Lemma 1 (Chromatic lower bound on tight transversals).** Let $B$ be a block
of $A$, let $`X\subseteq N_B`$ be a tight set with $`G_X=\Gamma(X)\subseteq
B`$, and choose one marked connector $`w_i\in F_i`$ from each group
$`i\in G_X`$; set $`W_X=\{w_i : i\in G_X\}`$. Then

```math
\chi(G[W_X\cup X])\ge |X|+1.
\tag{3}
```

*Proof.* Suppose $`W_X\cup X`$ can be partitioned into $`c\le |X|`$ nonempty
independent sets $`I_1,\dots,I_c`$ of $G$. First choose a matching of $N$ into
$A$ leaving one group of $B$ vacant; the $`|B|-1`$ internal donors $`N_B`$
must fill the remaining groups of $B$, so $`N\setminus N_B`$ is matched into
$`A\setminus B`$. Next, for every subset $`Y\subseteq N_B\setminus X`$,
because $`X\ne\emptyset`$ and $`Y\cap X=\emptyset`$, equation (2) on
$`Y\cup X`$ gives

```math
|\Gamma(Y)\setminus G_X|
= |\Gamma(Y\cup X)|-|\Gamma(X)|
\ge (|Y|+|X|+1)-(|X|+1)
= |Y|.
```

Since $`|N_B\setminus X|=(|B|-1)-|X|=|B\setminus G_X|`$, Hall's theorem gives
a bijection from $`N_B\setminus X`$ onto $`B\setminus G_X`$ matching each
donor to a compatible marked connector in its assigned group.

Now remove all vertices of $N$ from $P$. All marked connectors of $A$ become
singleton classes, and if $k\ge 0$ classes not meeting $`F_A`$ become empty,
there are $`b+k`$ unused colors. Place $`N\setminus N_B`$ into $`A\setminus B`$
and $`N_B\setminus X`$ onto $`B\setminus G_X`$ by the matchings above, and
replace the $`|X|+1`$ singleton classes $`\{w_i\}`$ ($`i\in G_X`$) by
$`I_1,\dots,I_c`$. Since $`W_X\cup X`$ is disjoint from the other affected
destinations and $`N=(N\setminus N_B)\sqcup(N_B\setminus X)\sqcup X`$, this is
a proper partition of $S$ leaving
$`p_{\mathrm{new}}=b+k+(|X|+1-c)\ge b+k+1\ge b+1`$ unused colors.

Every group $`i\in A`$ has at most one marked connector that is not a
singleton (its assigned destination if $`i\in A\setminus G_X`$, or $`w_i`$
alone if $`i\in G_X`$), so every branch in $A$ fits at $`p_{\mathrm{new}}\ge
b+1`$. Every branch outside $A$ other than $L$ could not use any class meeting
$`F_A`$ and loses at most the $k$ emptied classes, so fits at
$`p_{\mathrm{new}}\ge b+k+1`$. The leaf $L$ fits outright. This contradicts
noncolorability. $\square$

**Lemma 2 (Two-loss placement and imperfect cores).** Let $B$ be a block of
$A$ containing compatible marked connectors $`u\in F_g`$ and $`v\in F_h`$.
Consider trying to place $`N_B`$ at marked connectors of $B$ while merging
$u,v$ so that each group of $B$ has at most two marked connectors with
company.

* If $g=h$, match $`N_B`$ into $`B\setminus\{g\}`$ by (2) and merge $u,v$; the
  placement succeeds.
* If $`g\ne h`$, exclude destinations $u,v$, give each remaining marked
  connector capacity $1$, and give each group $i\in B$ capacity $`b_i=2`$
  (reduced to $`b_g=b_h=1`$ for $g,h$). Writing $`a_i(X)`$ for the number of
  marked connectors in $`F_i\setminus\{u,v\}`$ compatible with $`X\subseteq
  N_B`$, max-flow min-cut gives a placement if and only if

```math
\sum_{i\in B}\min\{a_i(X),b_i\}\ge |X|
\quad\text{for every } X\subseteq N_B.
\tag{4}
```

Whenever (4) fails, let $`X\subseteq N_B`$ be the intersection of all
violating sets (which is nonempty and violating by submodularity, as the
minimum deficit is $-1$ from (2)). Then $X$ is tight with $`g,h\in G_X=\Gamma(X)`$,
every $`i\in G_X`$ has a **unique** marked connector $`w_i\in F_i`$ compatible
with any member of $X$ (with $`w_g=u`$ and $`w_h=v`$), and
$`W_X=\{w_i : i\in G_X\}`$ satisfies

```math
\omega(G[W_X\cup X])\le |X|\lt |X|+1\le \chi(G[W_X\cup X]).
\tag{5}
```

In particular, $`G[W_X\cup X]`$ is **imperfect**. Moreover, if some donor
$`d\in X`$ does not share a color class of $P$ with any member of $`W_X`$
(equivalently, does not share a class of $P$ with any marked connector of $A$,
since $`N_{\overline{G}}(d)\cap F_A\subseteq W_X`$), then omitting $d$ removes
every violating set of (4), so leaving $d$ untouched in its class of $P$ and
placing $`N_B\setminus\{d\}`$ via (4) still saves one color in $B$ with at
most two marked connectors having company per group.

*Proof.* The lower bound in (5) is Lemma 1. For the upper bound, let
$`K\subseteq W_X\cup X`$ be any clique of $G$, and put $`K_W=K\cap W_X`$ and
$`K_X=K\cap X`$. If $`K_X=\emptyset`$, then $`K\subseteq W_X`$ cannot contain
both $u$ and $v$ (which are nonadjacent in $G$), so $`|K|\le |W_X|-1=|X|`$.
If $`K_X\ne\emptyset`$, then every vertex of $`K_W`$ is adjacent in $G$ to
every vertex of $`K_X`$. By uniqueness of $`w_i`$ for $X$, each group
$`i\in\Gamma(K_X)`$ has $`w_i`$ nonadjacent in $G$ to some member of $`K_X`$,
so $`w_i\notin K_W`$. Hence by (2),

```math
|K_W|\le |W_X|-|\Gamma(K_X)|\le (|X|+1)-(|K_X|+1)=|X|-|K_X|,
```

giving $`|K|=|K_W|+|K_X|\le |X|`$. For the final claim, because $X$ is the
intersection of all violating sets of (4), deleting any $d\in X$ leaves no
violating set, so $`N_B\setminus\{d\}`$ can be placed in $B$ with $u,v$ merged
and at most two losses per group; since $d$ shared no class of $P$ with
$`F_A`$, clearing $`N\setminus\{d\}`$ still turns every member of $`F_A`$ into
a singleton while keeping $d$ in its original class outside $`F_A`$. $\square$

## At least two blocks have compatible pairs

We now prove that at least **two** blocks of $A$ contain compatible pairs of
marked connectors—at the exact threshold $`m\ge |S|+2`$.

Suppose to the contrary that at most one block of $A$ contains a compatible
pair. Choose that block $B$ (or any block of $A$ if none does), and set

```math
H = A\setminus B, \qquad M = N\setminus N_B.
```

Then $`|H|-|M|=(|A|-|N|)-(|B|-|N_B|)=w-1\ge 1`$, so $H$ is nonempty. Every
marked connector of $H$ is adjacent in $G$ to every other marked connector of
$F$ (both within $H$, across blocks of $A$, and outside $A$ by separation).

Set $`M^+=N_{\overline{G}}(F_H)\setminus F`$. Every donor
$`d\in M=N\setminus N_B`$ has a neighbor in $H$ (otherwise
$`|\Gamma(N_B\cup\{d\})|\le |B|=|N_B\cup\{d\}|`$, contradicting (2)), so
$`M\subseteq M^+`$. Since $`N_B`$ has no neighbors
in $H$ and $`T\setminus\{x_L\}`$ has no neighbors in $A$, we have either
$`M^+=M`$ or ($`L\in R_0`$, $`x_L\in T`$, and) $`M^+=M\cup\{x_L\}`$. In both
cases, **$`T\cup M^+=T\cup M`$** (because $`x_L\in T`$ in the second case) and
**$`M^+`$ can be matched into $H$**:

* If $`M^+=M`$, take a matching of $N$ into $A$ leaving a group of $B$ vacant;
  then $`N_B`$ fills the other groups of $B$, so $M$ matches into $H$.
* If $`M^+=M\cup\{x_L\}`$, choose $`g^*\in H`$ compatible with $`x_L`$ and any
  $`g_B\in B`$. Because $`g^*`$ and $`g_B`$ lie in different blocks of $A$,
  there is a matching of $N$ into $A$ leaving both $`g_B`$ and $`g^*`$ vacant.
  Then $`N_B`$ fills $`B\setminus\{g_B\}`$, so $M$ matches into
  $`H\setminus\{g^*\}`$; adding $`x_L\to g^*`$ matches $`M^+`$ into $H$.

**Claim (Two-incidence bound on $H$).** Every group of $H$ has at least two
incidences with $`T\cup M^+`$.

*Proof.* Take a private partition $`P'`$ for any branch $C$ of a group in $H$.
Since all marked connectors of $H$ are pairwise adjacent and adjacent to all
other marked connectors, they lie in distinct classes of $`P'`$ and all their
company in $`P'`$ belongs to $`M^+`$. If $`p'\ge b+1`$, removing the company
of $`F_H`$ and placing those removed vertices via the matching of $`M^+`$ into
$H$ leaves every group of $H$ with at most one non-singleton marked connector
(so all branches of $H$, including $C$, fit) and leaves every other branch
unaffected, a contradiction. Hence $`p'=b`$.

Next, $`P'`$ has no class wholly contained in $`D\cup M^+`$. Suppose
otherwise, and choose the first donor set $`D'`$ in the history of the
restricted process such that $`D'\cup M^+`$ contains a whole class of $`P'`$
(taking $`D'=\emptyset`$ if $`M^+`$ already contains one). If $`D'\ne\emptyset`$,
the step creating $`D'`$ is an augmentation step from an earlier donor set
$`D_{\mathrm{prev}}\subsetneq D'`$ for which $`D_{\mathrm{prev}}\cup M^+`$
contains no whole class of $`P'`$. In the matching at the moment of $`D'`$,
every member $`d\in D'\setminus M^+`$ is assigned to a ready group $`g_d`$
whose final group lies outside $H$ (else $`d\in N_{\overline{G}}(F_H)\setminus
F=M^+`$). Every marked connector $f$ in $`g_d`$ (as $`g_d`$ stood then) was
marked at a donor set $`D_{\mathrm{mark}}\subseteq D_{\mathrm{prev}}`$, so
$`D_{\mathrm{mark}}`$ contains no whole class of $`P'`$; its owner $`C_f`$ lies
outside $H$, hence fits $`P'`$ at $`p'=b`$ (including when $`C_f=L`$, since $L$
fits $`P'`$ at $`p'=b`$ only when $`x_L`$ is a singleton in $`P'`$), forcing $f$
to be alone in its class of $`P'`$ modulo $`D_{\mathrm{mark}}`$ (and therefore
modulo $`D'`$).
In particular, the marked connectors of $H$ and of all earlier destination
groups $`g_d`$ (as they stood then) lie in pairwise distinct classes of $`P'`$,
and all their company in $`P'`$ belongs to $`D'\cup M^+`$. Removing
$`D'\cup M^+`$ from $`P'`$, placing $`M^+`$ into $H$ by its matching, and
placing $`D'\setminus M^+`$ into the earlier groups $`g_d`$ empties at least
one class ($`p'_{\mathrm{new}}=b+k\ge b+1`$). Every group of $H$ and every
earlier destination group $`g_d`$ (as it stood then, since ready groups have
branch roots and already contain both exceptional branches of each of their
marked connectors) has at most one non-singleton marked connector and fits at
$`p'_{\mathrm{new}}\ge b+1`$. Every other branch lies outside $H$ and these
earlier groups, so it fit $`P'`$, could not use any class meeting their marked
connectors, and loses at most the $k$ emptied classes. This colors $G$, a
contradiction.

Now suppose some group $g\in H$ has at most one incidence with $`T\cup M^+`$.
Because $g$ is ready, it has a branch root and hence no terminal; each edge of
its tree joins two branches. Reroot $g$ at the branch incident to $`T\cup M^+`$
if one exists, and at any branch otherwise. For every non-root branch $`B'`$
of this rerooted tree and every private partition $`P'`$ of a branch of $g$,
any class of $`P'`$ usable at $`B'`$ must contain a vertex outside
$`D\cup M^+`$; since $`B'`$ has no incidence in $T$, that vertex lies in
$`F_g`$, and any company of it would belong to $`M^+`$, impossible because
$`B'`$ has no incidence in $`M^+`$. Thus only singleton classes of incident
marked connectors of $`F_g`$ can serve $`B'`$. Working from the leaves of the
rerooted tree to the new root: in the private partition of $`B'`$, all edges
from its children are singletons by induction, so their rank at $`B'`$ is less
than $`h_{B'}`$; hence in every private partition of a branch of $g$ fitting
$`B'`$, its edge to its parent must be a singleton. In the private partition
of the new root, all of its incident marked connectors are therefore
singletons, meeting its rank demand $`h`$ and contradicting privacy. $\square$

Now count incidences of $`R_0\cup H`$ with $`T\cup M^+=T\cup M`$. The sets of
branches $`R_0`$ and $H$ are disjoint, $`T\cap M=\emptyset`$ (as
$`M\subseteq D`$), each group of $H$ has at least two incidences in
$`T\cup M`$, each root in $`R_0\setminus\{L\}`$ has at least two incidences in
$T$, and if $`L\in R_0`$ then $`x_L\in T`$ gives one incidence of $L$ in $T$.
Thus

```math
2r-1+2|H|\le 2|T\cup M| = 2|T|+2|M|,
```

and since both sides are integers with an even right-hand side,
$`r+|H|\le |T|+|M|`$. Combined with (1) and $`|H|-|M|=w-1`$, this yields

```math
w-1 = |H|-|M| \le |T|-r \le w-2,
```

a contradiction. Therefore **at least two blocks of $A$ contain compatible
pairs of marked connectors**.

## Completing the theorems and corollary

If two distinct blocks $`B_1,B_2`$ of $A$ can each supply a color saving in
$P$ with at most two marked connectors having company per group (either by a
same-group pair, by (4) succeeding, or by leaving one donor $`d_j\in X_j`$
untouched in its class of $P$ outside $`F_A`$ as in Lemma 2), then we obtain a
$K$-coloring of $G$ as follows:

1. Start from a matching of $N$ into $A$ leaving one group vacant in $`B_1`$
   and one group vacant in $`B_2`$. Then $`N_{B_1}`$ and $`N_{B_2}`$ occupy
   all other groups of $`B_1`$ and $`B_2`$, so $`N\setminus(N_{B_1}\cup
   N_{B_2})`$ matches into $`A\setminus(B_1\cup B_2)`$.
2. In $P$, remove all vertices of $N$ except any retained donors
   $`d_j\in X_j`$ lying in classes outside $`F_A`$. Every marked connector of
   $A$ becomes a singleton; let $k\ge 0$ be the number of extra emptied
   classes outside $`F_A`$.
3. Place $`N\setminus(N_{B_1}\cup N_{B_2})`$ into $`A\setminus(B_1\cup B_2)`$
   (at most one loss per group) and perform the two placements and mergers in
   $`B_1`$ and $`B_2`$ (at most two losses per group, freeing two colors).

This yields a proper partition of $S$ with $`p_{\mathrm{new}}=b+k+2`$ unused
colors. Every group in $A$ has at most two non-singleton marked connectors and
fits at $`p_{\mathrm{new}}\ge b+2`$; every branch outside $A$ other than $L$
loses at most the $k$ emptied classes and fits at $`p_{\mathrm{new}}=b+k+2`$;
and $L$ fits outright. Contradiction.

* **Proof of the Perfect Separators Theorem.** If $G[S]$ is perfect, then
  every induced subgraph $`G[W_X\cup X]`$ is perfect and cannot satisfy (5).
  Thus (4) succeeds for every compatible pair in every block, so both blocks
  $`B_1,B_2`$ supply color savings, contradiction. Hence $`c(G-S)\le |S|+1`$.
* **Proof of Corollary 1.** If $`\alpha(G)\le 4`$, traceability follows from
  the [cut criterion](https://github.com/1337isnot1337/solved-conjectures/blob/da6be74235cf4fab31d372bd4c4cb1e5bdf94ab9/results/cameron-clow-path-perfect-cut/TRACEABILITY-CUT.md).
  If $`\alpha(G)\ge 5`$ and $I$ is a maximum independent set with connector
  set $R$ inducing a perfect subgraph $G[R]$, then $G-R$ has the $`|I|`$ clique
  branches of $I$ as components, so $`|I|=c(G-R)\le |R|+1`$, i.e.,
  $`|R|\ge |I|-1`$, which implies that $G$ has a spanning path by the same
  cut criterion.
* **Proof of the Imperfect-Core Obstruction Theorem.** For an arbitrary
  minimal cut $S$ with $`c(G-S)\ge |S|+2`$, at least one of the two blocks
  $`B_1,B_2`$ cannot supply a color saving. Every compatible pair in that
  block must therefore lie across distinct groups and fail (4), giving (5) and
  forcing every donor $d\in X$ to share a class of $P$ with some
  $`w_i\in W_X`$ (hence to be exceptional at $`C_{w_i}`$ whenever
  $`C_{w_i}\ne L`$). Finally, by the Strong Perfect Graph Theorem, the
  imperfect graph $`G[W_X\cup X]`$ contains an induced odd hole $`C_{2k+1}`$
  or induced odd antihole $`\overline{C_{2k+1}}`$ ($k\ge 2$); since every
  induced cycle of length at least $11$ contains an induced $`P_3+3P_1`$ (take
  three consecutive vertices and three alternating nonneighbors), any induced
  odd hole in $G[S]$ has length $5$, $7$, or $9$. $\square$

## Scope, review, and open gap

This is a written proof assuming the cited branch-and-leaf reduction and cut
criterion on `main`. No Lean verification or computer check is claimed here.
The pre-polish draft (SHA-256
`c8831fb6fdf6b77a2d61dab70144cb36d0feefa941893d47da9d11984c32ca95`) passed two
independent static readings (Lane 24 Gemini and Lane 28 Claude Opus 5.6);
neither found a mathematical gap, and only the two wording clarifications on
$`M\subseteq M^+`$ and $`C_f=L`$ plus `\mathop{\mathrm{class}}` formatting
were added afterward.
The full Cameron–Clow classification for $`(P_3+3P_1)`$-free graphs remains
open solely in the case where every bad cut $S$ contains an imperfect core
$`G[W_X\cup X]`$ satisfying (5) and the owner-incidence condition above.
