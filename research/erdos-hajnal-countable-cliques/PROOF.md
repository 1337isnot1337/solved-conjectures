# Countable cliques in finite edge partitions on $`\omega_1`$

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The counterexample under CH

Assume the continuum hypothesis. We construct a graph on $`\omega_1`$ with cliques of every countable order type in every uncountable set and a red-blue coloring of its edges with no monochromatic clique of type $`\omega+2`$. In ZFC any finite edge coloring of a graph with no uncountable independent set guarantees a monochromatic $`\omega+1`$. By a theorem of Todorčević, it is relatively consistent that every finite edge coloring of every graph with no uncountable independent set admits one color containing cliques of every countable type. Thus, assuming ZFC is consistent, the countable-ordinal question is independent of ZFC.

All orders are inherited from the ordinals. Write $`[S]^2`$ for the unordered pairs from $`S`$. A colored graph assigns one of three marks to each pair, namely absent, red or blue. Only red and blue count as edges. An induced ordered copy preserves the order and all three marks.

**Theorem 1 (CH).** Suppose $`2^{\aleph_0}=\aleph_1`$. There is a colored graph $`G`$ on $`\omega_1`$ with the following properties.

1. Neither color contains a clique of order type $`\omega+2`$.
2. For every uncountable $`S\subseteq\omega_1`$, every $`\alpha\lt\omega_1`$ and every colored graph $`H`$ on $`\alpha`$ satisfying property 1, there is a strictly increasing $`f\colon\alpha\to S`$ preserving the mark of each pair.

In particular the exclusion in property 1 is the only restriction on the countable induced ordered graphs in any such $`S`$.

**Corollary 2 (CH).** Let $`X`$ be the union of the two edge classes of this same $`G`$. For every uncountable $`S\subseteq\omega_1`$ and every $`\alpha\lt\omega_1`$ there is a $`T\subseteq S`$ with $`\mathop{\mathrm{otp}}(T)=\alpha`$ and $`[T]^2\subseteq X`$. In each $`S`$ both colors contain cliques of type $`\omega+1`$, and neither contains one of type $`\omega+2`$ anywhere.

*Proof.* Choose an injection $`e\colon\alpha\to\omega`$. For $`i\lt j`$ color the pair red if $`e(i)\lt e(j)`$ and blue otherwise. A red clique embeds increasingly into $`\omega`$, and a blue clique is finite. Apply Theorem 1 to this complete colored graph. For the last assertion apply it also to the two constant colorings of $`\omega+1`$. $`\square`$

**The question.** Let $`\Phi`$ denote the following statement. Suppose $`X\subseteq[\omega_1]^2`$ contains the pairs of a set of type $`\alpha`$ inside each uncountable $`S\subseteq\omega_1`$, for every $`\alpha\lt\omega_1`$. For every decomposition $`X=\bigcup_{i\lt n}X_i`$, $`0\lt n\lt\omega`$, we have

```math
\exists i\lt n\ \ \forall\alpha\lt\omega_1\ \ \exists T\subseteq\omega_1
\quad\bigl(\mathop{\mathrm{otp}}(T)=\alpha\ \land\ [T]^2\subseteq X_i\bigr).
```

One index must work for all the ordinals. The witnesses in the conclusion can lie anywhere in $`\omega_1`$. For a cover, assigning each edge to its first class reduces the question to a partition. Corollary 2 refutes $`\Phi`$ under CH already for $`n=2`$.

This is Erdős–Hajnal Problem IV in the countable-ordinal formulation of P. Komjáth, *The Erdős–Hajnal problem list* (2025), Problem IV, <https://doi.org/10.1017/bsl.2025.1>. The printed Problem IV in P. Erdős and A. Hajnal, *Unsolved and solved problems in set theory* (1974), p. 283, <https://users.renyi.hu/~p_erdos/1974-36.pdf#page=15>, has $`\alpha\lt\omega_1`$ in the hypothesis and $`\alpha\lt\omega`$ in the conclusion. Reading $`I_n`$ there as the part denoted by $`T_n`$ in the decomposition, this finite conclusion holds in ZFC. Take an $`\omega`$-clique from the hypothesis and apply infinite Ramsey to its pairs. One infinite monochromatic subset supplies every finite size.

## 2. Finite diagrams and the last pair

To prove Theorem 1 we attach ordinals to finite monochromatic cliques. Their purpose is to forbid one infinite pattern while allowing arbitrary finite restrictions of a graph we wish to embed. After constructing $`G`$, we will find many possible images of a new vertex over a fixed finite set. We will need to choose even a vertex that comes *before* some of the vertices already embedded.

A diagram on a finite subset of $`\omega_1`$ records all pair marks and an ordinal $`h(C)`$ for each monochromatic clique $`C`$ of size at least three. Call it legal if the following two rules hold. Write $`c\lt d`$ for the greatest two members of $`C`$.

* $`h(C)\lt c+\omega`$.
* If $`\max(C\setminus\{c,d\})\lt b\lt c`$ and $`C'=C\cup\{b\}`$ is monochromatic, then $`h(C')\lt h(C)`$. Call this step an insertion.

Legality passes to restrictions. Two diagrams agreeing on their intersection can be joined by marking all pairs between their respective differences absent. Every clique and every insertion in the union then lies on one side. We use this join only when these absences are allowed.

A structure legal on all finite sets has no monochromatic $`\omega+2`$. With its last pair fixed, the first one, two, three and successively more points of the initial $`\omega`$, together with that pair, would give strictly decreasing ordinals.

Conversely, let $`H`$ be as in Theorem 1. Its insertion relation has no infinite forward chain. Such a chain would keep its last pair, adding a strictly increasing sequence below it, all of the same color with one another and with the pair. By well-founded recursion set

```math
h_H(C)=\sup\{h_H(C')+1:C'\text{ is obtained from }C\text{ by one insertion}\}.
```

The empty supremum is zero. There are only countably many eligible cliques, so induction gives countable ranks and we may fix a single countable ordinal $`\theta`$ strictly greater than all of them. These ranks need not satisfy the first rule at the original indices of $`H`$. We use them at images above $`\theta+\omega`$.

For a structure $`L`$ on an ordinal $`\gamma\le\omega_1`$ legal on finite sets, let $`Q(L)`$ be the partially ordered set of legal diagrams on $`F\cup\{t\}`$ with $`F\subseteq\gamma`$ finite, agreeing with $`L`$ on $`F`$. Here $`t`$ is a formal last point. We call $`F`$ the support, and write $`q\le p`$ if $`q`$ extends $`p`$, keeping the whole old diagram. A vertex above $`F`$ realizes $`q`$ when it gives the indicated diagram in place of $`t`$.

All rank bounds use old vertices, since $`t`$ is never second largest. Thus each support has only countably many prescriptions and the value of the last point is immaterial once it exceeds the support. We can add any finitely many old points to a support by keeping their actual old diagram and making them nonadjacent to $`t`$. Two conditions are compatible if they have a common extension. Restricting any such extension to the union of the supports and $`t`$ shows that compatibility depends only on the old structure on that union of supports.

## 3. Constructing the graph

At stage $`y\lt\omega_1`$ we have the structure on $`y`$. Write $`Q_y=Q(G\mathbin{\upharpoonright}y)`$. We choose a sequence of successively stronger members of $`Q_y`$, meeting countably many dense requirements, including one to put each old point in the support. Its union, with $`t`$ replaced by $`y`$, defines the next structure. Every finite restriction is covered at a finite step. At limit stages we take unions. We describe the requirements and prove their density.

Say that two disjoint sets *avoid each other* if there are no edges between them. We will keep a list of pairs $`(B,F)`$, with $`B`$ countably infinite and disjoint from the finite set $`F`$. The property to be preserved for each listed pair in the current vertex set $`V`$ is

```math
(*)\qquad
\text{for every finite }Z\subseteq V\setminus F,\quad
\text{infinitely many }x\in B\setminus Z\text{ have no edge to }Z.
```

In advance enumerate the following data.

1. All sequences $`(A_m)_{m\lt\omega}`$ of pairwise disjoint nonempty finite subsets of $`\omega_1`$.
2. All countable families $`D`$ of potential finite prescriptions with their ordinal supports, allowing all legal choices of the old finite diagrams.
3. All possible pairs $`(B,F)`$ of the indicated sizes and disjointness.

CH gives $`(\aleph_1)^{\aleph_0}=(2^{\aleph_0})^{\aleph_0}=\aleph_1`$, so this enumeration takes $`\omega_1`$ stages. Assign each item an activation ordinal strictly above its index and every ordinal in its data. This ordinal is countable. At each stage only countably many items have become active. At activation of a pair, list it if it satisfies $`(*)`$ in the old structure. We will also list certain derived pairs as soon as we obtain them.

### Avoiding the later vertices

For each active sequence with activation ordinal $`\beta`$ we arrange that for every finite $`Z\subseteq[\beta,\omega_1)`$, infinitely many $`A_m`$ avoid $`Z`$. At stage $`y\ge\beta`$, for finite $`Z\subseteq[\beta,y)`$ and each integer $`k`$, require some $`A_m`$ with $`m\ge k`$ already avoiding $`Z`$ to avoid $`y`$ as well. There are infinitely many candidates by induction, starting with the empty obstacle. Given a condition, one candidate misses its support by disjointness. Add the entire candidate as nonneighbors of the last point. This proves density and the induction step for an obstacle with greatest point $`y`$.

For every listed pair preserve $`(*)`$ in the same way. For a finite old obstacle outside $`F`$ demand a witness avoiding it and $`y`$, allowing any finite set of individual exclusions on the witness. Infinitely many old candidates are available, so one lies outside the support and the exclusions. Add it as a nonneighbor. At limits each finite obstacle has already appeared.

### Realizing a member of a predense family

A family is predense if every condition is compatible with a member. At every stage $`y`$ after or at activation of $`D`$, if $`D\subseteq Q_y`$ and $`D`$ is predense there, require an extension of a member of $`D`$. This is dense by compatibility. Consequently $`y`$ realizes a member of $`D`$ whenever the test succeeds.

### Extending a listed pair

Suppose $`(B,F)`$ is listed and all $`x\in B`$ occupy the same cut in $`F`$ and give identical diagrams over $`F`$, including the numerical ranks. Consider any prescription on $`F\cup\{x,y\}`$ agreeing with this diagram on $`F\cup\{x\}`$, using the same marks and ranks for every substitution $`x\in B`$. Require legality for **every** such substitution, since a rank bound can depend on $`x`$.

If the actual diagram on $`F\cup\{y\}`$ agrees with the prescription, let $`B'`$ consist of all $`x\in B`$ realizing the full prescription. We require $`(B',F\cup\{y\})`$ to satisfy $`(*)`$ immediately in $`y+1`$ and list this pair for use from the next stage on.

To achieve this conditional requirement, fix finite $`Z\subseteq y\setminus F`$ and finitely many exclusions on $`x`$. Extend a given condition to include $`F`$ in its support $`E`$. Disagreement on $`F\cup\{y\}`$ settles the requirement. In case of agreement use $`(*)`$ for $`Z\cup(E\setminus F)`$ to choose $`x\in B`$ outside $`E`$, $`Z`$ and the exclusions, with no edge to $`Z\cup(E\setminus F)`$. Join the condition and the prescription over $`F\cup\{y\}`$. The absences needed between $`x`$ and $`E\setminus F`$ hold in the actual old graph. The join is legal and agrees with that graph on all old points, so it is an extension. This proves density. If the final restriction matches, each demand has supplied a witness, and arbitrary finite exclusions give infinitely many.

All prescriptions here use finitely many ranks below $`y+\omega`$, so there are countably many of them at this stage. Each earlier stage added only countably many pairs. The demands above thus fit in the stated sequence in $`Q_y`$. This completes the recursion. We keep the ranks until the end of the embedding argument.

## 4. Choices inside an arbitrary uncountable set

Fix any uncountable $`S\subseteq\omega_1`$ in the completed construction. Put $`Q=Q(G)`$, still using the ranks. For $`q\in Q`$ let $`S(q)`$ be the points of $`S`$ above the support of $`q`$ that realize $`q`$.

**Lemma 3.** There is an $`r\in Q`$ such that $`S(q)`$ is uncountable for every $`q\le r`$.

*Proof.* First, every antichain in $`Q`$ is countable. From any uncountable set of conditions, the finite $`\Delta`$-system lemma gives uncountably many supports with common pairwise intersection $`R`$. We may take distinct supports and thin again for agreement on $`R\cup\{t\}`$, by countability over a fixed support. Discard any support equal to $`R`$. Take countably infinitely many of the pairwise disjoint differences from $`R`$ as a sequence $`(A_m)`$ of Section 3. Some other difference lies wholly above its activation ordinal, since only countably many differences can meet a bounded initial segment. One $`A_m`$ avoids that difference. Join the corresponding prescriptions over $`R\cup\{t\}`$. The actual old graph has the needed absences, so these conditions are compatible in $`Q`$.

If the conclusion fails, the conditions with $`S(q)`$ countable form a dense subset. Choose a maximal antichain $`D`$ in that subset. It is predense in $`Q`$ by density, and countable by the preceding paragraph. All its supports are bounded below $`\omega_1`$. Whenever $`y`$ exceeds this bound, $`D`$ is predense in $`Q_y`$. Indeed any condition there belongs to $`Q`$, and a common extension in $`Q`$ with a member of $`D`$ restricts to one in $`Q_y`$ on the combined support. After activation, every such $`y`$ realizes a member of $`D`$. Hence a tail of $`S`$ is covered by $`\bigcup_{q\in D} S(q)`$, a countable union of countable sets. This contradiction proves the lemma. $`\square`$

**Lemma 4.** Fix $`r`$ from Lemma 3. For $`q\le r`$ with support $`F`$ and any countable ordinal $`\eta`$ above $`F`$, there is a countably infinite $`B\subseteq S(q)`$ above $`\eta`$ such that $`(B,F)`$ satisfies $`(*)`$ in the completed graph. This pair was listed at some countable stage.

*Proof.* Start with $`\delta_0\gt\eta`$ countable. Given $`\delta_n`$, for each finite $`Z\subseteq\delta_n\setminus F`$ choose a countably infinite $`B_{n,Z}\subseteq S(q)`$ above $`\delta_n`$ avoiding $`Z`$. Indeed, we may extend $`q`$ by including $`Z`$ as nonneighbors of the last point and use Lemma 3. For each such set take an enumeration without repetition and use its sequence of singleton sets in Section 3. Choose $`\delta_{n+1}`$ countable and strictly above $`\delta_n`$, all these sets of points and all the corresponding activation ordinals. There are only countably many choices of $`Z`$.

Let $`\delta=\sup_{n\lt\omega}\delta_n`$ and take $`B=S(q)\cap(\eta,\delta)`$. For a finite obstacle $`W\subseteq\omega_1\setminus F`$ choose $`n`$ with $`Z=W\cap\delta\subseteq\delta_n`$. All of $`B_{n,Z}\subseteq B`$ avoids $`Z`$. Infinitely many of its points avoid $`W\setminus\delta`$ as well, since that part lies above the activation ordinal of the singleton sequence. This proves $`(*)`$. At activation of the enumerated pair $`(B,F)`$, the structure already contained $`B`$ and $`F`$. Every obstacle then considered was also an obstacle in the final graph, with the same edges to $`B`$. Thus the pair passed the test for listing. $`\square`$

## 5. Embedding the countable graph

Fix $`H`$ on $`\alpha\lt\omega_1`$ as in Theorem 1. Use $`h_H,\theta`$ from Section 2, and write $`R`$ for the support of $`r`$ from Lemma 3. We prescribe diagrams on $`R`$ and finitely many representatives $`x_i`$ for distinct indices $`i\lt\alpha`$. Require the representatives to lie above $`R`$ and $`\theta+\omega`$ in the order of their indices. Each must realize $`r`$ over $`R`$. Pairs of representatives have their marks from $`H`$.

For a monochromatic clique $`C`$ of size at least three write $`J=\{i:x_i\in C\}`$ and $`m=|C\cap R|`$. Use the following ranks.

* For $`|J|\le 1`$ keep the ranks from $`R`$ or $`r`$.
* For $`|J|=2`$ use $`\theta+(|R|-m)`$. Here $`m\ge 1`$.
* For $`|J|\ge 3`$ use $`h_H(J)`$.

These prescriptions agree on restrictions retaining $`R`$. In the last two cases the second largest point exceeds $`\theta+\omega`$, so the rank bound holds. An insertion preserves the last pair. With at most one representative it stays in the old diagram or a single copy of $`r`$. With two representatives it adds either a root point, decreasing the finite offset, or a representative, dropping the rank below $`\theta`$. With three or more representatives the inserted point must follow an earlier representative and hence must itself be a representative. The decrease follows from the recursion for $`h_H`$.

**Preparing choices in ordinal order.** For each $`i\lt\alpha`$ build a countable set $`P_i\subseteq S`$. Choose a countable cutoff above $`R`$, $`\theta+\omega`$, all the earlier $`P_j`$ and all listing stages used in their preparation. Consider every finite selection of representatives from distinct earlier sets $`P_j`$, one per chosen index, whose diagram with $`R`$ is as prescribed. Include the empty selection. There are only countably many selections, even at a limit index.

For each selection take $`F`$ to be its points together with $`R`$. The prescription for $`x_i`$ as a last point over $`F`$ gives $`q\le r`$, since the actual diagram on $`F`$ agrees. Apply Lemma 4 beyond the cutoff to obtain $`B`$ for this selection. Record its listing stage and include $`B`$ in $`P_i`$. Take $`P_i`$ to be the union of the sets so obtained. Thus every point of every later set is added to the graph strictly after the relevant pairs for $`P_i`$ were listed.

**Making choices in enumeration order.** Enumerate $`\alpha`$ without repetition in a finite sequence or a sequence of length $`\omega`$. At each step keep the prescribed diagram on $`R`$ and the finitely many representatives chosen so far. Suppose the next index is $`i`$. The already chosen representatives of smaller index determine a prepared pair $`(B,F)`$ for $`P_i`$. If no greater index has yet been chosen, any member of $`B`$ works.

Otherwise consider the already chosen representatives of greater index in increasing ordinal order. At each such point $`y`$, use the extension requirement of Section 3 at its original construction stage. The current base consists of $`F`$ and the greater representatives considered so far. The current set of candidates for $`x_i`$ is listed by then. Initially this follows from the cutoffs, and thereafter from listing the derived pair by the next stage. All candidates have the same cut and diagram over the current base. The prescription including $`y`$ is legal with the same numerical ranks for every candidate by the rank check above. Its restriction to the base and $`y`$ holds by the induction hypothesis on the chosen representatives. Thus the derived pair gives an infinite set of candidates with the required enlarged diagram.

Only finitely many such steps are needed to choose $`x_i`$. Taking any remaining candidate completes this step of the enumeration. The sets $`P_i`$ are successive in ordinal order, so $`i\mapsto x_i`$ is strictly increasing. Every pair eventually receives its prescribed mark, including every nonedge. Forgetting the ranks gives the copy in $`S`$. Section 2 already rules out a monochromatic $`\omega+2`$, completing the proof of Theorem 1. $`\square`$

## 6. The sharp ZFC guarantee

For a countable ordinal $`\xi`$ write $`A(\xi)`$ for $`\omega_1\to(\omega_1,\xi)^2`$. In graph language, every graph on $`\omega_1`$ with no uncountable independent set contains a clique of order type $`\xi`$.

**Finite thinning.** Let $`X`$ be any graph on $`\omega_1`$ with no uncountable independent set and $`X=\bigcup_{i\lt n}X_i`$ a finite decomposition. Starting with $`\omega_1`$, process the classes in order. Whenever possible, pass to an uncountable subset of the current set with no edge of $`X_i`$. If all steps succeeded, the last set would be uncountable and independent in $`X`$. Thus for some $`i`$ the current uncountable set $`U`$ has no uncountable subset independent in $`X_i`$. Every uncountable subset of $`U`$ has order type $`\omega_1`$, so each true $`A(\xi)`$ provides an $`X_i`$-clique of type $`\xi`$ in each such subset. The choice of $`i,U`$ is independent of $`\xi`$.

**Theorem 5 (ZFC).** Every finite edge coloring of a graph on $`\omega_1`$ with no uncountable independent set has a monochromatic clique of type $`\omega+1`$.

By finite thinning it suffices to use $`A(\omega+1)`$, due to Erdős and Rado, *A partition calculus in set theory* (1956), Corollary 1 to Theorem 34, p. 459, <https://users.renyi.hu/~p_erdos/1956-02.pdf#page=33>. Take $`m=n=0`$ and interchange the colors. We include a proof of this special case.

Let $`E`$ be a graph on $`\omega_1`$ with no uncountable independent set. For each uncountable $`A\subseteq\omega_1`$, the set $`D(A)`$ of vertices in $`A`$ with at most countably many neighbors in $`A`$ is countable. Otherwise at each step of a recursion of length $`\omega_1`$ we could choose another point of $`D(A)`$ outside the countably many previous points and their countably many neighbors in $`A`$. This would give an uncountable independent set.

Take a countable elementary submodel $`M\prec H(\chi)`$ for a sufficiently large regular cardinal $`\chi`$, containing $`E,\omega_1`$ as elements. Any countable set belonging to $`M`$ is contained in it, by an enumeration in $`M`$ and $`\omega\subseteq M`$. In particular $`M\cap\omega_1`$ is an initial segment. Choose $`v\in\omega_1\setminus M`$.

Start with $`A=\omega_1`$. At each step $`A\in M`$ is uncountable and contains $`v`$. Since $`D(A)\in M`$, it misses $`v`$. Choose in $`M`$ a maximal independent set in $`A\setminus D(A)`$ by elementarity. It is countable and contained in $`M`$, so by maximality some member $`x`$ is adjacent to $`v`$. Replace $`A`$ by its intersection with the neighborhood of $`x`$. This lies in $`M`$, contains $`v`$, and is uncountable because $`x\notin D(A)`$. Iteration gives infinitely many distinct pairwise adjacent points below $`v`$, all adjacent to $`v`$. Their first $`\omega`$ points in increasing order followed by $`v`$ prove the assertion. $`\square`$

The hypothesis of $`\Phi`$ rules out an uncountable independent set by taking $`\alpha=2`$. Therefore Theorem 5 applies, and Corollary 2 shows that even for that stronger hypothesis the next ordinal cannot be guaranteed in ZFC if ZFC is consistent.

## 7. Positive consistency and independence

**Theorem 6.** If ZF is consistent, each of the following theories is consistent.

1. $`\mathrm{ZFC}+\mathrm{CH}+\neg\Phi`$.
2. $`\mathrm{ZFC}+\mathrm{MA}+(2^{\aleph_0}=\aleph_2)+\Phi`$.

Here $`\mathrm{MA}`$ denotes Martin's axiom. In the second case we can also require the conclusion of $`\Phi`$ for all graphs without an uncountable independent set.

*Proof.* For the first theory, Gödel's constructible universe gives the relative consistency of ZFC + GCH from that of ZF. See K. Gödel, <https://doi.org/10.1073/pnas.24.12.556> and <https://doi.org/10.1073/pnas.25.4.220>. Use CH and Corollary 2.

For the second, the consistency input is S. Todorčević, *Forcing positive partition relations*, Transactions of the American Mathematical Society **280** (1983), 703–720, <https://doi.org/10.1090/S0002-9947-1983-0716846-0>. We give the hypotheses explicitly.

Let $`P`$ be the partition relation defined on p. 705, <https://scispace.com/pdf/forcing-positive-partition-relations-1chcmrco6e.pdf#page=3>. For every partition of $`[\omega_1]^2`$ into $`K_0,K_1`$, either $`K_0`$ contains all pairs of an uncountable set, or there are an uncountable $`A\subseteq\omega_1`$ and an uncountable family $`\mathcal F`$ of pairwise disjoint nonempty finite subsets of $`\omega_1`$ such that

```math
a\in A,\quad F\in\mathcal F,\quad a\lt\min F
\quad\Longrightarrow\quad
\exists b\in F\ \ \{a,b\}\in K_1.
```

Todorčević's Theorem 1(i),(ii), p. 706, <https://scispace.com/pdf/forcing-positive-partition-relations-1chcmrco6e.pdf#page=4>, gives, from consistency of ZF, consistency of ZFC with MA, $`2^{\aleph_0}=\aleph_2`$ and $`P`$ simultaneously. Here MA gives $`\mathrm{MA}_{\aleph_1}`$, since $`\aleph_1`$ is below the continuum. His Theorem 5, p. 716, <https://scispace.com/pdf/forcing-positive-partition-relations-1chcmrco6e.pdf#page=14>, gives from $`\mathrm{MA}_{\aleph_1}`$ and $`P`$ the single assertion

```math
\forall \xi\lt\omega_1\quad \omega_1\longrightarrow(\omega_1,\xi)^2 .
```

Take $`K_1`$ to be the edges and $`K_0`$ the nonedges to obtain precisely the assertions $`A(\xi)`$ of Section 6. Apply finite thinning once. The resulting class $`X_i`$ contains cliques of every countable order type in every uncountable subset of the same $`U`$. This proves the indicated strengthening of $`\Phi`$. $`\square`$

Thus, conditional on consistency of ZFC, ZFC proves neither $`\Phi`$ nor $`\neg\Phi`$. The two consistency implications use ordinary syntactic consistency. No assumption of a transitive model or of large cardinals is needed. The negative construction is a theorem of ZFC + CH itself. The positive argument uses the additional relation $`P`$ in Todorčević's consistency theorem.
