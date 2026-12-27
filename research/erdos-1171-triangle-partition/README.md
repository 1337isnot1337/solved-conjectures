# Erdős–Hajnal's ω₁² → (ω₁ω, 3, …, 3) problem (Erdős Problem #1171)

**Prior resolution verified on 27 December 2026.** Theorem 1.1 of Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer, https://hexagonmath.org/pdf/2611.00584v1#page=1 , proves the relation for **every finite** $`k`$ in ZFC. For pairs from the ordinal square $`\omega_1^2`$ the alternatives are a colour-0 copy of $`\omega_1\cdot\omega`$ or a triangle in one of the other $`k`$ colours. The final argument at https://hexagonmath.org/pdf/2611.00584v1#page=6 reflects the homogeneous set from a Cohen extension to the ground model. The introduction also credits Baumgartner and Hajnal for $`k=2`$. See https://erdosproblems.ai/wiki/problems/set_theory/E1171 and the tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/1141 .

The reduction and construction attempts below are historical research notes from 28 November 2026. The original search did not locate the earlier two-positive-colour theorem. No new solution is claimed here.

## Earlier partial argument

We prove in ZFC a **reduction theorem**: for every $k\ge 1$,

```math
\omega_1\omega\to(\omega_1\omega,\underbrace{3,\dots,3}_{k-1})^2_{k}\ \Longrightarrow\ \omega_1^2\to(\omega_1\omega,\underbrace{3,\dots,3}_{k})^2_{k+1}.
```

So the $k$-th case for $`\omega_1^2`$ follows from the $(k-1)$-th case for the much smaller ordinal $`\omega_1\omega`$. In
particular, $k=2$ holds in every model of $`\omega_1\omega\to(\omega_1\omega,3)^2`$. Any counterexample for $k=2$ therefore needs
$`\omega_1\omega\not\to(\omega_1\omega,3)^2`$, which is known to follow from CH. We also prove a structure theorem for hypothetical
counterexamples with $k=2$, and a no-go result that rules out the natural "block" constructions under CH. This approach alone did not decide
$k=2$ under CH.

## Statement and sources

Problem ([erdosproblems.com/1171](https://www.erdosproblems.com/1171), source [Va99, 7.84]): is it true that for all finite $`k<\omega`$,

```math
\omega_1^2 \to (\omega_1\omega, \underbrace{3,\ldots,3}_{k})^2_{k+1} ?
```

That is: for every colouring $`c:[\omega_1^2]^2\to\{0,1,\dots,k\}`$, either there is a set of order type $`\omega_1\omega`$ all of
whose pairs get colour $0$, or for some $`i\ge 1`$ there is a triangle all of whose pairs get colour $i$.

* [Va99] *Some of Paul's favorite problems*, booklet for the conference "Paul Erdős and his mathematics", Budapest, 1999, problem 7.84
  (as cited on erdosproblems.com).
* Background: P. Erdős, A. Hajnal, *Unsolved and solved problems in set theory*, Proc. Tarski Symposium (Proc. Sympos. Pure Math.
  25, AMS 1974), 269–287, p. 274 (PDF: [renyi.hu](https://users.renyi.hu/~p_erdos/1974-36.pdf)). There they recall that they proved
  $`\omega_1^2\to(\omega_1\cdot\alpha,3)^2`$ for all $`\alpha<\omega_1`$ (in *Ordinary partition relations for ordinal numbers*,
  Period. Math. Hungar. 1 (1971)) and ask whether $`\omega_1^2\to(\omega_1\cdot\omega,4)^2`$.
* J. Baumgartner [Ba89b], *Remarks on partition ordinals* (1989): $`\mathrm{MA}_{\aleph_1}`$ implies
  $`\omega_1\omega\to(\omega_1\omega,n)^2`$ for all $`n<\omega`$.
* Baumgartner–Hajnal (1987): CH implies $`\omega_1^2\not\to(\omega_1\omega,4)^2`$. Erdős–Hajnal: CH implies
  $`\omega_1\omega\not\to(\omega_1\omega,3)^2`$. Both are recorded, with weaker hypotheses, in W. Chen, S. Garti, T. Weinert,
  *Cardinal characteristics of the continuum and partitions*, Israel J. Math. (2020), [arXiv:1801.00238](https://arxiv.org/abs/1801.00238).

Ordinal arithmetic: $`\omega_1^2=\omega_1\cdot\omega_1`$ consists of $`\omega_1`$ consecutive copies of $`\omega_1`$, and
$`\omega_1\omega=\omega_1\cdot\omega`$ of $`\omega`$ copies. "Order type" always means order type in the ordinal ordering.

## Conventions

We identify $`\omega_1^2`$ with $`\omega_1\times\omega_1`$ ordered lexicographically ($`\omega_1\cdot\alpha+\beta\leftrightarrow(\alpha,\beta)`$).
The **row** $`R_\alpha=\{\alpha\}\times\omega_1`$ has order type $`\omega_1`$, and $`R_\alpha<R_{\alpha'}`$ for $`\alpha<\alpha'`$.
For a colouring $c$ with colours $`0,\dots,k`$, a vertex $u$ and a colour $`i\ge 1`$ put

```math
N_i(u)=\{v: c(\{u,v\})=i\},\qquad N(u)=\bigcup_{i\ge 1}N_i(u),\qquad S_i(u)=\{\alpha:\ |N_i(u)\cap R_\alpha|=\aleph_1\}.
```

For $`W\subseteq\omega_1\times\omega_1`$ and $`u\in W`$ put $`S^W(u)=\{\alpha: |N(u)\cap W\cap R_\alpha|=\aleph_1\}`$ and
$`S^W_i(u)=\{\alpha: |N_i(u)\cap W\cap R_\alpha|=\aleph_1\}`$. A set is *0-homogeneous* if all its pairs have colour 0. Colour $i$
is *triangle-free* if no 3-set has all pairs of colour $i$. We say $W$ is *$`\omega_1^2`$-like* if it meets uncountably many rows in
uncountable sets, and *$`\omega_1\omega`$-like* if it meets infinitely many rows in uncountable sets.

## Main result

**Lemma 1 (shape of $`\omega_1\omega`$-sets).** A set $`X\subseteq\omega_1\times\omega_1`$ of order type $`\omega_1\omega`$ is
$`\omega_1\omega`$-like. Conversely, every $`\omega_1\omega`$-like set contains a subset of order type $`\omega_1\omega`$, and every
$`\omega_1^2`$-like set contains a subset of order type $`\omega_1^2`$. Hence the problem asks whether there must be a
0-homogeneous $`\omega_1\omega`$-like set. (The order of the rows and the order inside each row are irrelevant.)

**Lemma 2 (free-set lemma).** Let $`k\ge1`$ and let $`c:[\omega_1\times\omega_1]^2\to\{0,\dots,k\}`$ have all colours
$`1,\dots,k`$ triangle-free. Let $W$ be $`\omega_1^2`$-like with $`S^W(u)`$ finite for every $`u\in W`$. Then $W$ contains a
0-homogeneous set of order type $`\omega_1\omega`$.

**Theorem A (reduction, ZFC).** For every $`k\ge 1`$: if $`\omega_1\omega\to(\omega_1\omega,3^{(k-1)})^2_{k}`$, then
$`\omega_1^2\to(\omega_1\omega,3^{(k)})^2_{k+1}`$. Here $`3^{(j)}`$ means $j$ entries equal to $3$. For $k=1$ the hypothesis is the
trivial relation $`\omega_1\omega\to(\omega_1\omega)^2_1`$.

**Corollaries.**
1. (Erdős–Hajnal) $`\omega_1^2\to(\omega_1\omega,3)^2`$ holds in ZFC.
2. $`\omega_1\omega\to(\omega_1\omega,3)^2`$ implies $`\omega_1^2\to(\omega_1\omega,3,3)^2_3`$. More generally the $k$-th case of the
   problem follows from $`\omega_1\omega\to(\omega_1\omega,R)^2`$, where $`R=R(3;k-1)`$ is the $(k-1)$-colour Ramsey number for
   triangles.
3. If $`\omega_1^2\not\to(\omega_1\omega,3,3)^2_3`$, then $`\omega_1\omega\not\to(\omega_1\omega,3)^2`$. So a negative answer for
   $k=2$ can only occur in models of $`\omega_1\omega\not\to(\omega_1\omega,3)^2`$, such as models of CH, of
   $`\mathfrak d=\aleph_1+\clubsuit`$ (Takahashi), or of $`\mathfrak b=\aleph_1+\clubsuit`$ (Lambie-Hanson–Weinert).
4. Under $`\mathrm{MA}_{\aleph_1}`$ all cases hold. This follows from Baumgartner's theorem together with Corollary 2. It also
   follows directly by restricting to an initial segment of type $`\omega_1\omega`$, since a union of $k$ triangle-free colours
   contains no complete graph on $`R(3;k)`$ vertices.

**Theorem B (structure of a counterexample for $k=2$).** Let $`c:[\omega_1\times\omega_1]^2\to\{0,1,2\}`$ have colours 1 and 2
triangle-free and no 0-homogeneous set of type $`\omega_1\omega`$. Then:

* (B1) $`S_1(u)`$ and $`S_2(u)`$ are countable for every $u$.
* (B2) For all $u,v$, the set $`N_1(u)\cap N_2(v)`$ meets only finitely many rows in uncountable sets.
* (B3) For every $`\omega_1^2`$-like $W$, the set $`\{u\in W: S^W(u)\text{ finite}\}`$ meets only countably many rows in uncountable
  sets. In particular almost every vertex of $W$ (all but countably many in all but countably many rows) has an infinite
  $`S^W_i(u)`$ for some $i$.
* (B4) If $`S^W_i(u)`$ is infinite, let $`Z=N_i(u)\cap W\cap\bigcup_{\alpha\in S^W_i(u)}R_\alpha`$. Then $Z$ is
  $`\omega_1\omega`$-like and colour $`3-i`$ restricted to $Z$ witnesses $`\omega_1\omega\not\to(\omega_1\omega,3)^2`$. Moreover
  every $`z\in Z`$ has $`|N_{3-i}(z)\cap Z\cap R_\alpha|=\aleph_1`$ for only finitely many $\alpha$.

So a counterexample must contain, inside essentially every vertex's neighbourhood, a whole Erdős–Hajnal-type graph for
$`\omega_1\omega\not\to(\omega_1\omega,3)^2`$, and these must persist in every $`\omega_1^2`$-like subset.

**Proposition C (no-go for block constructions).** Let $`k\ge1`$ and let $`c:[\omega_1\times\omega_1]^2\to\{0,\dots,k\}`$ have all
non-zero colours triangle-free. For each $`i\le k`$ let $`\mathfrak B_i`$ be a partition of $`\omega_1`$ into countable sets
("blocks" of rows). Each of the following implies that $c$ has a 0-homogeneous set of type $`\omega_1\omega`$:

* (a) for every colour $i$ and every vertex $u$, the set $`S_i(u)`$ is covered by finitely many blocks of $`\mathfrak B_i`$;
* (b) for some colour $`i_0`$, every colour $`i\neq i_0`$ is *block-local*: no pair of colour $i$ joins two rows that lie in
  different blocks of $`\mathfrak B_i`$.

Part (b) rules out the natural CH attempt for $k=2$. That attempt puts Erdős–Hajnal graphs witnessing
$`\omega_1\omega\not\to(\omega_1\omega,3)^2`$ (colour 2) on the blocks of a fixed partition of the rows into countable sets, and
uses an arbitrary triangle-free colour 1 to kill the sets that meet every block in finitely many rows.

## Proof

### Proof of Lemma 1

Let $X$ have type $`\omega_1\omega`$ and write $`X=\bigcup_{n<\omega}X_n`$ with $`X_0<X_1<\cdots`$ consecutive blocks of type
$`\omega_1`$. Suppose some $`X_n`$ met every row in a countable set. Being uncountable, $`X_n`$ would meet uncountably many rows,
hence be cofinal in $`\omega_1\times\omega_1`$, which is impossible since $`X_{n+1}\neq\emptyset`$ lies above $`X_n`$. So
$`X_n\cap R_{\alpha_n}`$ is uncountable for some $`\alpha_n`$. Such a set is cofinal in $`R_{\alpha_n}`$, so all of $`X_{n+1}`$
lies above $`R_{\alpha_n}`$, which gives $`\alpha_{n+1}>\alpha_n`$. Thus $X$ meets the infinitely many rows $`R_{\alpha_n}`$ in
uncountable sets.

Conversely, let $X$ meet each row of an infinite set $A$ in an uncountable set. Pick $`\alpha_0<\alpha_1<\cdots`$ in $A$. Then
$`\bigcup_n (X\cap R_{\alpha_n})`$ is a union of consecutive blocks, each of type $`\omega_1`$, so it has type $`\omega_1\omega`$.
In the same way, an $`\omega_1^2`$-like set contains a union of uncountable pieces of rows $`\alpha_\nu`$ for an increasing
sequence $`(\alpha_\nu)_{\nu<\omega_1}`$, and that union has type $`\omega_1^2`$. Subsets of 0-homogeneous sets are 0-homogeneous. $\square$

### Proof of Lemma 2

*Step 1 (inside rows).* Let $`Q=\{\alpha: |W\cap R_\alpha|=\aleph_1\}`$; it is uncountable. Fix $`\alpha\in Q`$ and consider the
graph $N$ (all non-zero colours) on $`W\cap R_\alpha`$, a set of type $`\omega_1`$. By the Erdős–Dushnik–Miller theorem
$`\omega_1\to(\omega_1,\omega)^2`$, this graph has either an uncountable independent set or an infinite clique. An infinite clique
would contain, by Ramsey's theorem for $k$ colours, a triangle in a single non-zero colour, which is impossible. So there is an
uncountable 0-homogeneous $`I_\alpha\subseteq W\cap R_\alpha`$.

*Step 2 (Δ-systems).* By the Δ-system lemma, applied to the indexed family $`\langle S^W(u):u\in I_\alpha\rangle`$ of finite sets
(if one set repeats uncountably often, take those indices), there are an uncountable $`J_\alpha\subseteq I_\alpha`$ and a finite
$`r(\alpha)`$ with $`S^W(u)\cap S^W(u')=r(\alpha)`$ for distinct $`u,u'\in J_\alpha`$. Apply the Δ-system lemma again to
$`\langle r(\alpha):\alpha\in Q\rangle`$. This gives an uncountable $`Q'\subseteq Q`$ and a finite $\rho$ with
$`r(\alpha)\cap r(\beta)=\rho`$ for distinct $`\alpha,\beta\in Q'`$. Let $`Q''=Q'\setminus\rho`$.

*Step 3 (an infinite free set of rows).* Choose $`\alpha_0,\alpha_1,\dots\in Q''`$ recursively. Take $`\alpha_n`$ outside the
finite set

```math
\{\alpha_m:m\lt n\}\ \cup\ \bigcup_{m\lt n}r(\alpha_m)\ \cup\ \{\beta\in Q'': \exists m\lt n\ \ \alpha_m\in r(\beta)\}.
```

The last set is finite: $`\alpha_m\notin\rho`$, so $`\alpha_m\in r(\beta)`$ forces $`\alpha_m\in r(\beta)\setminus\rho`$, and these
tails are pairwise disjoint, so each $`\alpha_m`$ lies in at most one of them. Then $`\alpha_m\notin r(\alpha_n)`$ for all
$`m\neq n`$.

*Step 4 (thinning the rows).* Fix $n$ and $`m\neq n`$. If $`\alpha_m\in S^W(u)`$ for some $`u\in J_{\alpha_n}`$, then
$`\alpha_m\in S^W(u)\setminus r(\alpha_n)`$, and the sets $`S^W(u)\setminus r(\alpha_n)`$ ($`u\in J_{\alpha_n}`$) are pairwise
disjoint. So at most one $u$ qualifies. Removing these countably many vertices leaves an uncountable $`Y_n\subseteq J_{\alpha_n}`$
such that $`|N(u)\cap W\cap R_{\alpha_m}|\le\aleph_0`$ for all $`u\in Y_n`$ and $`m\neq n`$.

*Step 5 (interleaving).* Order $`\omega_1\times\omega`$ lexicographically; this order has type $`\omega_1`$. By recursion along it,
choose

```math
u^n_\xi\in Y_n\setminus\Big(\{u^m_\eta:(\eta,m)<(\xi,n)\}\cup\bigcup_{(\eta,m)<(\xi,n),\ m\neq n}N(u^m_\eta)\cap W\cap R_{\alpha_n}\Big).
```

This is possible because the excluded set is countable and $`Y_n`$ is uncountable. Let $`H_n=\{u^n_\xi:\xi<\omega_1\}`$
(uncountable) and $`H=\bigcup_n H_n`$. Two points of the same $`H_n`$ lie in the 0-homogeneous set $`I_{\alpha_n}`$. For points
$`u^m_\eta`$ and $`u^n_\xi`$ with $`m\ne n`$, the one chosen later avoids the neighbourhood $N$ of the earlier one. So $H$ is
0-homogeneous and $`\omega_1\omega`$-like, and Lemma 1 gives the required subset of type $`\omega_1\omega`$. $\square$

### Proof of Theorem A

Let $`c:[\omega_1\times\omega_1]^2\to\{0,\dots,k\}`$ have colours $`1,\dots,k`$ triangle-free. We find a 0-homogeneous set of type
$`\omega_1\omega`$.

*Case 1:* $`S_i(u)`$ *is infinite for some vertex* $`u`$ *and colour* $`i\ge1`$. Pick $`\alpha_0<\alpha_1<\cdots`$ in $`S_i(u)`$ and
let $`Z=\bigcup_n(N_i(u)\cap R_{\alpha_n})`$. It has order type $`\omega_1\omega`$. No pair inside $Z$ has colour $i$, since such a
pair together with $u$ would form a triangle of colour $i$. So $c$ restricted to $`[Z]^2`$ uses colour 0 and the $k-1$ colours
in $`\{1,\dots,k\}\setminus\{i\}`$, all of them triangle-free. Transport this colouring to $`\omega_1\omega`$ by an order
isomorphism and rename the colours. The hypothesis $`\omega_1\omega\to(\omega_1\omega,3^{(k-1)})^2_k`$ then gives either a
monochromatic triangle in a non-zero colour, which is impossible, or a 0-homogeneous subset of $Z$ of type $`\omega_1\omega`$.
For $k=1$ no hypothesis is needed: $Z$ itself is 0-homogeneous.

*Case 2: every $`S_i(u)`$ is finite.* Then $`S^W(u)=\bigcup_{i}S_i(u)`$ is finite for $`W=\omega_1\times\omega_1`$, and Lemma 2
applies. $\square$

Corollary 1 is the case $k=1$. Corollary 2 is the case $k=2$; the general form holds because a union of $k-1$ triangle-free
colours contains no complete graph on $`R(3;k-1)`$ vertices. Corollary 3 is the contrapositive of Corollary 2.

### Proof of Theorem B

(B1) Suppose $`S_1(u)`$ is uncountable. Then $`Z=N_1(u)\cap\bigcup_{\alpha\in S_1(u)}R_\alpha`$ is $`\omega_1^2`$-like and contains
no pair of colour 1. By Lemma 1 it contains a subset of type $`\omega_1^2`$. On that subset only colours 0 and 2 occur, and colour
2 is triangle-free, so Corollary 1 (with colour 2 renamed 1) gives a 0-homogeneous set of type $`\omega_1\omega`$. This is a
contradiction. The case of colour 2 is symmetric.

(B2) The set $`N_1(u)\cap N_2(v)`$ has no pair of colour 1 (a triangle with $u$) and no pair of colour 2 (a triangle with $v$), so
it is 0-homogeneous. If it met infinitely many rows uncountably, Lemma 1 would give a 0-homogeneous set of type $`\omega_1\omega`$.

(B3) Let $`W'=\{u\in W: S^W(u)\text{ finite}\}`$. If $`W'`$ were $`\omega_1^2`$-like, then $`S^{W'}(u)\subseteq S^W(u)`$ would be
finite for all $`u\in W'`$, and Lemma 2 applied to $`W'`$ would give a contradiction. Since $`S^W(u)=S^W_1(u)\cup S^W_2(u)`$, every
$`u\notin W'`$ has $`S^W_i(u)`$ infinite for some $i$.

(B4) $Z$ is $`\omega_1\omega`$-like by definition, and it has no pair of colour $i$. A 0-homogeneous $`\omega_1\omega`$-like subset of
$Z$ is excluded by hypothesis, so colour $`3-i`$ on $Z$ is a triangle-free graph without independent $`\omega_1\omega`$-like sets.
Transported along an order isomorphism of an $`\omega_1\omega`$-subset as in Lemma 1, it witnesses
$`\omega_1\omega\not\to(\omega_1\omega,3)^2`$. For $`z\in Z`$, the set $`N_{3-i}(z)\cap Z`$ has no pair of colour $i$ and no pair of
colour $`3-i`$, so it is 0-homogeneous. By hypothesis and Lemma 1 it meets only finitely many rows uncountably. $\square$

### Proof of Proposition C

Write $`B_i(\gamma)`$ for the block of $`\mathfrak B_i`$ containing $\gamma$. Choose rows $`\gamma_\nu`$ ($`\nu<\omega_1`$)
recursively with $`\gamma_\nu\notin\bigcup_{\mu<\nu}\bigcup_{i\le k}B_i(\gamma_\mu)`$, which is possible because this union is
countable. Then each block of each $`\mathfrak B_i`$ contains at most one element of $`Q=\{\gamma_\nu:\nu<\omega_1\}`$, and any two
distinct rows of $Q$ lie in different blocks of every $`\mathfrak B_i`$.

(a) Let $`W=\bigcup_{\gamma\in Q}R_\gamma`$, an $`\omega_1^2`$-like set. Since there are only finitely many colours, for
$`u\in W`$ we have $`S^W(u)\subseteq\bigcup_{i\le k}(S_i(u)\cap Q)`$. Each $`S_i(u)\cap Q`$ is finite, because $`S_i(u)`$ is covered
by finitely many blocks and each block meets $Q$ in at most one point. Lemma 2 applies to $W$.

(b) For each $`\gamma\in Q`$ choose an uncountable 0-homogeneous $`I_\gamma\subseteq R_\gamma`$, as in Step 1 of the proof of
Lemma 2, and let $`W'=\bigcup_{\gamma\in Q}I_\gamma`$. Pairs inside one $`I_\gamma`$ have colour 0. A pair between different rows
of $Q$ joins different blocks of every $`\mathfrak B_i`$, so it cannot have a block-local colour. Hence on $`W'`$ only the colours
0 and $`i_0`$ occur, and colour $`i_0`$ is triangle-free. By Lemma 1, $`W'`$ contains a subset of type $`\omega_1^2`$, and
Corollary 1 (with $`i_0`$ renamed 1) gives a 0-homogeneous subset of type $`\omega_1\omega`$. $\square$

## Verification

The results are purely set-theoretic and no computation is involved, so there are no scripts. The proofs use only standard
theorems: the Erdős–Dushnik–Miller theorem $`\omega_1\to(\omega_1,\omega)^2`$, Ramsey's theorem, and the Δ-system lemma. Baumgartner's
$`\mathrm{MA}_{\aleph_1}`$ theorem is cited only for Corollary 4.

## Prior work and search

Searched on 2026-11-28:

* The erdosproblems.com thread for #1171 (cached copy). Its single comment, by lezhe on 5 Sep 2026, notes that the statement is
  not disprovable, by Baumgartner's MA result, and suggests the status "not disprovable". It reports no proof.
* The formal-conjectures entry `Erdos1171`: the main statement is `research open`, and `k_one` (Erdős–Hajnal) is `research solved`.
* Erdős–Hajnal 1974 (Tarski Symposium), p. 274: the $`\omega_1\cdot\alpha`$ theorem and the question about 4.
* Chen–Garti–Weinert (arXiv 1801.00238): survey of the CH, $`\mathfrak d`$, $`\mathfrak b`$ and $`\clubsuit`$ results and of the
  open questions 6.2–6.7 (for example, whether $`\omega_1^2\not\to(\omega_1\omega,4)^2`$ implies
  $`\omega_1\omega\not\to(\omega_1\omega,3)^2`$). It does not mention colourings with two triangle-free colours.
* M. Golshani, arXiv:2608.13213 (Aug 2026), on $`\mathrm{MA}`$ and $`\omega_1^2\to(\omega_1^2,3)^2`$: not about this problem.
* Web searches for the relation with two or more triangle-free colours found nothing. Komjáth's *The Erdős–Hajnal problem list*
  (Bull. Symb. Logic 2025) is paywalled and could not be checked.

That search did not find the resolution cited above.

## Remarks on CH constructions (heuristic, not claimed as theorems)

These notes record why the obvious CH constructions fail, to save time for anyone continuing.

* **The Erdős–Hajnal construction for $`\omega_1\omega\not\to(\omega_1\omega,3)^2`$** is a CH recursion: list all countable
  "traces" $`(A_\xi,X_\xi)`$. Each vertex $`(n,\beta)`$ picks one point from every earlier trace with $`\min A_\xi=n`$, always in a
  later row not adjacent to the earlier picks. It works because a vertex then has neighbours in later rows only one at a time,
  and has large neighbourhoods only in the finitely many earlier rows. On $`\omega_1^2`$ the set of earlier rows is infinite, so
  the forward neighbourhoods of picked points can swallow later traces. This is exactly the situation that (B3)/(B4) and Lemma 2
  say a counterexample must exhibit.
* **Splitting colours by a colouring of pairs of rows.** One can fix $`\chi:[\omega_1]^2\to m`$ and let colour $c$ live only on
  pairs of rows with $`\chi=c`$. By Ramsey's theorem it then suffices that colour $c$ kills every $`\omega_1\omega`$-like set on
  infinite $`\chi`$-$`c`$-homogeneous sets of rows. With the Erdős–Hajnal "minimum-row target" recursion this works for colour $c$
  if $\chi$ has no $c$-homogeneous set of type $`\omega+1`$. But $`\omega_1\to(\omega+1)^2_m`$ for every finite $m$, so this needs
  infinitely many colours. More generally, any scheme in which each row may be hit, in each colour, by only finitely many
  "target rows" fails: a free set for the resulting finite set mapping contains an infinite homogeneous set that nobody can kill.
  This is the mechanism of Lemma 2.
* **Half-graph schemes.** Give every row $t$ hitting sets $`D^c_t`$, and make every vertex $`(t,\beta)`$ $c$-adjacent exactly to the
  points put into $`D^c_t`$ before stage $\beta$. Then each colour is automatically triangle-free provided a point $y$ is put into
  $`D^c_t`$ only when $`y\notin N_c(D^c_t)`$ at that moment. Under CH bookkeeping, the only $`\omega_1\omega`$-like 0-homogeneous
  sets $H$ that survive are those in which every $`y\in H\setminus R_t`$ lies in $`\bigcap_c N_c(D^c_t)`$ for every row $t$ of $H$.
  Keeping such survivors away requires, in particular, that the families $`\{S'_1(u)\}`$ and $`\{S'_2(v)\}`$ be mutually almost
  disjoint, where $`S'_i(u)`$ is the set of rows in which $`N_i(u)`$ is co-countable. Indeed, if $`S'_1(u)\cap S'_2(v)`$ were
  infinite, then $`N_1(u)\cap N_2(v)`$ would be a 0-homogeneous $`\omega_1\omega`$-like set. A Sierpiński colouring of the rows
  (cliques for colour 1, anticliques for colour 2) achieves this disjointness. It reduces the problem to two one-colour tasks of
  the form "a triangle-free graph killing every $`\omega_1\omega`$-like set on infinite cliques of a given graph on the rows". We
  could not complete these tasks: every invariant we tried led to a matching argument producing an unkillable infinite clique.

## Former research directions

The ZFC theorem above rules out all the proposed counterexamples. The proposed equivalence also fails under CH, since the smaller ordinal relation fails there.

* **The case $k=2$ under CH (or ◇).** By Theorem A and Theorem B, a CH counterexample must be built from Erdős–Hajnal graphs for
  $`\omega_1\omega\not\to(\omega_1\omega,3)^2`$ sitting inside the colour-$`i`$ neighbourhoods. By (B3) they must be present
  robustly in every $`\omega_1^2`$-like subset, and by Proposition C they cannot be organised along any fixed partition of the rows
  into countable blocks. A negative answer for **any single** $k$, even a very large one, in some model would show the statement
  is independent of ZFC.
* **A ZFC proof for $k=2$** would have to show that the structure described in Theorem B is contradictory, using the interplay of
  the many Erdős–Hajnal graphs that live in different neighbourhoods. None of them can be ruled out individually, since each is
  consistent under CH.
* The natural equivalence to aim for is "$`\omega_1^2\to(\omega_1\omega,3,3)^2_3`$ if and only if $`\omega_1\omega\to(\omega_1\omega,3)^2`$".
  Theorem A gives the "if" direction.
