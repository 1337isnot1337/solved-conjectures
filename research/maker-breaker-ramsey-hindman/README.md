# Maker–Breaker games for Ramsey’s and Hindman’s theorems

Claude and Cinna Davis

We use $`\mathbb N=\{0,1,2,\dots\}`$, and $`[A]^{\le k}`$ is the set of all **nonempty** subsets of $`A`$ with at most $`k`$ elements. In the games below Maker and Breaker alternately claim finite nonempty subsets of $`\mathbb N`$ that nobody has claimed before. Maker wins if at the end she has claimed all sets of a certain kind. The outcome does not depend on who starts.

N. Bowler, M. Emde and F. Gut proved in *The* $`K^{\aleph_0}`$ *game: Vertex colouring* ([Mathematika 69 (2023), 584–599](https://doi.org/10.1112/mtk.12196), [arXiv 2011.09428](https://arxiv.org/abs/2011.09428)) that Maker can claim all edges of an infinite complete subgraph of $`K^{\aleph_0}`$. They asked:

> **Question 6.3.** Let $`H`$ be a complete infinite $`k`$-regular hypergraph. In the Maker–Breaker game on $`H`$ where it is Makers aim to have an isomorphic copy of $`H`$ be contained in $`G_M`$, is there a winning strategy for Maker?
>
> **Question 6.4.** Consider the Maker–Breaker game in which the players alternately claim finite subsets of $`\mathbb N`$ and it is Makers aim to claim an infinite set $`\mathcal F`$ of pairwise disjoint finite subsets of $`\mathbb N`$ as well as the union of every finite subset of $`\mathcal F`$. Is there a winning strategy for one of the players?

Here $`G_M`$ is the hypergraph of Maker’s edges, and the edges of $`H`$ are all $`k`$-element subsets of a countably infinite set. After Question 6.3 they mention the $`\le k`$-regular hypergraph and the infinite complete hypergraph as further cases. [Gut’s dissertation](https://ediss.sub.uni-hamburg.de/handle/ediss/10725) of 2024 repeats both questions as open problems (Questions 4.15 and 4.16).

**Theorem 1.** Let $`k,b\ge1`$. Suppose that Breaker claims up to $`b`$ sets in each of his turns. Then Maker has a strategy, described explicitly in Section 1, such that after $`\omega`$ turns there is an infinite set $`A\subset\mathbb N`$ for which she has claimed all sets in $`[A]^{\le k}`$.

So Maker wins on the $`\le k`$-regular hypergraph, and **the answer to Question 6.3 is yes** for every $`k`$. In the game of Question 6.3 only sets with exactly $`k`$ elements can be claimed. There Maker follows the same strategy and imagines the claims of smaller sets, without answers by Breaker. She has to imagine only finitely many claims before each real one, because the theorem holds for every infinite sequence of claims that the strategy can produce, see (P2) below.

**Theorem 2.** Breaker has a strategy such that at the end there is no infinite set $`A\subset\mathbb N`$ for which Maker has claimed all nonempty finite subsets of $`A`$.

**Theorem 3** (ZFC). Maker has a winning strategy in the game of Question 6.4. She wins after $`\omega`$ turns.

So **the answer to Question 6.4 is yes, for Maker**. The empty set plays no role. If one wants the union of the empty subset of $`\mathcal F`$ as well, then Maker needs to claim $`\varnothing`$ in the first turn. The proof of Theorem 3 uses Borel determinacy and does not give an explicit strategy.

The map $`e\mapsto\sum_{i\in e}2^i`$ is a bijection from the finite nonempty subsets of $`\mathbb N`$ to the positive integers, and it maps disjoint unions to sums. So Theorem 3 implies:

**Corollary.** If two players alternately claim positive integers, then Maker has a strategy to claim all sums of finitely many different elements of some infinite set.

## 1. Proof of Theorem 1

We fix $`b`$ and define for each $`k\ge1`$ an auxiliary game $`\Gamma_k`$. In this game a list of *given* vertices $`u_0\lt u_1\lt\cdots`$ in $`\mathbb N`$ grows. At any time the board consists of the nonempty sets of at most $`k`$ given vertices. In each step Maker does one of the following.

- She *calls* for a new vertex. Then she is given a vertex $`u`$ which is greater than all given vertices, such that

  **(S)** no set containing $`u`$ is claimed at this time.
- She claims a set of the board which is not claimed. Then Breaker claims at most $`b`$ sets of the board which are not claimed.

The *record* of a play is the sequence of the sets that Maker has claimed so far. We define a strategy $`\tau_k`$ for Maker in $`\Gamma_k`$ with the following two properties.

- **(P1)** After each call, when $`u`$ is given, she claims $`\{u\}`$ in the next step.
- **(P2)** Let $`r=(e_0,e_1,\dots)`$ be an infinite sequence such that every finite initial segment of $`r`$ is the record of a play with $`\tau_k`$. Then there is an infinite set $`A`$ such that all sets in $`[A]^{\le k}`$ occur in $`r`$.

In (P2) different initial segments may come from different plays.

Theorem 1 follows from this. In the real game Maker follows $`\tau_k`$. When she has to call, she chooses for $`u`$ a number which is greater than all elements of all sets claimed so far. Then (S) is true. Claims of Breaker that contain a vertex which is not given are ignored in $`\Gamma_k`$, and by (S) such a vertex will never be given. After $`\omega`$ turns the sequence of all sets claimed by Maker is as in (P2). If only sets with $`k`$ elements can be claimed, then her claims of smaller sets are made in $`\Gamma_k`$ only, and Breaker does not answer them. By (P2) no infinite sequence of claims contains only finitely many sets with $`k`$ elements. So she always reaches her next real claim after finitely many steps.

*The strategy* $`\tau_1`$. She calls and claims $`\{u\}`$, again and again. (P1) and (P2) are clear.

*The strategy* $`\tau_k`$ *for* $`k\ge2`$. She repeats the following. She calls for a vertex $`w`$ and claims $`\{w\}`$. Then she *processes* $`w`$. This means that she claims sets $`\{w\}\cup y`$ with $`y`$ from a virtual play of $`\Gamma_{k-1}`$ in which she follows $`\tau_{k-1}`$. In this virtual play claiming $`y`$ stands for claiming $`\{w\}\cup y`$, and Breaker’s virtual claims are the sets $`y`$ of the virtual board for which he claims $`\{w\}\cup y`$. If $`\tau_{k-1}`$ calls for a new vertex, let $`\rho`$ be the record of the virtual play at this time. Then she looks for a vertex $`u\lt w`$ given earlier in $`\Gamma_k`$ such that

- (a) $`\rho`$ is an initial segment of the record of the virtual play for $`u`$,
- (b) $`u`$ is greater than all vertices in the sets of $`\rho`$,
- (c) no set containing both $`u`$ and $`w`$ is claimed.

The least such $`u`$ is given in the virtual play. If there is none, then the processing of $`w`$ is finished, and she calls for the next vertex in $`\Gamma_k`$.

By (c) the condition (S) is satisfied in the virtual play. When $`w`$ is given, no set containing $`w`$ is claimed. In his answer to the claim $`\{w\}`$ Breaker may claim sets $`\{w\}\cup y`$ before the virtual play begins, but by (c) the vertices of these sets $`y`$ will not be given in the virtual play. The processing of $`w`$ takes only finitely many steps, because it uses only the finitely many vertices less than $`w`$. So $`\tau_k`$ is well defined, and it has the property (P1).

*Proof of (P2) for* $`k\ge2`$. We assume (P2) for $`k-1`$. Let $`r`$ be as in (P2). The vertices given in $`r`$ are the $`w`$ for which $`\{w\}`$ occurs in $`r`$. There are infinitely many, because the processing of each vertex is finite. Let $`h(w)`$ be the record of the whole virtual play for $`w`$. It can be read off from $`r`$. For a finite sequence $`\rho`$ let $`W(\rho)`$ be the set of all vertices $`w`$ given in $`r`$ for which $`\rho`$ is an initial segment of $`h(w)`$. So $`W(\varnothing)`$ is infinite.

**(1)** *If $`W(\rho)`$ is infinite, then there is a set $`y`$ such that $`W(\rho^\frown y)`$ is infinite.*

Consider $`w\in W(\rho)`$ and a play whose record is an initial segment of $`r`$ and contains the whole processing of $`w`$. Let $`n`$ be the length of $`\rho`$. After $`\rho`$ the strategy $`\tau_{k-1}`$ has two possibilities in the virtual play for $`w`$.

It can claim a set $`y`$ of vertices that occur in $`\rho`$. There are only finitely many such sets.

It can call for a new vertex. At this time Maker has made $`n+1`$ claims since $`w`$ was given, and before that no set containing $`w`$ was claimed. So Breaker has claimed at most $`b(n+1)`$ sets containing $`w`$. Each of them contains at most $`k-1`$ other vertices. Maker’s sets containing $`w`$ have no other vertices than $`w`$ and those in $`\rho`$. So at most $`m=b(n+1)(k-1)`$ vertices $`u`$ satisfy (b) but not (c). Let $`U`$ be the set of the first $`m+1`$ elements of $`W(\rho)`$ which satisfy (b). If $`w`$ is greater than all elements of $`U`$, then a vertex is given, and it is in $`U`$. Its set $`y=\{u\}`$ is claimed next by (P1).

So for all but finitely many $`w\in W(\rho)`$ the sequence $`h(w)`$ extends $`\rho^\frown y`$ for one of finitely many sets $`y`$. This proves (1).

By (1) there is an infinite sequence $`r'=(y_0,y_1,\dots)`$ such that $`W(\rho)`$ is infinite for each finite initial segment $`\rho`$ of $`r'`$. Each such $`\rho`$ is the record of a play with $`\tau_{k-1}`$, namely of a virtual play. By (P2) for $`k-1`$ there is an infinite set $`A'`$ such that all sets in $`[A']^{\le k-1}`$ occur in $`r'`$. Choose elements $`a_0\lt a_1\lt\cdots`$ of $`A'`$ such that all sets in $`[\{a_0,\dots,a_{i-1}\}]^{\le k-1}`$ occur in $`r'`$ before $`\{a_i\}`$. This is possible, because these are finitely many sets, and the sets $`\{a\}`$ with $`a\in A'`$ occur at infinitely many places, in increasing order.

Let $`A=\{a_i:i\in\mathbb N\}`$ and $`e\in[A]^{\le k}`$. We show that $`e`$ occurs in $`r`$. Let $`a=\max e`$, and let $`\rho`$ be the part of $`r'`$ before $`\{a\}`$. There is a virtual play in which $`a`$ was given after the record $`\rho`$. So $`a`$ is a vertex given in $`r`$, and $`\{a\}`$ occurs in $`r`$. By (a) the sequence $`\rho`$ is an initial segment of $`h(a)`$. If $`e\ne\{a\}`$, then $`y=e\setminus\{a\}`$ is in $`[A]^{\le k-1}`$, and it occurs in $`\rho`$ by the choice of the $`a_i`$. So $`y`$ occurs in $`h(a)`$, which means that $`\{a\}\cup y=e`$ occurs in $`r`$. $`\square`$

For $`k=2`$ this strategy is similar to that of Bowler, Emde and Gut.

## 2. Proof of Theorem 2

If $`e`$ is a finite nonempty set of positive integers with $`|e|\lt\min e`$, let $`e^+=e\cup\{|e|\}`$. Then $`|e^+|=\min e^++1`$, and $`e=e^+\setminus\{\min e^+\}`$. So the pairs $`\{e,e^+\}`$ are pairwise disjoint. Whenever Maker claims a set from one of these pairs, Breaker claims the other one if it is free. So Maker never owns both sets of a pair.

Let $`A\subset\mathbb N`$ be infinite. Choose $`a\in A`$ with $`a\ge1`$ and a set $`e\subset A`$ with $`a`$ elements which are all greater than $`a`$. Then $`e`$ and $`e^+=e\cup\{a\}`$ are nonempty finite subsets of $`A`$, and Maker has not claimed both. $`\square`$

## 3. Proof of Theorem 3

For $`n\ge1`$ let $`D_n`$ be the set of all $`e\subset\{0,\dots,n\}`$ with $`\max e=n`$. It has $`2^n`$ elements, an even number. Let $`X=\bigcup_{n\ge1}D_n`$. This is the set of all finite nonempty subsets of $`\mathbb N`$ except $`\{0\}`$. For a set $`\mathcal F`$ of pairwise disjoint finite nonempty sets let $`\mathrm{FU}(\mathcal F)`$ be the set of all unions of finitely many, but at least one, elements of $`\mathcal F`$.

**The phase game.** Let $`\mathcal C`$ be a set of subsets of $`X`$. The game $`P(\mathcal C)`$ has phases $`n=1,2,\dots`$. In phase $`n`$ the players alternately claim elements of $`D_n`$ until all of them are claimed. Maker begins each phase. So each player gets half of $`D_n`$. Let $`M\subset X`$ be the set of all elements claimed by Maker at the end. Then $`X\setminus M`$ is the set of all elements claimed by Breaker. Maker wins if $`M\in\mathcal C`$.

**Lemma 1.** Let $`\mathcal C`$ be a Borel subset of the space $`2^X`$ such that $`M\in\mathcal C`$ or $`X\setminus M\in\mathcal C`$ for every $`M\subset X`$. Then Maker has a winning strategy in $`P(\mathcal C)`$.

*Proof.* The set $`M`$ is a continuous function of the play. So the set of all plays which Maker wins is Borel, and by [Martin’s theorem](https://doi.org/10.2307/1971035) one of the players has a winning strategy. Suppose that Breaker has a winning strategy $`\sigma`$. We describe a strategy for Maker which uses $`\sigma`$. She imagines a play of $`P(\mathcal C)`$ in which the real Breaker is the first player and she is the second player, who follows $`\sigma`$.

In each phase $`n`$ she first claims any element $`e`$ of $`D_n`$. It is her *reserve*. In the imagined play the reserve is regarded as not claimed. When Breaker claims $`f`$, the first player claims $`f`$ in the imagined play, and $`\sigma`$ gives an answer $`g`$. If $`g`$ is not the reserve, she claims $`g`$. If $`g`$ is the reserve, then she already owns it, and she claims any free element of $`D_n`$, which is her new reserve. If there is no free element, then the phase is over. The number of elements of $`D_n`$ is even. So after the last claim of Breaker only the reserve is left in the imagined play, and this is the last answer of $`\sigma`$ in the phase.

At the end of each phase the second player of the imagined play owns the same elements of $`D_n`$ as Maker in the real play. So the first player of the imagined play owns $`X\setminus M`$ at the end. As $`\sigma`$ is a winning strategy, $`X\setminus M\notin\mathcal C`$. Hence $`M\in\mathcal C`$. So Maker has a winning strategy too. This is a contradiction. $`\square`$

**Lemma 2.** There is a Borel set $`\mathcal C\subset2^X`$ with the following properties. If $`M\in\mathcal C`$, then $`M`$ contains $`\mathrm{FU}(\mathcal F)`$ for some infinite set $`\mathcal F`$ of pairwise disjoint sets. For every $`M\subset X`$ we have $`M\in\mathcal C`$ or $`X\setminus M\in\mathcal C`$.

*Proof.* Without the word “Borel” this is Hindman’s theorem. We use that this theorem has proofs in which the set $`\mathcal F`$ is constructed from the colouring by iterated Turing jumps. We identify $`X`$ with $`\mathbb N`$ by a computable bijection. Let $`M^{(\omega j)}`$ be the $`j`$-fold iterate of the $`\omega`$-jump on $`M`$. For $`M\subset X`$ let $`\mathcal S_M`$ be the set of all $`Y\subset\mathbb N`$ which are computable from $`M^{(\omega j)}`$ for some $`j\in\mathbb N`$. If $`Y,Z\in\mathcal S_M`$, then the $`\omega`$-jump of $`Y\oplus Z`$ and everything computable from it are in $`\mathcal S_M`$. So $`\mathcal S_M`$ is the second order part of an $`\omega`$-model of the system $`\mathsf{ACA}_0^+`$. The finite unions theorem is provable in this system by [Blass, Hirst and Simpson](https://doi.org/10.1090/conm/065/891245), see also Theorem 2.8 of [Towsner](https://arxiv.org/pdf/0906.3885#page=4). We apply it in the model to the 2-colouring of the finite nonempty sets given by $`M`$, with any colour for $`\{0\}`$. There is an infinite set $`\mathcal F\in\mathcal S_M`$ of pairwise disjoint finite nonempty sets such that all elements of $`\mathrm{FU}(\mathcal F)`$ have the same colour. We remove from $`\mathcal F`$ the set which contains $`0`$, if there is one. Then $`\mathrm{FU}(\mathcal F)\subset M`$ or $`\mathrm{FU}(\mathcal F)\subset X\setminus M`$.

Let $`\mathcal C`$ be the set of all $`M\subset X`$ for which there is such an $`\mathcal F\in\mathcal S_M`$ with $`\mathrm{FU}(\mathcal F)\subset M`$. As $`\mathcal S_M=\mathcal S_{X\setminus M}`$, the two properties are true. The maps $`M\mapsto M^{(\omega j)}`$ are Borel. So $`\mathcal C`$ is a union of countably many Borel sets, one for each $`j`$ and each program which computes $`\mathcal F`$ from $`M^{(\omega j)}`$. $`\square`$

**End of the proof.** Let $`\mathcal C`$ be as in Lemma 2, and let $`\rho`$ be a winning strategy for Maker in $`P(\mathcal C)`$ by Lemma 1. In the real game Maker chooses numbers $`a_0\lt a_1\lt a_2\lt\cdots`$ and plays the phase game on their subsets. For $`e\in X`$ let $`\varphi(e)=\{a_i:i\in e\}`$, which is defined as soon as $`a_0,\dots,a_{\max e}`$ are chosen.

When phase $`n`$ begins, she chooses $`a_n`$ greater than $`a_{n-1}`$ and greater than all elements of all sets claimed so far. (At the beginning of phase $`1`$ she chooses $`a_0`$ and $`a_1`$ in this way.) All sets $`\varphi(e)`$ with $`e\in D_n`$ contain $`a_n`$. So none of them is claimed at this time. If Breaker starts the real game, then she begins phase $`1`$ after his first claim. In the phase she claims $`\varphi(g)`$ when $`\rho`$ claims $`g`$. If Breaker claims a set $`\varphi(f)`$ where $`f\in D_n`$ is not claimed in the phase game, then Breaker claims $`f`$ in the phase game. If he claims anything else, then Breaker claims any free element of $`D_n`$ in the phase game. So at every time in phase $`n`$, if $`e\in D_n`$ is free in the phase game, then $`\varphi(e)`$ is free in the real game. Therefore Maker can always make her claims. Each phase takes finitely many turns.

After $`\omega`$ turns let $`M`$ be the set of all elements of $`X`$ which she has claimed in the phase game. As $`\rho`$ is a winning strategy, $`M\in\mathcal C`$. So there is an infinite set $`\mathcal F`$ of pairwise disjoint sets with $`\mathrm{FU}(\mathcal F)\subset M`$. The sets $`\varphi(x)`$ with $`x\in\mathcal F`$ are pairwise disjoint, and Maker has claimed all unions of finitely many of them, because $`\varphi(x_1)\cup\dots\cup\varphi(x_l)=\varphi(x_1\cup\dots\cup x_l)`$. $`\square`$

## 4. Remarks

- The proof of Theorem 3 works for other theorems on 2-colourings of the finite subsets of $`\mathbb N`$, if a homogeneous object can be found in a Borel way. For Ramsey’s theorem it gives Question 6.3 again, but no explicit strategy and nothing on the $`\le k`$-regular hypergraph. In that case one adds a dummy element to $`D_n`$ if the number of $`k`$-element sets with maximum $`n`$ is odd. When a strategy tells Maker to claim the dummy element, she claims any other free set in the real game.
- There is no such principle without the condition on Borel sets. Let $`U`$ be a nonprincipal ultrafilter on a countable set $`X`$. For every $`M\subset X`$ one of the sets $`M`$ and $`X\setminus M`$ is in $`U`$. Suppose that Maker had a strategy to claim a set in $`U`$. Then Breaker could follow the same strategy from his first turn on, as if Maker had not claimed her first element $`x`$. If the strategy tells him to claim $`x`$ or an element that he already owns, then he claims any free element and continues as if he had claimed the one he was told to. At the end he owns all elements given by the strategy with the possible exception of $`x`$. They form a set in $`U`$, because $`U`$ is nonprincipal. So the players would own two disjoint sets in $`U`$.
- We do not know an explicit strategy for Theorem 3. We also do not know who wins if Breaker may claim two sets in each turn.
