# Maker–Breaker games on uncountable complete graphs

Claude and Cinna Davis

For graphs $`G`$ and $`H`$ the game $`\mathrm{MB}(G,H)`$ is played in turns indexed by ordinals. In each turn first Maker and then Breaker claims an edge of $`G`$ that nobody has claimed before. The game ends when all edges are claimed. Maker wins if the graph of her edges has a subgraph isomorphic to $`H`$. Let $`K_\kappa`$ be the complete graph with vertex set $`\kappa`$, and let $`K_{\omega,\kappa}`$ be the complete bipartite graph with sides $`\omega`$ and $`\kappa`$. In $`\mathrm{MB}(K_{\omega_1},K_{\mathrm{club}})`$ Maker wins if there is a closed unbounded set $`C\subset\omega_1`$ such that she has claimed all edges $`\{\delta,\gamma\}`$ with $`\delta,\gamma\in C`$.

These games were studied by N. Bowler, F. Gut, A. Joó and M. Pitz in their paper *Maker–Breaker games on* $`K_{\omega_1}`$ *and* $`K_{\omega,\omega_1}`$ ([J. Symb. Logic 88 (2023), 697–703](https://doi.org/10.1017/jsl.2022.49), [arXiv 2201.08681](https://arxiv.org/abs/2201.08681)). They show that Breaker wins the games $`\mathrm{MB}(K_{\omega,\omega_1},K_{\omega,\omega_1})`$, $`\mathrm{MB}(K_{\omega_1},K_{\omega_1})`$ and $`\mathrm{MB}(K_{\omega_1},K_{\mathrm{club}})`$ under ZFC and the continuum hypothesis. Maker wins the first game if $`\omega_1\lt\mathfrak p`$. Under ZF+DC+AD Maker wins the second game, and Breaker has no winning strategy in the third. They ask four questions.

> **Question 1.5.** Is it consistent with ZFC that neither Maker nor Breaker has a winning strategy in the game $`\mathrm{MB}(K_{\omega,\omega_1},K_{\omega,\omega_1})`$?
>
> **Question 1.6.** Does Breaker have a winning strategy in $`\mathrm{MB}(K_{\omega_1},K_{\omega_1})`$ under ZFC?
>
> **Question 1.7.** Does Maker have a winning strategy in $`\mathrm{MB}(K_{\omega_1},K_{\mathrm{club}})`$ under ZF+DC+AD?
>
> **Question 3.4.** Is it consistent with ZFC+$`\aleph_\omega\lt2^{\aleph_0}`$ that Maker has a winning strategy in the game $`\mathrm{MB}(K_{\omega,\omega_\omega},K_{\omega,\omega_\omega})`$?

Games on complete graphs were studied much earlier as *Ramsey games*. J. E. Baumgartner, F. Galvin, R. Laver and R. McKenzie introduced them in 1973 (*Game theoretic versions of partition relations*, Colloq. Math. Soc. János Bolyai 10, 131–135). In the game $`R(\kappa,2,\beta)`$ of A. Hajnal and Zs. Nagy (*Ramsey games*, [Trans. Amer. Math. Soc. 284 (1984), 815–827](https://doi.org/10.1090/S0002-9947-1984-0743746-3)) White and Black claim pairs of ordinals less than $`\kappa`$ in the same way as Maker and Breaker, and White wins if she has claimed all pairs from a set of order type $`\beta`$. So $`R(\kappa,2,\omega_1)`$ is the game $`\mathrm{MB}(K_\kappa,K_{\omega_1})`$. Their Theorem 1 says that Black wins $`R(\lambda^+,2,\lambda^+)`$ if $`2^\lambda=\lambda^+`$. For $`\lambda=\omega`$ this is the result on $`\mathrm{MB}(K_{\omega_1},K_{\omega_1})`$ under the continuum hypothesis. Then they ask:

> **Problem 1** (Hajnal and Nagy). Is it a theorem of ZFC that Black wins $`R(2^{\aleph_0},2,\aleph_1)`$?

We answer all five questions. The answers to Questions 1.5, 1.6, 1.7 and 3.4 are yes, no, yes and yes, and the answer to Problem 1 is no.

An ultrafilter $`U`$ on an uncountable cardinal $`\kappa`$ is *normal* if it is $`\kappa`$-complete, contains no singleton, and contains the diagonal intersection $`\{\gamma\lt\kappa:\gamma\in X_\delta\text{ for all }\delta\lt\gamma\}`$ of every sequence $`(X_\delta)_{\delta\lt\kappa}`$ of its elements.

**Theorem 1** (ZF). Let $`\kappa`$ be an uncountable cardinal. Maker has a strategy in the game with board $`K_\kappa`$ such that at the end of every play the following holds. For every normal ultrafilter $`U`$ on $`\kappa`$ there is $`A\in U`$ such that Maker has claimed all edges $`\{\delta,\gamma\}`$ with $`\delta,\gamma\in A`$.

Under ZF+DC+AD the closed unbounded subsets of $`\omega_1`$ generate a normal ultrafilter. This goes back to Solovay, see Theorem 28.2 and its proof in Kanamori's *The Higher Infinite* and [Proposition 4.5](https://arxiv.org/abs/1601.05454) of Dorais and Hathaway. So the strategy of Theorem 1 is a winning strategy for Maker in $`\mathrm{MB}(K_{\omega_1},K_{\mathrm{club}})`$, and **the answer to Question 1.7 is yes**.

For measurable cardinals $`\kappa`$ in ZFC a stronger theorem is known. Nagy proved that White even gets all finite subsets of a set $`A\in U`$, and P. Komjáth gave a simple strategy for this (*A simple strategy for the Ramsey-game*, [Studia Sci. Math. Hungar. 19 (1984), 231–232](https://real-j.mtak.hu/5485/)). Our strategy is similar to his. In step $`\omega^{\gamma}+\omega^{\delta}`$ with $`\delta\lt\gamma`$ his White claims the pair $`\{\delta,\gamma\}`$. His proof uses closed unbounded subsets of regular uncountable cardinals $`\gamma\lt\kappa`$. There are none if $`\kappa=\omega_1`$, so the proof below is different.

**Theorem 2** (ZFC). The Proper Forcing Axiom implies that Breaker has no winning strategy in $`\mathrm{MB}(K_{\omega_1},K_{\omega_1})`$.

**Theorem 3.** If ZFC is consistent with the existence of an inaccessible cardinal, then it is consistent with ZFC that Breaker has no winning strategy in $`\mathrm{MB}(K_{\omega_1},K_{\omega_1})`$.

So **the answer to Question 1.6 is no**. Together with the result for the continuum hypothesis, the existence of a winning strategy for Breaker is independent of ZFC. A larger board does not help Breaker:

**Lemma 0** (ZFC). Let $`\kappa\ge\omega_1`$. If Breaker has a winning strategy in $`\mathrm{MB}(K_\kappa,K_{\omega_1})`$, then he has one in $`\mathrm{MB}(K_{\omega_1},K_{\omega_1})`$.

*Proof.* Let $`\sigma`$ be a winning strategy for Breaker on $`K_\kappa`$. In the game on $`K_{\omega_1}`$ he imagines a play on $`K_\kappa`$ in which he follows $`\sigma`$. Maker makes the same claims in both plays. If $`\sigma`$ tells him to claim an edge of $`K_{\omega_1}`$ that he does not own yet, he claims it. Otherwise he claims any free edge of $`K_{\omega_1}`$, and this claim does not take place in the imagined play. So at any time every edge of $`K_{\omega_1}`$ that is claimed in the imagined play has the same owner in the real play, and Maker can always make her claims in the imagined play. When the real play is over, the imagined play is continued in any way. Maker has no uncountable complete subgraph in the imagined play. As all her real edges are among her imagined edges, she has none in the real play. $`\square`$

With $`\kappa=2^{\aleph_0}`$ we see that in the situation of Theorem 2 or Theorem 3 Black does not win $`R(2^{\aleph_0},2,\aleph_1)`$. So **the answer to Problem 1 is no**.

Recall that a set $`P\subset\omega`$ is a *pseudo-intersection* of a family of subsets of $`\omega`$ if $`P\setminus X`$ is finite for all $`X`$ in the family. We write $`P\subset^*X`$ if $`P\setminus X`$ is finite. A family has the *strong finite intersection property* if all intersections of finitely many of its members are infinite. The cardinal $`\mathfrak p`$ is the least size of a family with this property which has no infinite pseudo-intersection. For a cardinal $`\kappa`$ let $`V[(r_\xi)_{\xi\lt\kappa}]`$ be the extension of $`V`$ by $`\kappa`$ random reals, that is, by the measure algebra of $`2^{\kappa\times\omega}`$.

**Theorem 4** (ZFC). Let $`\kappa\ge\omega_1`$.

- (a) In $`V[(r_\xi)_{\xi\lt\kappa}]`$ Maker has no winning strategy in $`\mathrm{MB}(K_{\omega,\omega_1},K_{\omega,\omega_1})`$.
- (b) If $`\omega_1\lt\mathfrak p`$ holds in $`V`$, then in $`V[(r_\xi)_{\xi\lt\kappa}]`$ Breaker has no winning strategy in $`\mathrm{MB}(K_{\omega,\omega_1},K_{\omega,\omega_1})`$.

It is consistent relative to ZFC that $`\omega_1\lt\mathfrak p`$, for example under Martin's axiom and the negation of the continuum hypothesis. If we add $`\omega_1`$ random reals to such a model, then neither player has a winning strategy. So **the answer to Question 1.5 is yes**.

**Theorem 5** (ZFC). Let $`\kappa`$ be an uncountable cardinal of countable cofinality with $`\kappa\lt\mathfrak p`$. Then Maker has a winning strategy in $`\mathrm{MB}(K_{\omega,\kappa},K_{\omega,\kappa})`$.

Martin's axiom implies $`\mathfrak p=2^{\aleph_0}`$, and it is consistent with $`2^{\aleph_0}=\aleph_{\omega+1}`$. So **the answer to Question 3.4 is yes**. For uncountable cofinality the statement of Theorem 5 is Remark 3.2 of the paper.

## 1. Proof of Theorem 1

We work in ZF. An ordinal $`\gamma\gt0`$ is *indecomposable* if $`\gamma=\omega^a`$ for some ordinal $`a`$. If $`\gamma=\omega^a`$ and $`\delta\lt\gamma`$, then $`\gamma\le\gamma+\delta\lt\omega^{a+1}`$. So $`\gamma`$ is the largest indecomposable ordinal $`\le\gamma+\delta`$, and the ordinal $`\gamma+\delta`$ determines $`\gamma`$ and $`\delta`$.

**The strategy.** Before every turn with index less than $`\kappa`$ fewer than $`\kappa`$ edges are claimed. So the game lasts at least $`\kappa`$ turns. Consider turn $`\omega\cdot\beta`$, where $`\beta=\gamma+\delta\lt\kappa`$ with $`\gamma`$ indecomposable and $`\delta\lt\gamma`$. If the edge $`\{\delta,\gamma\}`$ is not claimed, Maker claims it. In all other cases and in all other turns she claims the least unclaimed edge in a fixed well-order of the edges.

Let a play be given in which Maker follows this strategy, and let $`U`$ be a normal ultrafilter on $`\kappa`$. We use the following standard facts.

- (a) *If $`X\in U`$ and $`f:X\to\kappa`$ satisfies $`f(\gamma)\lt\gamma`$ for all $`\gamma\in X`$, then $`f`$ is constant on a set in $`U`$.* Otherwise all sets $`X_\nu=\{\gamma\in X:f(\gamma)\ne\nu\}`$ are in $`U`$. Their diagonal intersection contains some $`\gamma\in X`$, and $`\nu=f(\gamma)`$ gives a contradiction.
- (b) *Every closed unbounded set $`C\subset\kappa`$ is in $`U`$.* Otherwise $`\gamma\mapsto\sup(C\cap\gamma)`$ is defined on a set in $`U`$ of ordinals $`\gamma\gt\min C`$ with $`\gamma\notin C`$, and its values are less than $`\gamma`$. By (a) it is constant on a set in $`U`$. This set is bounded by the next element of $`C`$. But $`U`$ is $`\kappa`$-complete and contains no singleton, so it contains no bounded set.
- (c) *There is $`A\in U`$ such that all edges between vertices of $`A`$ belong to the same player.* For $`\delta\lt\kappa`$ one player, say $`i_\delta`$, owns the edge $`\{\delta,\gamma\}`$ for all $`\gamma`$ in a set $`X_\delta\in U`$ of ordinals $`\gamma\gt\delta`$, and $`i_\delta`$ is unique. Take $`X_\delta`$ as large as possible. There is a player $`i`$ with $`Y=\{\delta:i_\delta=i\}\in U`$. Let $`A`$ be the intersection of $`Y`$ with the diagonal intersection of the sets $`X_\delta`$.

By (b) we may assume that all elements of the set $`A`$ in (c) are indecomposable. Suppose that all edges between vertices of $`A`$ belong to Breaker. Let $`t(\delta,\gamma)`$ be the index of the turn in which he claims $`\{\delta,\gamma\}`$, for $`\delta\lt\gamma`$ in $`A`$. The function $`t`$ is injective. In turn $`\omega\cdot(\gamma+\delta)`$ Maker did not claim $`\{\delta,\gamma\}`$, so this edge was claimed before. Hence

```math
 t(\delta,\gamma)=\omega\cdot b+n\quad\text{with } b\lt\gamma+\delta,\ n\lt\omega .
```

Fix $`\delta\in A`$. The set $`\{\gamma\in A:\gamma\gt\delta\}`$ is in $`U`$. It is the union of the set $`D`$ of all $`\gamma`$ with $`b\lt\gamma`$ and the sets $`D_{\xi,n}`$ of all $`\gamma`$ with $`t(\delta,\gamma)=\omega\cdot(\gamma+\xi)+n`$, where $`\xi\lt\delta`$ and $`n\lt\omega`$. If $`D\in U`$, then by (a) and by completeness $`b`$ and $`n`$ are constant for all $`\gamma`$ in a set in $`U`$. This is impossible because $`t`$ is injective. By completeness one of the sets $`D_{\xi,n}`$ is in $`U`$. It is unique. So for every $`\delta\in A`$ there are unique $`\xi_\delta\lt\delta`$ and $`n_\delta\lt\omega`$ with

```math
 A_\delta=\{\gamma\in A:\gamma\gt\delta,\ t(\delta,\gamma)=\omega\cdot(\gamma+\xi_\delta)+n_\delta\}\in U .
```

By (a) and by completeness there are different $`\delta,\delta'\in A`$ with $`\xi_\delta=\xi_{\delta'}`$ and $`n_\delta=n_{\delta'}`$. Let $`\gamma\in A_\delta\cap A_{\delta'}`$. Then $`t(\delta,\gamma)=t(\delta',\gamma)`$, which is a contradiction. So all edges between vertices of $`A`$ belong to Maker. $`\square`$

## 2. Proof of Theorem 2

We work in ZFC. Let $`\sigma`$ be a strategy for Breaker in the game with board $`K_{\omega_1}`$. We only use $`\sigma`$ at positions after countably many turns. A *play* of length $`\ell\le\omega_1`$ is a sequence of $`\omega\cdot\ell`$ turns in which Breaker follows $`\sigma`$. We construct a proper forcing $`\mathbb P=\mathbb P(\sigma)`$ that adds a play of length $`\omega_1`$ and an uncountable complete subgraph of Maker's graph.

### 2.1. The plays

Let $`h`$ be a play of length $`\ell`$. For $`\alpha\lt\ell`$ let $`v_\alpha`$ be the least ordinal that is greater than all $`v_\beta`$ with $`\beta\lt\alpha`$ and all vertices of edges claimed in the first $`\omega\cdot\alpha`$ turns. Let $`N_\alpha`$ be the set of all $`\beta\lt\alpha`$ such that Maker claims $`\{v_\beta,v_\alpha\}`$ in one of the turns $`\omega\cdot\alpha+n`$, $`n\lt\omega`$.

Let $`\mathbb P_0`$ be the set of all $`r=(h,\Delta,(\mathcal X_\delta)_{\delta\in\Delta})`$ such that $`h`$ is a play of countable length $`\ell_r=\ell`$, $`\Delta`$ is a set of limit ordinals $`\delta`$ with $`0\lt\delta\le\ell`$, each $`\mathcal X_\delta`$ is a countable set of infinite subsets of $`\delta`$, and

- (1) if $`\delta\in\Delta`$, $`X\in\mathcal X_\delta`$ and $`w\subset\ell\setminus\delta`$ is finite, then $`X\cap\bigcap_{\alpha\in w}N_\alpha`$ is infinite.

We write $`r'\le r`$ if $`\ell_r\le\ell_{r'}`$, the play of $`r`$ is an initial segment of the play of $`r'`$, $`\Delta_r=\Delta_{r'}\cap(\ell_r+1)`$, and both conditions have the same $`\mathcal X_\delta`$ for $`\delta\in\Delta_r`$. So for every $`r'`$ and every $`\ell\le\ell_{r'}`$ there is exactly one $`r\ge r'`$ with $`\ell_r=\ell`$. In particular

- (2) if $`s,s'\ge r`$ and $`\ell_s\le\ell_{s'}`$, then $`s'\le s`$.

**Lemma 1.** (a) Every $`r\in\mathbb P_0`$ has an extension of length $`\ell_r+1`$.

(b) Let $`r_0\ge r_1\ge\cdots`$ be in $`\mathbb P_0`$ with strictly increasing lengths, let $`\ell`$ be the supremum of the lengths, and let $`\mathcal Y`$ be a countable set of infinite subsets of $`\ell`$. Then there is $`r\in\mathbb P_0`$ of length $`\ell`$ with $`r\le r_n`$ for all $`n`$, $`\ell\in\Delta_r`$ and $`\mathcal X_\ell=\mathcal Y`$.

*Proof.* (a) Let $`\ell=\ell_r`$. The sets $`X\cap\bigcap_{\alpha\in w}N_\alpha`$ in (1), including those with $`w=\varnothing`$, are countably many infinite subsets of $`\ell`$. Let $`Y_0,Y_1,\dots`$ be a list in which each of them appears infinitely often. No edge at $`v_\ell`$ is claimed in the first $`\omega\cdot\ell`$ turns. So in turn $`\omega\cdot\ell+n`$ there is $`\beta\in Y_n`$ such that $`\{v_\beta,v_\ell\}`$ is not claimed, and Maker claims such an edge. (If there are no such sets, she claims any edges.) Then $`N_\ell`$ has infinite intersection with each of these sets, and (1) holds for finite sets $`w\subset(\ell+1)\setminus\delta`$.

(b) Take the union, and add $`\ell`$ to $`\Delta`$ with $`\mathcal X_\ell=\mathcal Y`$. Every finite $`w\subset\ell`$ is contained in some $`\ell_{r_n}`$, so (1) holds for $`\delta\lt\ell`$. For $`\delta=\ell`$ it only says that the elements of $`\mathcal Y`$ are infinite. $`\square`$

So $`\mathbb P_0`$ is $`\sigma`$-closed, and $`|\mathbb P_0|\le2^{\aleph_0}`$.

### 2.2. Models

Let $`\mathfrak c=2^{\aleph_0}`$ and $`\theta=(2^{\mathfrak c})^+`$. In this section a *model* is a countable elementary submodel $`N`$ of $`H(\theta)`$ with $`\sigma,\mathbb P_0\in N`$. Let $`\delta_N=N\cap\omega_1`$. This is a countable limit ordinal. If $`N\in N'`$ for models $`N,N'`$, then $`N\subset N'`$ and $`\delta_N\lt\delta_{N'}`$.

For $`r\in\mathbb P_0`$ let $`G_N(r)=\{s\in\mathbb P_0\cap N:r\le s\}`$. If $`\dot X\in N`$ is a $`\mathbb P_0`$-name for a subset of $`\omega_1`$, let $`\dot X[N,r]`$ be the set of all $`\xi`$ in $`\delta_N`$ such that $`s\Vdash\xi\in\dot X`$ for some $`s\in G_N(r)`$. We say that $`r`$ is *ready for* $`N`$ if

- $`G_N(r)`$ meets every dense subset of $`\mathbb P_0`$ that is an element of $`N`$, and
- $`\delta_N\in\Delta_r`$, and $`\dot X[N,r]\in\mathcal X_{\delta_N}`$ for every $`\mathbb P_0`$-name $`\dot X\in N`$ such that $`\Vdash`$ "$`\dot X`$ is an uncountable subset of $`\omega_1`$".

If $`r`$ is ready for $`N`$ and $`r'\le r`$, then $`G_N(r')=G_N(r)`$ by (2), since elements of $`N\cap\mathbb P_0`$ have length less than $`\delta_N\le\ell_r`$. So $`r'`$ is ready for $`N`$.

**Lemma 2.** Let $`N`$ be a model and $`r_0\in\mathbb P_0\cap N`$. Then there is $`r\le r_0`$ of length $`\delta_N`$ which is ready for $`N`$.

*Proof.* List the dense subsets of $`\mathbb P_0`$ in $`N`$ and choose $`r_0\ge r_1\ge\cdots`$ in $`N`$ with strictly increasing lengths such that $`r_{n+1}`$ is in the $`n`$-th dense set. By Lemma 1 the lengths have supremum $`\delta_N`$. Let $`G=\{s\in\mathbb P_0\cap N:r_n\le s\text{ for some }n\}`$. If $`\dot X\in N`$ is a name for an uncountable subset of $`\omega_1`$ and $`\zeta\lt\delta_N`$, then the conditions that force $`\xi\in\dot X`$ for some $`\xi\gt\zeta`$ are dense. So some $`s\in G`$ forces this for some $`\xi\in N`$. Hence the set of all $`\xi\in\delta_N`$ such that some $`s\in G`$ forces $`\xi\in\dot X`$ is infinite. Let $`\mathcal Y`$ be the countable set of all these sets, and take $`r`$ from Lemma 1(b). Then $`G_N(r)=G`$. $`\square`$

### 2.3. The forcing

Let $`\mathbb P`$ be the set of all $`p=(r_p,F_p,\mathcal N_p)`$ such that $`r_p\in\mathbb P_0`$, $`F_p`$ is a finite set of ordinals less than the length of $`r_p`$, $`\mathcal N_p`$ is a finite set of models, and

- (3) $`\beta\in N_\alpha`$ for all $`\beta\lt\alpha`$ in $`F_p`$,
- (4) $`\mathcal N_p`$ is linearly ordered by $`\in`$, and $`r_p`$ is ready for all $`N\in\mathcal N_p`$,
- (5) for all $`\beta\lt\alpha`$ in $`F_p`$ there is $`N\in\mathcal N_p`$ with $`\beta\lt\delta_N\le\alpha`$.

Let $`q\le p`$ if $`r_q\le r_p`$, $`F_q\supset F_p`$ and $`\mathcal N_q\supset\mathcal N_p`$. Condition (3) says that $`\{v_\alpha:\alpha\in F_p\}`$ spans a complete subgraph of Maker's graph. We have $`\mathbb P\subset H(\theta)`$.

**Lemma 3.** Let $`M`$ be a countable elementary submodel of $`H(\theta^*)`$ for a large regular $`\theta^*`$ with $`\sigma,\mathbb P\in M`$, and let $`N=M\cap H(\theta)`$. Every $`q\in\mathbb P`$ with $`N\in\mathcal N_q`$ is $`(M,\mathbb P)`$-generic.

*Proof.* Let $`D\in M`$ be a dense open subset of $`\mathbb P`$, and let $`p\le q`$. We have to find an element of $`D\cap M`$ which is compatible with $`p`$. We may assume $`p\in D`$. Write $`r=r_p`$ and $`\delta=\delta_N`$. Let $`F_0=F_p\cap\delta`$, let $`\alpha_1\lt\dots\lt\alpha_k`$ be the elements of $`F_p\setminus\delta`$, and let $`\mathcal N_0=\mathcal N_p\cap N`$. So $`\mathcal N_0`$ is the set of all elements of $`\mathcal N_p`$ before $`N`$, and $`F_0,\mathcal N_0\in N`$.

For $`0\le j\le k`$ we define $`\mathbb P_0`$-names $`\dot{\mathcal F}_j`$ for sets of $`j`$-element subsets of $`\omega_1`$. Let $`\dot{\mathcal F}_k`$ be the set of all pairs $`(\check t,r^*)`$ for which there is a set $`\mathcal N^*\supset\mathcal N_0`$ with $`(r^*,F_0\cup t,\mathcal N^*)\in D`$, where $`t`$ has $`k`$ elements and all of them are greater than those of $`F_0`$. For $`j\lt k`$ let $`\dot{\mathcal F}_j`$ be a name for the set of all $`t`$ such that $`\{\beta\gt\max t:t\cup\{\beta\}\in\dot{\mathcal F}_{j+1}\}`$ is uncountable. These names are in $`H(\theta)`$ and can be defined in $`H(\theta^*)`$ from elements of $`M`$. So we may choose them in $`N`$.

*Claim. $`r\Vdash\{\alpha_1,\dots,\alpha_j\}\in\dot{\mathcal F}_j`$ for $`j=k,k-1,\dots,0`$.* For $`j=k`$ this holds because $`p\in D`$. Let $`j\lt k`$ and suppose that the claim is true for $`j+1`$. There is $`N^*\in\mathcal N_p`$ which contains $`\alpha_1,\dots,\alpha_j`$ and $`\dot{\mathcal F}_{j+1}`$ such that $`\delta_{N^*}\le\alpha_{j+1}`$. For $`j=0`$ take $`N^*=N`$. For $`j\ge1`$ take $`N^*`$ from (5) with $`\alpha_j\lt\delta_{N^*}\le\alpha_{j+1}`$. As $`\delta\le\alpha_j\lt\delta_{N^*}`$, we have $`N\in N^*`$ and so $`N\subset N^*`$. Let $`\dot X\in N^*`$ be a name for $`\{\beta\gt\alpha_j:\{\alpha_1,\dots,\alpha_j,\beta\}\in\dot{\mathcal F}_{j+1}\}`$. Since $`r`$ is ready for $`N^*`$, some $`s\in G_{N^*}(r)`$ either forces that $`\dot X`$ is uncountable or forces $`\dot X\subset\xi`$ for some $`\xi\in N^*\cap\omega_1=\delta_{N^*}`$. The second case is impossible, because $`r\le s`$ and $`r\Vdash\alpha_{j+1}\in\dot X`$ and $`\alpha_{j+1}\ge\delta_{N^*}`$. In the first case $`r\le s`$ gives the claim for $`j`$.

Now we choose $`\beta_1\lt\dots\lt\beta_k`$ in $`\delta`$ and $`s_0\ge s_1\ge\dots\ge s_k`$ in $`G_N(r)`$ such that

```math
 s_j\Vdash\{\beta_1,\dots,\beta_j\}\in\dot{\mathcal F}_j\quad\text{and}\quad \beta_j\in N_{\alpha_1}\cap\dots\cap N_{\alpha_k}.
```

By the claim $`r\Vdash\varnothing\in\dot{\mathcal F}_0`$. Some element $`s_0`$ of $`G_N(r)`$ decides this statement, and it can only decide it positively. Let $`j\lt k`$ and suppose that $`\beta_1,\dots,\beta_j`$ and $`s_j`$ are chosen. Then $`s_j`$ forces that $`\{\beta\gt\beta_j:\{\beta_1,\dots,\beta_j,\beta\}\in\dot{\mathcal F}_{j+1}\}`$ is uncountable. Let $`\dot X\in N`$ be a name for this set if it is uncountable, and for $`\omega_1`$ otherwise. As $`r`$ is ready for $`N`$, we have $`\dot X[N,r]\in\mathcal X_\delta`$. By (1) for $`w=\{\alpha_1,\dots,\alpha_k\}`$ there is $`\beta_{j+1}\in\dot X[N,r]\cap N_{\alpha_1}\cap\dots\cap N_{\alpha_k}`$. By (2) there is $`s_{j+1}\le s_j`$ in $`G_N(r)`$ with $`s_{j+1}\Vdash\beta_{j+1}\in\dot X`$. Since $`s_j`$ forces that we are in the first case of the definition of $`\dot X`$, this is as required.

Let $`t=\{\beta_1,\dots,\beta_k\}`$. We have $`s_k\Vdash t\in\dot{\mathcal F}_k`$. So the set of all $`s`$ for which there is $`r^*\ge s`$ with $`(\check t,r^*)\in\dot{\mathcal F}_k`$ is dense below $`s_k`$. As $`r`$ is ready for $`N`$, there is such an $`s`$ in $`G_N(r)`$, and by elementarity there is such an $`r^*`$ in $`N`$. Then $`r\le s\le r^*`$. By the definition of $`\dot{\mathcal F}_k`$ and by elementarity there is $`\mathcal N^*\in M`$ with $`\mathcal N_0\subset\mathcal N^*`$ and $`p^*=(r^*,F_0\cup t,\mathcal N^*)\in D\cap M`$. We show that

```math
 p^+=(r,\ F_p\cup t,\ \mathcal N^*\cup\mathcal N_p)
```

is an element of $`\mathbb P`$. Then $`p^+\le p`$ and $`p^+\le p^*`$, and the lemma is proved.

- (3) holds for pairs in $`F_0\cup t`$, because $`p^*\in\mathbb P`$ and $`r\le r^*`$. It holds for pairs in $`F_p`$, because $`p\in\mathbb P`$. It holds for $`\beta_i`$ and $`\alpha_{i'}`$ by the choice of $`\beta_i`$.
- (4) The elements of $`\mathcal N^*`$ are in $`M\cap H(\theta)=N`$. So they are elements of $`N`$ and of all elements of $`\mathcal N_p`$ after $`N`$. The other elements of $`\mathcal N_p`$ are in $`\mathcal N_0\subset\mathcal N^*`$. So $`\mathcal N^*\cup\mathcal N_p`$ is linearly ordered by $`\in`$. As $`r\le r^*`$ and $`r^*`$ is ready for the elements of $`\mathcal N^*`$, so is $`r`$.
- (5) holds for pairs in $`F_0\cup t`$ and for pairs in $`F_p`$. For $`\beta\in F_0\cup t`$ and $`\alpha_i`$ we have $`\beta\lt\delta_N\le\alpha_i`$. $`\square`$

**Lemma 4.** The forcing $`\mathbb P`$ is proper. There is $`q^*\in\mathbb P`$ which forces that $`\dot B=\bigcup\{F_p:p\in\dot G\}`$ is uncountable, where $`\dot G`$ is the generic filter.

*Proof.* Let $`M`$ and $`N`$ be as in Lemma 3 and let $`p\in\mathbb P\cap M`$. Then $`r_p\in N`$ and $`\mathcal N_p\subset N`$. By Lemma 2 there is $`r\le r_p`$ which is ready for $`N`$. So $`(r,F_p,\mathcal N_p\cup\{N\})`$ is a condition below $`p`$, and it is $`(M,\mathbb P)`$-generic by Lemma 3. Hence $`\mathbb P`$ is proper.

Let $`p=(r_p,\varnothing,\varnothing)`$ be a condition, and suppose that it forces $`\dot B`$ to be countable. Choose $`M\ni p`$ and $`r`$ as before with $`\ell_r=\delta_N`$. By Lemma 1(a) there is $`r'\le r`$ of length $`\delta_N+1`$. Then $`q=(r',\{\delta_N\},\{N\})`$ is a condition below $`p`$. It is $`(M,\mathbb P)`$-generic, so it forces $`\sup\dot B\lt\delta_N`$. But it also forces $`\delta_N\in\dot B`$. This is a contradiction. So some $`q^*\le p`$ forces that $`\dot B`$ is uncountable. $`\square`$

### 2.4. End of the proof

For $`\xi\lt\omega_1`$ let $`D_\xi`$ be the set of all $`p\le q^*`$ such that $`r_p`$ has length at least $`\xi`$, and let $`E_\xi`$ be the set of all $`p\le q^*`$ with $`F_p\not\subset\xi`$. By Lemma 1 the set $`D_\xi`$ is dense below $`q^*`$, and $`E_\xi`$ is dense below $`q^*`$ because $`q^*`$ forces $`\dot B`$ to be uncountable. By the Proper Forcing Axiom there is a filter $`G\ni q^*`$ on $`\mathbb P`$ which meets all these sets. The plays of the conditions $`r_p`$, $`p\in G`$, are initial segments of one play $`h`$ of length $`\omega_1`$. The set $`B=\bigcup_{p\in G}F_p`$ is uncountable, and by (3) Maker has claimed all edges between the vertices $`v_\alpha`$ with $`\alpha\in B`$. These vertices are different. We continue the play $`h`$ in any way until all edges are claimed. Breaker follows $`\sigma`$ in this play and loses. So $`\sigma`$ is not a winning strategy. $`\square`$

## 3. Proof of Theorem 3

Let $`\kappa`$ be an inaccessible cardinal. Let $`(R_\gamma,\dot Q_\gamma)_{\gamma\lt\kappa}`$ be the countable support iteration in which $`\dot Q_\gamma`$ is a name for the following forcing in $`V^{R_\gamma}`$. Its conditions are $`1`$ and all pairs $`(\sigma,p)`$ such that $`\sigma`$ is a strategy for Breaker at positions after countably many turns and $`p\in\mathbb P(\sigma)`$. Here $`1`$ is the largest element, and $`(\sigma',p')\le(\sigma,p)`$ if $`\sigma'=\sigma`$ and $`p'\le p`$. By Lemma 4 this forcing is proper. We use the following [standard facts](https://doi.org/10.1007/978-1-4020-5764-9_6) on proper forcing.

- The iteration $`R_\kappa`$ is proper. Every $`R_\gamma`$ with $`\gamma\lt\kappa`$ has a dense subset of cardinality less than $`\kappa`$, and $`R_\kappa`$ satisfies the $`\kappa`$-chain condition.
- If $`\gamma\le\kappa`$ has uncountable cofinality, then every countable sequence of ordinals in $`V^{R_\gamma}`$ is in $`V^{R_\beta}`$ for some $`\beta\lt\gamma`$.

Suppose that $`p\in R_\kappa`$ forces that $`\dot\sigma`$ is a strategy for Breaker. For $`\beta\lt\kappa`$ there are fewer than $`\kappa`$ positions after countably many turns in $`V^{R_\beta}`$. By the chain condition there is $`g(\beta)\lt\kappa`$ such that the restriction of $`\dot\sigma`$ to these positions has an $`R_{g(\beta)}`$-name. Choose $`\gamma\lt\kappa`$ of cofinality $`\omega_1`$ with $`p\in R_\gamma`$ and $`g(\beta)\lt\gamma`$ for all $`\beta\lt\gamma`$. By the second fact the restriction of $`\dot\sigma`$ to the positions after countably many turns in $`V^{R_\gamma}`$ has an $`R_\gamma`$-name $`\dot\tau`$. It is a strategy in $`V^{R_\gamma}`$. Let $`p'\le p`$ be the extension with $`p'(\gamma)=(\dot\tau,q^*)`$, where $`q^*\in\mathbb P(\dot\tau)`$ is as in Lemma 4.

Take a generic extension $`V^{R_\kappa}`$ with $`p'`$ in the generic filter, and let $`\sigma`$ and $`\tau`$ be the interpretations. As in Section 2.4, $`V^{R_{\gamma+1}}`$ contains a sequence $`h`$ of $`\omega_1`$ turns and an uncountable set $`B`$ such that Maker has claimed all edges between the vertices $`v_\alpha`$ with $`\alpha\in B`$. All proper initial segments of $`h`$ are in $`V^{R_\gamma}`$, and Breaker follows $`\tau`$ in them. Since $`\sigma`$ extends $`\tau`$, he follows $`\sigma`$ in $`h`$. The forcing $`R_\kappa`$ preserves $`\omega_1`$, so $`B`$ is uncountable in $`V^{R_\kappa}`$. So $`\sigma`$ is not a winning strategy in $`V^{R_\kappa}`$. $`\square`$

## 4. Proof of Theorem 4

In the games on $`K_{\omega,\kappa}`$ we write $`uv`$ for the edge between $`u\lt\omega`$ and the vertex $`v\lt\kappa`$ of the other side. By a *vertex* we mean an element of the uncountable side. A vertex $`v`$ is *fresh* if no edge $`uv`$ is claimed, and *complete* if all edges $`uv`$ are claimed.

### 4.1. Maker has no winning strategy

Write $`V'=V[(r_\xi)_{\xi\lt\kappa}]`$ and $`V_S=V[(r_\xi)_{\xi\in S}]`$ for $`S\subset\kappa`$ in $`V`$. We use two standard facts. Every hereditarily countable set in $`V'`$ is in $`V_S`$ for some countable $`S`$. If $`\xi\notin S`$, then $`r_\xi`$ is random over $`V_S`$, so it is in no null set coded in $`V_S`$. We regard $`r_\xi`$ as a sequence $`x=(x_0,x_1,\dots)`$ of independent uniformly distributed elements of $`[0,1)`$.

Let $`\mu\in V'`$ be a strategy for Maker. We describe a play in $`V'`$ in which Maker follows $`\mu`$. The turns $`\omega\cdot\beta+n`$ with $`n\lt\omega`$ form *block* $`\beta`$. We will have the following for all $`\beta\lt\omega_1`$.

- (6) At the start of block $`\beta`$ every vertex is fresh or complete, and only countably many vertices are complete.

*Breaker's moves in block* $`\beta`$. Let $`v^0`$ be the least fresh vertex at the start of the block, and let $`v^1,v^2,\dots`$ be the other vertices in the order in which they lose their freshness during the block. Consider turn $`\omega\cdot\beta+n`$ after Maker's claim. Let $`z_0`$ be the unclaimed edge $`uv^j`$ with the least value of $`u+j`$, and with the least $`u`$ among these, where only those $`v^j`$ are considered that are already known. For $`i\ge0`$ let $`z_{i+1}`$ be the edge which Maker claims in the next turn according to $`\mu`$ if Breaker claims $`z_i`$ now. Then all $`z_i`$ are unclaimed edges. Breaker claims $`z_i`$ if

```math
 1-2^{-i}\le x_n\lt1-2^{-i-1},
```

where $`x`$ is a random sequence to be chosen for the block. So he claims $`z_i`$ with probability $`2^{-i-1}`$ for the index $`i`$, and then Maker claims $`z_{i+1}`$ in the next turn.

Let $`\mathcal F_n`$ be the $`\sigma`$-algebra generated by $`x_0,\dots,x_{n-1}`$. The position in turn $`\omega\cdot\beta+n`$ after Maker's claim depends only on these numbers. For every edge $`e`$

```math
 \Pr(\text{Maker claims } e\text{ in turn }\omega\beta+n+1\mid\mathcal F_n)=\sum_{i\ge1,\,z_i=e}2^{-i}\le2\sum_{i\ge0,\,z_i=e}2^{-i-1}=2\Pr(\text{Breaker claims }e\text{ in turn }\omega\beta+n\mid\mathcal F_n). \tag{7}
```

**Lemma 5.** Let the position at the start of block $`\beta`$ be fixed, and let $`x`$ be random. Then the following holds almost surely.

- (a) At the end of the block $`v^0`$ and all vertices that have lost their freshness are complete.
- (b) Let $`E`$ be a fixed set of edges. If Maker claims infinitely many elements of $`E`$ in the block, then so does Breaker.

*Proof.* (a) In each turn Breaker claims $`z_0`$ with conditional probability at least $`1/2`$. So he does this infinitely often almost surely. Suppose that some $`uv^j`$ is never claimed. From some turn on $`v^j`$ is known. After that, whenever Breaker claims $`z_0=u'v^{j'}`$, we have $`u'+j'\le u+j`$. There are only finitely many such edges, a contradiction.

(b) Let $`p_n`$ and $`q_n`$ be the conditional probabilities given $`\mathcal F_n`$ that Maker claims an element of $`E`$ in turn $`\omega\beta+n+1`$ and that Breaker claims an element of $`E`$ in turn $`\omega\beta+n`$. By (7) we have $`p_n\le2q_n`$. Both events belong to $`\mathcal F_{n+1}`$. By Lévy's form of the Borel–Cantelli lemma, almost surely infinitely many of these events occur for Maker only if $`\sum p_n=\infty`$, and infinitely many occur for Breaker if $`\sum q_n=\infty`$. $`\square`$

*The choice of the random sequences.* Let the play be defined up to the start of block $`\beta`$, and let (6) be true. The edges $`z_i`$ that can occur in block $`\beta`$ and Maker's answers form a function $`\Phi_\beta`$ on the countable set of all finite sequences of indices $`i`$. So there is a countable set $`S_\beta\subset\kappa`$ in $`V`$ such that $`V_{S_\beta}`$ contains $`\Phi_\beta`$ and the position at the start of the block. Choose $`\xi_\beta\in\kappa\setminus S_\beta`$ different from all $`\xi_{\beta'}`$ with $`\beta'\lt\beta`$, and let $`x=r_{\xi_\beta}`$ in block $`\beta`$. The exceptional set in Lemma 5(a) is a null set coded in $`V_{S_\beta}`$. So (a) is true for our play, and (6) holds for $`\beta+1`$. For limit ordinals (6) follows from the earlier cases. As $`v^0`$ is always the least fresh vertex, all vertices are complete after the $`\omega_1`$ blocks, and the game is over.

*Maker loses.* Suppose that there are an infinite set $`A\subset\omega`$ and an uncountable set $`O\subset\omega_1`$ such that Maker has claimed all edges $`uv`$ with $`u\in A`$ and $`v\in O`$. There is a countable $`S\subset\kappa`$ with $`A\in V_S`$. For each $`v\in O`$ there is exactly one block in which $`v`$ is fresh at the start and complete at the end. Each block is responsible for only countably many $`v`$, and $`\xi_\beta\in S`$ for only countably many $`\beta`$. So there is $`v\in O`$ for which this block $`\beta`$ satisfies $`\xi_\beta\notin S`$. Then $`r_{\xi_\beta}`$ is random over $`V_{S\cup S_\beta}`$, and this model contains $`A`$, $`\Phi_\beta`$ and the position at the start of the block. So the statement of Lemma 5(b) for $`E=\{uv:u\in A\}`$ is true for our play. Maker has claimed all elements of the infinite set $`E`$ in block $`\beta`$. Hence Breaker has claimed some elements of $`E`$, a contradiction. $`\square`$

### 4.2. Breaker has no winning strategy

Let $`\omega_1\lt\mathfrak p`$ in $`V`$. Let $`\mathbb B`$ be the measure algebra, and for a sentence $`\varphi`$ of the forcing language let $`\Pr(\varphi)`$ be the measure of its Boolean value. Let $`\dot\sigma`$ be a $`\mathbb B`$-name for a strategy for Breaker. In $`V`$ we define names for a play in which Breaker follows $`\dot\sigma`$, and vertices $`v_\alpha\in\omega_1`$ for $`\alpha\lt\omega_1`$. Let $`\dot N_\alpha`$ be the name for the set of all $`u\lt\omega`$ such that Maker claims $`uv_\alpha`$ in one of the turns $`\omega\cdot\alpha+n`$, $`n\lt\omega`$. For rational $`\varepsilon\gt0`$ let

```math
 L_{\alpha,\varepsilon}=\{u\lt\omega:\Pr(u\in\dot N_\alpha)\gt1-\varepsilon\}.
```

These sets are in $`V`$. By recursion on $`\alpha`$ we ensure that

- (8) the family of all $`L_{\alpha,\varepsilon}`$ has the strong finite intersection property.

Let $`\alpha\lt\omega_1`$, and let the play be defined for the turns before $`\omega\cdot\alpha`$. Only countably many vertices are not fresh, and $`\mathbb B`$ satisfies the countable chain condition. So there is $`v_\alpha\lt\omega_1`$ which is forced to be fresh. Let $`((Y_n,\varepsilon_n))_{n\lt\omega}`$ be a sequence in which every pair $`(Y,\varepsilon)`$ occurs infinitely often, where $`\varepsilon`$ is a positive rational number and $`Y`$ is $`\omega`$ or an intersection of finitely many sets $`L_{\beta,\delta}`$ with $`\beta\lt\alpha`$. In turn $`\omega\cdot\alpha+n`$ the set $`\dot C_n`$ of all $`u`$ such that $`uv_\alpha`$ is already claimed has at most $`2n`$ elements. So $`\sum_u\Pr(u\in\dot C_n)\le2n`$, and there is $`m_n\in Y_n`$ with $`\Pr(m_n\in\dot C_n)\lt\varepsilon_n`$ and $`m_n\gt m_{n'}`$ for all $`n'\lt n`$. Maker claims $`m_nv_\alpha`$ if this edge is not claimed, and the least unclaimed edge in a fixed well-order otherwise. Then $`m_n\in Y_n\cap L_{\alpha,\varepsilon_n}`$. So $`Y\cap L_{\alpha,\varepsilon}`$ is infinite for all $`Y`$ and $`\varepsilon`$. As $`L_{\alpha,\varepsilon}\subset L_{\alpha,\varepsilon'}`$ for $`\varepsilon\lt\varepsilon'`$, this proves (8) for the family up to $`\alpha`$.

By $`\omega_1\lt\mathfrak p`$ there is an infinite set $`P\in V`$ with $`P\subset^*L_{\alpha,\varepsilon}`$ for all $`\alpha`$ and $`\varepsilon`$. So for every $`\alpha`$ there is a function $`g_\alpha:\omega\to\omega`$ such that $`\Pr(u\notin\dot N_\alpha)\le2^{-j}`$ for all $`u\in P`$ with $`u\ge g_\alpha(j)`$. Since $`\mathfrak p\le\mathfrak b`$, there is $`g:\omega\to\omega`$ such that for every $`\alpha\lt\omega_1`$ we have $`g_\alpha(j)\le g(j)`$ for all but finitely many $`j`$. Choose $`a_0\lt a_1\lt\cdots`$ in $`P`$ with $`a_j\ge g(j)`$, and let $`A=\{a_j:j\lt\omega\}`$. Then $`\sum_j\Pr(a_j\notin\dot N_\alpha)\lt\infty`$ for all $`\alpha`$. By the Borel–Cantelli lemma it is forced that $`A\subset^*\dot N_\alpha`$ for all $`\alpha\lt\omega_1`$.

In $`V'`$ there are a finite set $`F\subset A`$ and an uncountable set $`O\subset\omega_1`$ with $`A\setminus N_\alpha=F`$ for all $`\alpha\in O`$. The vertices $`v_\alpha`$ are different, and Maker has claimed all edges between $`A\setminus F`$ and $`\{v_\alpha:\alpha\in O\}`$. After these $`\omega_1`$ turns the play is continued in any way. So Breaker's strategy is not winning. $`\square`$

## 5. Proof of Theorem 5

Let $`\kappa=\sup_n\kappa_n`$ with regular uncountable cardinals $`\kappa_0\lt\kappa_1\lt\cdots`$, and $`\kappa\lt\mathfrak p`$. We describe a strategy for Maker. All choices below are made with a fixed well-order of the relevant sets, so that they only depend on the position. The strategy has phases $`0,1,2,\dots`$. Phase $`n`$ has $`\kappa_n`$ steps, and each step has $`\omega`$ turns. Before the end of all phases fewer than $`\kappa`$ edges are claimed, so there are always fresh vertices.

Let $`P_{-1}=\omega`$. At the start of phase $`n`$ the infinite sets $`P_{-1}\supset P_0\supset\dots\supset P_{n-1}`$ and disjoint two-element sets $`G_0,\dots,G_{n-1}`$ are already chosen. Maker chooses a two-element set $`G_n\subset P_{n-1}`$ which is disjoint from $`G_0\cup\dots\cup G_{n-1}`$.

*Step* $`\eta\lt\kappa_n`$ *of phase* $`n`$. For $`\zeta\lt\eta`$ let $`v_{n,\zeta}`$ be the vertex and $`N_{n,\zeta}`$ the set of step $`\zeta`$. We assume that the sets $`N_{n,\zeta}\cap P_{n-1}`$ with $`\zeta\lt\eta`$ have the strong finite intersection property. As $`\kappa_n\lt\mathfrak p`$, there is an infinite set $`P_{n,\eta}\subset P_{n-1}`$ with $`P_{n,\eta}\subset^*N_{n,\zeta}`$ for all $`\zeta\lt\eta`$. Maker chooses a fresh vertex $`v=v_{n,\eta}`$. In the $`\omega`$ turns of the step she only claims edges $`uv`$ according to the following rules.

- If there is $`i\le n`$ such that Breaker has claimed $`uv`$ for one element $`u`$ of $`G_i`$ and the edge $`u'v`$ for the other element $`u'`$ is not claimed, she claims $`u'v`$.
- Otherwise, if there is $`i\le n`$ such that $`uv`$ is unclaimed for both $`u\in G_i`$, she claims such an edge.
- Otherwise she claims an unclaimed edge $`uv`$ with $`u\in P_{n,\eta}`$.

There is never more than one $`i`$ as in the first rule, because Maker reacts at once. The first two rules are used in at most $`n+1`$ turns. Let $`N_{n,\eta}`$ be the set of all $`u`$ such that Maker claims $`uv`$ in this step. Then $`N_{n,\eta}\cap G_i\ne\varnothing`$ for all $`i\le n`$, and $`N_{n,\eta}\cap P_{n,\eta}`$ is infinite. This set is almost contained in every $`N_{n,\zeta}\cap P_{n-1}`$ with $`\zeta\lt\eta`$. So the strong finite intersection property holds for all $`\zeta\le\eta`$. At limit steps it follows from the earlier steps.

*End of phase* $`n`$. As $`\kappa_n\lt\mathfrak p`$, there is an infinite set $`P\subset P_{n-1}`$ with $`P\subset^*N_{n,\eta}`$ for all $`\eta\lt\kappa_n`$. Since $`\kappa_n`$ is regular and uncountable, there are a finite set $`F`$, elements $`a^n_i\in G_i`$ for $`i\le n`$ and a set $`H_n\subset\kappa_n`$ of cardinality $`\kappa_n`$ such that $`P\setminus N_{n,\eta}=F`$ and $`a^n_0,\dots,a^n_n\in N_{n,\eta}`$ for all $`\eta\in H_n`$. Let $`P_n=P\setminus F`$. So

- (9) $`P_n\cup\{a^n_0,\dots,a^n_n\}\subset N_{n,\eta}`$ for all $`\eta\in H_n`$.

*Maker wins.* As the sets $`G_i`$ are finite, there are $`a_i\in G_i`$ for $`i\lt\omega`$ such that for every $`m`$ there are infinitely many $`n\ge m`$ with $`a^n_i=a_i`$ for all $`i\le m`$. So we can choose numbers $`n_0\lt i_0\lt n_1\lt i_1\lt\cdots`$ such that

```math
 a^{n_{j+1}}_i=a_i\qquad\text{for all }i\le i_j\text{ and all }j .
```

Let $`A=\{a_{i_l}:l\lt\omega\}`$. This set is infinite. Let $`j\lt\omega`$ and $`\eta\in H_{n_j}`$. We show $`A\subset N_{n_j,\eta}`$. If $`l\lt j`$, then $`i_l\le i_{j-1}\lt n_j`$, and so $`a_{i_l}=a^{n_j}_{i_l}\in N_{n_j,\eta}`$ by (9). If $`l\ge j`$, then $`i_l\gt n_j`$, and so $`a_{i_l}\in G_{i_l}\subset P_{i_l-1}\subset P_{n_j}\subset N_{n_j,\eta}`$ by (9). Hence Maker has claimed all edges between $`A`$ and the vertices $`v_{n_j,\eta}`$ with $`j\lt\omega`$ and $`\eta\in H_{n_j}`$. There are $`\sup_j\kappa_{n_j}=\kappa`$ such vertices. $`\square`$

## 6. Remarks

- In Theorem 1 Maker only needs the first move after each limit.
- *If the splitting number* $`\mathfrak s`$ *is greater than* $`\omega_1`$*, then Maker has a winning strategy in* $`\mathrm{MB}(K_{\omega,\omega_1},K_{\omega,\omega_1})`$. This improves the condition $`\omega_1\lt\mathfrak p`$ of the paper. Whenever Breaker claims one of the edges $`(2k)v`$ and $`(2k+1)v`$, she claims the other one if it is free. At the end she has at least one edge of each such pair. Let $`E_v=\{k:\text{Maker has claimed }(2k)v\}`$. As $`\omega_1\lt\mathfrak s`$, there is an infinite set $`A\subset\omega`$ such that for each $`v`$ one of the sets $`A\setminus E_v`$ and $`A\cap E_v`$ is finite. So there are uncountably many $`v`$ for which the same case occurs with the same finite set. This gives a copy of $`K_{\omega,\omega_1}`$ on the even or on the odd numbers.
- We do not know whether Theorem 3 holds without the inaccessible cardinal, or whether the Proper Forcing Axiom gives a winning strategy for Maker in $`\mathrm{MB}(K_{\omega_1},K_{\omega_1})`$.
