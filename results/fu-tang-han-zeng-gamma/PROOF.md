# Gamma-positivity of the excedance polynomial of 123-avoiding derangements

Yassine Smara, December 3, 2026. This is a Markdown transcription of the published paper ([DOI 10.5281/zenodo.24798526](https://doi.org/10.5281/zenodo.24798526)). Numbering follows the paper: results are numbered within sections and equations are numbered (1)–(5).

Notation: the two colours are $`\mathsf A`$ and $`\mathsf B`$, $`\mathfrak S_n`$ is the symmetric group, $`\mathfrak D_n(123)`$ the set of 123-avoiding derangements, $`\mathcal G`$ a group of derangements, $`\Gamma^{+}_d`$ the cone of $`\gamma`$-nonnegative polynomials, $`\mathcal F_d`$ the forgetting operator, $`\mathrm{Act}`$ the set of active indices and $`\mathbf 1[\cdot]`$ an indicator.

## Abstract

Let $`G_n(t)=\sum_{\pi}t^{\mathop{\mathrm{exc}}\pi}`$, where $`\pi`$ runs over the derangements of $`\{1,\dots,n\}`$ that avoid the pattern $`123`$ and $`\mathop{\mathrm{exc}}\pi`$ is the number of excedances of $`\pi`$. Fu, Tang, Han and Zeng conjectured in 2019 that $`G_n(t)`$ has nonnegative coefficients in its $`\gamma`$-expansion, and that $`G_n(-1)=(-1)^{n/2}F_{n/2}`$ for a sequence of positive integers $`F_m`$ when $`n`$ is even, while $`G_n(-1)=0`$ when $`n`$ is odd. We prove this conjecture. More precisely, writing $`G_n(t)=\sum_j\gamma_{n,j}t^j(1+t)^{n-2j}`$, we show that $`\gamma_{n,j}\ge0`$ for all $`n`$ and $`j`$, and that $`\gamma_{2m,m}\ge C_m^2`$, where $`C_m`$ is the $`m`$-th Catalan number; hence $`(-1)^mG_{2m}(-1)=\gamma_{2m,m}\ge C_m^2`$. The proof encodes a $`123`$-avoiding permutation by its canonical partition into two decreasing subsequences, splits the derangements into explicit groups, and shows that, inside each group, the excedance polynomial is obtained from a product of two ballot numbers by operations that preserve $`\gamma`$-positivity. The conjecture has been formalised and proved in the Lean 4 proof assistant.

## 1. Introduction

For $`n\ge1`$ let $`\mathfrak S_n`$ be the set of permutations of $`[n]=\{1,\dots,n\}`$. A permutation $`\pi\in\mathfrak S_n`$ *avoids* $`123`$ if there are no indices $`i\lt j\lt k`$ with $`\pi(i)\lt \pi(j)\lt \pi(k)`$; we write $`\mathfrak S_n(123)`$ for the set of such permutations and $`\mathfrak D_n(123)`$ for the set of derangements (permutations without fixed points) in $`\mathfrak S_n(123)`$. An *excedance* of $`\pi`$ is an index $`i`$ with $`\pi(i)>i`$, and $`\mathop{\mathrm{exc}}\pi`$ is the number of excedances. Put

```math
G_n(t)=\sum_{\pi\in\mathfrak D_n(123)}t^{\mathop{\mathrm{exc}}\pi}.
```

A polynomial $`f(t)`$ is *palindromic* with centre $`d/2`$ if $`t^df(1/t)=f(t)`$. Such polynomials have a unique $`\gamma`$-*expansion* $`f(t)=\sum_{j=0}^{\lfloor d/2\rfloor}\gamma_jt^j(1+t)^{d-2j}`$, and $`f`$ is called $`\gamma`$-*positive* (more accurately, $`\gamma`$-nonnegative) if all $`\gamma_j\ge0`$; see [Petersen]. The reverse-complement map $`\pi\mapsto\pi^{rc}`$ preserves $`\mathfrak D_n(123)`$ and satisfies $`\mathop{\mathrm{exc}}\pi^{rc}=n-\mathop{\mathrm{exc}}\pi`$ on derangements, so $`G_n`$ is palindromic with centre $`n/2`$ [FTHZ, §5.3], and we write

```math
G_n(t)=\sum_{j=0}^{\lfloor n/2\rfloor}\gamma_{n,j}\,t^j(1+t)^{n-2j}.
```

More generally, for a pattern $`\tau\in\mathfrak S_3`$ let $`\mathfrak S_n(\tau)`$ be the set of permutations of $`[n]`$ containing no subsequence order-isomorphic to $`\tau`$, and $`\mathfrak D_n(\tau)`$ the set of derangements in $`\mathfrak S_n(\tau)`$. Fu, Tang, Han and Zeng [FTHZ] studied the $`(-1)`$-*phenomenon* for permutations avoiding one pattern of length three: for each pattern $`\tau`$ they considered the generating polynomials of the number of descents over $`\mathfrak S_n(\tau)`$ and over the coderangements in $`\mathfrak S_n(\tau)`$, and of $`\mathop{\mathrm{exc}}`$ over $`\mathfrak S_n(\tau)`$ and $`\mathfrak D_n(\tau)`$, and determined their values at $`t=-1`$ whenever such a phenomenon occurs, by means of $`\gamma`$-expansions obtained through a modified Foata–Strehl group action and of continued fractions [FTHZ, Tables 3 and 4]. The single case left open in their classification is that of $`\mathop{\mathrm{exc}}`$ over $`\mathfrak D_n(123)`$ [FTHZ, Table 4 and the sentence preceding Conjecture 5.11]; the cases of the patterns $`132`$, $`213`$ and $`321`$ are settled in [FTHZ, Theorems 1.5 and 5.10], while for $`231`$ and $`312`$ the polynomial is in general not palindromic. They conjectured the following.

**Conjecture 1.1** ([FTHZ, Conjecture 5.11])**.** For any $`n\ge1`$, the polynomial $`G_n(t)`$ has nonnegative coefficients in its $`\gamma`$-expansion. Moreover, there is a sequence $`(F_m)_{m\ge1}`$ of positive integers such that $`G_n(-1)=(-1)^{n/2}F_{n/2}`$ if $`n`$ is even and $`G_n(-1)=0`$ if $`n`$ is odd.

The modified Foata–Strehl action used in [FTHZ] is shown there to be closed on $`\mathfrak S_n(\tau)`$ for $`\tau\in\{132,213,231,312\}`$ [FTHZ, Lemma 3.9]; the pattern $`123`$ is not covered, and the methods of [FTHZ] do not seem to apply to $`G_n`$. The vanishing of $`G_n(-1)`$ for odd $`n`$ follows from the palindromicity of $`G_n`$ (see the proof of Corollary 1.3 below, and [Vatter, §4]), so the content of the second assertion is the sign: $`(-1)^{n/2}G_n(-1)>0`$ for every even $`n\ge2`$.

Vatter's recent survey of open problems on permutation patterns [Vatter, §4] discusses $`123`$-avoiding derangements at length, including their enumeration by Elizalde [Elizalde] and the sign part of the conjecture above, which is presented there as open. Among the notes on subsequent work collected in the section “Updates and acknowledgements” of [Vatter], it is recorded that Qixuan Fu has reported a proof that $`(-1)^{n/2}G_n(-1)>0`$ for every even $`n\ge2`$; we are not aware of a written account of that proof. A partial result of a different nature is the subject of a research note in the collection [SC]: the coefficient of $`t^k`$ in $`G_n(t)`$ is positive exactly when $`\lceil n/3\rceil\le k\le\lfloor 2n/3\rfloor`$, and the two extreme coefficients of $`G_{3m}(t)`$ are equal to the Catalan number $`C_m`$ (see Remark 7.1); that note states that it establishes neither the $`\gamma`$-nonnegativity nor the sign assertion. We are not aware of any earlier proof, or claim of a proof, of the $`\gamma`$-positivity of $`G_n`$.

Our main result settles Conjecture 1.1 completely and gives an explicit lower bound for $`F_m`$.

**Theorem 1.2.** For every $`n\ge1`$ and every $`j`$ one has $`\gamma_{n,j}\ge0`$. Moreover, for every $`m\ge1`$,

```math
\gamma_{2m,m}\ \ge\ C_m^2,\qquad C_m=\frac1{m+1}\binom{2m}{m}.
```

**Corollary 1.3.** Conjecture 1.1 holds, with $`F_m=\gamma_{2m,m}`$. In particular $`(-1)^mG_{2m}(-1)\ge C_m^2>0`$ for all $`m\ge1`$.

*Proof.* Evaluating $`t^j(1+t)^{n-2j}`$ at $`t=-1`$ gives $`0`$ unless $`n=2j`$, and $`(-1)^j`$ if $`n=2j`$. Hence $`G_n(-1)=0`$ for odd $`n`$ and $`G_{2m}(-1)=(-1)^m\gamma_{2m,m}`$. The $`\gamma_{n,j}`$ are integers: $`G_n`$ has integer coefficients, and the coefficient of $`t^i`$ in $`t^j(1+t)^{n-2j}`$ is $`\binom{n-2j}{i-j}`$, which vanishes for $`i\lt j`$ and equals $`1`$ for $`i=j`$, so that $`\gamma_{n,0},\gamma_{n,1},\dots`$ are determined recursively by integer relations. Theorem 1.2 gives $`\gamma_{2m,m}\ge C_m^2\ge1`$. ∎

The two evaluations in this proof use only the palindromicity of $`G_n`$. They show that the second assertion of Conjecture 1.1 holds if and only if $`\gamma_{2m,m}>0`$ for every $`m\ge1`$, and that then necessarily $`F_m=\gamma_{2m,m}`$. Conjecture 1.1 is therefore equivalent to the following statement, which is the one we prove, and the one that is formalised (Section 7): *for every $`n\ge1`$ the integers $`\gamma_{n,j}`$ are nonnegative, and $`\gamma_{n,n/2}>0`$ when $`n`$ is even.*

The values $`F_m=1,7,58,545,5570,60438,685980`$ for $`m\le7`$ (Table 1) are sequence A318233 in the OEIS [OEIS] (and $`G_n(1)`$ is A318232), while $`C_m^2=1,4,25,196,1764,17424,184041`$; we do not know whether $`F_m/C_m^2`$ is bounded.

### Outline of the proof

A permutation avoids $`123`$ if and only if it is the union of two decreasing subsequences. In Section 2 we fix one such decomposition canonically and record it by two binary words, one indexed by positions and one by values; a “height function” $`h`$ built from the two words is nonnegative, and fixed points and excedances are read off from two counting functions $`T_{\mathsf A},T_{\mathsf B}`$ compared with thresholds $`k_{\mathsf A},k_{\mathsf B}`$. In Section 3 we partition $`\mathfrak D_n(123)`$ into groups indexed by a cut-off $`r`$ and a central word $`\delta`$, and show that a group is in bijection with the set of triples consisting of two independent ballot-type lattice paths of length $`r`$ and an orientation of the “mixed” central indices, subject to a single balance condition. In Section 4 we show that, within a group, $`\mathop{\mathrm{exc}}`$ depends only on the orientation of certain “active” central indices, which gives the excedance polynomial of the group in closed form (Proposition 4.2). In Section 5 we prove that these polynomials are $`\gamma`$-positive by elementary manipulations in the basis $`t^j(1+t)^{d-2j}`$, and in Section 6 we conclude; the bound $`\gamma_{2m,m}\ge C_m^2`$ is the contribution of one particular group. Section 7 contains numerical data and a description of the formalisation in Lean, and Section 8 some open questions.

## 2. Canonical two-colouring of a 123-avoiding permutation

### 2.1 Colourings and words

Let $`\pi\in\mathfrak S_n`$. A *colouring* of $`\pi`$ is a map $`\kappa\colon[n]\to\{\mathsf A,\mathsf B\}`$ (defined on positions) such that for each colour $`X`$ the subsequence of $`\pi`$ formed by the positions of colour $`X`$ is decreasing. The *row word* and *column word* of $`\kappa`$ are $`R=R_1\cdots R_n`$ and $`C=C_1\cdots C_n`$, where

```math
R_i=\kappa(i),\qquad C_v=\kappa(\pi^{-1}(v))\qquad(i,v\in[n]).
```

Thus $`R_i`$ is the colour of position $`i`$ and $`C_v`$ the colour of the position carrying the value $`v`$. Let $`k_{\mathsf A}`$ be the number of letters $`\mathsf A`$ in $`R`$ (equivalently in $`C`$), and $`k_{\mathsf B}=n-k_{\mathsf A}`$.

Let $`\Gamma_\pi`$ be the graph on $`[n]`$ whose edges are the pairs $`\{i,j\}`$ with $`i\lt j`$ and $`\pi(i)\lt \pi(j)`$. A map $`\kappa\colon[n]\to\{\mathsf A,\mathsf B\}`$ is a colouring of $`\pi`$ if and only if it is a proper $`2`$-colouring of $`\Gamma_\pi`$.

**Lemma 2.1.**

- (a) A permutation $`\pi\in\mathfrak S_n`$ has a colouring if and only if $`\pi`$ avoids $`123`$.
- (b) Let $`R,C\in\{\mathsf A,\mathsf B\}^n`$ have the same number of letters $`\mathsf A`$. There is exactly one permutation $`\Phi(R,C)\in\mathfrak S_n`$ having a colouring with row word $`R`$ and column word $`C`$: for each colour $`X`$, the $`s`$-th smallest position $`i`$ with $`R_i=X`$ is sent to the $`s`$-th largest value $`v`$ with $`C_v=X`$. Moreover $`\Phi(R,C)`$ avoids $`123`$.

*Proof.* (a) If $`\pi`$ has a colouring, two of the three entries of an occurrence of $`123`$ would have the same colour and form an increasing pair, which is impossible. Conversely, let $`\pi`$ avoid $`123`$ and call a position $`i`$ *left* if $`\pi(i)\lt \pi(j)`$ for some $`j>i`$. If $`i\lt j`$ are both left and $`\pi(i)\lt \pi(j)`$, then $`\pi(i)\lt \pi(j)\lt \pi(l)`$ for some $`l>j`$, a contradiction; so left positions form a decreasing subsequence. If $`i\lt j`$ are both non-left and $`\pi(i)\lt \pi(j)`$, then $`i`$ is left, a contradiction. Colouring left positions $`\mathsf A`$ and the others $`\mathsf B`$ gives a colouring.

(b) In a colouring, the positions of colour $`X`$, read from left to right, carry the values of colour $`X`$ in decreasing order; this proves uniqueness and shows that the described map is the only candidate. Conversely the described map is a permutation, and colouring position $`i`$ by $`R_i`$ is a colouring of it with words $`(R,C)`$. It avoids $`123`$ by (a). ∎

### 2.2 The height function

For words $`R,C`$ with the same number $`k_{\mathsf A}`$ of letters $`\mathsf A`$ put, for $`0\le i\le n`$,

```math
R_{\mathsf A}(i)=\#\{l\le i:R_l=\mathsf A\},\qquad C_{\mathsf A}(i)=\#\{l\le i:C_l=\mathsf A\},\qquad h(i)=R_{\mathsf A}(i)+C_{\mathsf A}(n-i)-k_{\mathsf A} .
```

Then $`h(0)=h(n)=0`$ and

```math
h(i)-h(i-1)=\mathbf 1[R_i=\mathsf A]-\mathbf 1[C_{n+1-i}=\mathsf A]\in\{-1,0,1\}\qquad(1\le i\le n). \tag{1}
```

We call the pair $`(R_i,C_{n+1-i})`$ the $`i`$-*th step* of $`h`$; it is an *up step* if it equals $`(\mathsf A,\mathsf B)`$, a *down step* if it equals $`(\mathsf B,\mathsf A)`$, and a *flat step* $`\mathsf A\mathsf A`$ or $`\mathsf B\mathsf B`$ otherwise. When $`(R,C)`$ are the words of a colouring of $`\pi`$, since $`k_{\mathsf A}-C_{\mathsf A}(n-i)`$ is the number of values $`v>n-i`$ with $`C_v=\mathsf A`$,

```math
h(i)=\#\{l\le i:\kappa(l)=\mathsf A\}-\#\{v\ge n-i+1:C_v=\mathsf A\}. \tag{2}
```

An index $`i\in\{0,\dots,n\}`$ is a *cut* of $`\pi`$ if $`\pi(\{1,\dots,i\})=\{n-i+1,\dots,n\}`$.

**Lemma 2.2.** Let $`\pi\in\mathfrak S_n(123)`$ and let $`\kappa`$ be a colouring of $`\pi`$ with height function $`h`$.

- (a) $`h(i)=0`$ if and only if $`i`$ is a cut of $`\pi`$.
- (b) The connected components of $`\Gamma_\pi`$ are the intervals $`\{a,\dots,b\}`$ where $`a-1\lt b`$ are consecutive cuts. If $`[a,b]`$ is such a component, then $`\pi([a,b])=[n-b+1,n-a+1]`$.
- (c) Let $`[a,b]`$ be a component and let $`\kappa'`$ be obtained from $`\kappa`$ by exchanging the two colours on $`[a,b]`$. Then $`\kappa'`$ is a colouring of $`\pi`$, and its height function $`h'`$ satisfies $`h'(i)=-h(i)`$ for $`a-1\le i\le b`$ and $`h'(i)=h(i)`$ otherwise.

*Proof.* (a) By Lemma 2.1(b), the positions $`1,\dots,i`$ carry the $`R_{\mathsf A}(i)`$ largest values of colour $`\mathsf A`$ and the $`i-R_{\mathsf A}(i)`$ largest values of colour $`\mathsf B`$. The set $`\{n-i+1,\dots,n\}`$ consists of the $`k_{\mathsf A}-C_{\mathsf A}(n-i)`$ largest values of colour $`\mathsf A`$ and of the largest values of colour $`\mathsf B`$ (in number $`i-k_{\mathsf A}+C_{\mathsf A}(n-i)`$). Hence $`\pi([1,i])=[n-i+1,n]`$ if and only if $`R_{\mathsf A}(i)=k_{\mathsf A}-C_{\mathsf A}(n-i)`$, that is $`h(i)=0`$.

(b) If $`i`$ is a cut, no edge $`\{i',j'\}`$ with $`i'\le i\lt j'`$ exists, since $`\pi(i')\ge n-i+1>\pi(j')`$. Conversely, if no edge crosses $`i`$ (that is, $`\pi(i')>\pi(j')`$ whenever $`i'\le i\lt j'`$), then $`i`$ is a cut. Next, every component is an interval: if $`i\lt b\lt j`$ with $`i,j`$ in a component $`Q`$ and $`b\notin Q`$, a path from $`i`$ to $`j`$ in $`Q`$ contains an edge $`\{i',j'\}`$ with $`i'\lt b\lt j'`$, and $`\pi(i')\lt \pi(j')`$ forces $`\pi(i')\lt \pi(b)`$ or $`\pi(b)\lt \pi(j')`$, so $`b`$ is adjacent to $`i'`$ or $`j'`$, a contradiction. A component $`[a,b]`$ is crossed by no edge at $`a-1`$ and $`b`$, so these are cuts, and for $`a\le i\lt b`$ a path from $`a`$ to $`b`$ inside the component crosses $`i`$, so $`i`$ is not a cut. The last assertion follows from $`\pi([1,a-1])=[n-a+2,n]`$ and $`\pi([1,b])=[n-b+1,n]`$.

(c) There are no edges between different components, so $`\kappa'`$ is again a proper $`2`$-colouring. We use (2); recall that a position and its value have the same colour. Let $`V=\pi([a,b])=[n-b+1,n-a+1]`$. For $`i\le a-1`$ the sets $`[1,i]`$ and $`[n-i+1,n]`$ are disjoint from $`[a,b]`$ and $`V`$, so $`h'(i)=h(i)`$. For $`i\ge b`$ they contain $`[a,b]`$ and $`V`$ respectively, and the exchange changes the number of $`\mathsf A`$-positions in $`[a,b]`$ and the number of $`\mathsf A`$-values in $`V`$ by the same amount (these numbers are equal), so $`h'(i)=h(i)`$. Finally let $`a-1\le i\le b`$. The positions $`[1,a-1]`$ carry exactly the values $`[n-a+2,n]`$, so their contributions to the two terms of (2) cancel, and

```math
h(i)=\#\{l\in[a,i]:\kappa(l)=\mathsf A\}-\#\{v\in[n-i+1,n-a+1]:C_v=\mathsf A\}.
```

Both intervals $`[a,i]`$ and $`[n-i+1,n-a+1]`$ have $`i-a+1`$ elements and lie in $`[a,b]`$ and $`V`$ respectively, where all colours are exchanged. Therefore

```math
\begin{aligned}
h'(i)&=\bigl(i-a+1-\#\{l\in[a,i]:\kappa(l)=\mathsf A\}\bigr)
\\ &\qquad-\bigl(i-a+1-\#\{v\in[n-i+1,n-a+1]:C_v=\mathsf A\}\bigr)=-h(i).
\end{aligned}
```

∎

**Definition 2.3.** A colouring is *canonical* if its height function satisfies $`h\ge0`$ and every flat step at height $`0`$ (that is, every $`i`$ with $`h(i-1)=h(i)=0`$) is $`\mathsf A\mathsf A`$. Let $`\mathcal W_n`$ be the set of pairs $`(R,C)`$ of words with the same number of letters $`\mathsf A`$ whose height function has these two properties.

**Proposition 2.4.** Every $`\pi\in\mathfrak S_n(123)`$ has exactly one canonical colouring. The map sending $`\pi`$ to the words of its canonical colouring is a bijection $`\mathfrak S_n(123)\to\mathcal W_n`$, with inverse $`\Phi`$.

*Proof.* By Lemma 2.1(a), $`\pi`$ has a colouring $`\kappa`$. The colourings of $`\pi`$ are the proper $`2`$-colourings of $`\Gamma_\pi`$, obtained from $`\kappa`$ by exchanging colours on an arbitrary set of components. Let $`[a,b]`$ be a component with $`a\lt b`$. By Lemma 2.2(a),(b), $`h(i)\ne0`$ for $`a\le i\lt b`$; by (1) $`h`$ cannot change sign there, and by Lemma 2.2(c) exactly one of the two colourings of $`[a,b]`$ makes $`h>0`$ on $`[a,b-1]`$, independently of the other components. If $`\{i\}`$ is a singleton component, then $`i-1,i`$ are cuts, $`\pi(i)=n+1-i`$, and the $`i`$-th step of $`h`$ is $`(\kappa(i),\kappa(i))`$, a flat step at height $`0`$. Conversely, if $`h(i-1)=h(i)=0`$ then $`\{i\}`$ is a singleton component by Lemma 2.2. Since $`h`$ vanishes at cuts, $`\kappa`$ is canonical if and only if $`h>0`$ inside every non-singleton component and every singleton component has colour $`\mathsf A`$. This determines $`\kappa`$ uniquely.

If $`(R,C)\in\mathcal W_n`$, then $`\pi=\Phi(R,C)`$ avoids $`123`$ and has a colouring with words $`(R,C)`$; this colouring is canonical, hence it is the canonical colouring of $`\pi`$. Together with Lemma 2.1(b) this proves the bijection. ∎

### 2.3 Fixed points and excedances

For words $`R,C`$ as above put $`T_{\mathsf A}(i)=R_{\mathsf A}(i)+C_{\mathsf A}(i)`$ and $`T_{\mathsf B}(i)=2i-T_{\mathsf A}(i)`$ for $`0\le i\le n`$; thus $`T_X(i)`$ is the number of occurrences of the letter $`X`$ among $`R_1,\dots,R_i,C_1,\dots,C_i`$, and $`T_X(n)=2k_X`$. Put $`d_i=T_{\mathsf A}(i)-T_{\mathsf A}(i-1)\in\{0,1,2\}`$ for $`1\le i\le n`$. An index $`i`$ is *mixed* if $`d_i=1`$, i.e. if $`\{R_i,C_i\}=\{\mathsf A,\mathsf B\}`$.

**Lemma 2.5.** Let $`\kappa`$ be a colouring of $`\pi\in\mathfrak S_n`$ with words $`(R,C)`$, and let $`i\in[n]`$, $`X=R_i`$.

- (a) $`\pi(i)>i`$ if and only if $`T_X(i)\le k_X`$.
- (b) $`\pi(i)=i`$ if and only if $`C_i=X`$ and $`T_X(i)=k_X+1`$; in that case $`T_X(i-1)=k_X-1`$.
- (c) $`\pi`$ is a derangement if and only if, for each $`X\in\{\mathsf A,\mathsf B\}`$, the value $`k_X`$ occurs in the sequence $`T_X(0),T_X(1),\dots,T_X(n)`$.

*Proof.* Let $`s=\#\{l\le i:R_l=X\}`$, so that $`i`$ is the $`s`$-th position of colour $`X`$. By Lemma 2.1(b), $`\pi(i)`$ is the $`s`$-th largest, i.e. the $`(k_X+1-s)`$-th smallest, value of colour $`X`$. Let $`c=\#\{v\le i:C_v=X\}`$; then $`T_X(i)=s+c`$.

(a) $`\pi(i)>i`$ if and only if fewer than $`k_X+1-s`$ values of colour $`X`$ are $`\le i`$, i.e. $`c\le k_X-s`$, i.e. $`T_X(i)\le k_X`$.

(b) If $`\pi(i)=i`$ then $`C_i=\kappa(i)=X`$ and $`i`$ is the $`c`$-th smallest value of colour $`X`$, so $`c=k_X+1-s`$. Conversely, if $`C_i=X`$ and $`c=k_X+1-s`$, the $`(k_X+1-s)`$-th smallest value of colour $`X`$ is $`i`$ itself, so $`\pi(i)=i`$. In that case $`R_i=C_i=X`$ contributes $`2`$ to $`T_X(i)-T_X(i-1)`$.

(c) The sequence $`T_X`$ starts at $`0\le k_X`$, ends at $`2k_X\ge k_X`$, and increases by $`0`$, $`1`$ or $`2`$ at each step. It misses $`k_X`$ if and only if $`T_X(i-1)=k_X-1`$ and $`T_X(i)=k_X+1`$ for some $`i`$; then $`R_i=C_i=X`$ and $`\pi(i)=i`$ by (b). Conversely a fixed point produces such a jump by (b). ∎

In particular, $`\mathop{\mathrm{exc}}\pi=\#\{i\in[n]:T_{R_i}(i)\le k_{R_i}\}`$.

## 3. Groups and their product structure

From now on $`\pi\in\mathfrak D_n(123)`$, $`(R,C)\in\mathcal W_n`$ are the words of its canonical colouring, and $`h`$, $`T_X`$, $`k_X`$, $`d_i`$ are as in Section 2. Put $`m=\lfloor n/2\rfloor`$ and, for $`0\le i\le m`$,

```math
K_i=h(i)+h(n-i),\qquad N_{\mathsf A}(i)=T_{\mathsf A}(n-i)-T_{\mathsf A}(i),\qquad N_{\mathsf B}(i)=2(n-2i)-N_{\mathsf A}(i).
```

Thus $`N_X(i)`$ is the number of occurrences of $`X`$ among $`R_l,C_l`$ for $`i\lt l\le n-i`$. A direct computation gives

```math
K_i=T_{\mathsf A}(i)+T_{\mathsf A}(n-i)-2k_{\mathsf A}, \tag{3}
```

an identity valid for any pair of words with the same number of letters $`\mathsf A`$.

**Lemma 3.1.**

- (a) $`K_i\le N_{\mathsf A}(i)\iff T_{\mathsf A}(i)\le k_{\mathsf A}`$, $`K_i\le N_{\mathsf B}(i)\iff T_{\mathsf B}(n-i)\ge k_{\mathsf B}`$, and $`K_i\equiv N_{\mathsf A}(i)\equiv N_{\mathsf B}(i)\pmod 2`$.
- (b) The set $`\{i\in[0,m]:K_i\le\min(N_{\mathsf A}(i),N_{\mathsf B}(i))\}`$ is an interval $`[0,r]`$.
- (c) $`K_r=\min(N_{\mathsf A}(r),N_{\mathsf B}(r))`$.

*Proof.* (a) By (3), $`N_{\mathsf A}(i)-K_i=2(k_{\mathsf A}-T_{\mathsf A}(i))`$ and $`N_{\mathsf B}(i)-K_i=2(n-2i)-2T_{\mathsf A}(n-i)+2k_{\mathsf A}=2(T_{\mathsf B}(n-i)-k_{\mathsf B})`$.

(b) $`T_{\mathsf A}(i)`$ is nondecreasing and $`T_{\mathsf B}(n-i)`$ is nonincreasing in $`i`$, so by (a) the set is an initial segment; it contains $`0`$ because $`T_{\mathsf A}(0)=0\le k_{\mathsf A}`$ and $`T_{\mathsf B}(n)=2k_{\mathsf B}\ge k_{\mathsf B}`$.

(c) Suppose first $`r\lt m`$. Then $`T_{\mathsf A}(r+1)>k_{\mathsf A}`$ or $`T_{\mathsf B}(n-r-1)\lt k_{\mathsf B}`$. In the first case $`T_{\mathsf A}(r)\le k_{\mathsf A}\lt T_{\mathsf A}(r+1)`$, and since $`T_{\mathsf A}`$ increases by at most $`2`$ and takes the value $`k_{\mathsf A}`$ (Lemma 2.5(c)), $`T_{\mathsf A}(r)=k_{\mathsf A}`$, i.e. $`K_r=N_{\mathsf A}(r)`$. In the second case $`T_{\mathsf B}(n-r-1)\lt k_{\mathsf B}\le T_{\mathsf B}(n-r)`$ gives $`T_{\mathsf B}(n-r)=k_{\mathsf B}`$ in the same way, i.e. $`K_r=N_{\mathsf B}(r)`$. Together with $`K_r\le\min(N_{\mathsf A}(r),N_{\mathsf B}(r))`$ this proves (c). If $`r=m`$ and $`n`$ is even, then $`N_{\mathsf A}(m)=N_{\mathsf B}(m)=0`$ and $`0\le K_m\le0`$ since $`h\ge0`$. If $`r=m`$ and $`n`$ is odd, then $`N_{\mathsf A}(m)=d_{m+1}`$ and $`N_{\mathsf B}(m)=2-d_{m+1}`$; if $`d_{m+1}\in\{0,2\}`$ the minimum is $`0`$ and $`K_m=0`$ as before, and if $`d_{m+1}=1`$ the minimum is $`1`$ while $`K_m\in\{0,1\}`$ is odd by (a), so $`K_m=1`$. ∎

**Definition 3.2.** Let $`r=r(\pi)`$ be as in Lemma 3.1(b). The *central window* of $`\pi`$ is $`J=\{r+1,\dots,n-r\}`$, and its *central word* is $`\delta(\pi)=(d_{r+1},\dots,d_{n-r})\in\{0,1,2\}^{n-2r}`$. For $`r\in[0,m]`$ and $`\delta\in\{0,1,2\}^{n-2r}`$ the *group* $`\mathcal G(r,\delta)`$ is the set of $`\pi\in\mathfrak D_n(123)`$ with $`r(\pi)=r`$ and $`\delta(\pi)=\delta`$. For a group we put

```math
\sigma=\sum_l\delta_l,\quad \tau=2(n-2r)-\sigma,\quad K=\min(\sigma,\tau),\quad M=\#\{l:\delta_l=1\},\quad a=\frac{K-M}2 .
```

Since $`\sigma=M+2\#\{l:\delta_l=2\}`$ and $`\tau=M+2\#\{l:\delta_l=0\}`$, we have $`K\ge M`$ and $`K\equiv M\pmod 2`$, so $`a`$ is a nonnegative integer. For $`\pi\in\mathcal G(r,\delta)`$ we have $`\sigma=N_{\mathsf A}(r)`$, $`\tau=N_{\mathsf B}(r)`$ and $`K=K_r`$ by Lemma 3.1(c).

**Lemma 3.3.** Let $`\pi\in\mathcal G(r,\delta)`$. For $`r\le i\le n-r`$,

```math
T_{\mathsf A}(i)-k_{\mathsf A}=\frac{K-\sigma}2+\sum_{r\lt l\le i}d_l,\qquad
T_{\mathsf B}(i)-k_{\mathsf B}=-\frac{K+\tau}2+\sum_{r\lt l\le i}(2-d_l). \tag{4}
```

In particular these numbers depend only on $`(r,\delta)`$. Moreover $`T_X(i)\le k_X`$ for $`i\le r`$ and $`T_X(i)\ge k_X`$ for $`i\ge n-r`$, for both colours $`X`$, and $`\pi`$ has no index $`i\notin J`$ at which some $`T_X`$ jumps from $`k_X-1`$ to $`k_X+1`$.

*Proof.* From (3) and $`N_{\mathsf A}(r)=T_{\mathsf A}(n-r)-T_{\mathsf A}(r)`$ we get $`T_{\mathsf A}(r)-k_{\mathsf A}=(K-\sigma)/2`$, and $`T_{\mathsf B}(r)-k_{\mathsf B}=2r-n-(T_{\mathsf A}(r)-k_{\mathsf A})=-(K+\tau)/2`$ because $`\sigma+\tau=2(n-2r)`$. This gives (4). Evaluating at $`i=n-r`$ gives $`T_{\mathsf A}(n-r)-k_{\mathsf A}=(K+\sigma)/2\ge0`$ and $`T_{\mathsf B}(n-r)-k_{\mathsf B}=(\tau-K)/2\ge0`$, while $`T_{\mathsf A}(r)-k_{\mathsf A}\le0`$ and $`T_{\mathsf B}(r)-k_{\mathsf B}\le0`$ since $`K\le\min(\sigma,\tau)`$. The monotonicity of $`T_X`$ gives the inequalities for $`i\le r`$ and $`i\ge n-r`$. A jump to $`k_X+1`$ cannot occur at $`i\le r`$, and a jump from $`k_X-1`$ cannot occur at $`i>n-r`$ because then $`T_X(i-1)\ge k_X`$. ∎

**Lemma 3.4.** Let $`\pi\in\mathcal G(r,\delta)`$. Then $`h(i)>0`$ for every $`i`$ with $`r\lt i\lt n-r`$.

*Proof.* If $`r\lt i\lt n-r`$ then $`\min(i,n-i)\in(r,m]`$, and $`h(i)`$, $`h(n-i)`$ play symmetric roles; so it suffices to show $`h(i)>0`$ and $`h(n-i)>0`$ for $`r\lt i\le m`$. By Lemma 3.1(b), for such $`i`$ either $`T_{\mathsf A}(i)>k_{\mathsf A}`$ or $`T_{\mathsf B}(n-i)\lt k_{\mathsf B}`$. In the first case, as $`i\le n-i`$,

```math
\begin{aligned}
h(i)&=R_{\mathsf A}(i)+C_{\mathsf A}(n-i)-k_{\mathsf A}\ge T_{\mathsf A}(i)-k_{\mathsf A}>0,
\\ h(n-i)&=R_{\mathsf A}(n-i)+C_{\mathsf A}(i)-k_{\mathsf A}\ge T_{\mathsf A}(i)-k_{\mathsf A}>0.
\end{aligned}
```

In the second case, with $`R_{\mathsf B}(i)=i-R_{\mathsf A}(i)`$ and $`C_{\mathsf B}(i)=i-C_{\mathsf A}(i)`$ one checks $`h(i)=k_{\mathsf B}-R_{\mathsf B}(i)-C_{\mathsf B}(n-i)`$, and hence

```math
\begin{aligned}
h(i)&\ge k_{\mathsf B}-R_{\mathsf B}(n-i)-C_{\mathsf B}(n-i)=k_{\mathsf B}-T_{\mathsf B}(n-i)>0,
\\ h(n-i)&=k_{\mathsf B}-R_{\mathsf B}(n-i)-C_{\mathsf B}(i)\ge k_{\mathsf B}-T_{\mathsf B}(n-i)>0.
\end{aligned}
```

∎

### 3.1 Ballot paths

Let $`\mathcal P_r(h)`$ be the set of sequences of $`r`$ steps, each step being one of $`U=(\mathsf A,\mathsf B)`$, $`D=(\mathsf B,\mathsf A)`$, $`F_{\mathsf A}=(\mathsf A,\mathsf A)`$, $`F_{\mathsf B}=(\mathsf B,\mathsf B)`$, with height changes $`+1,-1,0,0`$ respectively, that start at height $`0`$, end at height $`h`$, never go below height $`0`$, and never use $`F_{\mathsf B}`$ at height $`0`$. Put $`b_{r,h}=\#\mathcal P_r(h)`$.

**Lemma 3.5.** For $`r\ge0`$ and $`h\ge0`$,

```math
b_{r,h}=\binom{2r}{r-h}-\binom{2r}{r-h-1}=\frac{(2h+1)\,(2r)!}{(r-h)!\,(r+h+1)!},
```

with the convention $`1/k!=0`$ for $`k\lt 0`$. In particular $`b_{r,0}=C_r`$.

*Proof.* Replace $`U`$, $`D`$, $`F_{\mathsf A}`$, $`F_{\mathsf B}`$ by the pairs of unit steps $`uu`$, $`dd`$, $`ud`$, $`du`$. This is a bijection from $`\mathcal P_r(h)`$ onto the set of $`\pm1`$ paths of length $`2r`$ from $`0`$ to $`2h`$ that never go below $`0`$: at even times the heights are doubled, the intermediate height of $`uu`$, $`dd`$, $`ud`$ lies between or above the two even heights, and that of $`du`$ from height $`2x`$ is $`2x-1`$, which is nonnegative exactly when $`x\ge1`$. By the reflection principle the number of such paths is $`\binom{2r}{r+h}-\binom{2r}{r+h+1}`$, which equals the stated expressions. ∎

### 3.2 The product structure

For $`\pi\in\mathcal G(r,\delta)`$ define:

- the *left path* $`\lambda(\pi)=\bigl((R_1,C_n),(R_2,C_{n-1}),\dots,(R_r,C_{n+1-r})\bigr)`$, the first $`r`$ steps of $`h`$; its heights are $`h(0),\dots,h(r)`$;
- the *right path* $`\rho(\pi)=\bigl((C_1,R_n),(C_2,R_{n-1}),\dots,(C_r,R_{n+1-r})\bigr)`$; by (1), $`h(n-j)-h(n-j+1)=\mathbf 1[C_j=\mathsf A]-\mathbf 1[R_{n+1-j}=\mathsf A]`$, so its heights are $`h(n),h(n-1),\dots,h(n-r)`$, and its $`j`$-th step is flat at height $`0`$ exactly when the $`(n+1-j)`$-th step of $`h`$ is, with the same letters;
- the *orientation* $`\varepsilon(\pi)`$, which records, for each mixed central index $`i\in J`$, the pair $`(R_i,C_i)\in\{(\mathsf A,\mathsf B),(\mathsf B,\mathsf A)\}`$.

Let $`u(\pi)`$ be the number of mixed central indices with $`(R_i,C_i)=(\mathsf A,\mathsf B)`$.

**Proposition 3.6.** Let $`\mathcal G(r,\delta)`$ be nonempty. The map $`\pi\mapsto(\lambda(\pi),\rho(\pi),\varepsilon(\pi))`$ is a bijection from $`\mathcal G(r,\delta)`$ onto the set of triples $`(\lambda,\rho,\varepsilon)`$ such that, for some $`H\in[0,K]`$,

```math
\lambda\in\mathcal P_r(H),\qquad \rho\in\mathcal P_r(K-H),\qquad u(\varepsilon)=\frac{K+M}2-H,
```

where $`\varepsilon`$ is any orientation of the $`M`$ mixed indices of $`J`$ and $`u(\varepsilon)`$ is the number of them oriented $`(\mathsf A,\mathsf B)`$. Consequently $`\#\mathcal G(r,\delta)=\sum_{H}b_{r,H}\,b_{r,K-H}\binom{M}{(K+M)/2-H}`$.

*Proof.* The letters $`R_i,C_i`$ with $`i\le r`$ or $`i>n-r`$ are exactly the letters occurring in $`\lambda`$ and $`\rho`$, and the letters $`R_i,C_i`$ with $`i\in J`$ are determined by $`\delta`$ and $`\varepsilon`$. Hence the map is injective, by Proposition 2.4.

*The image is contained in the stated set.* Since the colouring is canonical, $`\lambda`$ and $`\rho`$ never go below $`0`$ and have no flat $`\mathsf B\mathsf B`$ step at height $`0`$. Their final heights are $`H=h(r)`$ and $`h(n-r)=K_r-H=K-H`$. Counting letters $`\mathsf A`$, the outer indices contribute $`H-(K-H)`$ to $`\#\{\mathsf A\text{ in }R\}-\#\{\mathsf A\text{ in }C\}`$ (each up step of $`\lambda`$ or down step of $`\rho`$ contributes $`+1`$, and so on), the non-mixed central indices contribute $`0`$, and the mixed ones contribute $`u-(M-u)`$. Since both words contain $`k_{\mathsf A}`$ letters $`\mathsf A`$, $`2H-K+2u-M=0`$.

*Surjectivity.* Fix $`\pi_0\in\mathcal G(r,\delta)`$ and a triple $`(\lambda,\rho,\varepsilon)`$ as in the statement. Let $`(R,C)`$ be the words whose outer letters are read from $`\lambda,\rho`$ and whose central letters are given by $`\delta`$ and $`\varepsilon`$. By the balance condition, $`R`$ and $`C`$ contain the same number $`k_{\mathsf A}`$ of letters $`\mathsf A`$. Let $`h`$, $`T_X`$, $`K_i`$ refer to $`(R,C)`$. Then $`h`$ follows $`\lambda`$ on $`[0,r]`$ and $`\rho`$ (backwards) on $`[n-r,n]`$, so $`h\ge0`$ there, $`h(r)=H`$, $`h(n-r)=K-H`$, and by (3), $`K_r=K`$. The proof of Lemma 3.3 used only the values $`K_r=K`$ and $`d_l=\delta_l`$ ($`l\in J`$), so (4) holds for $`(R,C)`$; hence for $`i\in[r,n-r]`$ the numbers $`T_X(i)-k_X`$ are the same for $`(R,C)`$ and for $`\pi_0`$.

We claim $`(R,C)\in\mathcal W_n`$. On the outer parts this follows from the properties of $`\lambda`$ and $`\rho`$. For $`r\lt i\le m`$ the condition of Lemma 3.1(b) involves only $`T_{\mathsf A}(i)-k_{\mathsf A}`$ and $`T_{\mathsf B}(n-i)-k_{\mathsf B}`$, so it fails for $`(R,C)`$ because it fails for $`\pi_0`$; the proof of Lemma 3.4 then shows $`h(i)>0`$ for $`r\lt i\lt n-r`$. If $`\lvert J\rvert\ge2`$, every central step has an endpoint in $`(r,n-r)`$, hence is not a flat step at height $`0`$. If $`\lvert J\rvert=1`$, then $`n`$ is odd, $`r=m`$ and $`J=\{m+1\}`$; for $`\pi_0`$, $`\delta=(2)`$ is impossible (by (4) $`T_{\mathsf A}`$ would jump from $`k_{\mathsf A}-1`$ to $`k_{\mathsf A}+1`$ at $`m+1`$, a fixed point by Lemma 2.5), and $`\delta=(0)`$ is impossible (then $`K=0`$, so $`h(m)=h(m+1)=0`$ and the $`(m+1)`$-th step $`(R_{m+1},C_{m+1})`$ would be a flat step $`\mathsf B\mathsf B`$ at height $`0`$). So $`\delta=(1)`$, $`K=1`$, and one of $`h(m),h(m+1)`$ is positive. This proves the claim.

Let $`\pi=\Phi(R,C)`$. By Proposition 2.4, $`(R,C)`$ are the words of its canonical colouring. By Lemma 3.3 (for $`\pi_0`$ and for $`(R,C)`$), $`T_X(r)\le k_X\le T_X(n-r)`$, no jump over $`k_X`$ occurs outside $`J`$, and inside $`J`$ the sequence $`T_X-k_X`$ is the same as for $`\pi_0`$; hence $`T_X`$ takes the value $`k_X`$ and $`\pi`$ is a derangement by Lemma 2.5(c). The condition of Lemma 3.1(b) holds at $`i=r`$ (by Lemma 3.1(a), since $`K_r=K\le\min(\sigma,\tau)`$) and, if $`r\lt m`$, fails at $`r+1`$, as for $`\pi_0`$. So $`r(\pi)=r`$, $`\delta(\pi)=\delta`$, and $`\pi\in\mathcal G(r,\delta)`$ is the preimage of the given triple. The cardinality formula follows from Lemma 3.5. ∎

## 4. Excedances inside a group

Let $`\pi\in\mathfrak D_n(123)`$ with canonical words $`(R,C)`$. An *occurrence* is a pair (word, index), that is $`R_i`$ or $`C_i`$; an occurrence of the letter $`X`$ at index $`i`$ is *eligible* if $`T_X(i)\le k_X`$. Let $`e_i\in\{0,1,2\}`$ be the number of eligible occurrences among $`R_i`$ and $`C_i`$. A mixed index $`i`$ is *active* if $`e_i=1`$, i.e. if exactly one of $`T_{\mathsf A}(i)\le k_{\mathsf A}`$, $`T_{\mathsf B}(i)\le k_{\mathsf B}`$ holds; let $`\mathrm{Act}(\pi)`$ be the set of active indices and $`L=\#\mathrm{Act}(\pi)`$.

**Lemma 4.1.**

- (a) For each colour $`X`$ there are exactly $`k_X`$ eligible occurrences of $`X`$; hence $`\sum_ie_i=n`$.
- (b) There is a colour $`X^*`$ such that, for each $`i\in\mathrm{Act}(\pi)`$, the eligible occurrence at $`i`$ is the one of colour $`X^*`$.
- (c) $`\mathop{\mathrm{exc}}\pi=\dfrac{n-L}2+\#\{i\in\mathrm{Act}(\pi):R_i=X^*\}`$.
- (d) If $`\pi\in\mathcal G(r,\delta)`$, then $`\mathrm{Act}(\pi)\subseteq J`$, and $`\mathrm{Act}(\pi)`$, $`L`$ and $`X^*`$ depend only on $`(r,\delta)`$.

*Proof.* (a) The set $`\{i:T_X(i)\le k_X\}`$ is an interval $`[0,p_X]`$, and by Lemma 2.5(c) $`T_X(p_X)=k_X`$. The eligible occurrences of $`X`$ are the occurrences of $`X`$ at indices $`\le p_X`$, and there are $`T_X(p_X)=k_X`$ of them.

(b) The active indices lie in the symmetric difference of $`[1,p_{\mathsf A}]`$ and $`[1,p_{\mathsf B}]`$, which is $`(p_{\mathsf B},p_{\mathsf A}]`$ or $`(p_{\mathsf A},p_{\mathsf B}]`$; take $`X^*=\mathsf A`$ in the first case and $`X^*=\mathsf B`$ in the second (if $`L=0`$, $`X^*`$ is arbitrary).

(c) By Lemma 2.5(a), $`\mathop{\mathrm{exc}}\pi`$ is the number of eligible occurrences in $`R`$. If $`i`$ is not mixed, $`R_i=C_i`$ and $`e_i\in\{0,2\}`$; if $`i`$ is mixed and not active, $`e_i\in\{0,2\}`$ as well. In both cases $`R_i`$ is eligible if and only if $`e_i=2`$, so $`i`$ contributes $`e_i/2`$. An active index contributes $`1`$ if $`R_i=X^*`$ and $`0`$ otherwise. Summing and using (a), $`\mathop{\mathrm{exc}}\pi=\frac12\bigl(n-L\bigr)+\#\{i\in\mathrm{Act}(\pi):R_i=X^*\}`$.

(d) If $`i\le r`$ then both $`T_X(i)\le k_X`$ (Lemma 3.3), so $`e_i\ne1`$. If $`i>n-r`$ is mixed, both $`T_X`$ increase by $`1`$ at $`i`$, so $`T_X(i)\ge T_X(n-r)+1\ge k_X+1`$ and $`e_i=0`$. Thus $`\mathrm{Act}(\pi)\subseteq J`$. For $`i\in J`$, whether $`i`$ is mixed is given by $`\delta`$, and the numbers $`T_X(i)-k_X`$ depend only on $`(r,\delta)`$ by (4); so $`\mathrm{Act}(\pi)`$, and with it $`L`$ and $`X^*`$, depend only on $`(r,\delta)`$. ∎

By Lemma 4.1(a),(c), $`n-L`$ is even. For a group $`\mathcal G(r,\delta)`$ let

```math
w(u)=b_{r,a+u}\,b_{r,a+M-u}\quad(0\le u\le M),\qquad Q(t)=\sum_{u=0}^M\binom Mu w(u)\,t^u,
```

and let $`P(x_1,\dots,x_M)=\sum_{S\subseteq[M]}w(\lvert S\rvert)\prod_{i\in S}x_i`$ be the symmetric multi-affine polynomial with diagonal $`P(t,\dots,t)=Q(t)`$. Note that $`w(u)=w(M-u)`$.

**Proposition 4.2.** Let $`\mathcal G(r,\delta)`$ be nonempty, and let $`L`$ be its number of active indices. Then

```math
E_{r,\delta}(t):=\sum_{\pi\in\mathcal G(r,\delta)}t^{\mathop{\mathrm{exc}}\pi}=t^{(n-L)/2}\,P(\underbrace{t,\dots,t}_{L},\underbrace{1,\dots,1}_{M-L}).
```

*Proof.* Identify the mixed indices of $`J`$ with $`[M]`$, the active ones with $`[L]`$, and an orientation $`\varepsilon`$ with the set $`S\subseteq[M]`$ of indices oriented $`(\mathsf A,\mathsf B)`$. By Proposition 3.6, the number of $`\pi\in\mathcal G(r,\delta)`$ with $`\varepsilon(\pi)=S`$ is $`\sum_Hb_{r,H}b_{r,K-H}`$ over $`H=(K+M)/2-\lvert S\rvert`$, that is $`b_{r,a+M-\lvert S\rvert}\,b_{r,a+\lvert S\rvert}=w(\lvert S\rvert)`$. If $`X^*=\mathsf A`$, Lemma 4.1(c),(d) gives $`\mathop{\mathrm{exc}}\pi=(n-L)/2+\lvert S\cap[L]\rvert`$ for all these $`\pi`$, whence $`E_{r,\delta}(t)=t^{(n-L)/2}\sum_Sw(\lvert S\rvert)t^{\lvert S\cap[L]\rvert}`$, which is the stated value. If $`X^*=\mathsf B`$, the exponent is $`(n-L)/2+\lvert [L]\setminus S\rvert`$; replacing $`S`$ by its complement and using $`w(u)=w(M-u)`$ gives the same polynomial. ∎

## 5. Operations preserving gamma-positivity

For an integer $`d\ge0`$ let $`g_{d,j}(t)=t^j(1+t)^{d-2j}`$ for $`0\le j\le\lfloor d/2\rfloor`$, and let $`\Gamma^{+}_d`$ be the set of polynomials $`\sum_jc_jg_{d,j}`$ with all $`c_j\ge0`$. Every element of $`\Gamma^{+}_d`$ is palindromic with centre $`d/2`$, and $`t^eg_{d,j}=g_{d+2e,j+e}`$, so

```math
f\in\Gamma^{+}_d\ \Longrightarrow\ t^ef\in\Gamma^{+}_{d+2e}\qquad(e\ge0). \tag{5}
```

The coefficients $`c_j`$ of a palindromic polynomial of centre $`d/2`$ are fixed linear functions of its ordinary coefficients; hence a limit of elements of $`\Gamma^{+}_d`$ (coefficientwise, with degree $`\le d`$) lies in $`\Gamma^{+}_d`$.

**Lemma 5.1** (Diagonal multipliers)**.** Let $`d\ge0`$, let $`x`$ be a real number, and let $`\Theta`$ and $`\Theta_x`$ be the linear operators on polynomials of degree $`\le d`$ defined by $`\Theta(t^u)=u(d-u)\,t^u`$ and $`\Theta_x(t^u)=(x-u)(x-d+u)\,t^u`$. Then

```math
\begin{aligned}
\Theta\,g_{d,j}&=j(d-j)\,g_{d,j}+(d-2j)(d-2j-1)\,g_{d,j+1},
\\ \Theta_x\,g_{d,j}&=(x-j)(x-d+j)\,g_{d,j}+(d-2j)(d-2j-1)\,g_{d,j+1},
\end{aligned}
```

where the second term is absent when $`d-2j\le1`$ (its coefficient is then $`0`$). In particular $`\Theta(\Gamma^{+}_d)\subseteq\Gamma^{+}_d`$.

*Proof.* Put $`s=d-2j`$, so $`g_{d,j}=\sum_{v=0}^s\binom svt^{j+v}`$. Since $`(j+v)(d-j-v)=j(d-j)+v(s-v)`$ and $`v(s-v)\binom sv=s(s-1)\binom{s-2}{v-1}`$,

```math
\Theta g_{d,j}=j(d-j)g_{d,j}+s(s-1)\sum_v\binom{s-2}{v-1}t^{j+v}=j(d-j)g_{d,j}+s(s-1)\,t^{j+1}(1+t)^{s-2}.
```

The second formula follows from $`(x-u)(x-d+u)=x(x-d)+u(d-u)`$ and $`x(x-d)+j(d-j)=(x-j)(x-d+j)`$. Both coefficients in the first formula are nonnegative since $`0\le j\le d/2`$ and $`s(s-1)\ge0`$ for integers $`s\ge0`$. ∎

For integers $`p,q`$ and $`0\le u\le d`$ put, with the convention $`1/k!=0`$ for $`k\lt 0`$,

```math
W_{p,q}(u)=\frac1{(p-u)!\,(p-d+u)!\,(q-u)!\,(q-d+u)!},\qquad S_{p,q}(t)=\sum_{u=0}^d\binom du W_{p,q}(u)\,t^u .
```

**Lemma 5.2.** For all integers $`p,q`$ and $`d\ge0`$, $`S_{p,q}\in\Gamma^{+}_d`$.

*Proof.* If $`p\lt \lceil d/2\rceil`$, then for every $`u`$ one of $`p-u`$, $`p-d+u`$ is negative (their sum is $`2p-d\lt 0`$), so $`S_{p,q}=0`$; similarly if $`q\lt \lceil d/2\rceil`$. Assume $`p,q\ge\lceil d/2\rceil`$ and fix an integer $`N\ge\max(p,q,d)`$. Starting from $`f=g_{d,0}=(1+t)^d\in\Gamma^{+}_d`$, apply successively $`\Theta_N,\Theta_{N-1},\dots,\Theta_{p+1}`$ and then $`\Theta_N,\Theta_{N-1},\dots,\Theta_{q+1}`$.

*Every intermediate polynomial lies in* $`\Gamma^{+}_d`$. Consider one of the two descents, and let $`x`$ be the parameter of the operator about to be applied. We show by induction that every $`g_{d,j}`$ occurring with nonzero coefficient satisfies $`j\ge d-x`$. This holds for $`x=N\ge d`$. Since $`x>p\ge\lceil d/2\rceil\ge j`$ (resp. $`x>q`$), we have $`x-j>0`$, and $`x-d+j\ge0`$ by the induction hypothesis; so by Lemma 5.1 all coefficients produced by $`\Theta_x`$ are nonnegative. Moreover, $`\Theta_x`$ sends $`g_{d,j}`$ to a combination of $`g_{d,j}`$ and $`g_{d,j+1}`$, and the coefficient of $`g_{d,j}`$ vanishes for $`j=d-x`$; hence after applying $`\Theta_x`$ only blocks with $`j\ge d-x+1=d-(x-1)`$ occur, which is the induction hypothesis for the next parameter $`x-1`$. (At the start of the second descent the hypothesis holds trivially since $`x=N\ge d`$.)

*The result.* For $`0\le u\le d\le N`$ one has $`\prod_{x=p+1}^N(x-u)(x-d+u)=(N-u)!\,(N-d+u)!\big/\bigl((p-u)!\,(p-d+u)!\bigr)`$ with our convention (if $`u>p`$ the factor $`x=u`$ occurs and both sides vanish, and symmetrically if $`d-u>p`$). Hence the final polynomial is

```math
\sum_{u=0}^d\binom du\bigl((N-u)!\,(N-d+u)!\bigr)^2W_{p,q}(u)\,t^u\in\Gamma^{+}_d .
```

Dividing by $`(N!\,(N-d)!)^2`$, the polynomial $`\sum_u\binom du\rho_N(u)W_{p,q}(u)t^u`$ with $`\rho_N(u)=\bigl((N-u)!(N-d+u)!/(N!(N-d)!)\bigr)^2`$ lies in $`\Gamma^{+}_d`$. For fixed $`d`$ and $`u`$, $`\rho_N(u)\to1`$ as $`N\to\infty`$, since $`(N-u)!/N!\sim N^{-u}`$ and $`(N-d+u)!/(N-d)!\sim N^{u}`$. Letting $`N\to\infty`$ gives $`S_{p,q}\in\Gamma^{+}_d`$. ∎

**Lemma 5.3** (Forgetting a variable)**.** Let $`d\ge1`$ and let $`f(t)=\sum_{u=0}^d\binom du w_ut^u`$ be the diagonal of the symmetric multi-affine polynomial $`P=\sum_{S\subseteq[d]}w_{\lvert S\rvert}\prod_{i\in S}x_i`$. Then the diagonal of $`P(x_1,\dots,x_{d-1},1)`$ is

```math
\mathcal F_df:=\sum_{u=0}^{d-1}\binom{d-1}u(w_u+w_{u+1})t^u=f+\frac{(1-t)f'}d,
```

and $`\mathcal F_d\,g_{d,j}=\bigl(2-\frac{4j}d\bigr)g_{d-1,j}+\frac jd\,g_{d-1,j-1}`$, where a term with zero coefficient is omitted. Consequently $`\mathcal F_d(\Gamma^{+}_d)\subseteq\Gamma^{+}_{d-1}`$.

*Proof.* The first expression is clear, since $`P(x_1,\dots,x_{d-1},1)=\sum_{S\subseteq[d-1]}(w_{\lvert S\rvert}+w_{\lvert S\rvert+1})\prod_{i\in S}x_i`$. Using $`\frac ud\binom du=\binom{d-1}{u-1}`$ we get $`f'/d=\sum_u\binom{d-1}uw_{u+1}t^u`$, and $`f-tf'/d=\sum_u\bigl(\binom du-\binom{d-1}{u-1}\bigr)w_ut^u=\sum_u\binom{d-1}uw_ut^u`$, which gives the second expression. Now let $`s=d-2j`$ and $`f=g_{d,j}`$. Then

```math
d\,f+(1-t)f'=t^{j-1}(1+t)^{s-1}\bigl(dt(1+t)+j(1-t)(1+t)+st(1-t)\bigr),
```

and the bracket equals $`j+(d+s)t+(d-j-s)t^2=j(1+t)^2+(2d-4j)t`$. Dividing by $`d`$ gives the formula. If $`s=0`$ the coefficient $`2-4j/d`$ vanishes and the term $`g_{d-1,j}`$ (which would involve $`(1+t)^{-1}`$) is absent; if $`j=0`$ the second term is absent. The coefficients are nonnegative because $`0\le j\le d/2`$. ∎

**Proposition 5.4.** For every nonempty group, $`Q\in\Gamma^{+}_M`$.

*Proof.* By Lemma 3.5, with $`h=a+u`$ and $`h'=a+M-u`$,

```math
w(u)=b_{r,h}\,b_{r,h'}=\frac{((2r)!)^2\,(2h+1)(2h'+1)}{(r-h)!\,(r+h+1)!\,(r-h')!\,(r+h'+1)!}.
```

Take $`d=M`$, $`p=r-a`$ and $`q=r+a+M+1`$. Then $`p-u=r-h`$, $`p-M+u=r-h'`$, $`q-u=r+h'+1`$ and $`q-M+u=r+h+1`$, so

```math
w(u)=4((2r)!)^2\,(\alpha+u)(\alpha+M-u)\,W_{p,q}(u),\qquad\alpha=a+\tfrac12 .
```

Since $`(\alpha+u)(\alpha+M-u)=\alpha(\alpha+M)+u(M-u)`$,

```math
Q=4((2r)!)^2\bigl(\alpha(\alpha+M)\,S_{p,q}+\Theta S_{p,q}\bigr),
```

with $`\Theta`$ as in Lemma 5.1 for $`d=M`$. By Lemmas 5.2 and 5.1, and since $`\alpha(\alpha+M)>0`$, $`Q\in\Gamma^{+}_M`$. ∎

## 6. Proof of Theorem 1.2

The groups $`\mathcal G(r,\delta)`$ partition $`\mathfrak D_n(123)`$, so $`G_n=\sum E_{r,\delta}`$ over the nonempty groups. Fix a nonempty group. Setting the variables $`x_M,x_{M-1},\dots,x_{L+1}`$ of $`P`$ equal to $`1`$ one at a time, Lemma 5.3 shows that the diagonal of $`P(x_1,\dots,x_L,1,\dots,1)`$ is $`\mathcal F_{L+1}\mathcal F_{L+2}\cdots\mathcal F_M\,Q`$, which lies in $`\Gamma^{+}_L`$ by Proposition 5.4 and Lemma 5.3. By Proposition 4.2 and (5),

```math
E_{r,\delta}=t^{(n-L)/2}\,\mathcal F_{L+1}\cdots\mathcal F_M\,Q\ \in\ \Gamma^{+}_n .
```

Since $`\Gamma^{+}_n`$ is closed under addition, $`G_n\in\Gamma^{+}_n`$, i.e. $`\gamma_{n,j}\ge0`$ for all $`j`$.

Now let $`n=2m`$ and consider the decreasing permutation $`\pi_0=n(n-1)\cdots1`$. It avoids $`123`$ and has no fixed point. Its graph $`\Gamma_{\pi_0}`$ has no edges, so its canonical colouring is $`\kappa\equiv\mathsf A`$; then $`k_{\mathsf A}=n`$, $`T_{\mathsf A}(i)=2i\le k_{\mathsf A}`$ for $`i\le m`$ and $`T_{\mathsf B}\equiv0=k_{\mathsf B}`$, so $`r(\pi_0)=m`$ and $`\delta(\pi_0)`$ is the empty word. For the group $`\mathcal G(m,\varnothing)`$ we have $`\sigma=\tau=K=M=L=a=0`$, so Proposition 4.2 gives

```math
E_{m,\varnothing}(t)=t^{m}\,b_{m,0}^2=C_m^2\,t^m=C_m^2\,g_{2m,m}.
```

All other groups contribute elements of $`\Gamma^{+}_{2m}`$, hence nonnegative amounts to $`\gamma_{2m,m}`$. Therefore $`\gamma_{2m,m}\ge C_m^2`$. ∎

**Remark 6.1.** The proof gives slightly more than Theorem 1.2: every group polynomial $`E_{r,\delta}`$ is $`\gamma`$-positive with centre $`n/2`$, and its $`\gamma`$-coefficients are given by explicit finite sums.

**Remark 6.2** (Real-rootedness of the group polynomials)**.** The polynomials $`Q`$ and $`E_{r,\delta}`$ have in fact only real roots. This gives a second proof of the $`\gamma`$-positivity of $`E_{r,\delta}`$, hence of Theorem 1.2, in which Lemmas 5.1 and 5.2 are not needed; it is the analytic part of a second proof of the theorem, found independently of the first one and based on a slightly different grouping of the derangements. We sketch the argument. Call a real polynomial *good* if it is zero, or has nonnegative coefficients and only real roots (which are then nonpositive). A coefficientwise limit of good polynomials of bounded degree is good. Fix $`d\ge0`$. The following linear operations preserve the set of good polynomials of degree at most $`d`$:

- (i) $`f\mapsto t^ef^{(e)}`$ for an integer $`e\ge0`$, the dilations $`f(t)\mapsto f(t/N)`$ with $`N>0`$, and the reversal $`f(t)\mapsto t^df(1/t)`$;
- (ii) $`t^u\mapsto(u+c)\,t^u`$ for a real number $`c>0`$, that is $`f\mapsto tf'+cf`$: apply Rolle's theorem to $`\lvert t\rvert^cf(t)`$ on $`(-\infty,0]`$;
- (iii) $`t^u\mapsto t^u/(A+u)!`$ for an integer $`A\ge0`$: since $`1/(A+u)!=\lim_{N\to\infty}\prod_{s=1}^N(A+u+s)\big/\bigl(N!\,N^{A+u}\bigr)`$, this is a limit of compositions of operations (ii), dilations and multiplications by positive constants;
- (iv) $`t^u\mapsto t^u/(u-e)!`$ for an integer $`e\ge1`$ (with $`1/k!=0`$ for $`k\lt 0`$): since $`1/(u-e)!=u(u-1)\cdots(u-e+1)/u!`$, this is (iii) with $`A=0`$ followed by $`f\mapsto t^ef^{(e)}`$;
- (v) the conjugates of (ii)–(iv) by the reversal, in which $`u`$ is replaced by $`d-u`$.

For every integer $`p`$, the multipliers $`1/(p-d+u)!`$ and $`1/(p-u)!=1/\bigl((p-d)+(d-u)\bigr)!`$ are of type (iii) or (iv), or conjugate to such. By the formula for $`w(u)`$ in the proof of Proposition 5.4, $`Q`$ is thus obtained from the good polynomial $`(1+t)^M`$ by operations preserving good polynomials of degree at most $`M`$, and $`Q`$ is good. Next, $`\mathcal F_d`$ maps good polynomials of degree at most $`d`$ to good polynomials: if $`f\ne0`$ is such a polynomial and $`U(z)=z^df(1+1/z)`$, then $`U`$ is a polynomial of degree $`d`$ whose roots lie in $`[-1,0]`$, and $`U'(z)=d\,z^{d-1}(\mathcal F_df)(1+1/z)`$; by Rolle's theorem the roots of $`U'`$ lie in $`[-1,0]`$, and $`z\mapsto1+1/z`$ maps $`[-1,0)`$ onto $`(-\infty,0]`$. Hence $`E_{r,\delta}=t^{(n-L)/2}\mathcal F_{L+1}\cdots\mathcal F_MQ`$ is good. Finally, a good polynomial $`f`$ that is palindromic with centre $`d/2`$ lies in $`\Gamma^{+}_d`$: its nonzero roots other than $`-1`$ can be grouped in pairs $`\{-\rho,-1/\rho\}`$ with $`\rho>0`$, $`\rho\ne1`$, so that $`f`$ is a product of a nonnegative constant, a power of $`t`$, a power of $`1+t`$, and factors $`(t+\rho)(t+1/\rho)=(1+t)^2+(\rho+1/\rho-2)\,t`$ with $`\rho+1/\rho-2>0`$. Note that real-rootedness is not preserved by addition, so that this argument says nothing about the roots of $`G_n`$ itself (see Question 8.3).

## 7. Numerical data and formalisation

Table 1 lists $`G_n(1)=\#\mathfrak D_n(123)`$ and the nonzero $`\gamma`$-coefficients of $`G_n`$ for $`n\le14`$, computed by direct enumeration of $`\mathfrak S_n(123)`$. The values for $`n\le10`$ agree with those given in [FTHZ, §5.3], and the values of $`G_n(1)`$ and of $`F_m`$ with the entries A318232 and A318233 of [OEIS]. The nonzero coefficients of $`G_n(t)`$ themselves are listed in Table 2.

**Table 1.** The $`\gamma`$-coefficients of $`G_n`$; all other $`\gamma_{n,j}`$ vanish. For even $`n`$ the last column is $`F_{n/2}=\gamma_{n,n/2}`$; compare with $`C_{n/2}^2=1,4,25,196,1764,17424,184041`$.

| $`n`$ | $`G_n(1)`$ | nonzero $`\gamma_{n,j}`$ | $`(-1)^{n/2}G_n(-1)`$ |
| ---: | ---: | :--- | ---: |
| 1 | 0 | — | |
| 2 | 1 | $`\gamma_{2,1}=1`$ | 1 |
| 3 | 2 | $`\gamma_{3,1}=1`$ | |
| 4 | 7 | $`\gamma_{4,2}=7`$ | 7 |
| 5 | 20 | $`\gamma_{5,2}=10`$ | |
| 6 | 66 | $`(\gamma_{6,2},\gamma_{6,3})=(2,58)`$ | 58 |
| 7 | 218 | $`\gamma_{7,3}=109`$ | |
| 8 | 725 | $`(\gamma_{8,3},\gamma_{8,4})=(45,545)`$ | 545 |
| 9 | 2538 | $`(\gamma_{9,3},\gamma_{9,4})=(5,1249)`$ | |
| 10 | 8646 | $`(\gamma_{10,4},\gamma_{10,5})=(769,5570)`$ | 5570 |
| 11 | 31118 | $`(\gamma_{11,4},\gamma_{11,5})=(182,14831)`$ | |
| 12 | 108430 | $`(\gamma_{12,4},\gamma_{12,5},\gamma_{12,6})=(14,11942,60438)`$ | 60438 |
| 13 | 396716 | $`(\gamma_{13,5},\gamma_{13,6})=(4326,181054)`$ | |
| 14 | 1407860 | $`(\gamma_{14,5},\gamma_{14,6},\gamma_{14,7})=(714,177614,685980)`$ | 685980 |

**Table 2.** The polynomials $`G_n(t)`$ for $`2\le n\le14`$ ($`G_1=0`$): coefficients of $`t^k`$, from the lowest nonzero one.

| $`n`$ | lowest degree | coefficients |
| ---: | ---: | :--- |
| 2 | 1 | 1 |
| 3 | 1 | 1, 1 |
| 4 | 2 | 7 |
| 5 | 2 | 10, 10 |
| 6 | 2 | 2, 62, 2 |
| 7 | 3 | 109, 109 |
| 8 | 3 | 45, 635, 45 |
| 9 | 3 | 5, 1264, 1264, 5 |
| 10 | 4 | 769, 7108, 769 |
| 11 | 4 | 182, 15377, 15377, 182 |
| 12 | 4 | 14, 11998, 84406, 11998, 14 |
| 13 | 5 | 4326, 194032, 194032, 4326 |
| 14 | 5 | 714, 180470, 1045492, 180470, 714 |

**Remark 7.1** (Support and extreme coefficients)**.** Tables 1 and 2 illustrate the following facts, which are proved in the research note [SC] by a direct argument (deleting the arrows $`i\to\pi(i)`$ with $`\pi(i)>i`$ from the cycles of $`\pi`$ leaves decreasing paths with at most three vertices): for every $`n\ge1`$ the coefficient of $`t^k`$ in $`G_n(t)`$ is positive if and only if $`\lceil n/3\rceil\le k\le\lfloor2n/3\rfloor`$, and the coefficients of $`t^m`$ and of $`t^{2m}`$ in $`G_{3m}(t)`$ are equal to $`C_m`$. Consequently $`\gamma_{n,j}=0`$ for $`j\lt \lceil n/3\rceil`$, the first possibly nonzero coefficient $`\gamma_{n,\lceil n/3\rceil}`$ is positive for $`n\ge2`$, and $`\gamma_{3m,m}=C_m`$. These facts are not used in the present paper.

### Formalisation

Conjecture 1.1, in the equivalent form stated after Corollary 1.3, has been formalised and proved in the Lean 4 proof assistant [Lean] on top of the Mathlib library [Mathlib]. The formal statement defines, for a permutation $`\pi`$ of $`\{0,\dots,n-1\}`$, the property of containing the pattern $`123`$ and the number $`\mathop{\mathrm{exc}}\pi`$, then the polynomial $`G_n\in\mathbb{Z}[X]`$ as the sum of $`X^{\mathop{\mathrm{exc}}\pi}`$ over the derangements that do not contain $`123`$. It asserts that for every $`n\ge0`$ there are natural numbers $`\gamma_0,\dots,\gamma_{\lfloor n/2\rfloor}`$ such that

```math
G_n=\sum_{j=0}^{\lfloor n/2\rfloor}\gamma_j\,X^j(1+X)^{n-2j},\qquad\text{and}\quad\gamma_{n/2}>0\ \text{ if }n\ge2\text{ is even}
```

(theorem `FtzGamma.main`). The lower bound $`\gamma_{2m,m}\ge C_m^2`$ of Theorem 1.2 is not part of the formal statement: the development computes the contribution $`C_m^2X^m`$ of the group of the decreasing permutation and retains only its positivity.

The formal proof follows Sections 2–6, with three differences.

1. *Encoding.* A position $`i`$ is coloured $`\mathsf A`$ when $`\pi(i)\lt \pi(j)`$ for some $`j>i`$, as in the proof of Lemma 2.1(a); for $`\pi\in\mathfrak S_n(123)`$ this means $`\pi(i)\lt n+1-i`$. This colouring coincides with the canonical one, except that the positions with $`\pi(i)=n+1-i`$ (the singleton components of $`\Gamma_\pi`$) receive the colour $`\mathsf B`$ instead of $`\mathsf A`$. Accordingly the flat steps at height $`0`$ are $`\mathsf B\mathsf B`$, the roles of $`F_{\mathsf A}`$ and $`F_{\mathsf B}`$ are exchanged in the definition of the ballot paths, and the decreasing permutation is encoded by two constant words $`\mathsf B\cdots\mathsf B`$. The pairs of words with the same number of letters $`\mathsf A`$ that occur are characterised directly by the inequalities $`R_{\mathsf A}(i-1)\ge k_{\mathsf A}-C_{\mathsf A}(n-i)`$ for $`1\le i\le n`$, so that no analogue of Lemma 2.2 is needed. The arguments of Sections 3 and 4 are insensitive to this change of convention.
2. *Groups.* A group is the set of derangements with prescribed $`r`$, $`\delta`$ *and* $`K_r`$. Instead of Lemma 3.1(c), only the weaker statement $`K_r\in\{\sigma,\tau\}`$ is proved; it suffices, because it implies $`K_r\ge M`$ and $`K_r\equiv M\pmod 2`$.
3. *Lemma 5.2.* The passage to the limit $`N\to\infty`$ is replaced by the exact expansion

```math
\frac1{(p-u)!\,(p-d+u)!}=\sum_{j\ge0}\frac{u^{(j)}\,(d-u)^{(j)}}{j!\;p!\;(p-d+j)!}\qquad(0\le u\le d),
```

Here $`x^{(j)}=x(x-1)\cdots(x-j+1)`$ and $`1/k!=0`$ for $`k\lt 0`$; this is a form of the Chu–Vandermonde identity. Since $`\sum_u\binom du\,u^{(j)}(d-u)^{(j)}\,t^u=d^{(2j)}g_{d,j}(t)`$, the functions $`u\mapsto u^{(j)}(d-u)^{(j)}`$ with $`0\le j\le d/2`$ generate a convex cone of weights $`w`$ on $`\{0,\dots,d\}`$ for which $`\sum_u\binom duw(u)\,t^u\in\Gamma^{+}_d`$. This cone is shown to be closed under pointwise products, under multiplication by $`u(d-u)+\kappa`$ for $`\kappa\ge0`$ (the counterpart of Lemma 5.1), and under the operation $`w\mapsto\bigl(u\mapsto w(u)+w(u+1)\bigr)`$ from degree $`d`$ to degree $`d-1`$ (the counterpart of Lemma 5.3); by the expansion above it contains the weights $`W_{p,q}`$.

The $`\gamma`$-coefficients are first obtained as nonnegative rational numbers, and their integrality is proved as in Corollary 1.3. The development uses no unverified code execution (`native_decide`), and the only axioms are the standard ones (`propext`, `Classical.choice`, `Quot.sound`). It is available at <https://github.com/Krabs-dev/ftz123-gamma-lean> and archived as [doi:10.5281/zenodo.24798586](https://doi.org/10.5281/zenodo.24798586). In this repository the same development is registered as [`Conjectures.FuTangHanZengGamma`](../../lean/Conjectures/FuTangHanZengGamma.lean); see [the landing page](README.md#lean-verification).

## 8. Final remarks

**Question 8.1.** Is there a closed formula, or a simple combinatorial interpretation, for $`\gamma_{n,j}`$, and in particular for $`F_m=\gamma_{2m,m}`$? Proposition 4.2 expresses $`\gamma_{n,j}`$ as a finite sum over groups of explicit nonnegative quantities, but the set of pairs $`(r,\delta)`$ for which $`\mathcal G(r,\delta)`$ is nonempty is described only implicitly (by the absence of jumps of $`T_X`$ over $`k_X`$ in the central window and the maximality of $`r`$). An interpretation of $`\gamma_{n,j}`$ as the number of elements of a natural subset of $`\mathfrak D_n(123)`$, in the spirit of the interpretations of [FTHZ, Theorem 1.2], would be desirable.

**Question 8.2.** What is the asymptotic behaviour of $`F_m/C_m^2`$? The data of Table 1 give $`F_m/C_m^2\approx1,1.75,2.32,2.78,3.16,3.47,3.73`$ for $`m\le7`$.

**Question 8.3.** The polynomials $`G_n(t)`$ are real-rooted for $`n\le16`$ (by a direct computation with Sturm sequences). Is $`G_n(t)`$ real-rooted for all $`n`$? Real-rootedness of a palindromic polynomial with nonnegative coefficients implies its $`\gamma`$-positivity (see the end of Remark 6.2), so a positive answer would give another proof of Theorem 1.2.

**Remark 8.4.** For the patterns $`231`$ and $`312`$, the excedance polynomial of $`\mathfrak D_n(\tau)`$ is in general not palindromic (for instance it equals $`t+20t^2+10t^3`$ for $`\tau=231`$ and $`n=6`$): the symmetry argument breaks down because $`\pi\mapsto\pi^{rc}`$ exchanges $`\mathfrak S_n(231)`$ and $`\mathfrak S_n(312)`$, and these entries are marked $`\star`$ in [FTHZ, Table 4]. It would be interesting to know whether a suitable symmetrisation, or a refinement by another statistic, leads to a $`(-1)`$-phenomenon in these cases. Finally, [FTHZ] gives $`q`$-analogues of several of the $`(-1)`$-evaluations; a $`q`$-analogue of Corollary 1.3, for instance with respect to $`\mathrm{inv}`$ as in [FTHZ, Theorem 1.5, (1.12)], remains to be found.

## References

- [Elizalde] S. Elizalde, *Multiple pattern avoidance with respect to fixed points and excedances*, Electron. J. Combin. 11 (2004), no. 1, Research Paper R51, [doi:10.37236/1804](https://doi.org/10.37236/1804).
- [FTHZ] S. Fu, D. Tang, B. Han, J. Zeng, *(q,t)-Catalan numbers: gamma expansions, pattern avoidances, and the (−1)-phenomenon*, Adv. in Appl. Math. 106 (2019), 57–95, [doi:10.1016/j.aam.2019.01.009](https://doi.org/10.1016/j.aam.2019.01.009); [arXiv:1805.08945](https://arxiv.org/abs/1805.08945).
- [Lean] L. de Moura, S. Ullrich, *The Lean 4 theorem prover and programming language*, in: Automated Deduction – CADE 28, Lecture Notes in Comput. Sci. 12699, Springer, 2021, 625–635, [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).
- [Mathlib] The mathlib Community, *The Lean mathematical library*, in: Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, 367–381, [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).
- [OEIS] OEIS Foundation Inc., *The On-Line Encyclopedia of Integer Sequences*, sequences [A318232](https://oeis.org/A318232) and [A318233](https://oeis.org/A318233). Accessed December 3, 2026.
- [Petersen] T. K. Petersen, *Eulerian Numbers*, Birkhäuser Advanced Texts Basler Lehrbücher, Birkhäuser/Springer, New York, 2015, [doi:10.1007/978-1-4939-3091-3](https://doi.org/10.1007/978-1-4939-3091-3).
- [SC] *Solved conjectures in combinatorics and number theory*, repository curated by OpenAI Codex and Cinna Davis, research note *Fu–Tang–Han–Zeng conjecture: exact support and Catalan extreme coefficients*, November 2026, [research/fu-tang-han-zeng-derangements/extremal-support.md at 54e5c55](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/fu-tang-han-zeng-derangements/extremal-support.md); see also [issue #367](https://github.com/1337isnot1337/solved-conjectures/issues/367) and <https://itsdavis.com/solved-conjectures/>. Accessed December 3, 2026.
- [Vatter] V. Vatter, *An assortment of problems in permutation patterns: unimodality, equivalence, derangements, and sorting*, Discrete Math. Theor. Comput. Sci. 28:1 (Permutation Patterns 2025), #10 (2026), [doi:10.46298/dmtcs.17543](https://doi.org/10.46298/dmtcs.17543); [arXiv:2602.16355](https://arxiv.org/abs/2602.16355) (v4).
