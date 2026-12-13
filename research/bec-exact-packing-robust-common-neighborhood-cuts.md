# Exact BEC packing with robust common-neighborhood cuts

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product under explicit pseudorandomness and degree hypotheses. It does not resolve unrestricted BEC. Direct written self-audit only; no independent review, Lean certification, or priority claim.

The [pointwise one-round theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b71391b2180a0a76415d214d88515bc69c43bb79/research/bec-one-round-uniform-residual-candidacy.md) obtains positive minimum candidacy degree after one legal fixing for every remaining bijection. Here a condition on large cuts also gives the other hypothesis of [Kim–Liu's rotation lemma](https://arxiv.org/html/2612.10346v1), yielding an actual packing. Infinite examples satisfy the hypotheses with both actual degree maxima growing and with the degree product at equality.

## Statement

Use the degree and common-neighborhood hypotheses of the pointwise theorem **except for its average-degree assumption on H**, and assume $`a\le n^{1/6-\xi}`$ for a fixed positive $`\xi`$. Put $`\eta=(\log n)^{-3}`$ and $`m=\lceil a^3(\log n)^{12}\rceil`$. In addition assume this property of F: for every $`T\subseteq V(F)`$ of size at least $`\eta n`$, there is a set $`E_T`$ of at most $`6m+1`$ exceptional vertices such that
1. every vertex v outside $`E_T`$ has $`|N_F(v)\cap T|\le(1+\eta)b|T|/n`$;
2. every distinct pair outside $`E_T`$ has at least $`b^2|T|/(2n^2)`$ common neighbors in T;
3. every distinct triple outside $`E_T`$ has at most $`2b^3|T|/n^3`$ common neighbors in T.

Then H and F pack for all sufficiently large n, with no regularity or mean-degree requirement on H. Equivalently, for the given n and a, the complement of any F satisfying these conditions is universal for all n-vertex graphs of maximum degree at most a. The exceptions may depend on T. The condition is not imposed on all graphs of maximum degree b.

## One round and upper bound on multiplicities

First augment H by adding edges between nonadjacent vertices whose degrees are both below a, until no such pair remains. Vertices still below a form a clique and hence number at most a. The augmented graph has mean degree at least # Exact BEC packing with robust common-neighborhood cuts

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product under explicit pseudorandomness and degree hypotheses. It does not resolve unrestricted BEC. Direct written self-audit only; no independent review, Lean certification, or priority claim.

The [pointwise one-round theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b71391b2180a0a76415d214d88515bc69c43bb79/research/bec-one-round-uniform-residual-candidacy.md) obtains positive minimum candidacy degree after one legal fixing for every remaining bijection. Here a condition on large cuts also gives the other hypothesis of [Kim–Liu's rotation lemma](https://arxiv.org/html/2612.10346v1), yielding an actual packing. Infinite examples satisfy the hypotheses with both actual degree maxima growing and with the degree product at equality.

## Statement

Use the degree and common-neighborhood hypotheses of the pointwise theorem **except for its average-degree assumption on H**, and assume $`a\le n^{1/6-\xi}`$ for a fixed positive $`\xi`$. Put $`\eta=(\log n)^{-3}`$ and $`m=\lceil a^3(\log n)^{12}\rceil`$. In addition assume this property of F: for every $`T\subseteq V(F)`$ of size at least $`\eta n`$, there is a set $`E_T`$ of at most $`6m+1`$ exceptional vertices such that
1. every vertex v outside $`E_T`$ has $`|N_F(v)\cap T|\le(1+\eta)b|T|/n`$;
2. every distinct pair outside $`E_T`$ has at least $`b^2|T|/(2n^2)`$ common neighbors in T;
3. every distinct triple outside $`E_T`$ has at most $`2b^3|T|/n^3`$ common neighbors in T.

Then H and F pack for all sufficiently large n, with no regularity or mean-degree requirement on H. Equivalently, for the given n and a, the complement of any F satisfying these conditions is universal for all n-vertex graphs of maximum degree at most a. The exceptions may depend on T. The condition is not imposed on all graphs of maximum degree b.

## One round and upper bound on multiplicities

a(1-a/n)\ge3a/4`$ for large n, since all other vertices have degree a. Apply the pointwise theorem to this supergraph and F. In the remainder of the proof H denotes the supergraph: any packing for it is also a packing for the original H. Retain its constructed tentative map and clean fixed set A; let X and U be the source and target sets remaining, both of size h. Let $`\gamma=1/[2(\lceil4\log(2n)\rceil+1)]`$. The construction gives $`h=(1-\gamma+O(\gamma^2))n`$, and every remaining candidacy graph has minimum degree at least $`c_0\gamma^2n`$ for an absolute positive constant $`c_0`$. For every x with $`d_H(x)\ge a/2`$, the set $`Y_x=\phi(N_H(x)\cap A)`$ has size between $`\gamma a/3`$ and $`2\gamma a`$. These three properties hold simultaneously by the proof of the pointwise theorem.

Fix an arbitrary bijection from X to U, and let $`\bar\phi`$ be the full tentative map obtained by joining it with the fixed placements. Fix any $`S\subseteq X`$ and $`T\subseteq U`$ with sizes at least $`\theta n`$, where $`\theta=c_1\gamma^2`$ and $`c_1`$ is any fixed positive constant. For sufficiently large n, $`\theta>\eta`$. Put $`M=6m+1`$. The total conflict multiplicity on the cut is
$`B(S,T)=\sum_{x\in S}\sum_{y\in N_H(x)}|N_F(\bar\phi(y))\cap T|.`$
Nonexceptional images cost at most $`(1+\eta)b|T|/n`$ for each occurrence. The preimages of exceptional targets number at most M; each appears as neighbor of at most a source vertices and contributes at most b per occurrence. Thus the exceptional contribution is at most $`Mab\le Mn`$. If $`S_{\ell}`$ consists of the rows in S of degree less than $`a/2`$, then
$`B(S,T)\le (1+\eta)(|S|-|S_{\ell}|/2)|T|+Mn.`$
Since $`M=o(\gamma^6 n)`$, the last term is $`o(\gamma^2|S||T|)`$ at the cut sizes under consideration. If at least half of the rows are low, the candidate graph on the cut already has density at least one fifth, by subtracting this multiplicity bound from $`|S||T|`$.

## Repeat prohibitions on high rows

Otherwise let $`S_h=S\setminus S_{\ell}`$, so $`|S_h|\ge |S|/2`$. For x in $`S_h`$ count only fixed placements in $`Y'_x=Y_x\setminus E_T`$. The number of remaining pairs across high rows satisfies
$`\sum_{x\in S_h}\binom{|Y'_x|}{2}
\ge \frac{\gamma^2a^2|S_h|}{36}-Ma^2
\ge\frac{\gamma^2a^2|S_h|}{72}.`$
The first bound follows from $`|Y_x|\ge\gamma a/3`$, which is at least two for large n. Deleting a fixed image removes at most a pairs in each of at most a rows because its unique preimage has at most a source neighbors. The second inequality follows from $`M=o(\gamma^2|S_h|)`$.

With $`Z'_{xu}=|Y'_x\cap N_F(u)|`$, the overlap reserve on a high row is
$`\sum_{u\in T}(Z'_{xu}-1)_+
\ge
\binom{|Y'_x|}{2}\frac{b^2|T|}{2n^2}
-\binom{|Y'_x|}{3}\frac{2b^3|T|}{n^3}.`$
Use the common-neighborhood assumptions in T and the integer inequality $`(z-1)_+\ge\binom z2-\binom z3`$. The triple term is at most half the pair term: for two or more selected images the ratio is $`4(|Y'_x|-2)b/(3n)\le8\gamma/3`$, which tends to zero. For fewer than two both terms vanish. Summing gives at least
$`\frac{\gamma^2a^2|S_h|b^2|T|}{288n^2}
\ge \frac{\gamma^2|S||T|}{2304},`$
using $`ab\ge n/2`$. The total conflict multiplicity includes all these fixed contributions. For integer multiplicity z, its candidate indicator equals $`1-z+(z-1)_+`$. Therefore the candidate count on the cut is at least $`|S||T|-B(S,T)`$ plus the displayed overlap reserve. Since $`\eta=o(\gamma^2)`$ and the exceptional error is also $`o(\gamma^2|S||T|)`$, the candidate density is at least $`\gamma^2/4608`$ for large n. This is uniform in both the cut and the arbitrary residual bijection.

Choose $`\delta=\min\{c_0,1/5000\}\gamma^2`$ and take the fixed constant $`c_1`$ to be $`\min\{c_0,1/5000\}/4`$. Then $`h\ge n/2`$ makes the preceding cut estimate applicable whenever both sides of the cut have size greater than $`\delta h/2`$. The minimum-degree condition of Kim–Liu Lemma 9.7 follows from the pointwise theorem, and the cut condition follows from the preceding density estimate. Its size condition holds since $`\Delta(H[X])+1\le a+1\le\delta^2 h/8`$ for large n. The candidacy board L for the lemma forbids conflicts with the fixed vertices; by construction the restricted maps extend the existing partial packing. Applying their rotation lemma completes a packing.

## Nonempty exact-equality examples

Take even a and b with $`n=ab+a+b`$, in the stated range, for instance $`a=2j`$ and # Exact BEC packing with robust common-neighborhood cuts

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product under explicit pseudorandomness and degree hypotheses. It does not resolve unrestricted BEC. Direct written self-audit only; no independent review, Lean certification, or priority claim.

The [pointwise one-round theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b71391b2180a0a76415d214d88515bc69c43bb79/research/bec-one-round-uniform-residual-candidacy.md) obtains positive minimum candidacy degree after one legal fixing for every remaining bijection. Here a condition on large cuts also gives the other hypothesis of [Kim–Liu's rotation lemma](https://arxiv.org/html/2612.10346v1), yielding an actual packing. Infinite examples satisfy the hypotheses with both actual degree maxima growing and with the degree product at equality.

## Statement

Use the degree and common-neighborhood hypotheses of the pointwise theorem, and assume $`a\le n^{1/6-\xi}`$ for a fixed positive $`\xi`$. Put $`\eta=(\log n)^{-3}`$ and $`m=\lceil a^3(\log n)^{12}\rceil`$. In addition assume this property of F: for every $`T\subseteq V(F)`$ of size at least $`\eta n`$, there is a set $`E_T`$ of at most $`6m+1`$ exceptional vertices such that
1. every vertex v outside $`E_T`$ has $`|N_F(v)\cap T|\le(1+\eta)b|T|/n`$;
2. every distinct pair outside $`E_T`$ has at least $`b^2|T|/(2n^2)`$ common neighbors in T;
3. every distinct triple outside $`E_T`$ has at most $`2b^3|T|/n^3`$ common neighbors in T.

Then H and F pack for all sufficiently large n. The exceptions may depend on T. The condition is not imposed on all graphs of maximum degree b.

## One round and upper bound on multiplicities

Apply the pointwise theorem. Retain its constructed tentative map and clean fixed set A; let X and U be the source and target sets remaining, both of size h. Let $`\gamma=1/[2(\lceil4\log(2n)\rceil+1)]`$. The construction gives $`h=(1-\gamma+O(\gamma^2))n`$, and every remaining candidacy graph has minimum degree at least $`c_0\gamma^2n`$ for an absolute positive constant $`c_0`$. For every x with $`d_H(x)\ge a/2`$, the set $`Y_x=\phi(N_H(x)\cap A)`$ has size between $`\gamma a/3`$ and $`2\gamma a`$. These three properties hold simultaneously by the proof of the pointwise theorem.

Fix an arbitrary bijection from X to U, and let $`\bar\phi`$ be the full tentative map obtained by joining it with the fixed placements. Fix any $`S\subseteq X`$ and $`T\subseteq U`$ with sizes at least $`\theta n`$, where $`\theta=c_1\gamma^2`$ and $`c_1`$ is any fixed positive constant. For sufficiently large n, $`\theta>\eta`$. Put $`M=6m+1`$. The total conflict multiplicity on the cut is
$`B(S,T)=\sum_{x\in S}\sum_{y\in N_H(x)}|N_F(\bar\phi(y))\cap T|.`$
Nonexceptional images cost at most $`(1+\eta)b|T|/n`$ for each occurrence. The preimages of exceptional targets number at most M; each appears as neighbor of at most a source vertices and contributes at most b per occurrence. Thus the exceptional contribution is at most $`Mab\le Mn`$. If $`S_{\ell}`$ consists of the rows in S of degree less than $`a/2`$, then
$`B(S,T)\le (1+\eta)(|S|-|S_{\ell}|/2)|T|+Mn.`$
Since $`M=o(\gamma^6 n)`$, the last term is $`o(\gamma^2|S||T|)`$ at the cut sizes under consideration. If at least half of the rows are low, the candidate graph on the cut already has density at least one fifth, by subtracting this multiplicity bound from $`|S||T|`$.

## Repeat prohibitions on high rows

Otherwise let $`S_h=S\setminus S_{\ell}`$, so $`|S_h|\ge |S|/2`$. For x in $`S_h`$ count only fixed placements in $`Y'_x=Y_x\setminus E_T`$. The number of remaining pairs across high rows satisfies
$`\sum_{x\in S_h}\binom{|Y'_x|}{2}
\ge \frac{\gamma^2a^2|S_h|}{36}-Ma^2
\ge\frac{\gamma^2a^2|S_h|}{72}.`$
The first bound follows from $`|Y_x|\ge\gamma a/3`$, which is at least two for large n. Deleting a fixed image removes at most a pairs in each of at most a rows because its unique preimage has at most a source neighbors. The second inequality follows from $`M=o(\gamma^2|S_h|)`$.

With $`Z'_{xu}=|Y'_x\cap N_F(u)|`$, the overlap reserve on a high row is
$`\sum_{u\in T}(Z'_{xu}-1)_+
\ge
\binom{|Y'_x|}{2}\frac{b^2|T|}{2n^2}
-\binom{|Y'_x|}{3}\frac{2b^3|T|}{n^3}.`$
Use the common-neighborhood assumptions in T and the integer inequality $`(z-1)_+\ge\binom z2-\binom z3`$. The triple term is at most half the pair term: for two or more selected images the ratio is $`4(|Y'_x|-2)b/(3n)\le8\gamma/3`$, which tends to zero. For fewer than two both terms vanish. Summing gives at least
$`\frac{\gamma^2a^2|S_h|b^2|T|}{288n^2}
\ge \frac{\gamma^2|S||T|}{2304},`$
using $`ab\ge n/2`$. The total conflict multiplicity includes all these fixed contributions. For integer multiplicity z, its candidate indicator equals $`1-z+(z-1)_+`$. Therefore the candidate count on the cut is at least $`|S||T|-B(S,T)`$ plus the displayed overlap reserve. Since $`\eta=o(\gamma^2)`$ and the exceptional error is also $`o(\gamma^2|S||T|)`$, the candidate density is at least $`\gamma^2/4608`$ for large n. This is uniform in both the cut and the arbitrary residual bijection.

Choose $`\delta=\min\{c_0,1/5000\}\gamma^2`$ and take the fixed constant $`c_1`$ to be $`\min\{c_0,1/5000\}/4`$. Then $`h\ge n/2`$ makes the preceding cut estimate applicable whenever both sides of the cut have size greater than $`\delta h/2`$. The minimum-degree condition of Kim–Liu Lemma 9.7 follows from the pointwise theorem, and the cut condition follows from the preceding density estimate. Its size condition holds since $`\Delta(H[X])+1\le a+1\le\delta^2 h/8`$ for large n. The candidacy board L for the lemma forbids conflicts with the fixed vertices; by construction the restricted maps extend the existing partial packing. Applying their rotation lemma completes a packing.

## Nonempty exact-equality examples

Take even a and b with $`n=ab+a+b`$, in the stated range, for instance $`a=2j`$ b=2j^6`$ with # Exact BEC packing with robust common-neighborhood cuts

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product under explicit pseudorandomness and degree hypotheses. It does not resolve unrestricted BEC. Direct written self-audit only; no independent review, Lean certification, or priority claim.

The [pointwise one-round theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b71391b2180a0a76415d214d88515bc69c43bb79/research/bec-one-round-uniform-residual-candidacy.md) obtains positive minimum candidacy degree after one legal fixing for every remaining bijection. Here a condition on large cuts also gives the other hypothesis of [Kim–Liu's rotation lemma](https://arxiv.org/html/2612.10346v1), yielding an actual packing. Infinite examples satisfy the hypotheses with both actual degree maxima growing and with the degree product at equality.

## Statement

Use the degree and common-neighborhood hypotheses of the pointwise theorem, and assume $`a\le n^{1/6-\xi}`$ for a fixed positive $`\xi`$. Put $`\eta=(\log n)^{-3}`$ and $`m=\lceil a^3(\log n)^{12}\rceil`$. In addition assume this property of F: for every $`T\subseteq V(F)`$ of size at least $`\eta n`$, there is a set $`E_T`$ of at most $`6m+1`$ exceptional vertices such that
1. every vertex v outside $`E_T`$ has $`|N_F(v)\cap T|\le(1+\eta)b|T|/n`$;
2. every distinct pair outside $`E_T`$ has at least $`b^2|T|/(2n^2)`$ common neighbors in T;
3. every distinct triple outside $`E_T`$ has at most $`2b^3|T|/n^3`$ common neighbors in T.

Then H and F pack for all sufficiently large n. The exceptions may depend on T. The condition is not imposed on all graphs of maximum degree b.

## One round and upper bound on multiplicities

Apply the pointwise theorem. Retain its constructed tentative map and clean fixed set A; let X and U be the source and target sets remaining, both of size h. Let $`\gamma=1/[2(\lceil4\log(2n)\rceil+1)]`$. The construction gives $`h=(1-\gamma+O(\gamma^2))n`$, and every remaining candidacy graph has minimum degree at least $`c_0\gamma^2n`$ for an absolute positive constant $`c_0`$. For every x with $`d_H(x)\ge a/2`$, the set $`Y_x=\phi(N_H(x)\cap A)`$ has size between $`\gamma a/3`$ and $`2\gamma a`$. These three properties hold simultaneously by the proof of the pointwise theorem.

Fix an arbitrary bijection from X to U, and let $`\bar\phi`$ be the full tentative map obtained by joining it with the fixed placements. Fix any $`S\subseteq X`$ and $`T\subseteq U`$ with sizes at least $`\theta n`$, where $`\theta=c_1\gamma^2`$ and $`c_1`$ is any fixed positive constant. For sufficiently large n, $`\theta>\eta`$. Put $`M=6m+1`$. The total conflict multiplicity on the cut is
$`B(S,T)=\sum_{x\in S}\sum_{y\in N_H(x)}|N_F(\bar\phi(y))\cap T|.`$
Nonexceptional images cost at most $`(1+\eta)b|T|/n`$ for each occurrence. The preimages of exceptional targets number at most M; each appears as neighbor of at most a source vertices and contributes at most b per occurrence. Thus the exceptional contribution is at most $`Mab\le Mn`$. If $`S_{\ell}`$ consists of the rows in S of degree less than $`a/2`$, then
$`B(S,T)\le (1+\eta)(|S|-|S_{\ell}|/2)|T|+Mn.`$
Since $`M=o(\gamma^6 n)`$, the last term is $`o(\gamma^2|S||T|)`$ at the cut sizes under consideration. If at least half of the rows are low, the candidate graph on the cut already has density at least one fifth, by subtracting this multiplicity bound from $`|S||T|`$.

## Repeat prohibitions on high rows

Otherwise let $`S_h=S\setminus S_{\ell}`$, so $`|S_h|\ge |S|/2`$. For x in $`S_h`$ count only fixed placements in $`Y'_x=Y_x\setminus E_T`$. The number of remaining pairs across high rows satisfies
$`\sum_{x\in S_h}\binom{|Y'_x|}{2}
\ge \frac{\gamma^2a^2|S_h|}{36}-Ma^2
\ge\frac{\gamma^2a^2|S_h|}{72}.`$
The first bound follows from $`|Y_x|\ge\gamma a/3`$, which is at least two for large n. Deleting a fixed image removes at most a pairs in each of at most a rows because its unique preimage has at most a source neighbors. The second inequality follows from $`M=o(\gamma^2|S_h|)`$.

With $`Z'_{xu}=|Y'_x\cap N_F(u)|`$, the overlap reserve on a high row is
$`\sum_{u\in T}(Z'_{xu}-1)_+
\ge
\binom{|Y'_x|}{2}\frac{b^2|T|}{2n^2}
-\binom{|Y'_x|}{3}\frac{2b^3|T|}{n^3}.`$
Use the common-neighborhood assumptions in T and the integer inequality $`(z-1)_+\ge\binom z2-\binom z3`$. The triple term is at most half the pair term: for two or more selected images the ratio is $`4(|Y'_x|-2)b/(3n)\le8\gamma/3`$, which tends to zero. For fewer than two both terms vanish. Summing gives at least
$`\frac{\gamma^2a^2|S_h|b^2|T|}{288n^2}
\ge \frac{\gamma^2|S||T|}{2304},`$
using $`ab\ge n/2`$. The total conflict multiplicity includes all these fixed contributions. For integer multiplicity z, its candidate indicator equals $`1-z+(z-1)_+`$. Therefore the candidate count on the cut is at least $`|S||T|-B(S,T)`$ plus the displayed overlap reserve. Since $`\eta=o(\gamma^2)`$ and the exceptional error is also $`o(\gamma^2|S||T|)`$, the candidate density is at least $`\gamma^2/4608`$ for large n. This is uniform in both the cut and the arbitrary residual bijection.

Choose $`\delta=\min\{c_0,1/5000\}\gamma^2`$ and take the fixed constant $`c_1`$ to be $`\min\{c_0,1/5000\}/4`$. Then $`h\ge n/2`$ makes the preceding cut estimate applicable whenever both sides of the cut have size greater than $`\delta h/2`$. The minimum-degree condition of Kim–Liu Lemma 9.7 follows from the pointwise theorem, and the cut condition follows from the preceding density estimate. Its size condition holds since $`\Delta(H[X])+1\le a+1\le\delta^2 h/8`$ for large n. The candidacy board L for the lemma forbids conflicts with the fixed vertices; by construction the restricted maps extend the existing partial packing. Applying their rotation lemma completes a packing.

## Nonempty exact-equality examples

Take even a and b with $`n=ab+a+b`$, in the stated range, for instance $`a=2j`$ \xi=1/100`$. The eventual host complement works for every H of degree at most a simultaneously, in the sense of universality. In particular one may take an a-regular H so that both actual maximum degrees reach the caps. Define the initial F by independent binomial edges with probability
$`p=\frac{b-100\sqrt{b\log n}}{n-1}.`$
For large n this is positive and $`p=(1-o(\eta))b/n`$. With probability tending to one, all degrees are below b and within $`O(\sqrt{b\log n})`$ of b. Also all pair and triple common-neighborhood counts are within fixed arbitrarily small relative error of their bare binomial means. For a fixed tuple, targets outside the tuple have independent indicators of joining to all its vertices. The smallest relevant mean $`b^3/n^2`$ grows polynomially, so Chernoff and a union bound apply.

The robust cut property follows from a disjoint-witness count. For each eligible T, define bad singleton, pair, and triple tuples using upper singleton threshold $`(1+\eta/2)b|T|/n`$, lower pair threshold $`b^2|T|/(2n^2)`$, and upper triple threshold $`3b^3|T|/(2n^3)`$. For each k in $`\{1,2,3\}`$, consider m pairwise vertex-disjoint bad k-tuples. Let V be the union of their vertices. Their common-neighborhood counts into $`T\setminus V`$ are independent binomial variables with means $`p^k|T\setminus V|`$` each tuple uses a disjoint edge set with one endpoint outside V. Truncation can delete at most $`3m`$ targets from any full count. Because $`a^6(\log n)^{15}=o(n)`$, even for the smallest T this error is $`o(b^3|T|/n^3)`$. It is also $`o(\eta b|T|/n)`$, since $`a^4(\log n)^{18}=o(n)`$. A bad lower pair in T remains bad relative to the mean outside V, and a bad upper tuple still exceeds the appropriate outside mean by at least a constant fraction, or by a fraction of order $`\eta`$ for a singleton.

Chernoff therefore bounds the probability of m disjoint bad tuples, for each specified T and tuple list, by
$`\exp(-c m p^k |T|\eta_k^2),`$
where $`\eta_1=\eta`$ and $`\eta_2=\eta_3=1`$, for an absolute $`c>0`$. With $`ab\ge n/2`$ and $`|T|\ge n/(\log n)^3`$ this exponent dominates $`n\log n`$ for all three values of k. The number of T and tuple lists is at most $`2^n n^{3m}`$, whose log is $`O(n)+o(n\log n)`$. Thus every T has no matching of m bad tuples of any of the three types, with probability tending to one. For a fixed T take a maximal disjoint family of each type. The union of their vertices meets every bad tuple and has size less than $`(1+2+3)m`$.

Finally add edges incident only to one designated vertex until its degree is exactly b. This is possible without another vertex exceeding b, since all others had degree at most b minus one. There are only $`O(\sqrt{b\log n})`$ additions. The upper global pair and triple bounds survive, because this error is $`o(b^3/n^2)`$ under the lower bound on b. The lower bounds only improve. For every T, add the designated vertex to its exceptional set. Upper cut counts on tuples not containing it increase by at most one, since the only new common neighbor can be that vertex. The slack from $`1+\eta/2`$ to $`1+\eta`$, and from $`3/2`$ to 2, absorbs that one for every eligible T. The final F therefore satisfies the claimed hypotheses, with actual maximum degree b and $`(a+1)(b+1)=n+1`$.

## Scope and audit

The rotation step is [Kim–Liu v1, Lemma 9.7](https://arxiv.org/html/2612.10346v1), not a new rotation theorem. Their paper proves asymptotic BEC and exact large-order BEC with one bounded maximum degree; its §14.3 also records the exact all-bijections difficulty and the announcement by Kun without a verified manuscript. The deterministic robust-cut condition and proof here are different from fixed-degree random universality, for example [Ferber–Nenadov](https://arxiv.org/abs/1707.07914v1), and the examples do not assert novelty for a random graph packing phenomenon. The audit checked the maximum-degree-preserving augmentation, the scale of cuts relative to the minimum-degree parameter, the total loss from exceptional vertices, pair-minus-triple counting against an arbitrary residual bijection, independence after discarding matching endpoints, and the exact maximum degree adjustment. A bounded search did not verify an earlier theorem with this specific deterministic condition. No independent review or priority claim.
