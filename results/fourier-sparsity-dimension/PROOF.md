# The Fourier dimension bound and a saving for adaptive parity queries

## 1. Theorems and strategy

Let $`V=\mathbb F_2^n`$ and let $`G=V^*`$ be its dual. Write a Boolean sign as

```math
f(x)=\sum_{a\in S} c_a(-1)^{a(x)},\qquad f:V\to\{-1,1\},\qquad c_a\in\mathbb R\setminus\{0\}.
```

Write $`s=|S|`$. For a subspace $`D\le G`$, let $`g_S(D)=s-|\pi_D(S)|`$, where $`\pi_D:G\to G/D`$ is the quotient map. This counts the loss in the number of distinct frequencies when they are grouped by their cosets of $`D`$.

**Theorem 1.** Put $`\rho=1/4000`$. For all sufficiently large $`s`$ there is a nonzero $`D\le G`$ with

```math
g_S(D)\ \ge\ s^{1/2+\rho}\dim D.
```

**Theorem 2.** Uniformly in the ambient dimension,

```math
\dim\langle S\rangle=O(\sqrt s),\qquad D_\oplus(f)=O(s^{1/2-\rho}),
```

where $`D_\oplus`$ denotes deterministic adaptive parity decision tree depth. The order of the first bound is optimal. The results apply to arbitrary coefficient magnitudes, including very unbalanced functions.

We prove the first theorem by contradiction. Assume throughout Sections 2–4 that

```math
g_S(D)\le s^{1/2+\rho}\dim D\qquad\text{for every }D\le G. \qquad (1)
```

All asymptotics are as $`s`$ tends to infinity, with absolute constants. We will contradict even this weak inequality. Here are the main steps.

* Signs matter. A set of pair sums of independent generators can have few identifications per dimension. Section 2 uses a fourth trace to show why such a set cannot account for nearly all of a Boolean spectrum. Section 3 allows dependent generators by first taking a small quotient.
* The identity $`f^2=1`$ supplies a four-term relation through each pair of distinct frequencies. Section 4 turns many of them into a graph. Two terms of a relation are ends of an edge, and the other two are labels. From any vertex, each individual label is unlikely on a random incident edge.
* In Sections 5–6, an entropy argument shows that this graph forces many identifications in a small quotient. We observe the end of a walk and a noisy record of one label per step. At some length two walks from different starts can be coupled to have identical observations with high probability. The other labels then express the difference of the starts in a way that constrains its span.
* Section 7 gives the contradiction. Section 8 deduces both bounds using restriction and the nonadaptive procedure of [Sanyal](https://theoryofcomputing.org/articles/v015a011/v015a011.pdf).

## 2. Four distinct generators

Consider a simple graph on $`M`$ vertices, with $`m`$ edges carrying nonzero real weights $`w_{ab}=w_{ba}`$. Missing edges have weight zero. For each four-element set $`Q=\{a,b,c,d\}`$, put

```math
h_Q=w_{ab}w_{cd}+w_{ac}w_{bd}+w_{ad}w_{bc}.
```

**Lemma 3.** If $`M^3=o(m^2)`$, at least $`m^2/30`$ four-element sets have $`h_Q\ne0`$ for all sufficiently large $`m`$.

**Proof.** Take the symmetric matrix $`B`$ of edge signs, with zeros on the diagonal and on missing edges. For the three perfect matchings of $`Q`$, let $`b_1,b_2,b_3`$ be the products of their two signs, possibly zero. Define

```math
p_Q=\sum_i b_i^2,\qquad u_Q=\sum_{i\lt j}b_i b_j.
```

In $`\mathrm{tr}(B^4)\ge0`$, each pair of different matchings contributes eight times, corresponding to the starting point and orientation of their four-cycle. Walks with repeated vertices contribute $`O(M^3)`$. Hence $`\sum_Q u_Q\ge-O(M^3)`$. Also $`\sum_Q p_Q=\binom m2-O(M^3)`$ by counting pairs of disjoint edges.

If $`h_Q=0`$ and $`p_Q>0`$, there must be both signs among the nonzero products. For either two or three such products, $`u_Q=-1`$. Consequently

```math
p_Q+3u_Q\le 12\,\mathbf 1_{\{h_Q\ne0\}}.
```

Summing the displayed inequality gives at least $`(1/24-o(1))m^2`$ nonzero sums. $`\square`$

## 3. Pair sums cannot cover almost every frequency

**Lemma 4.** Under (1), for any $`z\in G`$ and $`H\subset G`$ with $`|H|\le s^{0.50725}`$,

```math
|S\cap(z+H+H)|\le(1-10^{-3})s
```

for all sufficiently large $`s`$.

**Proof.** Suppose more points are covered. We remove frequent short relations by taking a quotient. Start with $`D=0`$. At any stage, let $`L`$ be the set of distinct nonzero images of $`H`$ in $`G/D`$. If a nonzero element $`b`$ of that quotient has at least $`s^{0.06}`$ pairwise disjoint representations as sums of subsets of $`L`$ of sizes at most seven, enlarge $`D`$ by a lift of $`b`$. Continue until impossible. Each step increases dimension by one within $`\langle H\rangle`$, so there are at most $`|H|`$ steps.

To bound the cost, fix this entire sequence and disjoint witness sets for each step. For every set in a step choose representatives in $`H`$ for its members. They give disjoint subsets of $`H`$ within that step. Sample elements of $`H`$ independently with probability $`s^{-0.008}`$. The probability of missing a whole step, meaning that no witness set there is entirely sampled, is at most

```math
(1-s^{-0.056})^{s^{0.06}}\le \exp(-s^{0.004}).
```

By a union bound and Markov's inequality some sample of size at most $`2s^{0.49925}`$ contains a witness set at every step. Inductively its span contains each successive $`D`$, since the sum of the sampled witness at a step equals the chosen lift modulo the preceding $`D`$. Thus the final $`D`$ satisfies

```math
\dim D\le 2s^{0.49925},\qquad g_S(D)\le 2s^{0.9995}=o(s). \qquad (2)
```

Write $`\pi=\pi_D`$ and use the final $`L`$, of size $`M\le s^{0.50725}`$. Call a nonempty inclusion-minimal subset of $`L`$ summing to zero a circuit. Each $`a\in L`$ occurs in $`O(s^{0.36})`$ circuits of length at most eight. Indeed the remaining elements of such a circuit sum to $`a`$. For every nonzero target, a maximal disjoint family of representations of length at most seven has union of size at most $`7s^{0.06}`$ and this union meets every such representation. Choose an element of the union belonging to the required representation, subtract it and repeat. The residual target stays nonzero until the last element has been taken, by minimality of the circuit. After at most six choices the last element is determined. Summing over possible lengths proves the estimate.

Call a four-element subset of $`L`$ bad if two of its members belong to a common circuit of length at most eight. There are at most

```math
O(M^3s^{0.36})=o(s^2) \qquad (3)
```

bad sets, since $`3\cdot0.50725+0.36<2`$. Every other four-set has nonzero sum and no other subset of size at most four has that sum. To see uniqueness, the symmetric difference with a different representation would split into disjoint circuits of size at most eight by removing minimal zero sums. It would have at least as many elements from the original set as from outside it. Each circuit has at least three members and at most one from the original set, which is impossible.

Restrict $`f`$ to $`D^\perp\subset V`$. The new coefficients on $`G/D`$ are sums over cosets. At most $`2g_S(D)`$ original frequencies belong to nonsingleton cosets since $`k\le 2(k-1)`$ for $`k\ge 2`$. Every singleton survives. Among the covered points in singleton cosets, all but at most $`M+1`$ have images that can be written

```math
\pi(z)+a+b,\qquad a,b\in L,\quad a\ne b.
```

The exceptions allow a zero or a repeated summand. Choose one such representation per eligible point. This gives a simple graph on $`L`$, with different edges representing different frequencies. Give each edge its frequency's restricted coefficient. It has $`m\ge (1-10^{-3}-o(1))s`$ edges. There are at most $`s-m`$ other nonzero coefficients.

Apply Lemma 3 and discard the bad four-sets. This leaves at least $`m^2/30-o(s^2)`$ distinct nonzero sums of four labels with $`h_Q\ne0`$. At each such sum the contribution of **ordered** pairs of graph frequencies to the coefficient of the square of the restriction is exactly $`2h_Q`$. The two copies of $`\pi(z)`$ cancel and uniqueness excludes every other way to achieve the sum with two edges. At most $`2(s-m)s`$ sums can receive any contribution involving a remaining frequency. For large $`s`$ this is strictly less than the number just found. The square of the restriction therefore has a nonzero coefficient away from zero, contradicting $`f^2=1`$. $`\square`$

## 4. Many relations with two light directions

For $`d\ne0`$, let $`r(d)=|S\cap(S+d)|`$ count ordered pairs of difference $`d`$. Equation (1) with $`D=\langle d\rangle`$ gives

```math
r(d)\le 2s^{1/2+\rho}.
```

For $`a\in S`$ put $`E(a)=\sum_{b\in S\setminus\{a\}}r(a+b)`$.

**Lemma 5.** For $`j=2,8`$, at most $`O(s^{1-(j-1)\rho})`$ elements $`a`$ have $`E(a)>s^{1+(2j+1)\rho}`$.

**Proof.** Choose a random sample $`P\subset S`$ by independent inclusion with probability $`p=s^{-1/2-j\rho}`$ and take $`D=\langle P\rangle`$. For a fixed exceptional $`a`$, join distinct $`x,y`$ in $`S\setminus\{a\}`$ when $`a+x+y\in S`$. This graph has

```math
e=\frac12 E(a)-(s-1)
```

edges, since the pairs containing $`a`$ have been removed. Each $`x\ne a`$ has degree at most $`r(a+x)\le 2s^{1/2+\rho}`$. The number $`Z`$ of edges in $`P`$ has mean $`ep^2\gg s^\rho`$ and variance at most

```math
ep^2+4e s^{1/2+\rho}p^3=O(ep^2).
```

This follows by counting ordered pairs of incident edges, since disjoint edges are independent. In particular $`Z>0`$ with probability $`1-o(1)`$, uniformly over exceptional $`a`$. Such an edge identifies $`a`$ with the different element $`a+x+y`$ modulo $`D`$. The expected number of elements having a companion in their coset is at most

```math
2\mathbb E g_S(D)\le 2s^{1/2+\rho}sp=2s^{1-(j-1)\rho}.
```

This proves the bound. $`\square`$

Call $`d\ne0`$ heavy if $`r(d)\ge s^{1/2-24\rho}=s^{0.494}`$, and light otherwise. A plane means four distinct elements of $`S`$ with sum zero. Their six pairs have three different sums, each shared by two opposite pairs.

**Lemma 6.** There is a loopless undirected multigraph on a subset of $`S`$ with $`\Omega(s^2)`$ edges and the following properties.

* Every edge $`uv`$ carries two labels $`x,y\in S`$ such that $`u+v=x+y`$.
* All degrees are between $`c s`$ and $`s^{1+17\rho}`$, with $`c>0`$ absolute.
* At any vertex the number of incident edges using a specified label is at most $`s^{0.494}`$. The multiplicity between any two vertices is at most $`2s^{1/2+\rho}`$.

**Proof.** Choose $`a`$ with $`E(a)\le s^{1+5\rho}`$. All but $`o(s)`$ elements qualify by Lemma 5. Put

```math
H_a=\{d\ne0:a+d\in S,\ d\text{ heavy}\}.
```

Then $`|H_a|\le s^{1/2+29\rho}=s^{0.50725}`$. By Lemma 4 at least $`10^{-3}s`$ elements $`b`$ are outside $`a+H_a+H_a`$. We may also impose $`b\ne a`$ and $`r(a+b)\le s^{6\rho}`$, losing at most $`1+s^{1-\rho}`$ choices. For every remaining pair $`a,b`$, the coefficient at $`a+b`$ in $`f^2`$ vanishes. Its two terms $`c_a c_b`$ and $`c_b c_a`$ do not cancel each other. Hence a second unordered pair exists and the four elements form a plane.

In any such plane the direction $`a+b`$ is light. If the other two were both heavy, their sum $`a+b`$ would belong to $`H_a+H_a`$, a contradiction. Thus at least two directions are light.

We can keep $`\Omega(s^2)`$ different planes all of whose elements have $`E\le s^{1+17\rho}`$. Indeed Lemma 5 bounds the number of excluded elements by $`O(s^{1-7\rho})`$. For each excluded element, its partner in the pairing of sum $`a+b`$ can be chosen in at most $`s`$ ways, and the remaining pair in at most $`s^{6\rho}`$ ways. Even allowing all orders, this discards only $`O(s^{2-\rho})`$ original pairs. Each surviving plane accounts for at most twelve original ordered pairs.

From each distinct plane take just one edge. Choose its direction to be the heavy one if present, and otherwise any of the three. Use one of the two pairs in that direction as the ends $`u,v`$ and the remaining pair as labels $`x,y`$. All four sums across an end and a label are light. An incident edge with end $`u`$ and label $`x`$ comes from one of at most $`r(u+x)`$ planes. The analogous count for fixed ends gives the multiplicity bound. The total degree at $`u`$ is at most $`E(u)`$ by counting all planes through $`u`$. Finally, if we have at least $`2cs^2`$ edges, repeatedly delete vertices of current degree less than $`cs`$. At most $`cs^2`$ edges disappear. $`\square`$

## 5. Hiding one sample in a list

Use natural logarithms, Shannon entropy $`H`$, mutual information $`I`$, relative entropy $`\mathrm{KL}`$ and total variation distance $`\mathrm{TV}`$. All distributions here are finite. We use the chain rule, data processing and Pinsker's inequality $`2\mathrm{TV}(P,Q)^2\le\mathrm{KL}(P\Vert Q)`$.

Let $`U`$ be uniform on $`S`$ and set $`q=\lceil s^{0.495}\rceil`$. For any distribution $`P`$ on $`S`$, let $`K(P)`$ be the law of an ordered list with one sample from $`P`$ in a uniformly random position and $`q-1`$ independent samples from $`U`$ elsewhere. The position itself is hidden. Write $`U_q=U^{\otimes q}`$.

**Lemma 7.** Fix an absolute constant $`C`$. If $`\max_y P(y)\le C s^{-0.506}`$, then for all sufficiently large $`s`$ and all $`Q`$ supported on the support of $`P`$,

```math
\mathrm{KL}(K(Q)\Vert U_q)
\le \varepsilon+(1-\eta)\mathrm{KL}(Q\Vert P),
\qquad \varepsilon=s^{-\rho},\quad \eta=\rho/4.
```

**Proof.** The likelihood ratio of the list $`(w_1,\ldots,w_q)`$ relative to $`U_q`$ is $`q^{-1}\sum_i sQ(w_i)`$. Condition on the special position and its value $`y`$. Jensen's inequality for the logarithm gives

```math
\mathrm{KL}(K(Q)\Vert U_q)
\le \sum_{y:Q(y)>0} Q(y)\log(1+sQ(y)/q).
```

Let $`t=Q(y)/P(y)`$. If $`t\le s^{2\rho}`$, then $`sQ(y)/q\le C s^{-2\rho}\le\varepsilon`$ for large $`s`$. If $`s^{2\rho}<t\le s^2`$, then

```math
\log(1+sQ(y)/q)
\le\log t+\log(s^{-2\rho}+C s^{-4\rho})
\le\log t-\rho\log s
\le (1-\eta)(\log t-1).
```

The last inequality uses $`\eta\log t\le(\rho/2)\log s`$. For $`t>s^2`$ the same final bound follows from $`\log(1+sQ(y)/q)\le\log(1+s)`$. Now sum, using that the numbers

```math
Q(y)\log\frac{Q(y)}{P(y)}-Q(y)+P(y)
```

are nonnegative and sum to $`\mathrm{KL}(Q\Vert P)`$, with zero terms interpreted by continuity. $`\square`$

## 6. A walk with a hidden label

Take the graph of Lemma 6. Fix an ordering of its two labels on every edge. Run the stationary random walk $`Z_0,Z_1,\ldots`$ that starts with probabilities proportional to the degrees and chooses uniformly from incident edges at each step. Disconnected graphs and parallel edges are allowed. Let $`X_i,Y_i`$ be the ordered labels on step $`i`$. We have

```math
Z_{i-1}+Z_i=X_i+Y_i.
```

Conditional on a starting vertex for a step, either label separately has point probabilities bounded by $`c^{-1}s^{-0.506}`$. The labels on a step may be highly dependent.

Insert $`Y_i`$ in a list $`W_i`$ by the rule of Section 5. Use fresh independent positions and fillers at every step, independent of the entire walk. For $`t\ge0`$ define

```math
A_t=I(Z_0\,;\, W_1,\ldots,W_t,Z_t).
```

For $`t\ge1`$ let $`O=(W_2,\ldots,W_t,Z_t)`$. By stationarity $`I(Z_1\,;\,O)=A_{t-1}`$. Conditional on $`Z_1`$, the future observation $`O`$ is independent of the first transition, its labels and $`Z_0`$.

**Lemma 8.** For some $`1\le t=O(\log s)`$,

```math
I(Z_1\,;\,O\mid Z_0)\le 1/200.
```

**Proof.** First, the Markov property gives

```math
I(Z_0\,;\,O)=A_{t-1}-I(Z_1\,;\,O\mid Z_0).
```

To bound the extra information from $`W_1`$, apply Lemma 7 with $`P`$ the conditional law of $`Y_1`$ given $`Z_0`$, and $`Q`$ its conditional law given $`Z_0,O`$. The padding of $`W_1`$ remains independent under this conditioning. Hence

```math
\begin{aligned}
I(Z_0\,;\,W_1\mid O)
&\le I(Z_0,O\,;\,W_1)
\\ &\le\mathbb E\,\mathrm{KL}\big(\mathcal L(W_1\mid Z_0,O)\Vert U_q\big)
\\ &\le \varepsilon+(1-\eta) I(Y_1\,;\,O\mid Z_0)
\\ &\le \varepsilon+(1-\eta) I(Z_1\,;\,O\mid Z_0).
\end{aligned}
```

The second line uses the identity obtained by adding $`\mathrm{KL}(\mathcal L(W_1)\Vert U_q)`$ to the preceding mutual information. The last line is conditional data processing. Adding gives

```math
A_t\le A_{t-1}-\eta I(Z_1\,;\,O\mid Z_0)+\varepsilon.
```

Since $`A_0=H(Z_0)\le\log s`$ and $`A_t\ge0`$, summing over $`1\le t\le\lceil 500\log(s)/\eta\rceil`$ proves the claim for sufficiently large $`s`$. $`\square`$

**Lemma 9.** There is a probability measure $`\nu`$ on $`G`$ with $`H(\nu)=O(s^{0.495}\log^2 s)`$ having the following property. Choose a vertex according to stationarity and, independently given this vertex, take two random neighbours $`u,v`$ by the walk rule. With probability at least $`1/2`$,

```math
u\ne v,\qquad \mathrm{TV}(\nu,\nu+(u+v))\le 1/2,
```

where addition to a measure means translation.

**Proof.** Use the time from Lemma 8. For each vertex $`u`$ let $`P_u`$ be the law of the observation of $`t-1`$ lists and the endpoint from a walk starting at $`u`$. Thus $`\mathcal L(O\mid Z_0,Z_1)=P_{Z_1}`$. Conditional mutual information is the average relative entropy from these laws to the corresponding mixtures given $`Z_0`$. By Pinsker's inequality, Jensen's inequality and the triangle inequality,

```math
\mathbb E\,\mathrm{TV}(P_u,P_v)
\le 2\sqrt{I(Z_1\,;\,O\mid Z_0)/2}\le 1/10.
```

The probability of distance greater than $`1/3`$ is at most $`3/10`$. Also $`\Pr(u=v)\le 2s^{1/2+\rho}/(cs)=o(1)`$ by the multiplicity and degree bounds.

Now replace each recorded $`Y_i`$ by $`X_i`$ in its same position, keeping all filler values. Denote these lists by $`W'_i`$. For a walk starting at any fixed $`u`$, their joint law for $`t-1`$ steps has total variation distance $`o(1)`$ from $`U_q^{\otimes(t-1)}`$, uniformly in $`u`$. Indeed, given the past, the next $`X_i`$ has the same upper bound on its point probabilities, even after averaging over possible current vertices. Lemma 7 with $`P=Q`$ bounds the relative entropy per list by $`\varepsilon`$. The chain rule bounds the total by $`(t-1)\varepsilon=o(1)`$, and Pinsker gives the assertion.

Take $`\nu`$ to be the law of the sum of $`q(t-1)`$ independent uniform elements of $`S`$. Its entropy is at most $`q(t-1)\log s`$. For any walk of this length, summing its endpoint and **all entries of the observed lists** gives exactly the start plus the sum of all entries of the replacement lists. This follows by telescoping the edge equations, with identical fillers on both sides. Thus the image of $`P_u`$ under this summation map is within $`o(1)`$ of $`\nu+u`$. When $`\mathrm{TV}(P_u,P_v)\le 1/3`$, contraction under the same map and the triangle inequality give $`\mathrm{TV}(\nu+u,\nu+v)\le 1/3+o(1)`$. This proves the lemma. $`\square`$

## 7. The contradiction

Let $`D`$ be the span of all $`d`$ with $`\mathrm{TV}(\nu,\nu+d)\le 1/2`$. Choose a basis of $`D`$ among these elements and extend it to a basis of $`G`$. If $`B`$ has law $`\nu`$, translation by a chosen basis element toggles exactly its coordinate. Writing $`p`$ for the conditional probability of a one given all the other coordinates, its total variation distance under this toggle is $`\mathbb E|2p-1|`$. The conditional entropy of this coordinate is therefore at least

```math
\mathbb E (1-|2p-1|)\log 2\ \ge\ (\log 2)/2
```

by concavity of binary entropy. Conditioning each coordinate only on the preceding ones can only increase its entropy. The chain rule gives

```math
\dim D\le 2H(\nu)/\log 2=O(s^{0.495}\log^2 s).
```

In Lemma 9 the marginal of $`u`$ is stationary, so no vertex has probability greater than $`O(s^{1+17\rho}/s^2)`$. With probability at least $`1/2`$, $`u`$ has another element $`v`$ of its coset in $`S`$. There are consequently $`\Omega(s^{1-17\rho})`$ such elements. This yields

```math
g_S(D)=\Omega(s^{1-17\rho}),
\qquad
s^{1/2+\rho}\dim D=O(s^{1-19\rho}\log^2 s),
```

contradicting (1). This proves Theorem 1.

## 8. Adaptive and nonadaptive queries

Asking for a basis of $`D`$ restricts the input to a coset of $`D^\perp`$. The surviving frequencies there are a subset of the image in $`G/D`$ since coefficients in a common coset combine with signs. Thus the sparsity drops by at least $`g_S(D)`$ on every branch.

For the adaptive assertion, repeat Theorem 1 on the current restricted function. Put $`\beta=1/2+\rho`$. A step from sparsity $`k`$ to $`k'<k`$ costs at most

```math
(k-k')k^{-\beta}\le \int_{k'}^k x^{-\beta}\,dx.
```

Once below the absolute threshold for Theorem 1, query all remaining frequencies. Summation on every path gives depth $`O(s^{1-\beta})`$.

For the dimension assertion we give the details of the nonadaptive argument. Maintain one queried subspace $`A`$ for all answers. In the projection of the **original** $`S`$ modulo $`A`$, let $`\ell`$ be the number of classes and $`k_1,\ldots,k_\ell`$ their sizes. For a uniformly random assignment of answers to a basis of $`A`$, the expected sparsity of the restricted function is at least

```math
\sum_{j=1}^\ell 1/k_j\ge\ell^2/s.
```

Indeed, after factoring out one character in a class, the resulting coefficient as a function of the answers is a sum of $`k_j`$ different characters with the original nonzero weights. Its mean square is the sum of their squares, and its maximum square is at most $`k_j`$ times that sum by Cauchy–Schwarz. Its nonvanishing probability is at least $`1/k_j`$.

While $`\ell>C_0\sqrt s`$ for a sufficiently large absolute $`C_0`$, choose an answer attaining sparsity $`k\ge\ell^2/s`$ and apply Theorem 1 to that leaf. Its dual space is $`G/A`$. Enlarge $`A`$ by lifting a basis of the resulting subspace. This choice can be made from the function alone. It is independent of the actual input. If the new class count is $`\ell'`$, at least as many identifications occurred among the $`\ell`$ classes as among the selected $`k`$ classes, so the added dimension costs at most

```math
(\ell-\ell') k^{-\beta}
\le (\ell-\ell')s^\beta\ell^{-2\beta}.
```

For steps ending above $`C_0\sqrt s`$, the total is bounded by

```math
s^\beta\int_{C_0\sqrt s}^\infty x^{-2\beta}\,dx=O(\sqrt s)
```

because $`2\beta>1`$. The single crossing step costs at most $`s^\beta(C_0\sqrt s)^{1-2\beta}=O(\sqrt s)`$. Add one representative of each remaining class to span $`S`$. This proves the dimension bound.

Finally, take $`m`$ address bits and $`2^m`$ data bits. Output the sign of the addressed bit. Each address indicator expands in all $`2^m`$ address characters, multiplied by its own data character. Thus $`s=4^m`$ and the span has dimension $`2^m+m`$. This gives the matching order. $`\square`$

## 9. Consequences and scope

The nonadaptive parity decision tree complexity equals $`\dim\langle S\rangle`$. A basis suffices, and any fixed list of queries determining $`f`$ forces its Fourier support into their span by invariance under translations in their common kernel. The same number of bits is necessary and sufficient in a fixed-length deterministic one-way protocol for the XOR function $`(x,y)\mapsto f(x+y)`$. Two inputs to the sender can share a message exactly when their difference is a period of $`f`$, and the group of periods is $`\langle S\rangle^\perp`$ by Fourier inversion.

For [Carlet's Open problem 3](https://opencryptology.org/2020/1587/versions/20240114T061314Z.pdf#page=13), let $`b+L`$ be an affine space of bent Boolean functions on $`2m`$ bits. By definition the unnormalized Walsh sums of each sign are all $`\pm 2^m`$. Enlarge $`L`$ by all affine functions, which preserve bentness under addition. Let $`a_x\in L^*`$ be evaluation at $`x`$. These vectors are distinct because linear functions separate inputs, and span $`L^*`$ since only the zero function vanishes identically. The function on $`L`$ given by

```math
h(g)=2^{-m}\sum_x (-1)^{b(x)+a_x(g)}
```

is a sign by bentness at frequency zero. Its Fourier support consists exactly of the $`4^m`$ evaluation vectors. Hence $`\dim L=O(2^m)`$.

For the matching order, on two blocks of $`m`$ variables take the affine family

```math
x\cdot y+B(y)+\sum_{i=1}^m x_i G_i(y_1,\ldots,y_{i-1}),
```

with arbitrary Boolean $`B,G_i`$. The coefficient vector of $`x`$ is a triangular permutation of $`y`$, so summing first over $`x`$ in each Walsh sum leaves just one $`y`$ and magnitude $`2^m`$. The directions are independent as spaces by setting $`x=0`$ and then testing individual unit vectors. Their total dimension is $`2^m+\sum_i 2^{i-1}=2^{m+1}-1`$.

This settles the order of growth. The [companion proof](../plateaued-fourier-rank/PROOF.md) gives the exact maximum for bent families and the sharp affine rank for plateaued spectra. The polylogarithmic adaptive parity decision tree bound remains open.
