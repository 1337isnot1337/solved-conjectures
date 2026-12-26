# Almost disjoint families at singular cardinals and Hajnal’s Problem 37(A)

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the sharp bound

Under the generalized continuum hypothesis, can one choose almost disjoint sets of size $`\aleph_\omega`$ in a set of size $`\aleph_{\omega+1}`$ so that **every** subset of size $`\aleph_{\omega+1}`$ contains a whole chosen set? **Yes.** This follows by a short modification of the proof of P. Komjáth, *Dense systems of almost-disjoint sets*, in *Finite and infinite sets*, II (1984), 527–536, Theorem 4, <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=94> and <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=95>. The theorem gives countably infinite members. Section 4 explains how its branching argument gives members of size $`\aleph_\omega`$.

This is Problem 37(A), credited to A. Hajnal in P. Erdős and A. Hajnal, *Unsolved problems in set theory* (1971), p. 35, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=19>. The definition preceding 37 uses sets of size $`a`$ and tests of size $`a^+`$ on a ground set of size $`b`$. Part (A) takes $`a=\aleph_\omega`$ and $`b=a^+`$.

Our main question is how far one can shorten the tests in the natural well-order. At $`\aleph_\omega`$, even $`\omega`$ successive blocks of type $`\omega_\omega`$ suffice, and no smaller order type does. Theorem 1 gives the exact threshold at every singular cardinal $`\mu`$ under $`2^\mu=\mu^+`$. The lower bound holds in ZFC even if the test need only contain all but fewer than $`\mu`$ points of some member.

Work in ZFC and identify cardinals with initial ordinals. Write $`[S]^\nu`$ for the subsets of $`S`$ of cardinality $`\nu`$. A family in $`[S]^\mu`$ is *almost disjoint* if $`|A\cap B|\lt\mu`$ for every two distinct members. The bound is pointwise. Write $`\mathop{\mathrm{otp}}(X)`$ for order type in the inherited order.

**Theorem 1.** Let $`\mu`$ be an infinite singular cardinal. Put

```math
\theta=\mathop{\mathrm{cf}}(\mu),\qquad \lambda=\mu^+,\qquad
\tau=\mu\cdot\theta
```

with **ordinal** multiplication in the last expression.

1. If $`2^\mu=\lambda`$, there is an almost disjoint family $`\mathcal F\subseteq[\lambda]^\mu`$ all of whose members have order type $`\mu`$. For every $`Y\subseteq\lambda`$ with $`\mathop{\mathrm{otp}}(Y)\ge\tau`$, exactly $`\lambda`$ members of $`\mathcal F`$ are contained in $`Y`$.
2. In ZFC, for every almost disjoint family $`\mathcal F\subseteq[\lambda]^\mu`$ and every ordinal $`\gamma\lt\tau`$, some $`Y\subseteq\lambda`$ has order type $`\gamma`$ and satisfies $`|B\setminus Y|=\mu`$ for **every** $`B\in\mathcal F`$.

For the cardinal question let $`\Phi(\mu)`$ say that every set $`S`$ of size $`\lambda=\mu^+`$ admits an almost disjoint $`\mathcal F\subseteq[S]^\mu`$ such that each $`Y\in[S]^\lambda`$ contains a member. Well-order $`S`$ in type $`\lambda`$. Each such $`Y`$ then has type $`\lambda`$, which exceeds $`\tau`$ since $`|\tau|=\mu`$. Thus part 1 implies $`\Phi(\mu)`$, in particular $`\Phi(\aleph_\omega)`$ under just $`2^{\aleph_\omega}=\aleph_{\omega+1}`$.

The earlier formulation is A. Hajnal, *Some results and problems on set theory* (1960), Problem 5, p. 298, <https://real-j.mtak.hu/7407/1/MTA_ActaMathHung_11.pdf#page=332>. It asks for conditions (i)–(iii) of Theorem 9 at $`\alpha=\omega`$ and gives no separate GCH clause. The asterisk convention on p. 277, <https://real-j.mtak.hu/7407/1/MTA_ActaMathHung_11.pdf#page=311>, concerns the use of GCH in proofs. Hajnal’s starred Theorems 9 and 10, pp. 296–297, <https://real-j.mtak.hu/7407/1/MTA_ActaMathHung_11.pdf#page=330>, give the regular case under GCH, including the ordinal bound $`\mu\cdot\mu`$ in Theorem 10. Section 4 weakens the arithmetic for the cardinal question at countable cofinality. Section 5 treats $`\Phi(\aleph_\omega)`$ with the GCH assumption removed. Section 6 deduces the cardinal answer from results on free sets.

## 2. Constructing the family

A difficulty at a singular cardinal is that $`\theta`$ sets of size below $`\mu`$ can cover a set of size $`\mu`$. In the proof of Theorem 5(b), p. 533, <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=96>, Komjáth constructs countable members on a singular cardinal of countable cofinality. He takes at most one point per interval while avoiding a growing initial part of the list of earlier sets. For partitions at fixed suprema with countable members see also W. Chen and G. Galgon, Theorem 6.1, <https://www.yorku.ca/chenwb37/papers/antichains1.pdf#page=11>.

We apply the interval argument separately at each possible supremum. All choices there use the same partition. On interval $`i`$ the same cardinal $`\mu_i`$ bounds how many points each member may take and how many earlier members a new choice must avoid. The successive blocks in a test of type $`\tau`$ let both bounds grow to $`\mu`$.

Fix strictly increasing infinite cardinals $`\mu_i`$ for $`i\lt\theta`$ with supremum $`\mu`$. For each $`\delta\lt\lambda`$ of cofinality $`\theta`$, fix a strictly increasing continuous sequence $`(d_i^\delta)_{i\lt\theta}`$ cofinal in $`\delta`$, starting at zero. Put

```math
I_i^\delta=[d_i^\delta,d_{i+1}^\delta).
```

These intervals partition $`\delta`$. Every bounded subset of $`\delta`$ meets fewer than $`\theta`$ intervals. We will use the fact that a union of fewer than $`\theta`$ sets of size below $`\mu`$ has size below $`\mu`$. Their sizes have a common bound below $`\mu`$ by cofinality, and the product of this bound and the number of sets is still below $`\mu`$.

**Intervals with enough points.** Let $`X\subseteq\lambda`$ have order type $`\tau`$. Since $`|X|=\mu`$ and $`\lambda`$ is regular, $`\delta=\sup X\lt\lambda`$. The starts of the $`\theta`$ successive blocks of type $`\mu`$ in $`X`$ form a strictly increasing cofinal sequence in $`\delta`$. Thus $`\mathop{\mathrm{cf}}(\delta)=\theta`$ by regularity of $`\theta`$.

The set

```math
J_X=\{i\lt\theta:|X\cap I_i^\delta|=\mu\}
```

is unbounded in $`\theta`$. For any $`j\lt\theta`$ take a whole block beyond $`d_{j+1}^\delta`$. The first point of the next block bounds it strictly below $`\delta`$, so it meets fewer than $`\theta`$ intervals. At least one of these intervals therefore contains $`\mu`$ points of the block.

**Recursion.** Assume $`2^\mu=\lambda`$. The number of possible $`X`$ is at most

```math
\lambda^\mu=(2^\mu)^\mu=2^\mu=\lambda.
```

List all pairs $`(X,\eta)`$ with $`\mathop{\mathrm{otp}}(X)=\tau`$ and $`\eta\lt\lambda`$ in order type $`\lambda`$. At the stage for $`(X,\eta)`$ we choose a new member $`A\subseteq X`$ of supremum $`\delta=\sup X`$. Let $`\mathcal P`$ consist of the earlier members with supremum $`\delta`$. There are at most $`\mu`$ predecessors at this stage. Fix an injection $`h\colon\mathcal P\to\mu`$.

For $`i\in J_X`$ take the first $`\mu_i`$ points of

```math
(X\cap I_i^\delta)\setminus
\bigcup\{B\cap I_i^\delta:B\in\mathcal P,\ h(B)\lt\mu_i\}
```

as $`A_i`$. Otherwise put $`A_i=\varnothing`$. This choice is possible by induction. Each earlier $`B\in\mathcal P`$ used at most $`\mu_i`$ points of this very interval, and $`h`$ selects at most $`\mu_i`$ earlier members. In cardinal arithmetic at most $`\mu_i\cdot\mu_i=\mu_i\lt\mu`$ points are removed from a set of size $`\mu`$.

Put $`A=\bigcup_{i\lt\theta}A_i`$. Since $`J_X`$ is unbounded, $`A`$ is cofinal in $`\delta`$ and $`|A|=\mu`$. Every bounded part of $`A`$ below $`\delta`$ has size below $`\mu`$ by the interval count. In particular every proper initial segment of $`A`$ has size below $`\mu`$, so $`\mathop{\mathrm{otp}}(A)=\mu`$.

For each $`B\in\mathcal P`$ we have $`h(B)\lt\mu_i`$ for all sufficiently large $`i`$. Thus $`A\cap B`$ is bounded in $`\delta`$ and has size below $`\mu`$. For two members of different suprema the intersection is bounded below the larger supremum, giving the same conclusion. This also proves that no choice repeats a member. Every $`X`$ receives $`\lambda`$ distinct members, and there are only $`\lambda`$ stages. Any longer $`Y`$ contains an initial segment of type $`\tau`$. This proves part 1.

## 3. Why every smaller order type fails

Fix an arbitrary almost disjoint $`\mathcal F\subseteq[\lambda]^\mu`$. Its members may have any order type. For $`\gamma\lt\mu`$ any set of type $`\gamma`$ works. Otherwise, given $`\mu\le\gamma\lt\tau`$, choose $`0\lt\rho\lt\theta`$ with $`\gamma\le\mu\cdot\rho`$, by continuity of ordinal multiplication in the right argument.

If some tail $`[\beta,\lambda)`$ with $`\beta\lt\lambda`$ meets every member in fewer than $`\mu`$ points, take a set of type $`\gamma`$ there. Otherwise, for each $`j\lt\rho`$ choose $`B_j\in\mathcal F`$ having $`\mu`$ points strictly above the supremum of the earlier members’ union. This union has size at most $`\mu`$, so its supremum is below $`\lambda`$. Split the first $`\mu`$ points of the new portion into two sets of size $`\mu`$. Keep one as $`C_j`$ and discard the other.

Each $`C_j`$ has type $`\mu`$, and the $`C_j`$ are successive. Thus $`C=\bigcup_{j\lt\rho}C_j`$ has type $`\mu\cdot\rho`$. The discarded points of each $`B_j`$ lie above all earlier choices and below all later ones, so $`|B_j\setminus C|=\mu`$. Any other member meets each $`C_j`$ in fewer than $`\mu`$ points and hence meets $`C`$ in fewer than $`\mu`$ points, since $`\rho\lt\mathop{\mathrm{cf}}(\mu)`$. Take the initial segment of $`C`$ of type $`\gamma`$. This proves part 2. $`\square`$

## 4. A weaker hypothesis for the cardinal question

We adapt the proof of Komjáth’s Theorem 4, pp. 531–532, <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=94> and <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=95>. For a strong limit $`\mu`$ of countable cofinality, his theorem gives pairwise finitely intersecting countably infinite sets on a support of size $`2^\mu`$, with a member inside every $`\mu^+`$-subset. His footnote credits S. Shelah with an independent proof of that theorem.

The key fact in Komjáth’s proof is that each test admits $`2^\mu`$ branches along which **every** finite prefix has more than $`\mu`$ extensions in the test. We keep $`\mu`$ points per such prefix in one set $`X`$ of size $`\mu`$. Assigning distinct branches to repeated copies of these sets and taking increasing numbers of points along each branch gives members of size $`\mu`$. The branch count below works under the equality in Theorem 2, even without the strong limit hypothesis.

**Theorem 2.** Suppose $`\mathop{\mathrm{cf}}(\mu)=\omega\lt\mu`$, $`\lambda=\mu^+`$, and

```math
\chi=\mu^{\aleph_0}=2^\mu.
```

There is an almost disjoint $`\mathcal F\subseteq[\lambda]^\mu`$ such that each $`Y\in[\lambda]^\lambda`$ contains $`\chi`$ distinct members.

The equality holds if $`2^\mu=\mu^+`$, by König’s theorem and $`\mu^{\aleph_0}\le 2^\mu`$. It also holds whenever $`\mu`$ is a strong limit of countable cofinality. Indeed, partition $`\mu`$ into countably many pieces of sizes below $`\mu`$. A subset is determined by its intersections with these pieces, and each intersection has at most $`\mu`$ possibilities. This gives $`2^\mu\le\mu^{\aleph_0}`$ without assuming $`2^\mu=\mu^+`$. Theorem 2 concerns tests of cardinality $`\lambda`$ only.

*Proof.* Work on a set $`D\subseteq{}^\omega\mu`$ of cardinality $`\lambda`$, possible since $`\chi\ge\lambda`$. For each finite sequence $`s`$ from $`\mu`$ put $`N_s=\{x\in D:s\subseteq x\}`$, where inclusion means extension of sequences. Fix $`Y\in[D]^\lambda`$ and consider the tree

```math
T=\{s:|Y\cap N_s|=\lambda\}.
```

There are only $`\mu`$ finite sequences. Deleting all points of $`Y`$ having a prefix outside $`T`$ removes at most $`\mu\cdot\mu=\mu`$ points. Thus each node of $`T`$ lies on $`\lambda`$ distinct branches witnessed by remaining points. In particular every node has two incomparable extensions.

**Counting branches.** We show that the set $`[T]`$ of all infinite branches, including those outside $`D`$, has size $`\chi`$. Let $`\kappa`$ be the least cardinal for which there is a node $`u`$ such that at every positive finite distance above $`u`$ there are fewer than $`\kappa`$ extensions in $`T`$. Such a bound exists since $`\mu^+`$ works. Fix such a $`u`$, let $`k_n`$ count its extensions at distance $`n\ge 1`$, and put $`\nu=\sum_{n\ge 1} k_n\le\mu`$. A branch through $`u`$ is determined by a sequence of these extensions. Thus

```math
\lambda\le\nu^{\aleph_0}\le\mu^{\aleph_0}
\quad\text{and hence}\quad
\mu^{\aleph_0}\le(\nu^{\aleph_0})^{\aleph_0}=\nu^{\aleph_0}.
```

Above any node $`s`$ choose countably many pairwise incomparable proper extensions $`v_n`$ by repeatedly setting aside one of two incomparable extensions and continuing above the other. For each $`n\ge 1`$, since $`k_n\lt\kappa`$, minimality of $`\kappa`$ gives some level above $`v_n`$ with at least $`k_n`$ extensions of $`v_n`$. Select $`k_n`$ there. Together these selections give $`\nu`$ pairwise incomparable proper extensions of $`s`$. Repeat at every selected node, beginning at the root. Along each path lengths increase strictly, and distinct choices separate paths. This gives $`\nu^{\aleph_0}=\chi`$ distinct branches, as required.

**Choosing the members.** For $`X\in[D]^\mu`$ define

```math
P_X=\{f\in{}^\omega\mu:\ \forall n\lt\omega,
\ |X\cap N_{f\upharpoonright n}|=\mu\}.
```

For the given $`Y`$, choose $`\mu`$ points of $`Y\cap N_s`$ for each $`s\in T`$ and take their union $`X`$. Then $`|X|=\mu`$ and $`[T]\subseteq P_X`$. Hence every such $`Y`$ contains an $`X`$ with $`|P_X|=\chi`$.

Since $`\lambda^\mu\le(2^\mu)^\mu=\chi`$, list all pairs $`(X,\eta)`$ with $`|P_X|=\chi`$ and $`\eta\lt\chi`$ in order type $`\chi`$. At each stage choose an unused $`f\in P_X`$. Fewer than $`\chi`$ branches have been used, even if $`\chi`$ is singular. Fix increasing infinite cardinals $`\mu_n\lt\mu`$ cofinal in $`\mu`$. For this pair take $`\mu_n`$ points of $`X\cap N_{f\upharpoonright n}`$ for each $`n`$ and let $`A`$ be their union.

Then $`|A|=\mu`$. For each $`m`$ fewer than $`\mu`$ points of $`A`$ lie outside $`N_{f\upharpoonright m}`$, since only the finitely many choices with $`n\lt m`$ can contribute. Distinct branches have disjoint cones at some common level. The corresponding members therefore intersect only in the union of two sets of size below $`\mu`$. They are distinct, and each $`Y`$ contains all $`\chi`$ members chosen for its $`X`$. Transport the family along a bijection from $`D`$ to $`\lambda`$. $`\square`$

## 5. Without the arithmetic assumption

**Theorem 3.** If ZFC is consistent, then $`\Phi(\aleph_\omega)`$ is independent of ZFC, even with CH added.

*Proof.* For the positive direction Gödel’s constructible universe gives the relative consistency of ZFC with GCH. The adaptation of Komjáth’s proof in Section 4 suffices, as does Theorem 1. For the negative direction start from GCH and put

```math
\mu=\aleph_\omega,\qquad \lambda=\mu^+,\qquad K=\lambda^+.
```

We will preserve CH and force two bounds. Every almost disjoint family in $`[\lambda]^\mu`$ has size at most $`\lambda`$. Every family in $`[\lambda]^\mu`$ supplying a subset of each $`Y\in[\lambda]^\lambda`$ has size greater than $`\lambda`$.

The first bound follows from the chain condition recorded by S. Shelah, *Power set modulo small, the singular of uncountable cofinality* (2007), p. 227, $`\boxtimes_3`$, <https://shelah.logic.at/files/95364/861.pdf#page=3> and <https://arxiv.org/pdf/math/0612243#page=3>. Shelah attributes it to J. E. Baumgartner, <https://doi.org/10.1016/0003-4843(76)90018-8>. In Shelah’s notation take $`\kappa=\mathop{\mathrm{cf}}(\mu)=\omega`$, $`\theta=\aleph_1`$ and $`\chi=K`$. In the ground model $`\theta^{\lt\theta}=\theta`$ and $`2^\mu=\lambda`$. Adding $`K`$ Cohen subsets of $`\omega_1`$ then gives the $`K`$-chain condition for $`([\mu]^\mu,\supseteq)`$, where stronger conditions are smaller sets. Two conditions are incompatible precisely when their intersection has size below $`\mu`$. Thus no almost disjoint family on $`\mu`$ has size $`K`$.

Every $`\mu`$-subset of $`\lambda`$ is bounded in $`\lambda`$. Among $`K`$ such sets, $`K`$ have a common bound since $`\lambda\lt K`$ and $`K`$ is regular. The bounding ordinal has cardinality $`\mu`$, so the same exclusion holds on $`\lambda`$. Thus the earlier chain condition together with the unused row argument below gives the negative direction. We include a direct proof of the first bound as well.

We use the usual forcing theorem and relative consistency argument. For background see K. Gödel, <https://doi.org/10.1073/pnas.24.12.556> and <https://doi.org/10.1073/pnas.25.4.220>, and T. Jech, *Set Theory*, Chapters 14–15, <https://doi.org/10.1007/3-540-44761-X_14> and <https://doi.org/10.1007/3-540-44761-X_15>.

**The forcing.** Conditions are countable partial functions from $`K\times\lambda`$ to $`2`$, with extensions stronger. A ground-model bijection of $`K\times\lambda`$ with $`K\times\omega_1`$ identifies this with the Cohen forcing just described. Unions give lower bounds for descending countable sequences. In particular there are no new countable sequences of ordinals, since successive extensions can decide all entries of a name for such a sequence.

We record the thinning argument in the ground model. Suppose $`\kappa`$ is regular, $`\sigma`$ is infinite, $`\sigma^+\lt\kappa`$, and $`\rho^\sigma\lt\kappa`$ for all infinite cardinals $`\rho\lt\kappa`$. From any list $`(D_\xi)_{\xi\lt\kappa}`$ of sets of size at most $`\sigma`$, one can select $`\kappa`$ indices with all pairwise intersections equal to the same set, called the root.

Indeed, code the union into $`\kappa`$. The ordinals $`\xi\lt\kappa`$ of cofinality $`\sigma^+`$ form a stationary set. Every closed unbounded set contains the supremum of a strictly increasing sequence of length $`\sigma^+`$ from that set. For these $`\xi`$, the set $`D_\xi\cap\xi`$ is bounded in $`\xi`$. Pressing down gives a common bound on a stationary subset. Below that bound there are fewer than $`\kappa`$ possible traces by the power assumption. By regularity, $`\kappa`$ indices have the same trace $`R`$. Choose recursively from them, each new index above all earlier indices and all ordinals in the earlier selected sets. Regularity permits $`\kappa`$ steps, and each pair of selected sets intersects in exactly $`R`$.

Apply this to countable domains with $`\kappa=\aleph_{n+2}`$ for $`n\lt\omega`$, using $`(\aleph_{n+1})^{\aleph_0}=\aleph_{n+1}`$ by GCH. CH lets us keep $`\kappa`$ conditions with identical values on the root. In particular $`n=0`$ gives the $`\aleph_2`$ chain condition. This preserves cardinals and cofinalities at least $`\aleph_2`$, and countable closure preserves $`\aleph_1`$ and CH. We also use the thinning argument with $`(\kappa,\sigma)=(K,\mu)`$, since in the ground model $`\lambda^\mu=\lambda`$.

**Bounding almost disjoint families.** Suppose a condition $`p`$ forces a sequence of $`K`$ pairwise almost disjoint sets of size $`\mu`$ in $`\lambda`$. For each set, name an enumeration of length $`\mu`$ and for each entry take a maximal antichain below $`p`$ deciding that entry. Each antichain has size at most $`\aleph_1`$. This gives a name for the set consisting of at most $`\mu`$ pairs of ordinals and conditions. The union of the domains used, together with $`\mathop{\mathrm{dom}}(p)`$, is a support of size at most $`\mu`$. Membership of a particular ordinal depends only on the support. Indeed, the forcing is the product of its restrictions to the support and its complement.

Thin the supports to $`K`$ indices with a common root. Label its coordinates identically, and label the remaining coordinates of each support injectively from a separate copy of $`\mu`$. There are at most $`\mu^{\aleph_0}=\lambda`$ possible labeled conditions in the ground model. There are at most $`\lambda^\mu=\lambda`$ possible labeled names, including the sets of labels used, since the ordinal entries are below $`\lambda`$. Thus two names $`\dot A,\dot B`$ on supports $`D,E`$ correspond under a bijection $`\pi\colon D\to E`$ fixing $`D\cap E`$ pointwise. It leaves the ordinal entries unchanged. Extend it to a permutation of coordinates by swapping the two remainders and fixing everything else. This automorphism fixes $`p`$.

Starting with $`q_0=p`$, construct successively stronger conditions $`q_n`$ on $`D`$. At step $`n`$ put $`r=\aleph_{n+2}`$. At least $`\mu`$ ordinals can individually be forced into $`\dot A`$ below $`q_n`$, since otherwise $`q_n`$ would force $`\dot A`$ into a ground set of size below $`\mu`$. Choose distinct $`\alpha_i`$ for $`i\lt r`$ and extensions $`t_i`$ of $`q_n`$ on $`D`$ forcing $`\alpha_i\in\dot A`$. The product factorization justifies restricting the extensions to $`D`$.

Thin to $`r`$ conditions with a common root of their domains and identical values there, and reindex them by $`r`$. Their common restriction $`q_{n+1}`$ extends $`q_n`$. We claim

```math
q_{n+1}\cup\pi q_{n+1}\ \Vdash
\ |\dot A\cap\dot B|\ge r.
```

Each $`t_i\cup\pi t_i`$ is a condition extending the displayed one and forcing $`\alpha_i`$ into both sets. The two functions agree on their overlap because $`\pi`$ fixes $`D\cap E`$. Outside the displayed condition these domains are pairwise disjoint as $`i`$ varies. Indeed, any overlap between an original and a transported domain lies in $`D\cap E`$, so for distinct indices it already belongs to the common restriction.

Any stronger condition has countable domain, so it can conflict with at most countably many of these extensions. Given any bound below $`r`$, we can therefore extend further to force a common point $`\alpha_i`$ with $`i`$ above that bound. This forces the successful indices to be unbounded in the preserved regular cardinal $`r`$, proving the claim.

Now $`\bigcup_{n\lt\omega}(q_n\cup\pi q_n)`$ is a single countable condition below $`p`$. It forces the intersection to have size at least $`\sup_{n\lt\omega}\aleph_{n+2}=\mu`$, a contradiction.

**Excluding small families with the containment property.** Suppose $`p`$ forces such a family of size at most $`\lambda`$. Name an enumeration of length $`\lambda`$ with repetitions. The same support estimate puts all the member names and $`p`$ on at most $`\lambda`$ coordinates. Choose $`\zeta\lt K`$ whose row $`\{\zeta\}\times\lambda`$ is unused. Let $`Y`$ consist of the ordinals $`\alpha\lt\lambda`$ with generic bit 1 at $`(\zeta,\alpha)`$. By density $`Y`$ is unbounded in the regular cardinal $`\lambda`$ and hence has size $`\lambda`$.

Fix a member name and any extension of $`p`$. Only countably many bits in this row have been specified. Since the member has size $`\mu`$, some ordinal outside those positions can be forced into it. Make that decision on its support, keeping the rest of the extension unchanged, and set the corresponding unused bit to 0. Thus for each index it is dense below $`p`$ to put a point of that member outside $`Y`$. This forces that no listed member is contained in $`Y`$. Together the two bounds give $`\neg\Phi(\aleph_\omega)`$ in the extension. $`\square`$

## 6. A deduction from set mappings

In Problem 35, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=18>, the mapping assigns a set to each point. The 1974 update, p. 278, <https://users.renyi.hu/~p_erdos/1974-36.pdf#page=10>, corrects the size of the free set sought to $`\aleph_{\omega+1}`$. We show how the negative answer yields $`\Phi(\aleph_\omega)`$ under the hypothesis of Theorem 1.

Let $`\mathop{\mathrm{cf}}(\mu)=\omega\lt\mu`$, $`\lambda=\mu^+`$ and $`2^\mu=\lambda`$. Suppose $`f`$ assigns to each $`x\lt\lambda`$ a set $`f(x)\subseteq\lambda\setminus\{x\}`$ of size at most $`\mu`$, with $`|f(x)\cap f(y)|\lt\mu`$ for distinct $`x,y`$. Suppose further that no set of size $`\lambda`$ is free, meaning every such set contains distinct $`x,y`$ with $`y\in f(x)`$. W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer give such a mapping in Theorem 1.1, <https://hexagonmath.org/pdf/2611.00784v1#page=1>. At $`\mu=\aleph_\omega`$, see also A. Gomez and D. Motwani, Theorem 1, <https://raw.githubusercontent.com/divij-mot/erdos1173/e473185945ca3fc44a9d1c6a1ac49e0924cec2fd/paper.pdf#page=1>. Both papers use agreement on finite prefixes to control intersections. For the containment argument in Section 4 this method goes back at least to Komjáth, <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=95>.

Given $`Y\in[\lambda]^\lambda`$, choose an increasing sequence $`(y_i)_{i\lt\lambda}`$ in $`Y`$ with $`y_i\notin\bigcup_{j\lt i}f(y_j)`$. At each step at most $`\mu`$ points are excluded by the earlier values and the initial segment through the earlier points. Put

```math
H_i=\{j\lt i:y_j\in f(y_i)\}.
```

Fewer than $`\lambda`$ indices have $`|H_i|\lt\mu`$. Otherwise color just these indices in increasing order with $`\mu`$ colors, avoiding the colors of the already colored indices in $`H_i`$. A color class of size $`\lambda`$ exists since $`\mu\cdot\mu=\mu`$ in cardinal arithmetic. Its points would be free by the coloring and the choice of the sequence.

Consequently, on a stationary set of $`i\lt\lambda`$ of cofinality $`\omega_1`$, we have $`|H_i|=\mu`$. For each such $`i`$ some $`j_i\lt i`$ satisfies $`|H_i\cap j_i|=\mu`$. Indeed, take regular cardinals strictly above $`\aleph_1`$ increasing to $`\mu`$ in $`\omega`$ steps. For each such cardinal some initial segment of $`i`$ contains at least that many points of $`H_i`$, since $`i`$ is the union of $`\omega_1`$ bounded initial segments. The countably many bounds have supremum below $`i`$. By pressing down we can fix $`j_i=j`$ on a stationary subset.

It follows that $`X=\{y_k:k\lt j\}`$ has size $`\mu`$ and that $`|X\cap f(x)|=\mu`$ for $`\lambda`$ many $`x`$. We have found such an $`X`$ inside every $`Y`$. List all such $`X\subseteq\lambda`$ of size $`\mu`$ in at most $`\lambda`$ steps, using $`\lambda^\mu=\lambda`$. For each choose a previously unused $`x`$ witnessing $`|X\cap f(x)|=\mu`$ and take $`X\cap f(x)`$ as a member. The chosen sets inherit the almost disjointness bound from the distinct indices, giving $`\Phi(\mu)`$. This argument uses tests of size $`\lambda`$. The interval construction gives the smaller tests of Theorem 1 directly.
