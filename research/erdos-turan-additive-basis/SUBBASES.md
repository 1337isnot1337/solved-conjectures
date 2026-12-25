# Which parts must a subbasis contain in full?

OpenAI Codex and Cinna Davis, 25 December 2026. Research draft related to [Erdős 28](https://www.erdosproblems.com/28) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No priority claim or formal verification.

A basis here means an asymptotic basis of order two in the positive integers. For a basis $`A`$ partitioned into infinite parts $`A_1,A_2,\ldots`$ and **any** $`D\subseteq A`$, put
```math
 U(D)=\{j:A_j\subseteq D\}.
```
When can the answer to whether $`D`$ is a basis be determined entirely by $`U(D)`$?

**Theorem.** A family $`\mathcal C\subseteq 2^{\mathbb N_{>0}}`$ can occur in the equivalence
```math
 D+D\ \text{is cofinite}\quad\Longleftrightarrow\quad U(D)\in\mathcal C
 \qquad\text{for every }D\subseteq A
 \tag{1}
```
if and only if it is nonempty, upward closed, closed in the product topology and excludes the empty set. The topology is that of coordinatewise convergence of indicator sequences.

In the construction one can fix any $`c>0`$, any positive weights $`p_j`$ with $`\sum_jp_j=1`$, and any infinite set $`E`$ of permitted exceptional sums. There is a sequence $`m_i\in E`$ with $`m_{i+1}\ge 2m_i`$ and arbitrarily large prescribed lower bounds on its terms such that, for ordered representations,
```math
 \sum_{j,k\ge1}\left|\frac{r_{A_j,A_k}(n)}{cL(n)}-p_jp_k\right|
 \longrightarrow 0\qquad(n\notin\{m_i\}).
 \tag{2}
```
An elementary proof below gives $`L(n)=(\log n)^2`$. Using the logarithmic construction of [Chengyi Fang](https://hexagonmath.org/pdf/2612.01527v1) with the overlap estimates cited below gives $`L(n)=\log n`$. In particular the whole basis has $`r_A(n)\sim cL(n)`$ off the exceptional sequence. The proof of the classification itself needs no logarithmic construction.

**Consequences.** The minimal subbases are precisely the unions of the parts indexed by inclusion-minimal members of $`\mathcal C`$. Indeed every basis subset contains the union of all its full parts, itself a basis by (1). A proper subset of such a union omits part of at least one of those parts. Every member of $`\mathcal C`$ contains a minimal one, by trying to delete indices successively and using closedness at the limit. An index that could not be deleted earlier cannot become deletable after further shrinkage, by upward closure.

* Taking $`\mathcal C`$ to require one of the first $`k`$ indices gives exactly $`k`$ minimal subbases, disjoint, and every subbasis contains at least one of them in full.
* More generally let $`K`$ be any nonempty closed subset of the space of binary sequences. In the successive index pairs $`\{2t-1,2t\}`$, pick the first or second member according to bit $`t`$ of $`x\in K`$. Take $`\mathcal C`$ to consist of all supersets of these selections. This is closed by compactness of $`K`$ and the closed coordinatewise inclusion relation. Its minimal members are exactly the selections since they are pairwise incomparable. The minimal subbases are thus homeomorphic to $`K`$ in the topology of membership on finite intervals. The map from $`K`$ to their indicators is continuous and injective on a compact space. This gives, in particular, exactly countably infinitely many minimal subbases by using sequences with at most one 1, or continuum many by taking all sequences.

## 1. Necessity

Every index set is realized as $`U(D)`$ by taking the corresponding union. Monotonicity and the cases $`D=A,\varnothing`$ give all conditions except closedness. Suppose $`I`$ is in the closure of $`\mathcal C`$. For each $`k\ge1`$ choose $`I_k\in\mathcal C`$ agreeing with $`I`$ on the first $`k`$ indices. Take strictly increasing positive integers $`N_k`$ such that $`\bigcup_{j\in I_k}A_j`$ represents every $`n\ge N_k`$.

For every $`j\notin I`$ omit just one element of $`A_j`$ larger than $`N_j`$, and let $`D`$ contain all remaining elements. If $`N_k\le n<N_{k+1}`$, the representation from $`I_k`$ survives. Its summands in the first $`k`$ parts are in parts kept in full. In the other parts the omissions exceed $`n`$. Hence $`D`$ is a basis, and $`U(D)=I`$. This proves closedness. Testing only unions of parts would miss this argument.
## 2. A background with small intersections

Write $`V_n(S)=S\cap(n-S)`$ and take an infinite sequence of candidate targets in $`E`$ growing at least by doubling. We need a disjoint union $`S=\bigcup_j S_j`$ with the following properties.

1. For every fixed $`j,k`$, $`r_{S_j,S_k}(n)\sim cp_jp_k L(n)`$, and $`r_{S,S}(n)\sim c L(n)`$.
2. With $`b(N)=\max_{1\le m<N}|V_m(S)\cap V_N(S)|`$, we have $`b(N)=o(L(N))`$.
3. At all sufficiently late candidate targets $`m`$, the set $`S`$ misses $`[m-(\log m)^8,m)`$.

**Elementary version.** Use $`L(n)=(\log n)^2`$. Independently for each positive integer $`x`$ select it with probability
```math
 q_x=\min\left(1,\sqrt{c/\pi}\,\frac{\log(2+x)}{\sqrt x}\right)
```
and, if selected, give it color $`j`$ with probability $`p_j`$, independently at different sites. We have
```math
 \sum_{x=1}^{n-1} q_xq_{n-x}\sim c(\log n)^2.
```
Indeed for $`\epsilon n\le x\le (1-\epsilon)n`$ use the Riemann sum with integrand $`1/\sqrt{t(1-t)}`$, of full integral $`\pi`$. The two ends contribute $`O_c(\sqrt\epsilon(\log n)^2)`$. The diagonal changes expectations by at most one. For distinct summands the expected colored counts acquire the factor $`p_jp_k`$. At fixed $`n`$ the distinct unordered pairs use disjoint sites, with contributions bounded by two. For a self count or the total count divide the off-diagonal sum by two to get a sum of independent indicators. A mixed count already has this form. For each fixed relative error in $`(0,1)`$, the Chernoff bound is $`O(\exp(-\Omega((\log n)^2)))`$, summable in $`n`$. This proves property 1 almost surely, taking countably many colors and errors. Property 3 follows by summing the one-site probabilities over the indicated intervals along the doubling sequence.

For property 2 fix $`m<N`$ and count $`x`$ for which $`x,m-x,N-x`$ are all selected positive integers. Discard the at most two choices where two coincide. For the others the sum of the success probabilities is
```math
 \ll_c\frac{\log N}{\sqrt N}\sum_{y\le N}q_y^2
 \ll_c\frac{(\log N)^4}{\sqrt N}.
```
Indeed either $`x`$ or $`N-x`$ is at least $`N/2`$. Bound its factor directly, then apply Cauchy–Schwarz to the two remaining factors, each indexed injectively on that range. Each site occurs in at most three triples, so any triple shares a site with at most six others. Greedily split into seven classes of disjoint triples. Within each class the probability of at least ten successes is at most the tenth power of the displayed bound by independence and a union bound over ten-element subsets. Summing over $`m<N`$, all classes and $`N`$ gives a finite sum. Thus $`b(N)`$ is even bounded almost surely.

**Logarithmic version.** Use $`L(n)=\log n`$. Apply [Overlap, Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/5cdf8170ee6127d7976bdca2be58af936603a2b7/research/erdos-turan-additive-basis/OVERLAP.md) with constant $`c`$, assigning disjoint intervals of probability to the colors as in [Partition, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/5cdf8170ee6127d7976bdca2be58af936603a2b7/research/erdos-turan-additive-basis/PARTITION.md). Specifically, for a selection variable of probability $`q`$, use a single uniform variable and split $`(0,q]`$ into intervals of lengths $`qp_j`$. A fixed finite union of colors has the original independent selections over variables with probabilities multiplied by the sum of the corresponding weights. On a tail these are precisely the probabilities for the logarithmic constant $`c`$ times the square of that sum. The fixed supports and labels work simultaneously by the countable intersection in Partition. No truncation by color is needed. This yields the self counts and the two-color union counts, hence the mixed counts by subtraction. Apply Overlap to the whole set for property 2. The one-site bound from [Fang, equation (14)](https://hexagonmath.org/pdf/2612.01527v1) is smaller than every fixed inverse power of $`\log x`$ for large $`x`$ on the slow schedule of Overlap, giving property 3.

Fix a successful background in either version. The first property gives (2) for the background on all targets. Indeed the nonnegative normalized entries converge separately and their sum converges to the sum of the limits, which is one. Truncating to a large finite square and bounding the two tails by their masses gives convergence in the sum of absolute values.
## 3. Encoding the family

Let $`\mathcal T`$ be the collection of all finite sets of indices meeting every member of $`\mathcal C`$. None is empty. We have
```math
 I\in\mathcal C\quad\Longleftrightarrow\quad
 I\cap T\ne\varnothing\ \text{for every }T\in\mathcal T .
 \tag{3}
```
Indeed, if $`I\notin\mathcal C`$, no member of $`\mathcal C`$ is contained in $`I`$ by upward closure. The coordinate conditions of containing $`j`$, for $`j\notin I`$, cover the compact family $`\mathcal C`$. A finite subcover gives the required $`T`$. Applying this to the empty set also shows $`\mathcal T`$ is nonempty.

List all pairs consisting of a set $`T\in\mathcal T`$ and a tuple of positive integer ranks $`(d_j)_{j\in T}`$. This is a countable list. Repeat each pair infinitely often. At step $`i`$ write $`T_i`$ for the current set and $`B_i=\sum_{k\le i}|T_k|`$.

Start with the colored background. At step $`i`$ choose a sufficiently late candidate $`m_i`$ beyond the previous one. Make the following changes.

* Remove the larger member of every remaining background pair of sum $`m_i`$, taking the midpoint in the diagonal case. For every earlier inserted point, remove its partner of sum $`m_i`$ if that partner is still in the background.
* In each color $`j\in T_i`$ take the element $`a_j`$ of rank $`d_j`$ in its current part. Insert $`m_i-a_j`$ into that same color.

All earlier insertions are below $`m_i/2`$. Thus every removal lies in $`[m_i/2,m_i)`$. Before this step each part is infinite, and we can take $`m_i`$ large enough that the finitely many requested elements are at most $`(\log m_i)^8<m_i/2`$. They survive the removals. Property 3 guarantees space for their distinct partners. Two earlier insertions cannot sum to $`m_i`$, nor can two new ones. Each new point has only its intended partner. Hence the **entire** list of unordered representations of $`m_i`$ is now
```math
 \{a_j,m_i-a_j\},\qquad j\in T_i .
 \tag{4}
```
All later edits are at integers at least $`m_i`$, so positivity protects this list. Each finite interval eventually stabilizes. Every color remains infinite, for example by taking $`m_i`$ so large that the first $`i`$ elements of each of the first $`i`$ colors lie below $`m_i/2`$ before this step. They then survive forever. Denote the final parts by $`A_j`$.

## 4. Controlling all other targets

Impose two further lower bounds when choosing $`m_i`$. Require for all integers $`N\ge m_i/2`$ that
```math
 b(N)\le i^{-2} L(N),\qquad
 (i+1)B_i\le i^{-1} L(N).
```
These follow for sufficiently large $`m_i`$ from property 2 and divergence of $`L`$.

Take $`n`$ outside the edited sequence and let $`i`$ be the last index with $`m_i\le 2n`$, for $`n`$ sufficiently large. Later edits cannot affect $`n`$. New pairs involving insertions cost at most $`2B_i`$ ordered representations. Removals opposite earlier insertions lose at most $`2iB_i`$. For each $`k\le i`$, a lost original representation at $`n`$ due to a background pair at $`m_k`$ uses a point of
```math
 V_n(S)\cap V_{m_k}(S).
```
This intersection has size at most $`i^{-2} L(2n)`$ by the choice at step $`i`$, since $`n\ne m_k`$ and $`m_i/2\le n\le\max(n,m_k)\le2n`$. Each such point affects at most two ordered representations. Summing gives $`O(L(n)/i)=o(L(n))`$ changes over the entire matrix. This proves (2).

Finally take an arbitrary $`D\subseteq A`$. If $`U(D)\in\mathcal C`$, one full part suffices for all sufficiently large unedited sums by (2), and (3) gives an intact pair in (4) at every edited sum. Otherwise take $`T\in\mathcal T`$ disjoint from $`U(D)`$. In each $`A_j`$ with $`j\in T`$ choose one element absent from $`D`$. The tuple of their final ranks occurs infinitely often with $`T`$. After membership through these finitely many elements stabilizes, each such step uses exactly those missing elements in (4). None of these infinitely many sums is represented in $`D`$. This proves (1) for every subset, without taking a probability intersection over subsets.

These examples concern the structure of subbases of selected sets. They leave the general unboundedness question open. Please credit the cited authors, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/SUBBASES.md
