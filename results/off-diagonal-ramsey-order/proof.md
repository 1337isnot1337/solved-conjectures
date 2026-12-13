# Ramsey lower bounds and the order of independence for long flag streams

**Partial theorem, 12 December 2026.** For each fixed integer $d\ge3$ there is $c_d>0$ such that for every sufficiently large $t$,

```math
 r(d+1,t)\ \ge\ c_d\,\frac{t^d}{(\log t)^{d-1}(\log\log t)^{d-1}}.
 \tag{1}
```

The [constant-factor question](https://github.com/1337isnot1337/solved-conjectures/issues/1531) would remove $(\log\log t)^{d-1}$. See [sources](sources.md) for the contributions of Bradač, OpenAI (OAI) and others. The [short-row estimate](short-rows.md) uses the Poisson smoothing of Orlitsky, Suresh and Wu.

**Order for this construction.** Write $\sigma=\log q$, $Y=\log\sigma$. For a prime $q$ consider the [ordered flag graph](foundations.md#1-stream-and-entropy) in $\mathrm{PG}(d,q)$. Uniformly for $M_0\ge q^d\sqrt\sigma$ positions the minimum independence number over all streams, allowing repetitions, is

```math
 \Theta_d\left(q\sigma Y+M_0/q^{d-1}\right).
```

The same bounds hold with probability tending to one for independent uniform flags. The [lower bound on independence](flag-obstruction.md) works for prime powers and all choices of flags and order. Here we prove the upper bound over primes and deduce (1).

The key length is $N=\lfloor q^d\sigma Y\rfloor$. We aim to bound the independence number by $O_d(q\sigma Y)$. Each step discards some positions in a putative large independent set and describes the rest by much smaller domains. An entropy lower bound remains in force for every subsequence. Once the description is short enough it contradicts this lower bound. The factor $Y$ pays for losses over many steps. We separate two sets of subspace labels to make the argument work at this length without restricting the number of visits to any particular rectangle.

The geometric tests divide into three cases. A [common projection](ordered.md) preserves ordered sparse pairs through successive dimensions. At the integer sizes we record a bounded list of subspaces arising from complementary endpoint cores. In the remaining high-rank classes, the first of two fresh rows tolerates a small number of errors when selecting a subspace.

## 1. Parameters, exposure and qualification

Use the setting, graph, conditioning and entropy lower bound in [the construction](foundations.md#1-stream-and-entropy), with parameters

```math
 \sigma=\log q,\quad Y=\log\sigma,\quad
 \lambda\to\infty,\quad\lambda\le\log Y,\quad
 \kappa=Y\lambda^{12},\quad
 k=\lfloor q\sigma\kappa\rfloor,\qquad N=\lfloor q^d\sigma Y\rfloor .
```

The integer $q$ runs through primes. All constants may depend on $d$. Assume along such a sequence that the chance of a consistent $k$-tuple is at least $e^{-k}$. Condition on its existence and choose one. Each successive subsequence $F$ of length $n$ has

```math
 H(F)\ge d\sigma\,\mathbb E n+
 \mathbb E\left[n\log\frac{n}{Cq\sigma Y}\right]-k .
 \tag{2}
```

A context of entropy at most $\Lambda$ specifies length and domains with at most $q^d e^\Delta$ flags per slot. Use the schedule

```math
 D\ge1+\Lambda/k+\Delta/\kappa,\qquad
 D_0=1+d\sigma/\kappa,\qquad D'=C_*+D/\lambda,
```

stopping once $`D\le2C_*`$. At each performed step use

```math
 K=DY,\qquad P=K\lambda,\qquad
 m=\lceil qK\lambda^4\rceil,\qquad T=\lceil qK\lambda^2\rceil .
 \tag{3}
```

The initial context is empty with $\Delta=d\sigma$. Uniformly $Y\le K\le C\sigma/\lambda^{12}$, $P=o(\sigma)$, and

```math
 k/m\le\sigma^2,\qquad
 m\sigma/K=O(k/Y),\qquad
 qP\sigma=O(kD/\lambda^{11}) .
 \tag{4}
```

Apply the two scans, domain bounds and joint deficit calculation in [the marking argument](foundations.md#2-marking-and-the-target-for-one-step). The temporary history $\theta_0$ includes the previous context and the at most $Cq\sigma$ expensive flags. Drop these slots. Given that history, each remaining slot has log domain bound $J=d\sigma+C$, and the total expected joint deficit from this bound is at most $CkD$. In particular,

```math
 H(F)\le d\sigma\,\mathbb E n+C kD.
 \tag{5}
```

Restore the original orientation of every reciprocal marking bound by replacing $u$ by $(d+1)\sigma-u$ if the scan was reversed. In either orientation the resulting bounds on the original first and second domains are

```math
 A_i=C_0e^{(d+1)\sigma-u_i},\qquad B_i=C_0 e^{u_i},\qquad
 \sigma\le u_i\le d\sigma.
 \tag{6}
```

Split these slots into integer bands $|u_i-r\sigma|\le10K$ and the intervening open bands. Other slots have a high rank pair $(r,r')$ with $r+r'>d+1$. They have at most $Cq^{r'}$ possible first and $Cq^r$ possible second points and at most $2q^{d-r}$ first partners per second point and $2q^{d-r'}$ second partners per first point. Use one class per band or high rank pair.

Use [the two passes with a common representative](foundations.md#3-two-passes-and-vector-exposure) in each class. These operate on blocks of length $m$ in time order, dropping the final incomplete block. The histories of the two passes have disjoint sets of exposed positions after $\theta_0$, and each block has one common fresh representative. Denote the set of fresh representatives of a pass by $E$. All conditional laws at a pass are taken at its own history $\theta$ with indices chosen and fresh values still hidden. At each unexposed slot $v$ set

```math
 \delta_v=J-H_\theta(F_v),\qquad
 I_v=I_\theta(F_v; F_{E\setminus\{v\}}).
```

By (6) of that argument, $\mathbb E\sum_v(1+\delta_v+T I_v)\le CkD$ and the sum restricted to fresh indices is at most $CkD/m$ in expectation. These follow by telescoping total correlation, with the representative of a slot's own block omitted when comparing the expected sums for fresh and other slots.

Use [the good endpoints, heavy atoms, cores and maximum trim](foundations.md#4-endpoints-cores-and-a-maximum-over-representatives). Require both endpoints good and the joint atom at most $q^{-d}e^K$. In open classes also impose the maximum trim against every strictly ordered fresh representative in the same pass as there. Call the resulting event retained. The expected sum of removed probabilities is

```math
 O(k(e^{-K}+D/K+q\lambda D/T))=O(k/Y)
```

and over representatives it is $O(k/(mY))$. Use only blocks whose representative in both passes has retained mass at least $.9$, with $q(I_i^{(1)}+I_i^{(2)})\le\lambda^{-2}$. Superscripts denote passes. Their complement costs $O(k/Y)$ in expectation since $q\lambda^2D/T\le1/Y$. Assign each target an unexposed pass. Drop targets failing retention and those with retained probability below $.8$ in that pass. This costs $O(k/Y)$ in expectation by summing the one-pass bounds **before** any selection using both histories.

## 2. Open bands

Apply the [open-band support construction](foundations.md#5-sparse-supports-on-open-bands). Its independent inclusions have expected sizes at least $cq e^{3K}$ by the open-band margin, so the tails pay for the ambient union.

In each pass this supplies supports $S_i,T_i$ at each usable representative. Their log sizes are $(d+1)\sigma-u_i+O(K)$ and $u_i+O(K)$. Every point of $S_i$ is sparse into $T_j$ for $i<j$ at rate $O(1/(q\lambda))$ and conversely, with the analogous statements for retained target endpoints strictly on the appropriate side of a donor. By mixing $u_j\le u_i+O(K)$ for $i<j$. Thus replacing $u_i$ by the suffix maximum $b_i$ over usable representatives gives the same size bounds and nonincreasing labels. The labels agree across passes.

Apply [the numerical splitting argument](ordered.md#4-splitting-near-the-exceptional-sizes) on $[\sigma,d\sigma]$, stopping at fine bins of width between $K/2$ and $K$ or at distance at least $C_d(G+P)$ from every half-integer multiple of $\sigma$, where $G$ is the node width. The at most $O_d(1+P/G)$ splits per width still have total width $O_d(\sigma)$ by $P(1+\log\lambda)=O(\sigma)$. The full [sparse-pair estimate](sparse-pairs.md) applies at these splits in fixed dimension $d$. Thus the total cost there is $O(qP\sigma)$, with $O(m\sigma/K)$ endpoint and small-bin losses. At stopped fine bins the inherited domains suffice directly.

Within any other stopped node, use the first and last donors of each nonempty fine bin to bracket its targets. Drop the two donor blocks' targets. Use as a pair the first support of the first donor and second support of the last donor, intersected with the inherited domains after checking at least $.9$ survival. Retain the first donor's label for the pair. All ordered sparsity hypotheses of [the common projection lemma](ordered.md) hold, also within each pair, by strict ordering and the bounded losses. Its size hypotheses hold since the two donor labels are within $K$. Apply the lemma, using its target guarantee for every bracketed slot in its assigned pass. Mixing on the two returned caps gives a domain of at most $q^d e^{O(K)}$ incident flags.

Including the splitting tests there are $O_d(\sigma^2)$ supports and calls. The pointwise validation errors at most $\sigma^{-100}$ before entering stopped nodes suffice for all the intersection checks as in [the coverage argument](ordered.md#4-splitting-near-the-exceptional-sizes). The remaining failures have probability $O_d(\sigma^{-90})$ per stopped node and $O_d(\sigma^{-95})$ per fixed target, with fresh tables conditional on the inputs. We can discard the class on a failed call. The total expected loss including all endpoint deletions is $O(k/Y)$. By summing (3) of the projection lemma over disjoint stopped nodes the cost, including splits, is

```math
 O(qP(\sigma+P\sigma/K))=O(kD/\lambda^{10}).
 \tag{7}
```

## 3. Conflict at a target

For the remaining classes use two conflict bounds, both applied before any choice of donors using the two histories. Write $F_v=(c,y)$ for the target, and $(a,b)$ for an earlier fresh donor $i$. With $p_i$ its original conditional law in this pass, put

```math
 D_i(c,y)=\Pr_{(a,b)\sim p_i}(a\perp y,\ c\not\perp b),
 \qquad \overline D_i(y)=\mathbb E_\theta[D_i(c,y)\mid y].
```

For each target keep only flags for which

```math
 \max_i D_i(c,y)\le\eta/q,\qquad
 \max_i \overline D_i(y)\le\eta/q,
 \tag{8}
```

and likewise against later donors in the reversed and swapped system. The constant $\eta>0$ is sufficiently small, fixed after all hit thresholds below. The expected sum of losses is $O_\eta(qkD/T)=O(k/Y)$. Indeed the actual law forbids every conflict. Under the product of the target marginal and the joint fresh vector omitting the target, the probability of any conflict with the target is at most $C I_v$. At each fixed target this bounds the maximum of its individual conflict probabilities in expectation. Averaging that maximum given $y$ bounds the maximum of the averages as well. Markov's inequality proves the estimate. We use (8) for targets only, keeping the original donor laws for all choices.

## 4. Integer bands

Fix the band about $r\sigma$, $1\le r\le d$. An earlier donor $i$ has normalized retained law $\nu_i$, with first marginal bounded by $e^{O(K)}q^{-(d+1-r)}$ and second by $e^{O(K)}q^{-r}$. Choose a sufficiently small fixed $c_0>0$. For a target with $y$ satisfying the good-endpoint conditions and (8), we first handle

```math
 \nu_i(a\perp y)\ge c_0/q .
 \tag{9}
```

### A list for large hit probabilities

Let $V_i(a),U_v(y)$ be the conditional cores defined using the **original** laws as in [the core argument](foundations.md#cores), and set $\rho=.01/(d+1)$. On good endpoints their dimensions are at least $r,d+1-r$, respectively, by (6) and the width $10K=o(\sigma)$. Recall that if the two conditional laws at $a,y$ have probability at most $\rho^2$ of $c\not\perp b$, the cores are orthogonal, hence complementary.

Under $p_i$ there is mass at least $.9c_0/q$ of good first points hitting $y$. By the averaged part of (8), among these at most $\eta/(\rho^2 q)$ mass has conditional conflict above $\rho^2$. The rest therefore have the **same** core

```math
 V_i(a)=U_v(y)^\perp=:L,\qquad
 \dim L=r,\quad y\subseteq L,\quad a\perp L .
```

If the actual $c$ does not annihilate $L$, each of these first points has conditional probability greater than $\rho$ of $c\not\perp b$ by the definition of the core. This contradicts the first part of (8) for small $\eta$. So the actual target belongs to the rectangle $R_L$ of $L$.

Let $\mu_i$ be $p_i$ restricted only by removing heavy joint atoms, without normalization. For the good first points identified above at least $.97$ conditional mass is both in the core and nonheavy. Thus

```math
 \mu_i(R_L)\ge c_0/(2q).
```

There are at most $O_{c_0}(q)$ such $r$-spaces. Indeed for distinct $L,L'$ the intersection $R_L\cap R_{L'}$ requires a second point in $L\cap L'$ of dimension at most $r-1$ and a first point annihilating $L+L'$ where the sum has dimension at least $r+1$. There are at most $4 q^{d-3}$ flags in this intersection, none if a required point space is empty. The mass is at most $4q^{-3}e^K$. With $h$ qualifying spaces and $Z$ the number of their rectangles at a sample of $\mu_i$ (padded to probability by a null outcome), we obtain

```math
 h\le 2q\,\mathbb E Z/c_0,\qquad
 (\mathbb E Z)^2\le\mathbb E Z^2
 \le \mathbb E Z+4 h^2 q^{-3}e^K .
```

This gives the count since $e^K=q^{o(1)}$. Send all qualifying spaces by bases in $O(q\sigma)$ bits. Their rectangles cover at most $Cq^d$ flags. The same calculation works for a later donor in reverse orientation.

### Small hit probabilities

When $r=1$ take the earliest usable donor and drop its block. The first marginal bound is $e^{O(K)}q^{-d}$. Send $Cq\sigma$ independent samples of that marginal by rejection from uniform points in the full first space for $O(qK\sigma)$ bits. Thin each proposed point by its likelihood ratio to uniform divided by $e^{C K}$ for a sufficiently large fixed $C$, requiring acceptance of every point of the row. This yields the desired conditional law and a table of the specified index length suffices with failure at most $e^{-q}$. Accept second points with fewer than one fifth of the row length divided by $q$ hits. Variance leaves at most $qe^{O(K)}$ points with true probability below $1/(2q)$ and the others are all excluded with probability at least $1-q^{-10}$ by the binomial tail and a union bound, for $C$ large. Declare failure on oversize. Each target with probability below $c_0/q$ passes except with probability $O(q^{-10})$. There are at most $2q^{d-1}$ incident first points per accepted second point. The list above handles (9). For $r=d$ reverse the roles and use the latest usable donor.

### Separating the labels

Work at one middle integer band $2\le r\le d-1$. Choose the earliest and latest usable representatives $i<j$, dropping their blocks and using only strictly intervening blocks. If there are at most two usable blocks drop them all. This costs at most $2m$ beyond the unusable blocks. Use the same representatives for both passes, but perform the next operation in each pass separately.

Fix a pass history. Use the original conditional laws $p_i,p_j$ on flags $(a,b),(c,y)$, and the normalized retained laws $\nu_i,\nu_j$ defined by retaining as in Section 1. Denote their first and second marginals by superscripts $A$ and $B$. Use the [cores](foundations.md#cores) from the original laws. Put a label on each good selected endpoint,

```math
 L_i(a)=V_i(a),\qquad L_j(y)=U_j(y)^\perp .
```

They are subspaces of the same dual vector space. For each label $L$, the mass with this label in either retained marginal is at most $C e^K/q$. Indeed given a good $a$, at least $.97$ of the original conditional mass is in its core and nonheavy. If $L_i(a)=L$, all those flags lie in the rectangle $a\perp L,\ b\subseteq L$. It contains at most $4q^{d-1}$ flags, and each nonheavy joint atom is at most $q^{-d}e^K$. Sum over the indicated $a$ and use domination by a constant times the original law. The argument for $y$ is the dual one.

There is consequently a partition of labels into red and blue for which at least one third of $\nu_i^A$ has red label and at least one third of $\nu_j^B$ has blue label. For independent fair colors each required mass has mean $1/2$ and variance at most $C e^K/q=o(1)$. Let $\alpha,\beta$ be the respective restricted and renormalized marginals.

If $a\perp y$ across these two supports, the conditional probability of $c\not\perp b$ in the original product law given $a,y$ is greater than $\rho^2$, with $\rho=.01/(d+1)$. Otherwise the core argument forces $U_j(y)\subseteq V_i(a)^\perp$. Their dimension lower bounds are $d+1-r,r$ respectively, so the labels agree, impossible. Consistency in the actual law and [event transfer](foundations.md#1-stream-and-entropy) now give

```math
 \Pr_{\alpha\times\beta}(a\perp y)
 \le C_d\Pr_{p_i\times p_j}(a\perp y,\ c\not\perp b)
 \le C_d I_{ij}\le C_d/(q\lambda^2).
 \tag{10}
```

Here $I_{ij}$ is bounded by the information against the entire fresh vector omitting $i$, and usability bounds that information. We only use (10) at histories satisfying the deterministic usability conditions. We never condition the laws used in that estimate on the selection in the other pass. Only the encoder uses this partition. The decoder needs the tests that follow.

Use $\alpha,\beta$ to select the two supports. Their atom bounds increase by at most a factor of three. Include independently with probabilities equal to their masses times $q^{d+1-r}e^{-C_5K}$ and $q^r e^{-C_5K}$, respectively, with $C_5$ sufficiently large. Both expected sizes are at least $q^{2-o(1)}$. Some realization has sizes within a factor $1.1$ of their expectations and incidence fraction at most $C/(q\lambda)$, by concentration and Markov using (10). We can simultaneously require every point that had hit probability at most $c_0/q$ under the corresponding **full retained** marginal to have incidence fraction at most $10c_0/q$ into the sampled support. The restricted hit probability was at most $3c_0/q$, so a binomial-type tail pays for the ambient union.

Apply the full [sparse-pair estimate](sparse-pairs.md) at cost $O(qP\sigma)$. Its two validations use fixed positive fractions of the supports and rows of length at least $C qY$. Taking $c_0$ small, accounting for the factor ten, ensures a pointwise rejection bound $\sigma^{-100}$ for the indicated points by the binomial tail. The two resulting caps contain at most $q^d e^{O(K)}$ incident pairs by mixing.

If the actual target has a larger hit probability on either side, use [the rectangle list](#a-list-for-large-hit-probabilities) with the **full retained** law on that side. The list bound uses the size of a rectangle and the nonheavy atom bound, with no assumption on the number of actual visits to it. A constant-alphabet mask distinguishes the alternatives. This proves the integer-class bounds.

## 5. High ranks

Fix $r,r'$ with $r+r'>d+1$. Use the earliest usable representative $i$ in this class as donor and drop its block. The normalized retained donor law $\nu_i$ has first and second atoms bounded by $Ce^K q^{-r'},Ce^K q^{-r}$ and second support of size at most $Cq^r$. We work in one pass at a time.

For a retained target $(c,y)$ satisfying (8), put $p_y=\nu_i(a\perp y)$. Except on a set of expected cost $o(k/Y)$ we have $p_y\ge .4/q$. In fact incidence variance allows at most $C q^{d+1-r'}e^K$ exceptional points at a fixed donor. Their mass at a retained target, before normalizing retention, is at most $Cq^{d+1-r-r'} e^{2K}\le q^{-1+o(1)}$. Sum over all $\le\sigma^2$ possible donors and the two passes before selection.

### The correct subspace

For $y$ with $p_y\ge .4/q$, take its original conditional core $U_v(y)$ defined exactly as for a reciprocal slot. Its dimension is at least $d+1-r$. Indeed goodness gives marginal mass at least $c e^{-K}q^{-r}$ at $y$. At least $.97$ of its conditional mass is in the core and nonheavy, with each such atom at most $C e^{2K}q^{r-d}$. A subspace of dimension at most $d-r$ has too few points, since $e^{2K}=q^{o(1)}$.

Put $L=U_v(y)^\perp$, of dimension at most $r$ and containing $y$. For any $b$ outside $L$ the conditional probability of $c\not\perp b$ at $y$ is greater than $\rho$. By (8) the mass under $\nu_i$ of hits on $y$ with $b$ outside $L$ is at most $2\eta/(\rho q)$. For $\eta$ small enough this is at most $.001/q$. But under $\nu_i$ every space of dimension less than $r$ has second mass at most $C e^K/q^2=o(1/q)$. Consequently $\dim L=r$. Moreover the actual $c$ annihilates $L$, since otherwise only the negligible mass in $L\cap c^\perp$ could avoid conflict among the hits inside $L$, contradicting (8).

### Learning the subspace

Draw two independent rows from $\nu_i$, each of length $h=\lceil qY\rceil$, and send them raw for $O(qY\sigma)$ bits. For each $y$ the decoder uses the first row to choose an $r$-space $V_y$ containing $y$ with at least $.2h/q$ hits on $y$ whose second points belong to $V_y$. Break ties deterministically and reject if none exists. On the second row require at least $.1h/q$ entries with second point in $V_y$. Supply every incident flag $(c,y)$ with $c\perp V_y$ at passing points.

For the fixed target above, the first row has at least $.3h/q$ hits in $L$ and at most $.05h/q$ hits outside $L$ except with probability $O(e^{-c'Y})$ by binomial tails. With probability $1-q^{-\Omega_d(1)}$ every space of dimension less than $r$ has fewer than $.1h/q$ second points of the entire first row, counted with multiplicities. For each such space the upper tail is at most $(Ce^K/q)^{.1h/q}$, and there are at most $q^{O_d(1)}$ spaces. On these events any other $r$-space has at most $.15h/q$ hits, using its proper intersection with $L$. Thus the decoder selects $V_y=L$. The independent second row passes it with failure probability $O(e^{-c'Y})$. Allowing some hits outside the selected space avoids multiplying the conflict error in (8) by the row length.

### Size of the decoded set

Apply the [rich-subspace union bound of OAI](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/05-compression.tex#L70-L162), based on Nie and Wang's closure inequality. Condition on the first row. For every $y$ with a selected space put $a_y=q\nu_i(b\subseteq V_y)$. When $a_y\ge u>0$ the second support has relative density at least $c u e^{-K}$ in $V_y$ by its atom bound. The union estimate therefore gives at most $C q^r(Ce^K/u)^{d+1}$ such points for $u$ bounded above by a small fixed $u_0$. Count those above $u_0$ directly. On dyads $u\le a_y<2u$ below it the second-row passing probability is at most $(C'u)^{.1h/q}$. Take $C'u_0\le1/2$. The contributions sum geometrically since $.1h/q\to\infty$, and points with $a_y=0$ never pass. The expected number passing is at most $q^r e^{O(K)}$. Since there are at most $2q^{d-r}$ partners per selected $y$, discarding the class on a domain larger than $q^d e^{C_6 K}$ costs probability at most $e^{-K}$ for $C_6$ sufficiently large. This argument needs only one subspace chosen from the first row per point. All sampling is fresh after the histories and actual targets are fixed.

This proves the required size and cost for the high classes, with expected losses $O(k/Y)$ since $e^{-c'Y}=o(1/Y)$.

## 6. Finishing the iteration

Each produced domain has size at most $q^d e^{O(P)}$. The total length of the descriptions for a step is $O(kD/\lambda^{10})$ by (4), (7) and the bounded number of classes. Masks and lengths cost $O(k)$. In particular only the new tests and their assignments need be transmitted, with $\sigma^{O_d(1)}$ bits for indexing the finite trees, sizes and projection choices. A constant-alphabet mask for each of the at most $k$ slots records its class, eligibility, assigned pass, chosen test type and survival. Given the lengths and masks the decoder can recover the partition into blocks and, using the transmitted split and bin assignments and tests, the domains of all surviving slots in order. No original stream indices or old contexts are required. All numerical bounds can use integer ceilings in the code, and row indices can use self-delimiting lengths with logarithmic overhead. A bounded-length binary message has entropy at most its length bound plus one in bits. We may fix the fresh public tables at each stage by averaging the total expected loss. Thus

```math
 \Lambda'\le Ck+O(kD/\lambda^{10}),\qquad
 \Delta'/\kappa\le CP/\kappa=CD/\lambda^{11}.
```

This justifies the scheduled $D'$ with $`C_*`$ large. There are $O(1+Y/\log\lambda)=o(Y)$ performed steps. Each step has expected loss $O(k/Y)$, including the at most two endpoint blocks of each middle integer band since $m=O(k/Y)$. The final expected length is therefore at least $k/2$. Now (2) has a surplus $\Omega(k\log\lambda)$ above $`d\sigma\,\mathbb E n`$, contradicting (5) with $`D\le2C_*`$.

## 7. The tail bound and the Ramsey number

Consequently for some constant $C_d$ the chance of an independent set of size at least $C_d q\sigma Y$ at length $N$ is at most $e^{-q\sigma Y}$ for all large primes. Otherwise take a subsequence on which the chance exceeds that threshold at multiples $A(q)\to\infty$ and set $\lambda=\min(\log Y,A(q)^{1/24})$. Such an event supplies a $k$-tuple with probability at least $e^{-k}$, contradicting the previous paragraph.

Shorter streams can be extended by independent draws. For longer streams split into $\lceil M_0/N\rceil$ blocks and pad the last one independently. The independence number of the whole stream is bounded by the sum of the block independence numbers. The expected sum of excesses over $C_d q\sigma Y$ is at most $\lceil M_0/N\rceil Ne^{-q\sigma Y}$. Markov gives the claimed upper bound with probability tending to one uniformly in $M_0$. Together with [the deterministic lower bound](flag-obstruction.md) this proves the claimed order for streams.

The clique exclusion in [Section 1 of the foundations](foundations.md#1-stream-and-entropy) holds for every stream. Choose a prime between $x$ and $2x$ with $`x=c'_d t/(\log t\,\log\log t)`$ and $c'_d$ sufficiently small. A length-$`N`$ stream with independence number less than $t$ gives (1). Conversely, in the range $M_0\ge q^d\sqrt{\log q}$, the deterministic bound forces $`q\log q\,\log\log q=O_d(t)`$ and $M_0=O_d(t q^{d-1})$ whenever the independence number is less than $t$. Substitution gives $`M_0=O_d(t^d/(\log t\,\log\log t)^{d-1})`$. Thus varying the length within that range and choosing the flags and order arbitrarily cannot improve (1) by an unbounded factor. The [field size argument](field-sizes.md) removes the length restriction from this last statement for prime fields.

See [the review](review.md) for scope and checks. There is no independent mathematical review or Lean verification.
