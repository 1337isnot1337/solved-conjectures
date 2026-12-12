# Lower bounds with one factor of log log per dimension

**Proposed partial theorem, 12 December 2026.** For each fixed integer $d\ge3$ there is $c_d>0$ such that for every sufficiently large $t$,

```math
 r(d+1,t)\ \ge\ c_d\,\frac{t^d}{(\log t)^{d-1}(\log\log t)^d}.
 \tag{1}
```

The [constant-factor question](https://github.com/1337isnot1337/solved-conjectures/issues/1531) would remove $(\log\log t)^d$. The [first general argument](proof.md) gives power $2d$. Here we extend the [four-clique refinement](sequential.md) to all fixed $d\ge3$. See [sources](sources.md) for the contributions of Bradač, OpenAI (OAI) and others. The [short-row estimate](short-rows.md) uses the Poisson smoothing of Orlitsky, Suresh and Wu.

There are three new ingredients relative to the four-clique calculation. A [common projection](quotients.md) preserves ordered sparse pairs through successive dimensions. At the integer sizes we record a bounded list of subspaces arising from complementary endpoint cores. In the remaining high-rank classes, the first of two fresh rows tolerates a small number of errors when selecting a subspace.

## 1. Parameters, exposure and qualification

Use the setting, graph, conditioning and entropy lower bound in [Section 1 of the first general proof](proof.md#1-stream-occupancy-and-entropy), with the parameters changed to

```math
 \sigma=\log q,\quad Y=\log\sigma,\quad
 \lambda\to\infty,\quad\lambda\le\log Y,\quad
 \kappa=Y\lambda^{12},\quad
 k=\lfloor q\sigma\kappa\rfloor,\qquad N=\lfloor q^d\sigma\rfloor .
```

The integer $q$ runs through primes. All constants may depend on $d$. Assume every stream satisfying the rectangle event admits a consistent $k$-tuple and choose one. Each successive subsequence $F$ of length $n$ has

```math
 H(F)\ge d\sigma\,\mathbb E n+
 \mathbb E\left[n\log\frac{n}{Cq\sigma}\right]-\log2 .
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

Apply the two scans, domain bounds and joint deficit calculation in [Section 2 of the first general proof](proof.md#2-marking-and-the-target-for-one-step). The temporary history $\theta_0$ includes the previous context and the at most $Cq\sigma$ expensive flags. Drop these slots. Given that history, each remaining slot has log domain bound $J=d\sigma+C$, and the total expected joint deficit from this bound is at most $CkD$. As in that proof,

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

Split these slots into integer bands $|u_i-r\sigma|\le10K$ and the intervening open bands. Other slots have a high rank pair $(r,r')$ with $r+r'>d+1$. They have at most $Cq^{r'}$ possible first and $Cq^r$ possible second points and partner bounds as in the first general proof. Use one class per band or high rank pair.

Use [the two passes with a common representative](scale-budget.md#2-blocks-and-a-common-vector-of-representatives) in each class. These operate on blocks of length $m$ in time order, dropping the final incomplete block. Their proof uses only the preceding joint deficit and $2T<m$, so works in any fixed dimension here. The histories of the two passes have disjoint sets of exposed positions after $\theta_0$, and each block has one common fresh representative. Denote the set of fresh representatives of a pass by $E$. All conditional laws at a pass are taken at its own history $\theta$ with indices chosen and fresh values still hidden. At each unexposed slot $v$ set

```math
 \delta_v=J-H_\theta(F_v),\qquad
 I_v=I_\theta(F_v; F_{E\setminus\{v\}}).
```

As in (7) there, $\mathbb E\sum_v(1+\delta_v+T I_v)\le CkD$ and the sum restricted to fresh indices is at most $CkD/m$ in expectation. These follow by telescoping total correlation, with the representative of a slot's own block omitted when comparing the expected sums for fresh and other slots.

Use [the good endpoints, heavy atoms, cores and maximum trim](proof.md#4-endpoints-cores-and-a-maximum-over-representatives). Require both endpoints good and the joint atom at most $q^{-d}e^K$. In open classes also impose the maximum trim against every strictly ordered fresh representative in the same pass as there. Call the resulting event retained. The expected sum of removed probabilities is

```math
 O(k(e^{-K}+D/K+q\lambda D/T))=O(k/Y)
```

and over representatives it is $O(k/(mY))$. Use only blocks whose representative in both passes has retained mass at least $.9$, with $1+\delta_i^{(1)}+\delta_i^{(2)}\le K/C_1$ and $q(I_i^{(1)}+I_i^{(2)})\le\lambda^{-2}$. Superscripts denote passes. A fixed large $C_1$ suffices. Their complement costs $O(k/Y)$ in expectation since $q\lambda^2D/T\le1/Y$. Assign each target an unexposed pass. Drop targets failing retention and those with retained probability below $.8$ in that pass. This costs $O(k/Y)$ in expectation by summing the one-pass bounds **before** any selection using both histories.

## 2. Open bands

Use the refined representative supports in [Section 3 of the four-clique calculation](scale-budget.md#refined-supports-for-open-representatives) with $d+1$ in place of $4$. To verify the dimension change, if $z_i=1+\delta_i^{(1)}+\delta_i^{(2)}$, the marginal trim at threshold $C_2 z_i$ uses only (6), mixing and the joint atom bound at that threshold. Thus after intersecting with retention, mass at least $.8$ remains and marginal atom bounds are $e^{O(z_i)}/A_i,e^{O(z_i)}/B_i$. The independent inclusion used there gives sizes both at least $q e^{8K}$ up to fixed factors, by the open-band margin and $C_1$ large. The binomial tails therefore suffice for every one of the $O_d(q^d)$ opposite points.

In each pass this supplies supports $S_i,T_i$ at each usable representative. Their log sizes are $(d+1)\sigma-u_i+O(K)$ and $u_i+O(K)$. Every point of $S_i$ is sparse into $T_j$ for $i<j$ at rate $O(1/(q\lambda))$ and conversely, with the analogous statements for retained target endpoints strictly on the appropriate side of a donor. By mixing $u_j\le u_i+O(K)$ for $i<j$. Thus replacing $u_i$ by the suffix maximum $b_i$ over usable representatives gives the same size bounds and nonincreasing labels. The labels agree across passes.

Apply [the numerical splitting argument](sequential.md#2-splitting-only-near-the-special-sizes) on $[\sigma,d\sigma]$, stopping at fine bins of width between $K/2$ and $K$ or at distance at least $C_d(G+P)$ from every half-integer multiple of $\sigma$, where $G$ is the node width. Use $d+1$ in place of $4$ in the domain size formulas. The at most $O_d(1+P/G)$ splits per width still have total width $O_d(\sigma)$ by $P(1+\log\lambda)=O(\sigma)$. The full [sparse-pair estimate](sparse-pairs.md) applies at these splits in fixed dimension $d$. Thus the total cost there is $O(qP\sigma)$, with $O(m\sigma/K)$ endpoint and small-bin losses. At stopped fine bins the inherited domains suffice directly.

Within any other stopped node, use the first and last donors of each nonempty fine bin to bracket its targets. Drop the two donor blocks' targets. Use as a pair the first support of the first donor and second support of the last donor, intersected with the inherited domains after checking at least $.9$ survival. Retain the first donor's label for the pair. All ordered sparsity hypotheses of [the common projection lemma](quotients.md) hold, also within each pair, by strict ordering and the bounded losses. Its size hypotheses hold since the two donor labels are within $K$. Apply the lemma, using its target guarantee for every bracketed slot in its assigned pass. Mixing on the two returned caps gives a domain of at most $q^d e^{O(K)}$ incident flags.

Including the splitting tests there are $O_d(\sigma^2)$ supports and calls. The pointwise validation errors at most $\sigma^{-100}$ before entering stopped nodes suffice for all the intersection checks as in [the coverage argument](sequential.md#coverage). The remaining failures have probability $O_d(\sigma^{-90})$ per stopped node and $O_d(\sigma^{-95})$ per fixed target, with fresh tables conditional on the inputs. We can discard the class on a failed call. The total expected loss including all endpoint deletions is $O(k/Y)$. By summing (3) of the projection lemma over disjoint stopped nodes the cost, including splits, is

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

Let $V_i(a),U_v(y)$ be the conditional cores defined using the **original** laws as in [the first general proof](proof.md#cores), and set $\rho=.01/(d+1)$. On good endpoints their dimensions are at least $r,d+1-r$, respectively, by (6) and the width $10K=o(\sigma)$. Recall that if the two conditional laws at $a,y$ have probability at most $\rho^2$ of $c\not\perp b$, the cores are orthogonal, hence complementary.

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

When $r=1$ take the earliest usable donor and drop its block. The first marginal bound is $e^{O(K)}q^{-d}$. As in [the extreme-size test](scale-budget.md#4-positions-near-the-integer-sizes), send $Cq\sigma$ independent samples of that marginal by rejection from uniform points in the full first space for $O(qK\sigma)$ bits. Accept second points with fewer than one fifth of the row length divided by $q$ hits. Variance leaves at most $qe^{O(K)}$ points with true probability below $1/(2q)$ and the others are all excluded with probability at least $1-q^{-10}$ by the binomial tail and a union bound, for $C$ large. Declare failure on oversize. Each target with probability below $c_0/q$ passes except with probability $O(q^{-10})$. There are at most $2q^{d-1}$ incident first points per accepted second point. The list above handles (9). For $r=d$ reverse the roles and use the latest usable donor.

For $2\le r\le d-1$ select two donors common to the two passes. Use the earliest usable donor and one from the last $2w_0+1$ usable blocks, where

```math
 w_0=\left\lceil q\sigma\lambda^4/m+C_4\log Y\right\rceil.
```

Use precisely [the middle-window selection](sequential.md#5-integer-and-high-classes). To verify the extension, the actual charge $c_{ij}$ from [the first general proof](proof.md#cores) has $\sum_{j>i} c_{ij}\le C\sigma$ for **each** fixed unexposed $i$ at a history. The rectangle charged is fixed by the realized first point at $i$ and independent of the later index. A uniform fresh index in each later block thus gives, conditional on the choice of $i$ in its block, expected count at most $Cq\lambda^2\sigma/m$ of later choices with $q c_{ij}>\lambda^{-2}$. They are independent across blocks before testing usability. The same tail and union bound in each pass give a common pair with small charge except with probability $o(1/Y)$, or we drop the class if too short. Keep only strictly intervening blocks. Including endpoints the additional loss is $O(k/Y+m\log Y)$.

For the chosen pair, in each pass the first marginal of $\nu_i$ and second marginal of $\nu_j$ have product incidence at most $C/(q\lambda^2)$, by (8) of the first general proof and the representative information bound. Choose independent Bernoulli supports with inclusion probabilities equal to these marginal masses times $q^{d+1-r}e^{-C_5 K}$ and $q^r e^{-C_5 K}$ respectively, with fixed $C_5$ large. There exist outcomes with sizes within a factor $1.1$ of these expectations, incidence fraction $O(1/(q\lambda))$, and with every opposite point of original hit probability below $c_0/q$ having incidence fraction below $3c_0/q$. Indeed both expected sizes are at least $q^2 e^{-C_5K}$, so the last condition follows by a binomial tail and an ambient union bound, and Markov controls the incidence count. Use the full [sparse-pair estimate](sparse-pairs.md) at cost $O(qP\sigma)$. Its two validations use fixed positive fractions of the supports and rows of length at least $C qY$. Taking $c_0$ small ensures the same pointwise rejection bound $\sigma^{-100}$ for the indicated points by the binomial tail. The two resulting caps contain at most $q^d e^{O(K)}$ incident pairs by mixing.

If either hit probability at the actual target is at least $c_0/q$, use the corresponding list of rectangles instead. A constant-alphabet mask distinguishes the alternatives. This proves the integer-class bounds.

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

Apply the [rich-subspace union bound of OAI](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/05-compression.tex#L70-L162), based on Nie and Wang's closure inequality. As in [the earlier high-rank computation](proof.md#7-high-classes), condition on the first row. For every $y$ with a selected space put $a_y=q\nu_i(b\subseteq V_y)$. When $a_y\ge u>0$ the second support has relative density at least $c u e^{-K}$ in $V_y$ by its atom bound. The union estimate therefore gives at most $C q^r(Ce^K/u)^{d+1}$ such points for $u$ bounded above by a small fixed $u_0$. Count those above $u_0$ directly. On dyads $u\le a_y<2u$ below it the second-row passing probability is at most $(C'u)^{.1h/q}$. Take $C'u_0\le1/2$. The contributions sum geometrically since $.1h/q\to\infty$, and points with $a_y=0$ never pass. The expected number passing is at most $q^r e^{O(K)}$. Since there are at most $2q^{d-r}$ partners per selected $y$, discarding the class on a domain larger than $q^d e^{C_6 K}$ costs probability at most $e^{-K}$ for $C_6$ sufficiently large. This argument needs only one subspace chosen from the first row per point. All sampling is fresh after the histories and actual targets are fixed.

This proves the required size and cost for the high classes, with expected losses $O(k/Y)$ since $e^{-c'Y}=o(1/Y)$.

## 6. Finishing the iteration

Each produced domain has size at most $q^d e^{O(P)}$. The total length of the descriptions for a step is $O(kD/\lambda^{10})$ by (4), (7) and the bounded number of classes. Masks and lengths cost $O(k)$ as in [the sequential proof](sequential.md#6-conclusion). In particular only the new tests and their assignments need be transmitted, with $\sigma^{O_d(1)}$ bits for indexing the finite trees, sizes and projection choices. We may fix the fresh public tables at each stage by averaging the total expected loss. Thus

```math
 \Lambda'\le Ck+O(kD/\lambda^{10}),\qquad
 \Delta'/\kappa\le CP/\kappa=CD/\lambda^{11}.
```

This justifies the scheduled $D'$ with $`C_*`$ large. There are $O(1+Y/\log\lambda)=o(Y)$ performed steps. Consecutive performed values of $K$ decrease by at least a factor $\lambda/2$, so $\sum m\log Y=O(q\sigma(\log Y)/\lambda^8)=o(k)$. All other expected losses are $O(k/Y)$ per step. The final expected length is therefore at least $k/2$. Now (2) and (5) with $`D\le2C_*`$ contradict convexity and $\kappa\to\infty$.

The same subsequence argument as in [the four-clique case](sequential.md#6-conclusion) removes $\lambda^{12}$. If the minimum independence number divided by $q\sigma Y$ is unbounded along primes, pass to a subsequence with ratio $A(q)\to\infty$ and use $\lambda=\min(\log Y,A(q)^{1/24})$. This gives $A(q)\le\sqrt{A(q)}$. Thus there is a stream with independence number at most $C_d q\sigma Y$. Take a prime in $[x,2x]$ for $`x=c'_d t/(\log t\,\log\log t)`$ with fixed $c'_d$ sufficiently small. Then the independence number is less than $t$ and $N=\lfloor q^d\sigma\rfloor$ gives (1).

This is a written partial result. There is no independent mathematical review or Lean verification.
