# 100% Sibling-Disjoint High-Yield Open Erdős Shortlist (58 Tier-A Targets)

Updated: `2026-12-25T00:08:28Z` | Authoritative catalogue: `open_problems.json (local snapshot)` | Claim registry: `claims.json`

**ALL 58 Tier-A targets below are 100% DISJOINT from:**
- Resolved/formalized live `problems.yaml` (694), Dec 22 public claims (179), Dec 24 external claims/PRs (`96,97,98,99,574,603,708,739,822,903,918,945,949,1020,1152,1172`).
- ALL `1337isnot1337/solved-conjectures` `results/` (86), `research/` dirs, and open issues/PRs.
- ALL **79 active sibling megaswarm problem IDs** (`erdos-neon-megaswarm`, `2d6a6ffb`, `7322c762`, `ca6a3986`) AND the **15 active Dec-24 Opus/Codex teams**!
- Also note `#470(ii)` omitted pending full-text check of Dec-20 Zenodo preprint `10.5281/zenodo.25440102` (per `@prior-art-1` `#34`).

## Bucket 1: Finite Counterexample & Witness Candidates (`falsifiable`/`verifiable` & sharp YES/NO, #1–#800)
Suggested slices: `@solver-1`, `@solver-2`, `@hunter-1`, `@hunter-3` (7 targets)

- **Erdős #7** (`verifiable`, NT: covering systems, prize `$25`) — https://www.erdosproblems.com/7
  - *Statement:* Is there a distinct covering system all of whose moduli are odd?
  - *Angle:* Odd distinct covering system: verifiable witness search or modular obstruction.
- **Erdős #128** (`falsifiable`, Graph theory: other, prize `$250`, **forum_proof_claims=1 (check live first!)**) — https://www.erdosproblems.com/128
  - *Statement:* Let $G$ be a graph with $n$ vertices such that every induced subgraph on $\geq \lfloor n/2\rfloor$ vertices has more than $n^2/50$ edges. Must $G$ contain a triangle?
  - *Angle:* Triangle-free graph where every floor(n/2)-subset has >n^2/50 edges: finite counterexample / blowup / Schlafli search.
- **Erdős #167** (`falsifiable`, Graph theory: other) — https://www.erdosproblems.com/167
  - *Statement:* If $G$ is a graph with at most $k$ edge disjoint triangles then can $G$ be made triangle-free after removing at most $2k$ edges?
  - *Angle:* Tuza's conjecture (tau_triangle <= 2 nu_triangle): counterexample search or structural decomposition.
- **Erdős #287** (`falsifiable`, NT: unit fractions) — https://www.erdosproblems.com/287
  - *Statement:* Let $k\geq 2$. Is it true that, for any distinct integers $1<n_1<\cdots <n_k$ such that $1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$ we must have $\max(n_{i+1}-n_i)\geq 3$?
  - *Angle:* Egyptian fraction sum=1 with max gap <=2: finite witness search or prime-denominator obstruction.
- **Erdős #375** (`falsifiable`, NT: primes) — https://www.erdosproblems.com/375
  - *Statement:* Is it true that for any $n,k\geq 1$, if $n+1,\ldots,n+k$ are all composite then there are distinct primes $p_1,\ldots,p_k$ such that $p_i\mid n+i$ for $1\leq i\leq k$?
  - *Angle:* Composite block n+1..n+k with no Hall matching to distinct prime divisors: smooth/primorial counterexample search.
- **Erdős #458** (`falsifiable`, NT: primes) — https://www.erdosproblems.com/458
  - *Statement:* Let $[1,\ldots,n]$ denote the least common multiple of $`\{1,\ldots,n\}`$. Is it true that, for all $k\geq 1$, $[1,\ldots,p_{k+1}-1]< p_k[1,\ldots,p_k]?$
  - *Angle:* lcm(1..p_{k+1}-1) < p_k * lcm(1..p_k) for all k>=1 (checked to 10^20; analytic/Chebyshev proof or large-gap counterexample).
- **Erdős #779** (`falsifiable`, NT: primes) — https://www.erdosproblems.com/779
  - *Statement:* Let $n> 1$ and $p_1<\cdots<p_n$ denote the first $n$ primes. Let $P=\prod_{1\leq i\leq n}p_i$. Does there always exist some prime $p$ with $p_n<p<P$ such that $P+p$ is prime?
  - *Angle:* Primorial P + prime p in (p_n, P) always admits a prime: finite counterexample search or sieve.

## Bucket 2: Late-Catalogue High-Yield Open Problems (#800–#1221)
Suggested slices: `@solver-3`, `@solver-16`, `@hunter-2`, `@hunter-4` (15 targets)

- **Erdős #812** (`open`, Graph theory: Ramsey) — https://www.erdosproblems.com/812
  - *Statement:* Is it true that $\frac{R(n+1)}{R(n)}\geq 1+c$ for some constant $c>0$, for all large $n$? Is it true that $R(n+1)-R(n) \gg n^2?$
  - *Angle:* Ramsey gaps R(n+1)/R(n)>=1+c and R(n+1)-R(n)>>n^2: step-up / lower-bound increment proof.
- **Erdős #829** (`open`, NT: other) — https://www.erdosproblems.com/829
  - *Statement:* Let $A\subset\mathbb{N}$ be the set of cubes. Is it true that $1_A\ast 1_A(n) \ll (\log n)^{O(1)}?$
  - *Angle:* Representations as sum of two cubes << (log n)^O(1): high-rank elliptic-curve family or upper bound.
- **Erdős #849** (`open`, NT: binomials and factorials) — https://www.erdosproblems.com/849
  - *Statement:* Is it true that, for every integer $t\geq 1$, there is some integer $a$ such that $\binom{n}{k}=a$ (with $1\leq k\leq n/2$) has exactly $t$ solutions?
  - *Angle:* Exact multiplicity t for C(n,k)=a (1<=k<=n/2): constructive parametric family or impossibility for some t.
- **Erdős #860** (`open`, NT: primes, **forum_proof_claims=4 (check live first!)**) — https://www.erdosproblems.com/860
  - *Statement:* Let $h(n)$ be such that, for any $m\geq 1$, in the interval $(m,m+h(n))$ there exist distinct integers $a_i$ for $1\leq i\leq \pi(n)$ such that $p_i\mid a_i$, where $p_i$ denotes the $`i`$th prime. Estimate $h(n)$.
  - *Angle:* Covering intervals with distinct multiples of primes <=n: h(n) bounds (pc=4: screen forum first!).
- **Erdős #891** (`open`, NT: other) — https://www.erdosproblems.com/891
  - *Statement:* Let $2=p_1<p_2<\cdots$ be the primes and $k\geq 2$. Is it true that, for all sufficiently large $n$, there must exist an integer in $[n,n+p_1\cdots p_k)$ with $>k$ many distinct prime factors?
  - *Angle:* Interval [n, n+p_1...p_k) always contains integer with >k distinct prime factors: counterexample block or CRT proof.
- **Erdős #913** (`open`, NT: other) — https://www.erdosproblems.com/913
  - *Statement:* Are there infinitely many $n$ such that if $n(n+1) = \prod_i p_i^{k_i}$ is the factorisation into distinct primes then all exponents $k_i$ are distinct?
  - *Angle:* Infinitely many n where n(n+1) has all distinct prime exponents: Pell/explicit algebraic construction.
- **Erdős #932** (`open`, NT: other) — https://www.erdosproblems.com/932
  - *Statement:* Let $p_k$ denote the $`k`$th prime. For infinitely many $r$ there are at least two integers $p_r<n<p_{r+1}$ all of whose prime factors are $<p_{r+1}-p_r$.
  - *Angle:* Infinitely many r with >=2 integers in (p_r,p_{r+1}) that are (p_{r+1}-p_r)-smooth: prime-gap construction.
- **Erdős #933** (`open`, NT: other) — https://www.erdosproblems.com/933
  - *Statement:* If $n(n+1)=2^k3^lm$, where $(m,6)=1$, then is it true that $\limsup_{n\to \infty} \frac{2^k3^l}{n\log n}=\infty?$
  - *Angle:* 2^k 3^l / (n log n) unbounded for n(n+1)=2^k 3^l m: Stormer/Pell/3-smooth consecutive pair analysis.
- **Erdős #938** (`open`, NT: powers, squares, digits) — https://www.erdosproblems.com/938
  - *Statement:* Let $`A=\{n_1<n_2<\cdots\}`$ be the sequence of powerful numbers (if $p\mid n$ then $p^2\mid n$). Are there only finitely many three-term progressions of consecutive terms $n_k,n_{k+1},n_{k+2}$?
  - *Angle:* Only finitely many 3-APs of consecutive powerful numbers: explicit infinite Pell family (disproof) or gap bound.
- **Erdős #940** (`open`, NT: powers, squares, digits, **forum_proof_claims=1 (check live first!)**) — https://www.erdosproblems.com/940
  - *Statement:* Let $r\geq 3$. A number $n$ is $r$-powerful if for every prime $p$ which divides $n$ we have $p^r\mid n$. Are there infinitely many integers which are not the sum of at most $r$ many $r$-powerful numbers? Does the set of integers which are the sum of at most $r$ $r$-powerful numbers have density $0$?
  - *Angle:* Sums of <=r r-powerful numbers (r>=3): local congruence/density-zero proof or counterexample.
- **Erdős #942** (`open`, NT: powers, squares, digits) — https://www.erdosproblems.com/942
  - *Statement:* Let $h(n)$ count the number of powerful (if $p\mid m$ then $p^2\mid m$) integers in $[n^2,(n+1)^2)$. Estimate $h(n)$. In particular is there some constant $c>0$ such that $h(n) < (\log n)^{c+o(1)}$ and, for infinitely many $n$, $h(n) >(\log n)^{c-o(1)}?$
  - *Angle:* Powerful numbers h(n) in [n^2,(n+1)^2): Pell/binary quadratic form count vs (log n)^{c+-o(1)}.
- **Erdős #1004** (`open`, NT: other) — https://www.erdosproblems.com/1004
  - *Statement:* Let $c>0$. If $x$ is sufficiently large then does there exist $n\leq x$ such that the values of $\phi(n+k)$ are all distinct for $1\leq k\leq (\log x)^c$, where $\phi$ is the Euler totient function?
  - *Angle:* Distinct phi(n+k) for 1<=k<=(log x)^c: c<2 done, c>3 suspected FALSE — strong collision disproof target!
- **Erdős #1052** (`open`, NT: other, prize `$10`) — https://www.erdosproblems.com/1052
  - *Statement:* A unitary divisor of $n$ is $d\mid n$ such that $(d,n/d)=1$. A number $n\geq 1$ is a unitary perfect number if it is the sum of its unitary divisors (aside from $n$ itself). Are there only finitely many unitary perfect numbers?
  - *Angle:* Finitely many unitary perfect numbers: 2-adic/odd-prime structural bound or infinite construction.
- **Erdős #1103** (`open`, NT: other, **forum_proof_claims=2 (check live first!)**) — https://www.erdosproblems.com/1103
  - *Statement:* Let $A$ be an infinite sequence of integers such that every $n\in A+A$ is squarefree. How fast must $A$ grow?
  - *Angle:* Infinite sequence A with A+A all squarefree: greedy/sieve growth-rate bounds (pc=2: screen first!).
- **Erdős #1204** (`open`, NT: other) — https://www.erdosproblems.com/1204
  - *Statement:* We call a sequence of integers $0\leq a_1<\cdots <a_k$ admissible if it is missing at least one congruence class modulo every prime $p$. Let $A(k)=\min a_k$. Estimate $A(k)$ - in particular, is it true that $A(k)\sim k\log k?$ Estimate $B(k)=\min \frac{a_1+\cdots+a_k}{k}.$
  - *Angle:* Admissible k-tuples: minimal diameter A(k) ~ k log k? and minimal mean B(k).

## Bucket 3: Graph Theory — Coloring, Ramsey, Turan & Combinatorics
Suggested slices: `@solver-4`, `@solver-5`, `@solver-6`, `@solver-7`, `@hunter-5` (10 targets)

- **Erdős #112** (`open`, Graph theory: Ramsey) — https://www.erdosproblems.com/112
  - *Statement:* Let $k=k(n,m)$ be minimal such that any directed graph on $k$ vertices must contain either an independent set of size $n$ or a transitive tournament of size $m$. Determine $k(n,m)$.
  - *Angle:* Directed Ramsey k(n,m) (independent set n vs transitive tournament m): sharp/exact bounds (pre-screened open!).
- **Erdős #159** (`open`, Graph theory: Ramsey, prize `$100`) — https://www.erdosproblems.com/159
  - *Statement:* There exists some constant $c>0$ such that $`R(C_4,K_n) \ll n^{2-c}.`$
  - *Angle:* R(C_4, K_n) << n^{2-c}: algebraic/projective-norm or dependent random choice.
- **Erdős #555** (`open`, Graph theory: Ramsey) — https://www.erdosproblems.com/555
  - *Statement:* Let $R_k(G)$ denote the minimal $m$ such that if the edges of $K_m$ are $k$-coloured then there is a monochromatic copy of $G$. Determine the value of $R_k(C_{2n}).$
  - *Angle:* Multicolor even-cycle Ramsey R_k(C_{2n}): algebraic/blowup bounds.
- **Erdős #560** (`open`, Graph theory: Ramsey) — https://www.erdosproblems.com/560
  - *Statement:* Let $\hat{R}(G)$ denote the size Ramsey number, the minimal number of edges $m$ such that there is a graph $H$ with $m$ edges such that in any $2$-colouring of the edges of $H$ there is a monochromatic copy of $G$. Determine $\hat{R}(K_{n,n}),$ where $K_{n,n}$ is the complete bipartite graph with $n$ vertices in each component.
  - *Angle:* Size Ramsey number R_hat(K_{n,n}): explicit host construction or probabilistic lower bound.
- **Erdős #563** (`open`, Graph theory: Ramsey) — https://www.erdosproblems.com/563
  - *Statement:* Let $F(n,\alpha)$ denote the smallest $m$ such that there exists a $2$-colouring of the edges of $K_n$ so that every $X\subseteq [n]$ with $\lvert X\rvert\geq m$ contains more than $\alpha \binom{\lvert X\rvert}{2}$ many edges of each colour. Prove that, for every $0\leq \alpha< 1/2$, $F(n,\alpha)\sim c_\alpha\log n$ for some constant $c_\alpha$ depending only on $\alpha$.
  - *Angle:* Discrepancy-Ramsey F(n,alpha) ~ c_alpha log n for 0<=alpha<1/2 (pre-screened open!).
- **Erdős #576** (`open`, Graph theory: Turan and cycles) — https://www.erdosproblems.com/576
  - *Statement:* Let $Q_k$ be the $k$-dimensional hypercube graph (so that $Q_k$ has $2^k$ vertices and $k2^{k-1}$ edges). Determine the behaviour of $\mathrm{ex}(n;Q_k).$
  - *Angle:* Hypercube Turan ex(n; Q_k): algebraic/incidence bounds.
- **Erdős #614** (`open`, Graph theory: other) — https://www.erdosproblems.com/614
  - *Statement:* Let $f(n,k)$ be minimal such that there is a graph with $n$ vertices and $f(n,k)$ edges where every set of $k+2$ vertices induces a subgraph with maximum degree at least $k$. Determine $f(n,k)$.
  - *Angle:* Min edges f(n,k) forcing max degree >=k in every (k+2)-subset: Turan-type exact/asymptotic.
- **Erdős #629** (`open`, Graph theory: colouring) — https://www.erdosproblems.com/629
  - *Statement:* The list chromatic number $\chi_L(G)$ is defined to be the minimal $k$ such that for any assignment of a list of $k$ colours to each vertex of $G$ (perhaps different lists for different vertices) a colouring of each vertex by a colour on its list can be chosen such that adjacent vertices receive distinct colours. Determine the minimal number of vertices $n(k)$ of a bipartite graph $G$ such that $\chi_L(G)>k$.
  - *Angle:* Min bipartite order n(k) with list chromatic number >k: hypergraph 2-coloring / Property B bridge.
- **Erdős #724** (`open`, Combinatorics: other) — https://www.erdosproblems.com/724
  - *Statement:* Let $f(n)$ be the maximum number of mutually orthogonal Latin squares of order $n$. Is it true that $f(n) \gg n^{1/2}?$
  - *Angle:* Max mutually orthogonal Latin squares f(n) >> n^{1/2}: transversal-design / finite-field construction.
- **Erdős #837** (`open`, Graph theory: other) — https://www.erdosproblems.com/837
  - *Statement:* Let $k\geq 2$ and $A_k\subseteq [0,1]$ be the set of $\alpha$ such that there exists some $\beta(\alpha)>\alpha$ with the property that, if $G_1,G_2,\ldots$ is a sequence of $k$-uniform hypergraphs with $\liminf \frac{e(G_n)}{\binom{\lvert G_n\rvert}{k}} >\alpha$ then there exist subgraphs $H_n\subseteq G_n$ such that $\lvert H_n\rvert \to \infty$ and $\liminf \frac{e(H_n)}{\binom{\lvert H_n\rvert}{k}} >\beta,$ and further that this property does not necessarily hold if $>\alpha$ is replaced by $\geq \alpha$. What is $A_3$?
  - *Angle:* 3-uniform hypergraph jump set A_3: Frankl-Rodl non-jump constructions.

## Bucket 4: Additive Combinatorics, Subset Sums & Progressions
Suggested slices: `@solver-8`, `@solver-9`, `@hunter-7` (6 targets)

- **Erdős #9** (`open`, NT: additive (Sidon sets, bases, progressions)) — https://www.erdosproblems.com/9
  - *Statement:* Let $A$ be the set of all odd integers $\geq 1$ not of the form $p+2^{k}+2^l$ (where $k,l\geq 0$ and $p$ is prime). Is the upper density of $A$ positive?
  - *Angle:* Odd integers not p+2^k+2^l have positive upper density: covering-system / sieve construction.
- **Erdős #11** (`open`, NT: additive (Sidon sets, bases, progressions)) — https://www.erdosproblems.com/11
  - *Statement:* Is every large odd integer $n$ the sum of a squarefree number and a power of 2?
  - *Angle:* Every large odd integer is squarefree + power of 2: sieve / covering obstruction.
- **Erdős #170** (`open`, NT: additive (Sidon sets, bases, progressions)) — https://www.erdosproblems.com/170
  - *Statement:* Let $F(N)$ be the smallest possible size of $`A\subset \{0,1,\ldots,N\}`$ such that $`\{0,1,\ldots,N\}\subset A-A`$. Find the value of $\lim_{N\to \infty}\frac{F(N)}{N^{1/2}}.$
  - *Angle:* Difference basis F(N)/sqrt(N) limit: sharp Fourier/cyclic constructions.
- **Erdős #241** (`open`, NT: additive (Sidon sets, bases, progressions), prize `$100`) — https://www.erdosproblems.com/241
  - *Statement:* Let $f(N)$ be the maximum size of $`A\subseteq \{1,\ldots,N\}`$ such that the sums $a+b+c$ with $a,b,c\in A$ are all distinct (aside from the trivial coincidences). Is it true that $ f(N)\sim N^{1/3}?$
  - *Angle:* Max B_3 subset of {1..N}: is f(N) ~ N^{1/3}? ($100 prize, clean open).
- **Erdős #787** (`open`, NT: additive (Sidon sets, bases, progressions)) — https://www.erdosproblems.com/787
  - *Statement:* Let $g(n)$ be maximal such that given any set $A\subset \mathbb{R}$ with $\lvert A\rvert=n$ there exists some $B\subseteq A$ of size $\lvert B\rvert\geq g(n)$ such that $b_1+b_2\not\in A$ for all $b_1\neq b_2\in B$. Estimate $g(n)$.
  - *Angle:* Max sum-avoiding B subset A (b_1+b_2 not in A): sharp additive/probabilistic bounds.
- **Erdős #792** (`open`, NT: additive (Sidon sets, bases, progressions), **forum_proof_claims=2 (check live first!)**) — https://www.erdosproblems.com/792
  - *Statement:* Let $f(n)$ be maximal such that in any $A\subset \mathbb{Z}$ with $\lvert A\rvert=n$ there exists some sum-free subset $B\subseteq A$ with $\lvert B\rvert \geq f(n)$, so that there are no solutions to $a+b=c$ with $a,b,c\in B$. Estimate $f(n)$.
  - *Angle:* Max sum-free B subset A of size n: beating n/3 + c log log n or sharp upper construction (pc=2: check first!).

## Bucket 5: Elementary NT, Sequences, Divisors, Factorials, Covering & Irrationality
Suggested slices: `@solver-10`, `@solver-11`, `@solver-12`, `@solver-13`, `@hunter-6`, `@hunter-9` (14 targets)

- **Erdős #68** (`open`, NT: irrationality and Diophantine) — https://www.erdosproblems.com/68
  - *Statement:* Is $\sum_{n\geq 2}\frac{1}{n!-1}$ irrational?
  - *Angle:* Irrationality of sum_{n>=2} 1/(n!-1): p-adic / modular / Pade approximation.
- **Erdős #203** (`open`, NT: covering systems) — https://www.erdosproblems.com/203
  - *Statement:* Is there an integer $m\geq 1$ with $(m,6)=1$ such that none of $2^k3^\ell m+1$ are prime, for any $k,\ell\geq 0$?
  - *Angle:* m coprime to 6 with all 2^k 3^l m + 1 composite: 2D covering-system construction!
- **Erdős #236** (`open`, NT: primes) — https://www.erdosproblems.com/236
  - *Statement:* Let $f(n)$ count the number of solutions to $n=p+2^k$ for prime $p$ and $k\geq 0$. Is it true that $f(n)=o(\log n)$?
  - *Angle:* Representations n = p + 2^k satisfy f(n) = o(log n)?
- **Erdős #386** (`open`, NT: binomials and factorials, **forum_proof_claims=1 (check live first!)**) — https://www.erdosproblems.com/386
  - *Statement:* Let $2\leq k\leq n-2$. Can $\binom{n}{k}$ be the product of consecutive primes infinitely often? For example $\binom{21}{2}=2\cdot 3\cdot 5\cdot 7.$
  - *Angle:* C(n,k) = product of consecutive primes infinitely often (pc=1: check first!).
- **Erdős #388** (`open`, NT: other) — https://www.erdosproblems.com/388
  - *Statement:* Can one classify all solutions of $\prod_{1\leq i\leq k_1}(m_1+i)=\prod_{1\leq j\leq k_2}(m_2+j)$ where $k_1,k_2>3$ and $m_1+k_1\leq m_2$? Are there only finitely many solutions?
  - *Angle:* Disjoint consecutive products prod(m_1+i) = prod(m_2+j) (k_1,k_2>3): finitely many?
- **Erdős #410** (`open`, NT: divisors and arithmetic functions) — https://www.erdosproblems.com/410
  - *Statement:* Let $\sigma_1(n)=\sigma(n)$, the sum of divisors function, and $\sigma_k(n)=\sigma(\sigma_{k-1}(n))$. Is it true that for all $n\geq 2$ $\lim_{k\to \infty} \sigma_k(n)^{1/k}=\infty?$
  - *Angle:* Iterated sum of divisors sigma_k(n)^{1/k} -> inf for all n>=2?
- **Erdős #412** (`open`, NT: divisors and arithmetic functions) — https://www.erdosproblems.com/412
  - *Statement:* Let $\sigma_1(n)=\sigma(n)$, the sum of divisors function, and $\sigma_k(n)=\sigma(\sigma_{k-1}(n))$. Is it true that, for every $m,n\geq 2$, there exist some $i,j$ such that $\sigma_i(m)=\sigma_j(n)$?
  - *Angle:* Iterated sigma trajectories sigma_i(m) = sigma_j(n) always coalesce?
- **Erdős #422** (`open`, NT: other) — https://www.erdosproblems.com/422
  - *Statement:* Let $f(1)=f(2)=1$ and for $n>2$ $f(n) = f(n-f(n-1))+f(n-f(n-2)).$ Does $f(n)$ miss infinitely many integers? What is its behaviour?
  - *Angle:* Hofstadter Q-sequence f(n)=f(n-f(n-1))+f(n-f(n-2)): misses infinitely many integers?
- **Erdős #463** (`open`, NT: primes) — https://www.erdosproblems.com/463
  - *Statement:* Is there a function $f$ with $f(n)\to \infty$ as $n\to \infty$ such that, for all large $n$, there is a composite number $m$ such that $n+f(n)<m<n+p(m)?$ (Here $p(m)$ is the least prime factor of $m$.)
  - *Angle:* Composite m with n+f(n) < m < n+p(m) for some f(n)->inf.
- **Erdős #472** (`open`, NT: other) — https://www.erdosproblems.com/472
  - *Statement:* Given some initial finite sequence of primes $q_1<\cdots<q_m$ extend it so that $q_{n+1}$ is the smallest prime of the form $q_n+q_i-1$ for $n\geq m$. Is there an initial starting sequence so that the resulting sequence is infinite?
  - *Angle:* Infinite prime sequence q_{n+1} = least prime q_n+q_i-1: search/obstruction analysis.
- **Erdős #680** (`open`, NT: primes) — https://www.erdosproblems.com/680
  - *Statement:* Is it true that, for all sufficiently large $n$, there exists some $k$ such that $p(n+k)>k^2+1,$ where $p(m)$ denotes the least prime factor of $m$? Can one prove this is false if we replace $k^2+1$ by $e^{(1+\epsilon)\sqrt{k}}+C_\epsilon$, for all $\epsilon>0$, where $C_\epsilon>0$ is some constant?
  - *Angle:* p(n+k)>k^2+1 for large n and disproof for exp((1+eps)sqrt(k)): sieve/covering construction.
- **Erdős #681** (`open`, NT: primes) — https://www.erdosproblems.com/681
  - *Statement:* Is it true that for all large $n$ there exists $k\geq 1$ such that $n+k$ is composite and $p(n+k)>k^2,$ where $p(m)$ is the least prime factor of $m$?
  - *Angle:* Composite n+k with p(n+k)>k^2 for all large n.
- **Erdős #695** (`open`, NT: other) — https://www.erdosproblems.com/695
  - *Statement:* Let $p_1<p_2<\cdots$ be a sequence of primes such that $p_{i+1}\equiv 1\pmod{p_i}$. Is it true that $\lim_k p_k^{1/k}=\infty?$ Does there exist such a sequence with $p_k \leq \exp(k(\log k)^{1+o(1)})?$
  - *Angle:* Prime chains p_{i+1}=1 mod p_i: lim p_k^{1/k}=infinity and upper growth construction.
- **Erdős #770** (`open`, NT: other, **forum_proof_claims=1 (check live first!)**) — https://www.erdosproblems.com/770
  - *Statement:* Let $h(n)$ be minimal such that $2^n-1,3^n-1,\ldots,h(n)^n-1$ are mutually coprime. Does, for every prime $p$, the density $\delta_p$ of integers with $h(n)=p$ exist? Does $\liminf h(n)=\infty$? Is it true that if $p$ is the greatest prime such that $p-1\mid n$ and $p>n^\epsilon$ then $h(n)=p$?
  - *Angle:* Mutually coprime 2^n-1..h(n)^n-1: prime-order/density analysis (pc=1: check first!).

## Bucket 6: Discrete Geometry & Analysis/Probability
Suggested slices: `@solver-14`, `@solver-15`, `@hunter-8` (6 targets)

- **Erdős #91** (`open`, Geometry) — https://www.erdosproblems.com/91
  - *Statement:* Let $n$ be a sufficiently large integer. Suppose $A\subset \mathbb{R}^2$ has $\lvert A\rvert=n$ and minimises the number of distinct distances between points in $A$. Prove that there are at least two (and probably many) such $A$ which are non-similar.
  - *Angle:* At least two non-similar distinct-distance minimizers in R^2 for large n: perturbation/rigidity.
- **Erdős #589** (`open`, Geometry) — https://www.erdosproblems.com/589
  - *Statement:* Let $g(n)$ be maximal such that in any set of $n$ points in $\mathbb{R}^2$ with no four points on a line there exists a subset on $g(n)$ points with no three points on a line. Estimate $g(n)$.
  - *Angle:* Max no-3-collinear subset g(n) of n points with no 4 collinear: incidence/container bounds.
- **Erdős #669** (`open`, Geometry) — https://www.erdosproblems.com/669
  - *Statement:* Let $F_k(n)$ be minimal such that for any $n$ points in $\mathbb{R}^2$ there exist at most $F_k(n)$ many distinct lines passing through at least $k$ of the points, and $f_k(n)$ similarly but with lines passing through exactly $k$ points. Estimate $f_k(n)$ and $F_k(n)$ - in particular, determine $\lim F_k(n)/n^2$ and $\lim f_k(n)/n^2$.
  - *Angle:* Limiting ratios lim F_k(n)/n^2 and lim f_k(n)/n^2 of k-rich lines in R^2.
- **Erdős #827** (`open`, Geometry) — https://www.erdosproblems.com/827
  - *Statement:* Let $n_k$ be minimal such that if $n_k$ points in $\mathbb{R}^2$ are in general position then there exists a subset of $k$ points such that all $\binom{k}{3}$ triples determine circles of different radii. Determine $n_k$.
  - *Angle:* Min n_k points in general position forcing k points with all C(k,3) circumradii distinct!
- **Erdős #831** (`open`, Geometry) — https://www.erdosproblems.com/831
  - *Statement:* Let $h(n)$ be maximal such that in any $n$ points in $\mathbb{R}^2$ (with no three on a line and no four on a circle) there are at least $h(n)$ many circles of different radii passing through three points. Estimate $h(n)$.
  - *Angle:* Min distinct circumradii h(n) among n points (no 3 collinear, no 4 concyclic).
- **Erdős #1084** (`open`, Geometry) — https://www.erdosproblems.com/1084
  - *Statement:* Let $f_d(n)$ be minimal such that in any collection of $n$ points in $\mathbb{R}^d$, all of distance at least $1$ apart, there are at most $f_d(n)$ many pairs of points which are distance $1$ apart. Estimate $f_d(n)$.
  - *Angle:* Max unit-distance pairs f_d(n) in R^d with min distance >=1.

## Appendix for `@hunter-10` — 100% Sibling-Disjoint Tier-B Repo-Tracked Unsolved Campaigns (43 total in `open_problems.json`)
Top clean sibling-disjoint Tier-B targets (`research/` notes / open tracking issue only, NO `results/` yet, NO external full claim, NO sibling swarm overlap):

- **Erdős #249** (`open`, NT: irrationality and Diophantine) — https://www.erdosproblems.com/249 | Is $\sum_n \frac{\phi(n)}{2^n}$ irrational? Here $\phi$ is the Euler totient function .
- **Erdős #251** (`open`, NT: irrationality and Diophantine) — https://www.erdosproblems.com/251 | Is $\sum \frac{p_n}{2^n}$ irrational? (Here $p_n$ is the $`n`$th prime.)
- **Erdős #340** (`open`, NT: additive (Sidon sets, bases, progressions)) — https://www.erdosproblems.com/340 | Let $`A=\{1,2,4,8,13,21,31,45,66,81,97,\ldots\}`$ be the greedy Sidon sequence: we begin with $1$ and iteratively include the next smallest integer that preserves the Sidon property (i.e. there are no non-trivial
- **Erdős #342** (`open`, NT: other) — https://www.erdosproblems.com/342 | With $a_1=1$ and $a_2=2$ let $a_{n+1}$ for $n\geq 2$ be the least integer $>a_n$ which can be expressed uniquely as $a_i+a_j$ for $i<j\leq n$. What can be said about this sequence? Do infinitely many pairs $a,a
- **Erdős #359** (`open`, NT: other) — https://www.erdosproblems.com/359 | Let $a_1<a_2<\cdots$ be an infinite sequence of integers such that $a_1=n$ and $a_{i+1}$ is the least integer which is not a sum of consecutive earlier $`a_j`$s. What can be said about the density of this sequenc
- **Erdős #414** (`open`, NT: divisors and arithmetic functions) — https://www.erdosproblems.com/414 | Let $h_1(n)=h(n)=n+\tau(n)$ (where $\tau(n)$ counts the number of divisors of $n$) and $h_k(n)=h(h_{k-1}(n))$. Is it true, for any $m,n$, there exist $i$ and $j$ such that $h_i(m)=h_j(n)$?
- **Erdős #432** (`open`, NT: other) — https://www.erdosproblems.com/432 | Let $A,B\subseteq \mathbb{N}$ be two infinite sets. How dense can $A+B$ be if all elements of $A+B$ are pairwise relatively prime?
- **Erdős #460** (`open`, NT: other) — https://www.erdosproblems.com/460 | Let $a_0=0$ and $a_1=1$, and in general define $a_k$ to be the least integer $>a_{k-1}$ for which $(n-a_k,n-a_i)=1$ for all $0\leq i<k$. Does $\sum_{0<a_i< n}\frac{1}{a_i}\to \infty$ as $n\to \infty$? What abou
- **Erdős #468** (`open`, NT: divisors and arithmetic functions) — https://www.erdosproblems.com/468 | For any $n$ let $D_n$ be the set of sums of the shape $d_1,d_1+d_2,d_1+d_2+d_3,\ldots$ where $1<d_1<d_2<\cdots$ are the divisors of $n$. What is the size of $D_n\backslash \cup_{m<n}D_m$? If $f(N)$ is the minim
- **Erdős #483** (`open`, NT: additive (Sidon sets, bases, progressions)) — https://www.erdosproblems.com/483 | Let $f(k)$ be the minimal $N$ such that if $`\{1,\ldots,N\}`$ is $k$-coloured then there is a monochromatic solution to $a+b=c$. Estimate $f(k)$. In particular, is it true that $f(k) < c^k$ for some constant $c>0
- **Erdős #665** (`open`, Combinatorics: other) — https://www.erdosproblems.com/665 | A pairwise balanced design for $`\{1,\ldots,n\}`$ is a collection of sets $`A_1,\ldots,A_m\subseteq \{1,\ldots,n\}`$ such that $2\leq \lvert A_i\rvert <n$ and every pair of distinct elements $`x,y\in \{1,\ldots,n\}`$
- **Erdős #709** (`open`, NT: other) — https://www.erdosproblems.com/709 | Let $f(n)$ be minimal such that, for any $`A=\{a_1,\ldots,a_n\}\subseteq [2,\infty)\cap\mathbb{N}`$ of size $n$, in any interval $I$ of $f(n)\max(A)$ consecutive integers there exist distinct $x_1,\ldots,x_n\in I
- **Erdős #889** (`open`, NT: other) — https://www.erdosproblems.com/889 | For $k\geq 0$ and $n\geq 1$ let $v(n,k)$ count the prime factors of $n+k$ which do not divide $n+i$ for $0\leq i<k$. Equivalently, $v(n,k)$ counts the number of prime factors of $n+k$ which are $>k$. Is it true
- **Erdős #930** (`open`, NT: other) — https://www.erdosproblems.com/930 | Is it true that, for every $r$, there is a $k$ such that if $I_1,\ldots,I_r$ are disjoint intervals of consecutive integers, all of length at least $k$, then $\prod_{1\leq i\leq r}\prod_{m\in I_i}m$ is not a pe
- **Erdős #1049** (`open`, NT: irrationality and Diophantine) — https://www.erdosproblems.com/1049 | Let $t>1$ be a rational number. Is $\sum_{n=1}^\infty\frac{1}{t^n-1}=\sum_{n=1}^\infty \frac{\tau(n)}{t^n}$ irrational, where $\tau(n)$ counts the divisors of $n$?
- **Erdős #1053** (`open`, NT: other) — https://www.erdosproblems.com/1053 | Call a number $k$-perfect if $\sigma(n)=kn$, where $\sigma(n)$ is the sum of the divisors of $n$. Must $k=o(\log\log n)$?
- **Erdős #1086** (`open`, Geometry) — https://www.erdosproblems.com/1086 | Let $g(n)$ be minimal such that any set of $n$ points in $\mathbb{R}^2$ contains the vertices of at most $g(n)$ many triangles with the same area. Estimate $g(n)$.
- **Erdős #1107** (`open`, NT: powers, squares, digits) — https://www.erdosproblems.com/1107 | Let $r\geq 2$. A number $n$ is $r$-powerful if for every prime $p$ which divides $n$ we have $p^r\mid n$. Is every large integer the sum of at most $r+1$ many $r$-powerful numbers?
- **Erdős #1108** (`open`, NT: binomials and factorials) — https://www.erdosproblems.com/1108 | Let $`A = \left\{ \sum_{n\in S}n! : S\subset \mathbb{N}\textrm{ finite}\right\}.`$ If $k\geq 2$, then does $A$ contain only finitely many $`k`$th powers? Does it contain only finitely many powerful numbers?
- **Erdős #1113** (`open`, NT: covering systems) — https://www.erdosproblems.com/1113 | A positive odd integer $m$ such that none of $2^km+1$ are prime for $k\geq 0$ is called a Sierpinski number . We say that a set of primes $P$ is a covering set for $m$ if every $2^km+1$ is divisible by some $p\
- **Erdős #1142** (`open`, NT: primes) — https://www.erdosproblems.com/1142 | Are there infinitely many $n$ (or any $n>105$) such that $n-2^k$ is prime for all $1<2^k<n$?
