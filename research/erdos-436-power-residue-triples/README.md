# Lehmer–Lehmer's consecutive power residue triples problem

**Source update, 29 December 2026.** [Yair Lavi, Corollary 1.2](https://zenodo.org/records/25309371/files/yair-lavi-three-consecutive-fifth-power-residues-density-multiplicative-triples.pdf#page=2) reports finiteness for $`k=5`$ in a manuscript dated 17 December, before the registration for all odd exponents below. [Page 3](https://zenodo.org/records/25309371/files/yair-lavi-three-consecutive-fifth-power-residues-density-multiplicative-triples.pdf#page=3) credits the twist estimate for each fixed constant and two averaging arguments to this collection. [Jonathan Agustin, Theorem 2](https://zenodo.org/records/25145711/files/Agustin_2026_Erdos_436.pdf#page=2) gives a superexponential lower bound as odd $k$ grows. That is compatible with finiteness for each fixed odd exponent.

## Finiteness for odd exponents, 21 December 2026

[Alexander J. D. Russell’s registered Lean proof](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000112&version=1) answers the question in [#1144](https://github.com/1337isnot1337/solved-conjectures/issues/1144). For every odd $`k`$ at least three, $`\Lambda(k,3)<\infty`$. Equivalently, for each such $`k`$ there is a bound on the first run of three nonzero $`k`$th power residues that works for all sufficiently large primes. The bound may depend on $`k`$. Its growth in part (iii) of [Erdős 436](https://www.erdosproblems.com/436) remains open.

The [solution](https://github.com/AlexxRussell/erdos-436-parts-ii-palomar/blob/390af4092413f2f48b383e03a6c1e70369fdd96b/Erdos436Solution.lean#L31-L62) supplies the analytic input to the reduction using Brice Pouly’s work and the Lean proof of Dirichlet GRH credited to Levent Alpöge and Anthropic. [Russell’s account](https://github.com/AlexxRussell/erdos-436-parts-ii-palomar/tree/390af4092413f2f48b383e03a6c1e70369fdd96b#scope-and-prior-work) also credits Plasma AI, Eldar Sufiyanov and Yair Lavi for earlier steps.

The [challenge](https://github.com/AlexxRussell/erdos-436-parts-ii-palomar/blob/390af4092413f2f48b383e03a6c1e70369fdd96b/Erdos436Challenge.lean#L46-L86) agrees with [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/436.lean#L52-L89) on the residue predicate, first run, prime limsup and statement of `erdos_436.parts.ii`. The [Palomar verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50790106272) records acceptance by Lean 4.37.0, `con-ron` and `nanoda`. We checked the statement and the archived report against the [registration](https://data.palomar-registry.org/entries/PALOMAR-2026-12-21-000112-v1.json). The kernel checks are Palomar’s. The notes below record the earlier partial results here.

## December 2026 partial result

**Partial result.** For fixed odd prime exponent k, the [exceptional-prime density bound](dec-density.md) gives an exponent arbitrarily close to one in every fixed reduced progression. The proof uses a [finite-distance criterion for logarithmic correlations](dec-entropy.md). The same criterion gives an [ordinary-average theorem at almost all scales](dec-scales.md) for products at infinite distance from all fixed twisted characters. See [issue #1144](https://github.com/1337isnot1337/solved-conjectures/issues/1144) for the claim, the [source comparisons](dec-sources.md) for priority and the [author review](dec-review.md) for limits and reproducible checks. No independent mathematical review or formal verification.

## November 2026 note

**November scope.** These arguments left finiteness open even for $k=5$. What is proved: (1) the standard reduction $`\Lambda(k,3)=\sup_f r(f)`$ over completely
multiplicative $`f:\mathbb N\to\mu_k`$, where $r(f)$ is the first $n$ with $f(n)=f(n+1)=f(n+2)=1$;
(2) unconditionally, for every odd $k$, every such $f$ that *pretends* to be a Dirichlet character has runs
of positive lower density, so a counterexample must be non-pretentious (both facts are standard and were
already recorded publicly, see Prior work); (3) conditionally on a three-point case of the logarithmically
averaged Elliott conjecture, $`\Lambda(k,3)<\infty`$ for all odd $k$; (4) computations: $\Lambda(3,3)=23532$
re-derived by SAT in 27 s, and the lower bounds $\Lambda(5,3)\ge299999$, $\Lambda(7,3)\ge3145310$,
$`\Lambda(9,3)>2\cdot10^8`$ and $`\Lambda(k,3)\ge3^k-2`$ for all odd $k$. The data suggest $\Lambda(5,3)$, if
finite, is far beyond exhaustive search.

## Statement and sources

Problem page: https://www.erdosproblems.com/436 (second question of Erdős Problem #436; [ErGr80]; asked by Lehmer and Lehmer [LeLe62]).

For a prime $p$ and $k,m\ge 2$ let $r(k,m,p)$ be the least $r\ge 1$ such that $r,r+1,\dots,r+m-1$ are all
$`k`$th power residues modulo $p$, and let $`\Lambda(k,m)=\limsup_{p\to\infty} r(k,m,p)`$.
Erdős–Graham ask: is $\Lambda(k,2)$ finite for all $k$? **Is $\Lambda(k,3)$ finite for all odd $k$?** How large
are they? This note is about the second question.

Known (as listed on the problem page): $`\Lambda(k,2)<\infty`$ for all $k$ (Hildebrand [Hi91]; elementary
proof via Hindman's theorem by Dietzel, arXiv:1810.01518); $\Lambda(2,2)=9$, $\Lambda(3,2)=77$,
$\Lambda(4,2)=1224$, $\Lambda(5,2)=7888$, $\Lambda(6,2)=202124$, $\Lambda(7,2)=1649375$; $\Lambda(3,3)=23532$
(Lehmer–Lehmer–Mills–Selfridge 1962, by machine); $\Lambda(k,3)=\infty$ for even $k$ (Lehmer–Lehmer); and
$\Lambda(k,m)=\infty$ for $m\ge 4$ (Graham 1964). The odd case $k\ge 5$ was open at the time of this note.

Notation. $`\mu_k`$ is the group of $`k`$th roots of unity, $`\zeta=e^{2\pi i/k}`$. For a completely multiplicative
$`f:\mathbb N\to\mu_k`$ let

```math
r(f)=\min\{n\ge 1:\ f(n)=f(n+1)=f(n+2)=1\}\qquad(\min\emptyset=\infty).
```

## Main result

**Theorem 1 (reduction).** Let $k\ge 3$ be odd. Then

```math
\Lambda(k,3)=\sup\{\,r(f):\ f:\mathbb N\to\mu_k\ \text{completely multiplicative}\,\}.
```

Consequently $`\Lambda(k,3)<\infty`$ if and only if every completely multiplicative $`f:\mathbb N\to\mu_k`$ takes
the value $1$ at three consecutive integers; in that case the supremum is attained. (The same proof gives
$`\Lambda(k,m)=\sup_f r_m(f)`$ for runs of any length $m$.)

**Theorem 2 (pretentious functions; unconditional, every odd $k$).** Let $k$ be odd, $`f:\mathbb N\to\mu_k`$
completely multiplicative, and $\chi$ a Dirichlet character mod $q$ such that the exceptional set
$`E=\{p\nmid q:\ f(p)\ne\chi(p)\}`$ satisfies $`\sum_{p\in E}1/p<\infty`$. Then the set of $n$ with
$f(n-1)=f(n)=f(n+1)=1$ has positive lower density. If $E$ is finite, then already

```math
r(f)\ \le\ \Big(q\prod_{p\in E}p\Big)^{k}-1 .
```

So a function with no three consecutive values $1$ (a counterexample) must be non-pretentious:
$`\sum_{p:\,f(p)\ne\chi(p)}1/p=\infty`$ for every Dirichlet character $\chi$.

**Theorem 3 (conditional).** Let $k$ be odd and assume the following three-point case $`(\mathrm{E}_k)`$ of the
logarithmically averaged Elliott conjecture: for completely multiplicative $`g_0,g_1,g_2:\mathbb N\to\mu_k`$, if
some $`g_i`$ pretends to no Dirichlet character (that is, $`\sum_p(1-\mathrm{Re}\,g_i(p)\overline{\chi(p)})/p=\infty`$
for every $\chi$), then

```math
\lim_{x\to\infty}\frac{1}{\log x}\sum_{n\le x}\frac{g_0(n)\,g_1(n+1)\,g_2(n+2)}{n}=0 .
```

Then every completely multiplicative $`f:\mathbb N\to\mu_k`$ has a set of $n$ with $f(n)=f(n+1)=f(n+2)=1$ of
positive lower logarithmic density, and hence $`\Lambda(k,3)<\infty`$.

($`(\mathrm{E}_k)`$ is a special case of the logarithmically averaged Elliott conjecture in the corrected form
stated by Tao–Teräväinen, arXiv:1708.02610, around (6)–(7): for $`\mu_k`$-valued $g$, the condition (6) there
forces $g$ to pretend to a Dirichlet character, by comparing $g^k=1$ with $`\chi^k n^{ikt}`$. Here we simply take
$`(\mathrm{E}_k)`$ as the hypothesis. It is open for every $k\ge3$.)

**Theorem 4 (computations).**
(a) $\Lambda(3,3)=23532$ (re-derived independently of [LLMS62], by SAT in 27 seconds); as calibration the same
program returns $\Lambda(3,2)=77$ and $\Lambda(5,2)=7888$.
(b) $\Lambda(5,3)\ge 299999$: an explicit completely multiplicative $`f:\mathbb N\to\mu_5`$ (found by SAT,
listed in `f_k5_N300000.txt`) has no three consecutive values $1$ in $[1,300000]$.
(c) $\Lambda(7,3)\ge 3145310$ and $`\Lambda(9,3)>2\cdot10^8`$, witnessed by $`f(n)=\zeta^{\Omega(n)}`$ ($\Omega$ = number
of prime factors with multiplicity): its first run is at $n=3145310$ for $k=7$ and beyond $`2\cdot 10^8`$ for $k=9$.
(d) $`\Lambda(k,3)\ge 3^k-2`$ for every odd $k\ge 3$, witnessed by $`f(n)=\zeta^{v_3(n)}`$.

None of this decides whether $\Lambda(5,3)$ is finite.

## Proof

### Theorem 1

*Upper bound.* Let $`p>k`$ be prime and $d=\gcd(k,p-1)$. The $`k`$th powers in $`\mathbb F_p^{*}`$ are exactly
the $`d`$th powers, a subgroup of index $d$ with cyclic quotient, so there is a surjective homomorphism
$`\psi:\mathbb F_p^{*}\to\mu_d\subseteq\mu_k`$ whose kernel is the set of $`k`$th power residues. Put
$`g_p(n)=\psi(n\,p^{-v_p(n)} \bmod p)`$; this is completely multiplicative $`\mathbb N\to\mu_k`$, and for
$`1\le n<p`$, $n$ is a $`k`$th power residue iff $`g_p(n)=1`$. If $`S=\sup_f r(f)<\infty`$ and $`p>S+2`$, the run
$`r(g_p),r(g_p)+1,r(g_p)+2`$ lies below $p$, so $`r(k,3,p)\le r(g_p)\le S`$. Hence $\Lambda(k,3)\le S$.

*Lower bound.* Fix $f$ and an integer $R$ with $R\le r(f)$. Let $`\ell_1,\dots,\ell_s`$ be the primes $\le R+2$
and $`K=\mathbb Q(\zeta_k)`$.

*Lemma (Kummer independence; uses* $`k`$ *odd).* If $`a=\prod\ell_i^{e_i}`$ is a $`d`$th power in $K$ for an odd
$d\mid k$, then $a$ is a $`d`$th power in $\mathbb Q$. In particular the classes of $`\ell_1,\dots,\ell_s`$ in
$`K^{*}/K^{*k}`$ are independent of order $k$ each.

*Proof.* Induction on $d$. Let $\ell\mid d$ be prime and $`a=\gamma^\ell`$, $\gamma\in K$. If $a$ were not an
$`\ell`$th power in $\mathbb Q$, $`x^\ell-a`$ would be irreducible over $\mathbb Q$, so $[\mathbb Q(\gamma):\mathbb Q]=\ell$;
as $K/\mathbb Q$ is abelian, $\mathbb Q(\gamma)/\mathbb Q$ is Galois, hence contains $`\zeta_\ell`$, forcing
$(\ell-1)\mid\ell$, impossible for $\ell\ge3$. So $`a=b^\ell`$ with $`b>0`$ rational. From $`b^\ell=\beta^d`$
($\beta\in K$) we get $`b=\eta\,\beta^{d/\ell}`$ with $`\eta\in\mu_\ell`$; since $`\mu_d\subseteq K`$ and
$`\mu_d\to\mu_\ell`$, $`x\mapsto x^{d/\ell}`$, is onto, $`\eta=\theta^{d/\ell}`$ with $`\theta\in\mu_d`$, so
$`b=(\theta\beta)^{d/\ell}`$ is a $`(d/\ell)`$th power in $K$, hence in $\mathbb Q$ by induction, and $`a=b^\ell`$ is a
$`d`$th power in $\mathbb Q$. For $d=k$ and $`0\le e_i<k`$ unique factorisation gives all $`e_i=0`$. $\square$

By Kummer theory, $`L=K(\ell_1^{1/k},\dots,\ell_s^{1/k})`$ has $`\mathrm{Gal}(L/K)\cong\mu_k^s`$ via
$`\sigma\mapsto(\sigma(\alpha_i)/\alpha_i)_i`$ ($`\alpha_i^k=\ell_i`$); the lemma makes this injection onto. By
Chebotarev there are infinitely many degree-one primes $\mathfrak p$ of $K$, unramified in $L$ and prime to
$`k\ell_1\cdots\ell_s`$, with Frobenius $\sigma$ satisfying $`\sigma(\alpha_i)/\alpha_i=f(\ell_i)`$ for all $i$. For such
$\mathfrak p$ over $p$ we have $p\equiv1\pmod k$, $`O_K/\mathfrak p=\mathbb F_p`$, and the power residue symbol
$`x\mapsto(x/\mathfrak p)_k`$ (the $`k`$th root of unity $`\equiv x^{(p-1)/k}`$ mod $\mathfrak p$) is a surjective
homomorphism $`\mathbb F_p^{*}\to\mu_k`$ with kernel the $`k`$th powers, equal to $`\sigma(\alpha_i)/\alpha_i=f(\ell_i)`$ at
$`x=\ell_i`$. By multiplicativity it agrees with $f$ on $1,\dots,R+2$, so no run of three $`k`$th power residues
starts below $R$: $r(k,3,p)\ge R$ for infinitely many $p$, whence $\Lambda(k,3)\ge R$. Letting $R\to r(f)$ gives
$`\Lambda(k,3)\ge\sup_f r(f)`$.

*Finiteness criterion.* If every $f$ has $`r(f)<\infty`$ but $`\sup_f r(f)=\infty`$, pick $`f_j`$ with
$`r(f_j)\to\infty`$ and a pointwise convergent subsequence in the compact space $`\mu_k^{\mathbb N}`$; the limit is
completely multiplicative and has no run at all, a contradiction. $\square$

### Theorem 2

First, $\chi$ has odd order: $`\chi^k(p)=1`$ for every prime $p\nmid q$ outside $E$, and a non-principal
character differs from $1$ on a set of primes of infinite $\sum1/p$ (Dirichlet), so $`\chi^k`$ is principal.
Hence $`\chi(-1)^2=1=\chi(-1)^k`$, and as $k$ is odd, $\chi(-1)=1$.

*Finite* $`E`$. Put $`Q=q\prod_{p\in E}p`$ and $`n=Q^k`$. Then $`f(n)=f(Q)^k=1`$, and $n\pm1$ are coprime to $q$ and
to every prime of $E$, so $f(n\pm1)=\chi(n\pm1)=\chi(\pm1)=1$. Thus $r(f)\le n-1$.

*General* $`E`$. Let $M$ be the set of $m\equiv1\pmod q$ with no prime factor in $E$, and
$`c_1=q^{-1}\prod_{p\in E}(1-1/p)>0`$. For each $y$ the $m\equiv1\ (q)$ free of primes of $E\cap[1,y]$ form a
periodic set of density $`q^{-1}\prod_{p\in E,\,p\le y}(1-1/p)\ge c_1`$ (CRT; $E$ avoids the primes of $q$),
and at most $`X\sum_{p\in E,\,p>y}1/p`$ of the $m\le X$ have a prime factor in $E\cap(y,\infty)$; so the lower
density of $M$ is at least $`c_1`$. Now fix $y$ with $`\varepsilon_y:=\sum_{p\in E,\,p>y}1/p<c_1/4`$, put
$`Q=q\prod_{p\in E,\,p\le y}p`$ and $`n=Q^km`$ for $m\in M$. Then $f(n)=f(m)=\chi(m)=1$ (every prime factor of
$m$ is prime to $q$ and outside $E$). The numbers $n\pm1\equiv\pm1\pmod Q$ have no prime factor dividing $q$ or
in $E\cap[1,y]$; if they also have none in $E\cap(y,\infty)$ then $f(n\pm1)=\chi(\pm1)=1$. Let $B$ be the set of
$m\le X$ for which $`Q^km+1`$ or $`Q^km-1`$ has a prime factor $p\in E$, $`p>y`$. Primes $p\le X$ contribute at
most $`2\sum_{p\in E,\,y<p\le X}(X/p+1)\le 2\varepsilon_yX+2\pi(X)`$. A prime $`p>X`$ dividing $`Q^km\pm1`$ leaves
a cofactor $`t\le Q^k`$, so these $m$ number at most $`2Q^k\pi(Q^kX+1)=o(X)`$. Hence the upper density of $B$
is at most $`2\varepsilon_y<c_1/2`$, the set $M\setminus B$ has lower density $`\ge c_1/2`$, and the $`n=Q^km`$
($m\in M\setminus B$) give $f(n-1)=f(n)=f(n+1)=1$ on a set of lower density $`\ge c_1/(2Q^k)>0`$. $\square$

### Theorem 3

Let $`H=\{j\in\mathbb Z/k:\ f^j \text{ pretends to some Dirichlet character}\}`$. By the triangle inequality
for the pretentious distance, $`\mathbb D(f^{a+b},\chi_a\chi_b)\le\mathbb D(f^a,\chi_a)+\mathbb D(f^b,\chi_b)`$, and
$`f^{-a}=\overline{f^a}`$, so $H$ is a subgroup, $`H=d\,\mathbb Z/k`$ with $d\mid k$. Expanding
$`\mathbf 1_{f(n)=1}=k^{-1}\sum_{j\in\mathbb Z/k}f(n)^j`$,

```math
\mathbf 1_{f(n)=f(n+1)=f(n+2)=1}=k^{-3}\!\!\sum_{j\in(\mathbb Z/k)^3}\! f^{j_1}(n)f^{j_2}(n+1)f^{j_3}(n+2).
```

If $`j\notin H^3`$ some $`f^{j_i}`$ is non-pretentious and $`(\mathrm E_k)`$ kills the logarithmic average of that
term. The terms with $`j\in H^3`$, $`j_i=dt_i`$, add up to $`(k/d)^3\,\mathbf 1_{g(n)=g(n+1)=g(n+2)=1}`$ with
$`g=f^d`$ ($`\mu_{k/d}`$-valued). Hence the logarithmic density of triples of $f$ equals, up to $o(1)$,
$`d^{-3}`$ times that of $g$. As $d\in H$, $g$ pretends to a character $\chi$; since $`g(p)\overline{\chi(p)}`$ is a
root of unity of bounded order for $p\nmid q$, $`1-\mathrm{Re}\,g(p)\overline{\chi(p)}`$ is bounded below when
$`g(p)\ne\chi(p)`$, so $`\sum_{p\nmid q,\,g(p)\ne\chi(p)}1/p<\infty`$, which is the hypothesis of Theorem 2 (with the odd
exponent $k/d$). So the triples of $g$ have positive lower natural, hence positive lower logarithmic,
density. $\square$

### Theorem 4

(a), (b) by `sat_lambda.py` and `verify_f.py`, (c) by `omegaT.c` (next section); all lower bounds go through
Theorem 1, which turns a function $f$ with $r(f)\ge R$ into infinitely many primes $p$ with $r(k,3,p)\ge R$.
(d): if $`f(n)=\zeta^{v_3(n)}`$, three
consecutive integers contain exactly one multiple $`n_0`$ of $3$, and $`f(n_0)=1`$ forces $`k\mid v_3(n_0)\ge1`$,
so $`n_0\ge3^k`$; and $`3^k-2,\,3^k-1,\,3^k`$ is a run. So $`r(f)=3^k-2`$, and Theorem 1 gives
$`\Lambda(k,3)\ge 3^k-2`$. $\square$

## Verification

All scripts are in this directory; Python is the prepared venv (`python-sat` with CaDiCaL 1.5.3, `numpy`,
`sympy`).

* `sat_lambda.py k NMAX [m] [solver] [batch] [target]` encodes "completely multiplicative
  $`F:[1,N]\to\mathbb Z/k`$ (additive notation, $`f=\zeta^F`$) with no $m$ consecutive zeros" in CNF: one-hot
  variables for every $F(n)$, the clauses $F(p)=s\wedge F(n/p)=t\Rightarrow F(n)=s+t$ for the least prime $p\mid n$,
  and the symmetry breaking "the first prime with $F(p)\ne0$ has $F(p)=1$" (valid for prime $k$, since
  $F\mapsto uF$, $`u\in(\mathbb Z/k)^{*}`$, preserves the problem). Run constraints are added lazily from the
  runs of the current model. In exact mode only constraints at positions $\le B$ are ever added, where $B$
  is the largest first-run position over the models found; UNSAT then proves $\Lambda=B$.
  Outputs:
  * `sat_lambda.py 3 200 2` gives `RESULT Lambda(3,2) = 77` (0.1 s);
  * `sat_lambda.py 5 9000 2` gives `RESULT Lambda(5,2) = 7888` (3 s);
  * `sat_lambda.py 3 24000 3` gives `RESULT Lambda(3,3) = 23532` (27 s, 963 solves, 7492 constraints),
    matching [LLMS62];
  * `sat_lambda.py 5 300000 3 cadical153 2000 299998`: a model with no run up to $300000$ (Theorem 4(b));
    `sat_lambda.py 7 200000 3 cadical153 2000 199998`: the same for $k=7$ up to $200000$.

  A run with $N=10^6$ ($5\cdot10^6$ variables, $3.5\cdot10^7$ clauses, 5.7 GB) did not finish in 10 minutes.
  The UNSAT answers are not accompanied by DRAT proofs; the $k=3$ value agrees with the 1962 machine proof,
  and the two $m=2$ values with [LLM63].
* `verify_f.py k N file` re-checks a model independently of the SAT code: it reads the prime values, rebuilds
  $F(n)$ by trial division, and reports the first run. Outputs: `f_k3_r23532.txt` gives first run $n=23532$
  ($k=3$); `f_k5_N300000.txt` gives no run with $n\le 299998$ ($k=5$); `f_k5_N100000.txt` and
  `f_k7_N200000.txt` similarly.
* `omegaT.c` (`gcc -O2 -o omegaT omegaT.c; ./omegaT k N rule`) sieves $`\Omega_T(n) \bmod k`$ exactly for
  $`f=\zeta^{\Omega_T}`$. Rule 0 ($`T=\{3\}`$) gives first runs $25,241,2185$ for $k=3,5,7$, that is $`3^k-2`$.
  Rule 3 ($T$ = all primes, $`f=\zeta^\Omega`$) gives first runs $170$, $15470$, $3145310$ for $k=3,5,7$ and none
  with $`n\le 2\cdot10^8`$ for $k=9$. The run $`3145310=2\cdot5\cdot7^4\cdot131`$, $`3145311=3^4\cdot13\cdot29\cdot103`$,
  $`3145312=2^5\cdot227\cdot433`$ (each with $\Omega=7$) was re-checked with `sympy.factorint`.

*Shape of the extremal functions.* The SAT models for $k=5,7$ have $f(3)=\zeta$ and $f(p)=1$ for most other
small primes, i.e. they are perturbations of $`\zeta^{v_3(n)}`$, whose only runs sit at multiples of $`3^k`$
(Theorem 4(d)). For $k=5$, up to $`10^5`$ the value $f(p)\ne1$ occurs at $8/25$ primes below $100$,
$85/143$ in $[100,1000)$, $155/501$ in $[1000,5000)$ and $2$–$`3\%`$ of the primes above $20000$; $f=1$ on $`40\%`$ of
$`[1,10^5]`$. By Theorem 2 such perturbations must eventually fail, so these models point to a very large
finite $\Lambda(5,3)$ (or to a non-pretentious counterexample), not to a pattern that can be continued.

## Prior work and search

Checked 2026-11-28: the cached erdosproblems.com thread (3 comments, no proof claims; the page says the
odd case $k\ge5$ is open); the screening data (status "open", formal-conjectures `erdos_436.parts.ii` open);
Dietzel, *On a theorem of Hildebrand*, arXiv:1810.01518 (2018), which states the odd case is open and gives
the Hindman-theorem proof for pairs; Tao–Teräväinen, arXiv:1708.02610 (structure of logarithmic
correlations; odd-order Elliott) and arXiv:1904.05096 (value patterns; all 27 patterns of $\omega \bmod 3$,
and the remark that $`f^3=1`$ makes three-point patterns of $`\mu_3`$-valued functions inaccessible to the
odd-order theorem); web searches on consecutive power residues; DataCite (Zenodo) and GitHub issue search.

Found and relevant (the problem is formalised as open in google-deepmind/formal-conjectures, PR #6804):

* GitHub issue the-omega-institute/trureturing#9854 (opened 2026-09-25, open, explicitly "not solved")
  records the same two standard facts as Theorems 1 and 2 here: the Kummer–Chebotarev/compactness
  equivalence for odd $k$, and positive density of runs for functions that pretend to a character, together
  with the observation that the sum-zero three-point correlations are the obstruction. Theorems 1 and 2 are
  therefore not claimed as new.
* OEIS A188384 lists the primes $p\le3331$ having no three consecutive nonzero quintic residues at all, citing
  Lehmer for "every prime above 3331 has three consecutive quintic residues". That is existence somewhere in
  $[1,p-1]$ (a consequence of character sum bounds), not a bound on $r(5,3,p)$ independent of $p$, so it does
  not answer the question.

Nothing found computes $\Lambda(5,3)$ or proves $`\Lambda(k,3)<\infty`$ for any odd $k\ge5$. The conditional
Theorem 3 and the lower bounds of Theorem 4(b)–(d) were not found elsewhere.

## What remains

* The question itself: whether every completely multiplicative $`f:\mathbb N\to\mu_k`$, $k$ odd, $k\ge5$,
  has $f(n)=f(n+1)=f(n+2)=1$ somewhere. By Theorem 2 only non-pretentious $f$ remain.
* Take $f$ with no nontrivial power $f^j$ pretending to a character (the case $`H=\{0\}`$ in the proof of
  Theorem 3; the mixed case $`H\ne\{0\}`$ only adds surviving terms). Expand the run indicator into the $`k^3`$
  logarithmic correlations $`\mathbb E\, f^{j_1}(n)f^{j_2}(n+1)f^{j_3}(n+2)`$. Halász, Tao's two-point theorem
  and the Tao–Teräväinen odd-order theorem dispose of every term except those with $`j_1,j_2,j_3\ne0`$ and
  $`f^{j_1+j_2+j_3}`$ weakly pretentious (in particular all with $`j_1+j_2+j_3\equiv0`$). These cannot be dropped by
  positivity: the measure on $`\mu_k^3`$ uniform on the $(a,b,c)$ with $`ac=\omega b^2`$ ($\omega\ne1$ fixed) has
  uniform two-dimensional marginals and Fourier support in $`\{j_1+j_2+j_3\equiv0\}`$ (so it is consistent with
  all the vanishing results), yet gives $(1,1,1)$ mass $0$.
  Ruling it out needs information on "even-order" three-point correlations such as
  $`\mathbb E\, f(n)\overline{f(n+1)}^{2}f(n+2)`$, the analogue of the open four-point case of logarithmic
  Chowla. For $k=3$ and the single function $e(\omega(n)/3)$, Tao–Teräväinen (arXiv:1904.05096) got the
  pattern by a separate argument at density $1/3$, which does not reach density $1/k$, $k\ge5$.
* A combinatorial proof in the style of Dietzel's (Hindman's theorem with a block-divisible sequence) must
  use that $k$ is odd. For even $k$ the function $`\chi_3`$ (Legendre symbol mod 3) has no run, so no general
  partition theorem giving configurations $`\{d,\,y-d,\,y,\,y+d\}`$ with $d\mid y$ in one colour class can exist.
* Exhaustive search for $k=5$ looks out of reach: the SAT models extend easily to $`3\cdot10^5`$, and the
  analogous jumps $\Lambda(3,2)=77\to\Lambda(3,3)=23532$ and $\Lambda(3,2)\to\Lambda(5,2)=7888$ suggest
  $\Lambda(5,3)$, if finite, is many orders of magnitude larger.
