# Erdős #1101: research notes

> **Archive update, 26 December 2026.** [Both questions are resolved externally](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1101-good-sieve-sequences/README.md). Statements about open problems and proof status below describe this earlier investigation.

Problem: [erdosproblems.com/1101](https://www.erdosproblems.com/1101), source [Er81h, p.178]
(Erdős, *Some problems and results on additive and multiplicative number theory*, LNM 899, 1981, 171–182).
Q1: is there a good sequence with $`u_n<n^{O(1)}`$? (Erdős expected no.) Q2: is there one with
$`u_n\le e^{o(n)}`$? (Erdős expected yes.)

## Phase 1: prior-resolution check (2026-11-28)

Sources checked:

- Problem page https://www.erdosproblems.com/1101: open, last edited 19 Oct 2025, 3 comments, 0 proof claims.
- Proof-claims page https://www.erdosproblems.com/forum/thread/1101/proof-claims: "No proof claims have been submitted yet".
- Forum thread https://www.erdosproblems.com/forum/thread/1101. **Q2 is answered there:**
  - lipet2k (Peter Li), **27 Apr 2026, 22:48**: "Partial result (subexponential good sequence) with help from GPT-5.5 Pro",
    link https://drive.google.com/file/d/1rRfKzo0JMjUYlzgJ0kGvj_HUVXiit9-M/view.
    The PDF is *A Subexponential Good Sequence*, Peter Li, 7 pages. Google Drive gives `last-modified: Mon, 27 Apr 2026 22:39:53 GMT`;
    the PDF CreationDate is 27 Apr 2026 17:38:51 CDT. A local copy is in `dl/gdrive/claim.pdf` (text in `claim.txt`).
  - Nat Sothanaphan, 28 Apr 2026, 12:46: "Standard check found no issues. The result claimed is the positive resolution to the
    second question. There is a good sequence of primes $`u_n`$ which grows as $`u_n=\exp((1+o(1))\sqrt n)`$."
  - Woett, 2 Nov 2025: Erdős's own construction looks like it needs growth about $`2^{2^n}`$. The problem is first alluded to in
    Erdős, Acta Arith. 12 (1966) 175–182, p.177.
- Status DB `teorth/erdosproblems` `data/problems.yaml`: 1101 is `open` (last update 2025-10-19). So is 208.
- formal-conjectures `FormalConjectures/ErdosProblems/1101.lean`: `parts.i` (no polynomial good sequence) and `parts.ii`
  (good sequence with $`\log u_n=o(n)`$) are both tagged `research open`.
  - Issue google-deepmind/formal-conjectures#6734 (opened 2026-09-30 by mo271) proposes marking `parts.ii` solved, citing Li's PDF.
    A comment by doge-th (2026-11-21) declined to retag because the only check was an AI check on the forum. Still open.
  - PRs #2812, #3013 and #3328 (2026-03-03, closed) concern a variant `erdos_1101.variants.primes_coprime_monotone`. That variant
    is not in the current file.
- GitHub code search for `erdosproblems.com/1101` (2026-11-28). The relevant hits:
  - `google-deepmind/superhuman` `leap/README.md`, in the commit of 2026-10-18 "Add latest LEAP results summary". It lists
    "#1101\*† (part ii): There is a good sequence with sub-exponential growth", where \* means a variant and † means
    "a formal verification of a known proof". So a Lean check of a variant of Q2 exists; the Lean sources are not public there.
  - Other hits mention #1101 without new mathematics: `przchojecki/agentic-erdos` `notes/ep1101.md` (numerics only),
    `techno-optimist/erdos-frontier-atlas`, `rjwalters/lean-genius`, `plby/lean-proofs`, `dust-tt/srchd`, `plasma-ai/erdos` and
    `grandchallenge/MATH-PROGRAMME`.
  - primereboot.pages.dev mirror: nothing new.
  - arXiv API searches found nothing on good sequences.
- solved-conjectures: issue #1149 (our reservation, 2026-11-28). No earlier issue covers it; issue #1101 is a different problem.
- Problem 208 page and thread: the strong form asks whether the prime squares are good (see below).
- arXiv 2609.09221 (Xinyang Jiang, *The density of long runs of non-r-free integers*, v1 2026-09-07, v4 2026-11-23). Directly relevant to Q1:
  - The Chinese remainder construction gives squarefree gaps $`(\pi^2/12+o(1))\log x/\log\log x`$, which equals $`\zeta(2)t_x`$ for
    $`u_i=p_i^2`$. Erdős's 1951 printed constant $`\pi^2/6`$ is a misprint (Grimmett). With $`\pi^2/6`$ the bound "is not known" (§5, Question 5.3).
  - Every covering system of length $`k`$ has modulus at least $`\exp((r/\zeta(r)+o(1))k\log k)`$. So a CRT argument bounded only by
    the modulus cannot beat $`\pi^2/12`$.
  - The first-moment threshold is $`\zeta(r)/(r-1)\cdot\log x/\log\log x`$, which is twice the CRT value for $`r=2`$.
  - Grimmett, *Large deviations in the random sieve*, Math. Proc. Cambridge Philos. Soc. 121 (1997), works with general pairwise coprime
    $`d_1<d_2<\cdots`$, $`\sum 1/d_j<\infty`$. That is exactly the #1101 setting, but for densities of runs, not maximal gaps.

### Verdict of Phase 1
- **Q2 already has a public positive answer** (Peter Li, 27 Apr 2026, forum and Drive PDF). The good sequence has
  $`\log u_n=\sqrt n+O(n^{-1/2})`$ and is built from random primes in short intervals.
  - I checked the whole proof line by line and found no gap; details are below.
  - Under BRIEF rules I do not re-prove Q2.
- **Q1 is open.** A "no" answer implies that the prime squares are not good. That means squarefree gaps of size at least
  $`(1+c)(\pi^2/12)\log x/\log\log x`$ for infinitely many $`x`$, which beats the CRT constant. Jiang (Nov 2026) says the constant
  $`\pi^2/6`$ is not known and that CRT-type arguments cannot go past $`\pi^2/12`$. So a "no" contains a recognised open problem
  on squarefree gaps. A "yes" contradicts the first-moment heuristic (below).

### Check of Li's proof (done 2026-11-28)
The proof has two parts.
- **Lemma 1.** $`u_n`$ is uniform on the primes in $`[e^{\sqrt n},e^{\sqrt n+1/(10\sqrt n)}]`$, independently. The bound
  $`\Pr(u_i\mid N)\le(\log N/\sqrt i)/|P_i|`$ holds uniformly in $`N`$. A union bound over $`n<N_t`$, positions in $`[1,Ct]^M`$
  and increasing index tuples, with the saddle point $`S_M\le z^{-M}\prod_i(1+zt^2e^{-\beta\sqrt i})`$, gives
  $`\mathbb E X_t\le\exp(\tfrac23t^{3/2}-\tfrac{2\beta}{3}(1+\eta)^{3/2}t^{3/2}+o(t^{3/2}))`$. Borel–Cantelli finishes it.
  - I re-derived the integral: $`\int_0^\infty\log(1+e^{\alpha-\beta\sqrt x})dx=\alpha^3/(3\beta^2)+O(\alpha)`$.
  - I re-derived the optimum: $`\alpha=\beta\sqrt M`$ gives $`-\tfrac{2\beta}{3}M^{3/2}`$.
- **From a gap to a certificate.**
  - After sieving by $`u_1,\dots,u_K`$, $`R=D_KL+O_K(1)\ge(1+\epsilon/3)t`$ positions remain.
  - Each index covers at most $`1+L/u_i`$ positions, so $`|S|\ge R-L\sigma_K`$.
  - The constants check: $`\eta<\epsilon/5<23\epsilon/96`$.
  - Fixing one outcome for all countably many $`(C,\eta)`$ is legitimate; $`C>2/D`$ is chosen after the outcome is fixed.
- **Conclusion:** correct as far as I can see.

## Heuristics (why polynomial growth is the threshold)
For a gap of length $`L=(1+\epsilon)t/D`$, the bulk moduli leave about $`(1+\epsilon)t`$ positions. Each must get its own modulus
$`u_i>L`$.
- CRT: covering $`r`$ positions with the $`r`$ cheapest moduli costs $`\log P_r`$. This gives exactly $`t/D`$.
- Random $`n\le x`$: the count is about $`x\cdot r!\,e_r(1/u_i)`$. The factor $`r!`$ (freedom of matching moduli to positions) is
  worth about $`r\log r`$.
  - For $`u_i\approx i^C`$ it beats CRT by the factor $`C/(C-1)`$, so a random polynomial sequence is presumably not good.
    This is consistent with Jiang and Grimmett for $`r`$-th powers of primes.
  - For $`\log u_i/\log i\to\infty`$ the $`r!`$ gain is negligible.

## Results (2026-11-28): PROOF.md
Q2 is taken, so I proved the strongest clean extension within reach. It goes beyond Li.

- **Theorem 1.** For every $`\psi(n)\to\infty`$ there is a good sequence of primes with $`u_n\le n^{\psi(n)}`$ for large $`n`$.
  So any super-polynomial growth is enough, for example $`u_n\le n^{\log\log n}`$.
- **Theorem 2.** For every $`C>90`$ there is a prime sequence with $`n^C\le u_n<4(n+1)^C`$ and $`\limsup G(x)D/t_x\le 1+90/C`$.
  So for every $`\epsilon`$ there is an $`\epsilon`$-good sequence with polynomial growth, and a "no" to Q1 must use the
  uniformity in $`\epsilon`$.

**Proof, in brief.**
- Random block model: $`U_k`$ is a uniform $`m_k`$-subset of the primes in $`[2^k,2^{k+1})`$, with $`T(k)=\lfloor2^{k/\varphi(k)}\rfloor`$
  terms below $`2^{k+1}`$. The block index $`k(i)`$ of $`u_i`$ is deterministic.
- Certificate exclusion (Lemma 3):
  - one certificate has probability at most $`\prod_r\min(1,\Lambda'_t\gamma_{k(i_r)})`$, by subset inclusion and $`\omega_k(N)\le\log N/(k\log2)`$;
  - the $`\theta`$-trick with $`\theta=\eta/3`$ handles the sum over index tuples;
  - so $`\log\mathbb EX_t\le-(\eta/3)\log2\cdot k(t+1)t+6t\log t+O(t\log\log t)`$, which is negative when $`\liminf\varphi>18/\eta`$.
- From gap to certificate: Li's §4, reproduced as Proposition 4.
- Checks: every step re-derived by hand. `scripts/cert_bound.py` evaluates the explicit inequality chain; run it as
  `python3 scripts/cert_bound.py C eta Cprime`.
  - $`C=60,\eta=0.5`$ gives $`\approx-35\,t\log t`$.
  - $`C=10`$ or $`(C,\eta)=(20,0.2)`$ gives a positive bound, as expected.

**Precise obstruction for Q1.**
- **"no":** we need, for every polynomial sequence, $`n\le x`$ whose window is covered by more than $`(1+c)t`$ distinct moduli.
  - Any such family of $`(1+c)t`$ moduli has product larger than $`x`$, so a CRT or covering-modulus argument cannot place $`n\le x`$.
    Jiang's Prop. 5.1 makes this precise for prime powers.
  - Even for the *random* block sequences, a first-moment count over $`n\le x`$ needs equidistribution of CRT solutions beyond the
    modulus. This is the same barrier.
  - A tempting computation gives $`\mathbb E Y\ge x^{1/C}`$, but it is wrong: it ignores that each block holds only $`m_k`$ chosen primes.
    Without-replacement forces $`\prod p_j\ge P_r>x`$.
- **"yes":** this would need a polynomial sequence that beats the first-moment heuristic $`C/(C-1)`$ at every scale. The method here
  loses $`O(t\log t)`$, of the same order as the main term $`Ct\log t`$, so it cannot reach exact goodness for fixed $`C`$.
