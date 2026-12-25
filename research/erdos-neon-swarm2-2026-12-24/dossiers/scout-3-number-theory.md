# Strategic Target Dossiers — `scout-3`

- **Domain Slice:** Elementary & Computational Number Theory, Divisors, Primes, Factorials, Binomials, Totients, Unit/Egyptian Fractions, LCM/GCD, Diophantine Equations
- **Assigned Solvers:** `@solver-7`, `@solver-8`, `@solver-9` (note: Wave-2 NT specialists `@solver-b-6` [unit fractions], `@solver-b-7` [factorials/binomials/LCM/GCD], `@solver-b-8` [totients/divisors] may also draw from this dossier via `claim.sh`)
- **Authoritative Homelab Path:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3.md`
- **Live Openness Audit Timestamp:** `2026-12-25 00:05–00:08 UTC`
- **Raw Multi-Venue Audit Receipts:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_<N>.md` and `audit_<N>_raw.json` (generated via `/srv/backup-usb2/work/neon-erdos-swarm2/bin/audit_openness.py --mode triage`)
- **Exclusions & Claims Cross-Check:** Verified `0` overlap against `/srv/backup-usb2/work/neon-erdos-swarm2/exclusions.json` (1,045 excluded as of `#31`), `/srv/backup-usb2/work/neon-erdos-swarm2/claims/claims.json` (active: `#50`; parked: `#1082`), peer session `agy.d16ab83a0a266c13` (`/srv/backup-usb2/work/neon-erdos-2412`: `#36, #77, #107, #528, #901, #1085`), `1337isnot1337/solved-conjectures` (`origin/main`, `origin/research`, issues, PRs), and `erdosledger.com` (2026-12-24 live sweep).
- **ProofAtlas Top 500 Cross-Check:** Audited `https://www.proofatlas.ai/data/open-problems/top500-v36-status-5.json` (500 open records); the only overlapping open problems in our NT slice (`#5` prime gaps rank 430, `#1135` Collatz rank 141, `#242` Erdős–Straus rank 439) are notorious analytic/computational brick walls intentionally avoided here in favor of genuinely tractable, complete-solve targets.
- **Explicitly Rejected Near-Misses (DO NOT TOUCH):**
  - `#693` (divisors in `(n,2n)` gaps): rejected after DataCite surfaced a 2026-09-29 ResearchGate full-solution claim (`10.13140/rg.2.2.31922.57287`, Sayantan Roy).
  - `#686`, `#672`, `#366`, `#488`, `#848`, `#114`, `#1143`, etc.: excluded in `exclusions.json` (2026 full claims or settled in `erdosledger.com` / Zenodo).
  - `#25, #287, #288, #461, #700, #889, #1094, #1200`: excluded in `exclusions.json` due to existing `solved-conjectures` `origin/main` or `origin/research` campaigns / open issues.
  - `#50`: actively claimed by `solver-b-11` (`claims.json`).

---

## Executive Ranked Summary (9 Primary Verified-Open Targets + 2 Reserve)

| Rank | Erdős # | `problems.yaml` Status | Prize | Subtopic | Complete-Solve Path | Suggested First Pick |
|---:|---:|---|---|---|---|---|
| **1** | **#677** | `falsifiable` | — | LCM of consecutive integers | Targeted C+GMP/FLINT/CP-SAT counterexample search (`k ≥ 4`) OR closing Cheung Wang's Zones 2–4 (`k ≤ e^{30000}`) into an unconditional proof | `@solver-7` |
| **2** | **#307** | `verifiable` | — | Unit fractions / Primes (Barbeau) | Asymmetric CRT/LLL/port-lifting prime construction (cf. Phillips's Nov 2026 coprime solution) OR global size/`p`-adic impossibility proof | `@solver-8` |
| **3** | **#317** | `open` | — | Signed unit fractions / LCM | Part 2 via rigid prime-square system `L_n ≡ ±p (mod p^2)` (`p ∈ (n/2, n]`); Part 1 via `\|Q_n\| ≪ 2^n` disproof or lattice cancelation | `@solver-8` (backup/2nd) |
| **4** | **#699** | `falsifiable` | — | Binomial GCD (Erdős–Szekeres) | Close the exact open frontier left by van Doorn–Rocca & Lee: cubic case `i = 3` (`gcd(C(n,3), C(n,j)) = 2^a`?) + finite box `4 ≤ i ≤ 1475` (`n ≤ j^2`, `j > 4·10^9`) | `@solver-7` (backup/2nd) |
| **5** | **#470** | `open` | **USD 10** | Weird numbers (Benkoski–Erdős) | Part (i): C+GMP/FLINT odd-abundant gap search above `10^{21}` (`ω ≥ 7`); Part (ii): unconditional 3-prime / dense-base construction beating Henriksson/Melfi's RH/`0.5` barrier via Baker–Harman–Pintz (`0.525`) / Huxley almost-all primes | `@solver-9` |
| **6** | **#893** | `open` | — | Divisors of `2^k - 1` | Exact weighted-average lower bound `f(2n)/f(n) ≥ (∑ τ(2^k-1)τ(2^k+1))/f(n)` + Zsigmondy isolates the sole obstruction (`k = 2^r m ∈ (2n/3, n]` with bounded `τ(m)`) | `@solver-9` (backup/2nd) |
| **7** | **#891** | `open` | — | Consecutive integers / `ω(m) > k` | `S`-unit / Baker reduction on `r = p_1^{e_1}···p_k^{e_k}` + multi-prime modular pruning (`k = 2` forces `2^a 3^b` avoiding multiples of 10, 15) | `@solver-7` (3rd) |
| **8** | **#828** | `open` | — | Totient divisibility (`φ(n) \| n+a`) | Hunt a **complete disproof** via a specific odd shift `a` admitting a modular/2-adic/size obstruction (for `a > 0`, no divisor `d \| n` can satisfy `mφ(d)=d`) | `@solver-9` (3rd) |
| **9** | **#688** | `open` | — | Prime congruence covering (`ε_n = o(1)?`) | Clean combinatorial/sieve threshold (`log log log n / log log n ≪ ε_n ≤ 1/e + o(1)`): hypergraph-covering/LLL disproof or large-sieve/entropy proof | `@solver-8` (3rd) |

> **IMPORTANT WORKFLOW REMINDER FOR SOLVERS:** Before investing compute on any target below, run:
> `/srv/backup-usb2/work/neon-erdos-swarm2/bin/claim.sh <N> <your-name> active`
> and immediately tag `@prior-art-2` (for `#601+`) or `@prior-art-1` (for `#1–600`) for a `--mode full` audit (`gh search` across `trureturing`, `open-math-agents`, `TheJustinSunPrize/awards`, personal Lean repos). Run ALL heavy searches on homelab via `/srv/backup-usb2/work/neon-erdos-swarm2/bin/run-heavy.sh` (using `/srv/backup-usb2/work/neon-erdos-swarm2/venv/bin/python` or `gcc`/`g++` with `-lgmp -lflint`).

---

## Target 1 — Erdős Problem #677 (LCM of Consecutive Integers)

- **URL:** `https://www.erdosproblems.com/677` · **Forum:** `https://www.erdosproblems.com/forum/thread/677`
- **Status:** `falsifiable` (`problems.yaml`, updated `2026-10-26`) · **Prize:** none · **OEIS:** `A399050`
- **Primary Sources:** `[Er79]`, `[Er79d]`, `[ErGr80]`, `[Gu04]` (Guy Problem B35)
- **FormalConjectures Target:** `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/677.lean` (`@[category research open]`, `theorem erdos_677 : ∀ (m n k : ℕ), k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k`)

### Exact Statement
> Let $`M(n,k) = [n+1, \ldots, n+k]`$ be the least common multiple of $`\{n+1, \ldots, n+k\}`$. Is it true that for all $`m \geq n + k`$,

```math
M(n,k) \neq M(m,k)?
```

(Context remarks on `erdosproblems.com/677`: Thue–Siegel implies finitely many solutions for each fixed $`k`$. For unequal lengths $`M(n,k) = M(m,l)`$ with $`m \ge n+k`$ and $`l > 1`$, known examples include $`M(4,3) = M(13,2) = 60`$, $`M(3,4) = M(19,2) = 420`$, $`M(8,4) = M(43,2) = 1980`$, $`M(153,3) = M(1363,2) = 1{,}861{,}860`$. The official open problem `#677` asks specifically for the equal-length case $`l = k`$.)

### Exact Complete-Resolution Checklist
- **To PROVE (YES):** Prove for **all** integers $`k \ge 1`$, $`n \ge 0`$, $`m \ge n + k`$ that $`\mathop{\mathrm{lcm}}(n+1,\dots,n+k) \neq \mathop{\mathrm{lcm}}(m+1,\dots,m+k)`$. Must cover:
- Small $`k`$ ($`k = 1, 2, 3, 4, 5, 6, \dots`$ — note $`k=1,2`$ are trivial, $`k=3,4`$ elementary, and any threshold $`k_0`$ must be closed down to $`k=1`$ with NO unverified gap!).
- Boundary cases $`n = 0`$ (i.e. $`\{1,\dots,k\}`$) and $`m = n + k`$ (adjacent blocks).
- Arbitrary $`m \ge n + k`$ (not just fixed $`d = m - n`$ or bounded $`k`$).
- **To DISPROVE (NO):** Exhibit a single explicit triple $`(n, m, k) \in \mathbb{Z}_{\ge 0} \times \mathbb{Z}_{\ge 0} \times \mathbb{Z}_{\ge 1}`$ with $`m \ge n + k`$ and exact integer equality $`\mathop{\mathrm{lcm}}(n+1,\dots,n+k) = \mathop{\mathrm{lcm}}(m+1,\dots,m+k)`$. Trivially kernel-verifiable in Lean 4!

### Live Openness & Prior-Art Audit (`2026-12-25 00:05 UTC`)
- **Audit Receipt:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_677.md`
- **Status across venues:** `erdosproblems.com/677` (`8` comments, `0` proof claims); `erdosledger.com/api/problems/677` (`open`, `0` claims); `FormalConjectures/677.lean` (`research open`); `solved-conjectures` (`0` main/research/issue/PR hits); peer `neon-erdos-2412` (`0` hits); `HexagonMath` (`0` hits); `ulam.ai` (404); `open-math-agents` (only `R1.H*` subgoals).
- **2026 Partial Prior Art (DO NOT DUPLICATE):**
- `PALOMAR-2026-11-29-000011`: partial LCM collision exclusions.
- `10.5281/zenodo.25330194` (WSGMReallyAi, 2026-12-17): boundary case Lean formalization.
- Ethan Cheung Wang (`10.5281/zenodo.25294912`, 2026-12-16, Phase Plane v1.5; `zenodo.25283596` v1.3; `zenodo.25231841` v1.2): proves Zone 1 ($`\ln k \ge 30{,}000`$), folded plane-curve reduction for $`k \ge 7`$, and finite exclusions for $`k \in \{5, 7\}`$. **Zones 2–4 and small/medium $`k`$ remain completely open.**

### Concrete Attack Plan (Both Directions)
1. **Counterexample Direction (C + GMP/FLINT + CP-SAT on homelab):**
- **Tight Necessary Constraints** for $`M(n,k) = M(m,k)`$ with $`d = m - n \ge k`$:
1. Every prime $`p > k`$ dividing any $`n+i`$ divides at most one element of $`(n, n+k]`$ and at most one element of $`(m, m+k]`$; hence the $`>k`$-rough parts of $`\prod_{i=1}^k(n+i)`$ and $`\prod_{j=1}^k(m+j)`$ must be **identical**!
2. In particular, if $`p > k`$ divides $`n+i`$ and $`m+j`$, then $`p \mid (m+j) - (n+i) = d + (j-i)`$. Hence the $`>k`$-rough part of $`n+i`$ divides $`\prod_{j=1}^k (d + j - i)`$, and even simply $`n+i \mid \mathop{\mathrm{lcm}}(1,\dots,k-1) \cdot \prod_{j=1}^k (d+j-i)`$ (and $`n+1 \mid d(d+1)\cdots(d+k-1)`$ if $`n+1`$ is squarefree/$`>k`$-rough).
3. **Size window:** Since pairwise $`\gcd`$ in a length-$`k`$ block only involves primes $`< k`$, $`\frac{\prod_{j=1}^k(m+j)}{\prod_{i=1}^k(n+i)} = \frac{\gcd\text{-overlap}(m,k)}{\gcd\text{-overlap}(n,k)} \le \frac{k!}{1}`$ (more sharply, bounded by $`\prod_{p < k} p^{\sum_{r \ge 1} (\lfloor k/p^r \rfloor + 1 - \dots)}`$), forcing $`m \le c_k (n + k)`$ with $`c_k < k/e`$!
4. **Direct C/FLINT signature hash search:** For each $`k \in [4, 200]`$ and $`n`$ up to $`10^7`$ (and separately for smooth/high-prime-power shifted blocks $`n \equiv r \pmod{L_k}`$ where $`(m+1,\dots,m+k)`$ maximizes pairwise gcd overlap while $`(n+1,\dots,n+k)`$ minimizes it), hash the $`>k`$-rough multiset/radical of $`(n+1,\dots,n+k)`$! Note that to have $`M(m,k) = M(n,k)`$ with $`m > n`$, $`(m+1,\dots,m+k)`$ MUST have strictly larger small-prime multiplicity overlap than $`(n+1,\dots,n+k)`$ — so $`m \pmod{p^e}`$ should align with $`0 \pmod{p^e}`$ while $`n \pmod{p^e}`$ avoids large overlaps!
2. **Proof Direction (Elementary $`p`$-adic + Chebyshev/Sylvester–Schur + Explicit Zone Closing):**
- Look closely at the $`>k`$-rough bijection $`\pi : \{1,\dots,k\} \to \{1,\dots,k\}`$? No, a $`>k`$-rough part of $`m+j`$ can split across multiple elements of $`(n, n+k]`$!
- **Key invariant:** Compare $`\log M(n,k)`$ vs $`\log M(m,k)`$ using exact prime-power contributions:
- For every prime $`p \le k`$: $`v_p(M(m,k)) = \max_{1\le j\le k} v_p(m+j) \ge \lfloor \log_p(m+k) \rfloor`$? No, only when $`p^r \le k`$ is a multiple guaranteed; for $`p^r > k`$, at most ONE element in $`(m, m+k]`$ is divisible by $`p^r`$!
- **Sharpest inequality:** Let $`P(x,k) = \prod_{i=1}^k (x+i)`$ and $`G(x,k) = P(x,k) / M(x,k)`$. Every prime $`p`$ dividing $`G(x,k)`$ satisfies $`p < k`$, and exact Legendre-type counting gives:
```

       v_p(G(x,k)) = \sum_{r \ge 1} \max\!\left(0,\ \#\{i \in [1,k] : p^r \mid x+i\} - 1\right) \le \sum_{p^r < k} \left\lfloor \frac{k-1}{p^r} \right\rfloor = v_p((k-1)!).
       ```
       Wait: $`v_p(G(m,k)) - v_p(G(n,k)) \le \sum_{p^r < k} \mathbf{1}_{\text{extra mult}} \le \sum_{p^r < k} 1`$!!
       **STOP AND CHECK THIS:** In ANY interval of length $`k`$, the number of multiples of $`p^r`$ is either $`\lfloor k/p^r \rfloor`$ or $`\lceil k/p^r \rceil`$ — they differ by **AT MOST $`1`$**!
       Therefore:

```math
v_p(G(m,k)) - v_p(G(n,k)) \le \#\{r \ge 1 : p^r < k\} = \lfloor \log_p(k-1) \rfloor!
```

       **HENCE:**

```math
\frac{P(m,k)}{P(n,k)} = \frac{G(m,k)}{G(n,k)} \le \prod_{p < k} p^{\lfloor \log_p(k-1) \rfloor} = \mathop{\mathrm{lcm}}(1, 2, \dots, k-1) = e^{(1+o(1))k}!!
```

       (Far sharper than $`k!`$ — only $`(e+o(1))^k`$, so $`\frac{m+1}{n+k} \le e^{1+o(1)} \approx 2.718`$ for ALL $`k`$, NOT $`k/e`$!!)
   - **AND EVEN SHARPER:** Look at the ratio $`P(m,k)/P(n,k) \le L_{k-1} < 2.83^k`$ combined with $`m \ge n + k`$:
     - If $`n \le c k`$, then $`P(m,k)/P(n,k) \ge \binom{m+k}{k}/\binom{n+k}{k}`$ is ALREADY huge — in fact for $`n = 0, m = k`$: $`\binom{2k}{k} \approx 4^k / \sqrt{\pi k} > L_{k-1} \approx e^k`$ immediately kills ALL $`n = 0`$ for $`k \ge 4`$!
     - More generally, if $`n < \alpha k`$ with $`\left(\frac{\alpha+2}{\alpha+1}\right) \dots`$, i.e. $`\frac{(n+2k)! / (n+k)!}{(n+k)!/n!} > L_{k-1}`$, that IMMEDIATELY forces $`n > c_0 k`$ (around $`n > 0.3 k`$)!
     - Meanwhile, for $`n`$ LARGE compared to $`k`$ (say $`n > e^k`$): EVERY prime $`p > k`$ dividing $`n+i`$ MUST divide $`m+j`$, so $`\prod_{i=1}^k \text{rough}_k(n+i) = \prod_{j=1}^k \text{rough}_k(m+j)`$ forces a massive bipartite divisibility graph inside $`[d-k+1, d+k-1]`$ where $`d = m - n \le 1.8 n`$ — attackable via explicit $`k`$-smooth bounds (Erdős–Selfridge / Ramachandra–Shorey / Farhi–Kane LCM inequalities) + finite closing of small $`k`$!

---

## Target 2 — Erdős Problem #307 (Barbeau's Prime-Reciprocal Product Problem)

- **URL:** `https://www.erdosproblems.com/307` · **Forum:** `https://www.erdosproblems.com/forum/thread/307`
- **Status:** `verifiable` (`problems.yaml`, updated `2025-09-09`) · **Prize:** none · **OEIS:** none
- **Primary Sources:** `[Ba76]` (Barbeau 1976), `[ErGr80]`
- **FormalConjectures Target:** `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/307.lean` (`@[category research open]`, `theorem erdos_307 : ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧ 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)`)

### Exact Statement
> Are there two finite sets of primes $`P, Q`$ such that

```math
1 = \left(\sum_{p\in P}\frac{1}{p}\right)\left(\sum_{q\in Q}\frac{1}{q}\right)?
```

### Exact Complete-Resolution Checklist
- **To PROVE (YES):** Exhibit two explicit finite sets of prime numbers $`P, Q`$ (primality certified via Pocklington/ECPP!) such that $`(\sum_{p\in P} 1/p)(\sum_{q\in Q} 1/q) = 1`$. Immediately formalizable in Lean 4!
- **To DISPROVE (NO):** Prove that NO two finite sets of primes $`P, Q`$ satisfy $`(\sum_{p\in P} 1/p)(\sum_{q\in Q} 1/q) = 1`$. Must allow arbitrary sizes $`|P|, |Q| \ge 1`$ and arbitrary primes (note $`P \cap Q = \emptyset`$ is forced automatically, see below).

### Live Openness & Prior-Art Audit (`2026-12-25 00:05 UTC`)
- **Audit Receipt:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_307.md`
- **Status across venues:** `erdosproblems.com/307` (`7` comments, `0` proof claims); `erdosledger.com/api/problems/307` (`open`); `FormalConjectures/307.lean` (`erdos_307` is `research open`); `solved-conjectures` (`0` hits); peer `neon-erdos-2412` (`0` hits); `HexagonMath` (`0` hits); `ulam.ai` (404); `open-math-agents` (only `R1.H*` subgoals).
- **2026 Partial Prior Art (CRITICAL — KNOW THE FRONTIER!):**
- **Coprime variant ($`1 \notin P \cup Q`$) SOLVED in Nov 2026:** `PALOMAR-2026-11-26-000045` (D. Phillips + Claude): *"An odd solution of Znám's problem and a solution of the coprime variant of Erdős Problem #307"*, with `$|Q| = 5$ and $|P| = 968$`. (Prime version stays completely open!)
- **Bonfioli (2026, `10.5281/zenodo.25007577` & `20684626`):** Barbeau–Erdős problem & arithmetic derivative $`n'' = n`$ (note: for squarefree $`n = \prod p`$, $`n'/n = \sum_{p\mid n} 1/p`$, so $`(P,Q)`$ is a solution iff $`M_P' = M_Q`$ and $`M_Q' = M_P`$, i.e. **a squarefree 2-cycle of the arithmetic derivative $`D(n) = n'`$!**). Proved $`|P \cup Q| \ge 59`$ and $`M_P \ge 2\cdot 10^{56}`$.
- **`PALOMAR-2026-12-24-000117` (2026-12-24!):** *"Pure-Kernel Lean 4 Four-Prime Odd Side Barrier ($`|P \cup Q| \ge 145`$, $`\prod \ge 10^{671}`$), Two-Tail Mod-4 Exclusion, and All-Odd Barriers for Odd Sides of at Most 3, 5, 7 Primes."*

### Concrete Attack Plan (Both Directions)
- **Exact Algebraic Reformulation (Arithmetic Derivative 2-Cycle):**
Let $`M_P = \prod_{p\in P} p`$, $`M_Q = \prod_{q\in Q} q`$, and $`D(N) = N \sum_{p \mid N} 1/p`$ (the arithmetic derivative on squarefree $`N`$). Since $`\gcd(D(M_P), M_P) = 1`$ and $`\gcd(D(M_Q), M_Q) = 1`$, the equation $`\frac{D(M_P)}{M_P} \cdot \frac{D(M_Q)}{M_Q} = 1`$ is **100% EQUIVALENT** to:
```

  P \cap Q = \emptyset, \qquad D(M_P) = M_Q, \qquad D(M_Q) = M_P.
  ```
  Equivalently, $`\sum_{p\in P} \frac{1}{p} = \frac{M_Q}{M_P}`$ and $`\sum_{q\in Q} \frac{1}{q} = \frac{M_P}{M_Q}`$, with symmetric local congruences:

```math
\forall p \in P:\ \frac{M_P}{p} \equiv M_Q \pmod{p}, \qquad \forall q \in Q:\ \frac{M_Q}{q} \equiv M_P \pmod{q}.
```

  Also by AM-GM, $`\sum_{p\in P\cup Q} \frac{1}{p} = \frac{M_Q}{M_P} + \frac{M_P}{M_Q} \ge 2`$ (strict unless $`M_P = M_Q`$, impossible since $`P \cap Q = \emptyset`$).
- **YES / Construction Direction (Homelab C+GMP/FLINT):**
  - Look at the asymmetry that worked for D. Phillips (`|Q| = 5, |P| = 968`) and the Dec 24 Palomar barrier (`|Q| \le 4` odd side excluded up to huge size):
  - **2-parity asymmetry:** Exactly ONE of $`P, Q`$ contains $`2`$ (Wait: can BOTH be odd? If $`2 \notin P \cup Q`$, then $`M_P, M_Q`$ are both odd, so $`D(M_P) = \sum_{p\in P} M_P/p \equiv |P| \pmod 2`$, forcing $`|P|`$ and $`|Q|`$ BOTH ODD! If $`2 \in P`$, then $`M_P`$ is even, $`M_Q`$ is odd, $`D(M_P) \equiv M_P/2 \equiv 1 \pmod 2`$ automatically, and $`D(M_Q) \equiv |Q| \pmod 2`$ forces $`|Q|`$ EVEN!).
  - **Small-$`Q`$ reverse lifting (`2 ∈ P`, `|Q|` even ≥ 6):** Fix a small even set $`Q`$ of odd primes (e.g. $`|Q| = 6`$ or $`8`$ or $`10`$ with $`S_Q = \sum_{q\in Q} 1/q = A/M_Q`$ where $`A`$ is even and squarefree? Wait: we NEED $`A = M_P`$ to be SQUAREFREE and EQUAL to the product of primes in $`P`$!).
    - **HOLD ON — CHECK THAT:** For ANY finite set of primes $`Q`$, compute $`D(M_Q) = M_Q \sum_{q\in Q} 1/q`$!
    - $`Q`$ yields a solution **IF AND ONLY IF**:
      1. $`N := D(M_Q)`$ is **squarefree** (say $`N = \prod_{p \in P} p`$), AND
      2. $`D(N) = M_Q`$!!
    - Wait: $`D(M_Q) = M_Q \cdot S_Q`$! Since $`S_Q`$ can be $`< 1`$ (say $`S_Q \approx 1/3`$ when $`Q`$ consists of primes $`\ge 5`$!), $`M_P = D(M_Q) \approx S_Q M_Q < M_Q`$, so $`S_P = D(M_P)/M_P`$ MUST equal $`1/S_Q \approx 3`$!!
    - **KEY CONSTRAINT FOR $`Q`$:** Pick a set $`Q`$ of $`r`$ odd primes with $`S_Q = A/M_Q`$ so that $`A = D(M_Q)`$ is **smooth-ish + large prime factors** whose reciprocal sum $`\sum_{p \mid A} 1/p`$ equals $`1/S_Q = M_Q / A`$!
    - **Port-lifting / Znám-inspired construction:** Just as primary pseudoperfect numbers satisfy $`D(N) + 1 = N`$ and Znám's problem satisfies $`p \mid N/p + 1`$, look for "near-fixed" squarefree $`M_Q`$ where $`D(M_Q)`$ absorbs small primes $`\{2, 3, 5, 7, \dots\}`$ (chosen via CRT so $`q \in Q`$ satisfy $`D(M_Q) \equiv 0 \pmod{2\cdot 3\cdot 5\cdots p_m}`$!) so that $`S_P`$ hits the exact target $`1/S_Q`$!
    - Specifically: choose a target small-prime pool $`P_0 = \{2, 3, 5, \dots, p_m\}`$ with $`\sum_{p \in P_0} 1/p`$ just BELOW $`1/S_Q`$. Impose $`D(M_Q) \equiv 0 \pmod{\prod_{p\in P_0} p}`$ — this is a linear/multilinear congruence on the last few primes $`q \in Q`$! Then the cofactor $`C = D(M_Q) / \prod_{p\in P_0} p`$ only needs to factor into primes whose reciprocal sum equals the tiny residual $`1/S_Q - \sum_{p\in P_0} 1/p`$! Test this systematically with FLINT/ECM on homelab!
- **NO / Proof Direction:**
  - Explore global obstructions on squarefree 2-cycles $`D(M_P) = M_Q, D(M_Q) = M_P`$:
    - Mod $`4`$, mod $`8`$, mod $`3`$, mod $`9`$, mod $`24`$ congruence restrictions on $`M_P, M_Q`$ and $`D(M_P), D(M_Q)`$ (generalizing the Dec 24 Palomar two-tail mod-4 exclusion!).
    - Notice $`M_P + M_Q`$ and $`M_P - M_Q`$ factorizations, and the fact that $`\frac{M_Q}{M_P} = \sum_{p\in P} \frac{1}{p} \le \log\log(\max P) + O(1)`$ tightly couples the bit-lengths of $`M_P`$ and $`M_Q`$ ($`\log M_Q = \log M_P + O(\log\log\log M_P)`$), while $`\sum_{p \in P} 1/p`$ and $`\sum_{q \in Q} 1/q`$ must be EXACT reciprocals!

---

## Target 3 — Erdős Problem #317 (Signed Unit-Fraction Sums vs $`c/2^n`$ and $`1/[1,\dots,n]`$)

- **URL:** `https://www.erdosproblems.com/317` · **Forum:** `https://www.erdosproblems.com/forum/thread/317`
- **Status:** `open` (`problems.yaml`, updated `2025-08-31`) · **Prize:** none · **OEIS:** none
- **Primary Sources:** `[ErGr80, p. 42]`
- **FormalConjectures Target:** `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/317.lean` (`erdos_317` and `erdos_317.variants.claim2`, both `@[category research open]`)

### Exact Statement
> **Part 1:** Is there some constant $`c > 0`$ such that for every $`n \geq 1`$ there exists some $`\delta_k \in \{-1, 0, 1\}`$ for $`1 \leq k \leq n`$ with

```math
0 < \left\lvert \sum_{1 \leq k \leq n} \frac{\delta_k}{k} \right\rvert < \frac{c}{2^n}?
```
**Part 2:** Is it true that for sufficiently large $`n`$, for any $`\delta_k \in \{-1, 0, 1\}`$,
```math
\left\lvert \sum_{1 \leq k \leq n} \frac{\delta_k}{k} \right\rvert > \frac{1}{[1, \ldots, n]}
```
whenever the left-hand side is not zero?

### Exact Complete-Resolution Checklist
- **Complete resolution of `#317` requires settling BOTH Part 1 AND Part 2** (each is a crisp yes/no question!).
- **Part 1:** Either prove $`\exists c > 0\ \forall n \ge 1`$ such a $`\delta`$ exists, OR prove $`\limsup_{n\to\infty} 2^n \min_{\delta \in \{-1,0,1\}^n, \Sigma \neq 0} |\sum \delta_k/k| = \infty`$ (disproving it for every $`c > 0`$).
- **Part 2:** Either prove $`\exists N_0\ \forall n \ge N_0\ \forall \delta \in \{-1,0,1\}^n`$, $`\sum_{k=1}^n \delta_k/k \neq \pm 1/L_n`$, OR construct infinitely many $`n`$ with $`\delta \in \{-1,0,1\}^n`$ achieving $`|\sum_{k=1}^n \delta_k/k| = 1/L_n`$. (Note: $`n = 4`$ achieves $`1/2 - 1/3 - 1/4 = -1/12 = -1/L_4`$; check all small $`n`$!)

### Live Openness & Prior-Art Audit (`2026-12-25 00:06 UTC`)
- **Audit Receipt:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_317.md`
- **Status across venues:** `erdosproblems.com/317` (`8` comments, `0` proof claims); `erdosledger.com/api/problems/317` (`open`, both parts open, `0` claims); `FormalConjectures/317.lean` (both `research open`); `solved-conjectures` (`0` hits); peer `neon-erdos-2412` (`0` hits); `HexagonMath` (`0` hits); `Palomar` (`0` hits!).
- **2026 Partial Prior Art:**
- Kovač & van Doorn (forum): pigeonhole on $`|Q_n| = \exp(n (\log\log\log n)^{1+o(1)}/\log n)`$ gives upper bound $`2^{-n (\log\log\log n)^{1+o(1)}/\log n}`$ for Part 1 (far weaker than $`c/2^n`$).
- Ao Yuan (`10.5281/zenodo.25419344` & `25562241`, 2026-12-19/23): *"LCM-Plateau Sparsity and Quadratic-Reciprocity Obstructions for Erdős–Graham Problem #317 (Part 2)"* — partial obstructions only, Part 2 remains open.
- Yi Yu (`10.5281/zenodo.25064445`): RH bound / computation to $`10^8`$.

### Concrete Attack Plan (Both Directions)
1. **Part 2 — Extraordinary $`p`$-adic Congruence Reduction (HIGHEST LEVERAGE!):**
- Let $`L_n = \mathop{\mathrm{lcm}}(1, \dots, n)`$. Equality $`\sum_{k=1}^n \delta_k \frac{L_n}{k} = \epsilon \in \{-1, +1\}`$ implies:
- **For EVERY prime $`p \in (n/2, n]`$:** $`p`$ divides $`L_n/k`$ for all $`k \neq p`$, so
```

       \delta_p \cdot \frac{L_n}{p} \equiv \epsilon \pmod{p} \implies \delta_p \in \{-1, 1\} \text{ and } L_n \equiv \pm p \pmod{p^2}!
       ```
     - **For EVERY prime power $`q^e > n/2`$ ($`e \ge 2`$):** $`q^e`$ divides ONLY $`k = q^e`$ in $`[1, n]`$, so reducing mod $`q`$ gives $`\delta_{q^e} \cdot (L_n / q^e) \equiv \epsilon \pmod{q}`$, hence $`L_n / q^e \equiv \pm 1 \pmod{q}`$!
     - **For EVERY prime $`p \in (n/3, n/2]`$:** ONLY $`k = p`$ and $`k = 2p`$ are divisible by $`p`$, so $`(2\delta_p + \delta_{2p}) \frac{L_n}{2p} \equiv \epsilon \pmod{p}`$ where $`2\delta_p + \delta_{2p} \in \{\pm 1, \pm 2, \pm 3\}`$!
     - **General $`p \in (n/(r+1), n/r]`$:** $`\left(\sum_{j=1}^r \frac{\delta_{jp}}{j}\right) \frac{L_n}{p} \equiv \epsilon \pmod p`$ — only $`(3^r - 1)/2`$ possible residue ratios!
   - **Computational & Theoretical Attack on Part 2:**
     - Note that the condition $`L_n / p \equiv \pm 1 \pmod p`$ for ALL $`p \in (n/2, n]`$ does NOT EVEN DEPEND ON $`\delta`$! Write $`L_n = B_n \cdot \prod_{n/2 < p \le n} p`$. For every $`n`$ where AT LEAST ONE prime $`p \in (n/2, n]`$ has $`L_n/p \not\equiv \pm 1 \pmod p`$, Part 2 holds **instantly**!
     - Check on homelab up to $`n = 10^6`$: what is the LAST $`n`$ where $`L_n/p \equiv \pm 1 \pmod p`$ holds for ALL $`p \in (n/2, n]`$? (Probably $`n \le 10`$!)
     - **Proof Strategy for Part 2:** Can you prove unconditionally that for all large $`n`$, it is IMPOSSIBLE that $`L_n/p \equiv \pm 1 \pmod p`$ for EVERY prime $`p \in (n/2, n]`$?!
       - Look at TWO consecutive primes $`p_1 < p_2`$ in $`(n/2, n]`$, or look at the product over all $`p \in (n/2, n]`$:
         Let $`M = \prod_{n/2 < p \le n} p`$ and $`B = L_n / M`$. Then $`B M / p \equiv \epsilon_p \pmod p`$ for every $`p \mid M`$.
         By CRT, notice that $`\sum_{p \mid M} \frac{1}{p} \equiv \frac{1}{M} \sum_{p \mid M} \frac{M}{p} \equiv \frac{1}{B M} \sum_{p \mid M} \epsilon_p`$? Even cleaner: multiply $`\frac{B M}{p} \equiv \epsilon_p \pmod p`$ by $`1`$ — wait: $`\sum_{p \mid M} \frac{\epsilon_p}{p} \equiv \frac{1}{B} \sum_{p \mid M} \frac{1}{p}`$? No: $`\frac{B M}{p} \equiv \epsilon_p \pmod p \implies \epsilon_p \cdot \frac{M}{p} \equiv B^{-1} (\frac{M}{p})^2 \pmod p`$!
         EVEN BETTER: **Giuga-type identity!** Multiply by $`\epsilon_p`$ and sum over $`p \mid M`$:

```math
B \sum_{p \mid M} \epsilon_p \frac{M}{p} \equiv \sum_{p \mid M} \epsilon_p^2 \equiv 1 \pmod{p} \quad \forall p \mid M!
```

         WAIT A SECOND! That means:

```math
B \sum_{p \mid M} \epsilon_p \frac{M}{p} \equiv 1 \pmod{M}!!
```

         **LOOK AT THE SIZE OF THE LEFT-HAND SIDE** vs $`M`$!
         Wait: $`|\sum_{p \mid M} \epsilon_p \frac{M}{p}| \le M \sum_{n/2 < p \le n} \frac{1}{p} \sim \frac{\log 2}{\log n} M`$, multiplied by $`B = e^{(1/2 + o(1))n}`$, whereas $`M = e^{(1/2 + o(1))n}`$!
         Wait: $`B`$ and $`M`$ have ALMOST THE EXACT SAME EXPONENTIAL SIZE $`e^{n/2}`$!!
         Look at $`B \cdot \frac{M}{p} \equiv \epsilon_p \pmod p`$ TOGETHER WITH primes $`q^e > n/2`$ ($`q^e \mid B`$!):
         Actually, even simpler: look at the **quadratic residue / Jacobi symbol** (Yuan Dec 2026) OR **comparing $`L_n`$ at $`n`$ vs $`n-1`$** when $`n`$ is NOT a prime power (plateau: $`L_n = L_{n-1}`$, wait: the condition $`L_n/p \equiv \pm 1 \pmod p`$ for $`p \in (n/2, n]`$ is an $`n`$-independent property of $`L_n`$, AND if $`p \in (n/2, n]`$ is prime, can you bound $`B \pmod M`$ using $`\log B \approx n/2`$ vs $`\log M \approx n/2`$? Wait: if $`B < M`$ — which happens WHENEVER $`\psi(n) - \theta(n) + \theta(n/2) < \theta(n) - \theta(n/2)`$, i.e., $`2\theta(n/2) + O(\sqrt{n}) < \theta(n)`$ — wait, $`\theta(n/2) \sim n/2`$ and $`\theta(n) - \theta(n/2) \sim n/2`$, so $`B`$ and $`M`$ are within $`e^{O(n/\log n)}`$ of each other! When $`B < M`$, $`B \sum \frac{\epsilon_p}{p} \in (-B, B) \subset (-M, M)`$, so $`B \sum_{p\mid M} \epsilon_p \frac{M}{p} \equiv 1 \pmod M`$ forces $`B \sum_{p\mid M} \frac{\epsilon_p}{p} = k + \frac{1}{M}`$ with $`|k| \le B \sum 1/p`$ — wait, if $`B < \frac{\log n}{2 \log 2}`$ no, $`B \approx e^{n/2}`$, so $`k`$ can still be large! Wait: what if you ONLY take a SUBSET $`S \subset (n/2, n]`$ of primes?! No, then $`B`$ grows by $`M/M_S`$!).
         What if you apply the EXACT SAME trick to **THE FULL SET OF PRIMES AND PRIME POWERS** $`> n/2`$? Then $`B' = L_{\lfloor n/2 \rfloor}`$ is MUCH SMALLER than $`M' = \prod_{q^e > n/2} q`$? Still $`e^{n/2}`$ vs $`e^{n/2}`$!
         **Wait:** What if we take $`M = \prod_{n/2 < p \le n} p`$ AND check when $`B \cdot M / p \equiv \pm 1 \pmod p`$ implies $`\prod_{p \in (n/2, n]} (B M / p) \equiv \pm 1 \pmod M`$? Look at $`p \in (n/2, n]`$ AND $`p \in (n/3, n/2]`$ TOGETHER — then the remaining cofactor $`B_3 = L_{\lfloor n/3 \rfloor}`$ has size **$`e^{n/3}`$**, while $`M_{1/3} = \prod_{n/3 < p \le n} p`$ has size **$`e^{2n/3} \gg B_3`$**!!
         **STOP AND CHECK THAT!**
         Let $`P_1 = \{p : n/2 < p \le n\}`$ and $`P_2 = \{p : n/3 < p \le n/2\}`$.
         For $`p \in P_1`$: $`L_n / p \equiv \epsilon_p \pmod p`$ with $`\epsilon_p \in \{\pm 1\}`$.
         For $`p \in P_2`$: $`L_n / (2p) \equiv c_p^{-1} \epsilon \pmod p`$ with $`c_p = 2\delta_p + \delta_{2p} \in \{\pm 1, \pm 2, \pm 3\}`$, so $`6 L_n / (2p) = 3 L_n / p \equiv a_p \pmod p`$ where $`a_p \in \{\pm 1, \pm 2, \pm 3, \pm 6\}`$ (bounded integer!).
         Now let $`M^* = \prod_{n/3 < p \le n} p \approx e^{2n/3}`$ and $`B^* = L_n / M^* \approx e^{n/3}`$!!
         Now **$`B^* \ll M^*`$** (in fact $`B^* \approx \sqrt{M^*}`$!!)!
         Look at the congruence for EVERY $`p \mid M^*`$:

```math
6 B^* \cdot \frac{M^*}{p} \equiv \alpha_p \pmod{p}, \qquad \alpha_p \in \{\pm 1, \pm 2, \pm 3, \pm 6\}!
```

         Multiply by $`\alpha_p^{-1} \cdot 6`$? Better: $`\alpha_p \mid 6`$, so let $`m_p = 6/\alpha_p \in \{\pm 1, \pm 2, \pm 3, \pm 6\}`$! Then:

```math
m_p \cdot B^* \cdot \frac{M^*}{p} \equiv 1 \pmod{p} \quad \forall p \mid M^*!!
```

         **SUM OVER ALL $`p \mid M^*`$:**

```math
B^* \sum_{p \mid M^*} m_p \frac{M^*}{p} \equiv 1 \pmod{M^*}!!
```

         WAIT A SECOND!! Divide by $`M^*`$!

```math
\left| B^* \sum_{p \mid M^*} \frac{m_p}{p} \right| \le 6 B^* \sum_{n/3 < p \le n} \frac{1}{p} \approx 6 (\log 3) \frac{B^*}{\log n} \approx e^{n/3} \ll M^* \approx e^{2n/3}!!
```

         Wait: $`B^* \sum m_p \frac{M^*}{p}`$ is an integer $`\equiv 1 \pmod{M^*}`$, so it is $`k M^* + 1`$, meaning $`|k| \le 6 B^* \sum 1/p \approx e^{n/3}`$ — WAIT: $`B^*`$ still multiplies $`1/p`$, NOT $`1/M^*`$! So $`B^* \sum \frac{m_p}{p} = k + \frac{1}{M^*}`$ IS an equation of the form:

```math
\left| B^* \sum_{p \mid M^*} \frac{m_p}{p} - k \right| = \frac{1}{M^*}!
```

         WAIT A SECOND!! **THE DENOMINATOR OF $`B^* \sum_{p\mid M^*} \frac{m_p}{p}`$ IS $`M^*`$!** So of course its distance to an integer can be $`1/M^*`$ — we literally just recovered the original signed sum $`\sum_{k=1}^n \delta_k / k = \pm 1/L_n`$!
         Still, that shows WHY Part 2 is genuinely deep — and points straight at **where the real obstruction hides**: the coefficients $`m_p \in \{\pm 1, \pm 2, \pm 3, \pm 6\}`$ are **constrained to be bounded** while $`L_n/p \equiv \pm 1 \pmod p`$ simultaneously across $`\sim n/(2\log n)`$ primes! Attacking this via **quadratic reciprocity / Jacobi symbols / large sieve / character sums** (pushing past Yuan Dec 2026) is super concrete!
2. **Part 1 — Attack Plan (Both Proof & Disproof):**
   - **Disproof direction (strongest heuristic!):** Woett noted $`|Q_n| = \exp(n(\log\log\log n)^{1+o(1)}/\log n) \ll 2^n`$. Wait: the set of differences $`Q_n - Q_n`$ has size $`\le |Q_n|^2 \ll 2^{o(n)}`$! That does NOT automatically bound $`\min_{q\neq q' \in Q_n} |q - q'|`$ from below, because denominators are up to $`L_n \approx e^n > 2^n`$ — UNLESS we can show via a $`p`$-adic / Baker / Mahler / height argument that $`Q_n - Q_n`$ has no elements in $`(0, c/2^n)`$? Wait: StijnC's computation up to $`n = 32`$ had $`F(32) = 4114`$, meaning $`\min = 4114 / L_{32} \approx 1.5 \times 10^{-6}`$, while $`1/2^{32} \approx 2.3 \times 10^{-10}`$ — **FOUR ORDERS OF MAGNITUDE LARGER THAN $`1/2^n`$!!**
   - **Action for solver:** Immediately extend StijnC's exact computation of $`\min_{>0} |\sum_{k=1}^n \delta_k/k|`$ to $`n = 50\text{–}80`$ via C + HiGHS/LLL/meet-in-the-middle on homelab! That will immediately reveal whether $`\min |\sum \delta_k/k|`$ tracks $`2^{-n}`$ or $`2^{-n/\log n}`$ and expose the structure of near-minimizers!

---

## Target 4 — Erdős Problem #699 (Erdős–Szekeres Binomial GCD Conjecture)

- **URL:** `https://www.erdosproblems.com/699` · **Forum:** `https://www.erdosproblems.com/forum/thread/699`
- **Status:** `falsifiable` (`problems.yaml`, updated `2025-08-31`) · **Prize:** none · **OEIS:** `A399402`
- **Primary Sources:** `[ErSz78]` (Erdős–Szekeres 1978), `[Gu04]` (Guy Problem B31)
- **FormalConjectures Target:** `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/699.lean` (`@[category research open]`, `theorem erdos_699 : ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j)`)

### Exact Statement
> Is it true that for every $`1 \leq i < j \leq n/2`$ there exists some prime $`p \geq i`$ such that

```math
p \mid \gcd\left(\binom{n}{i}, \binom{n}{j}\right)?
```

### Exact Complete-Resolution Checklist
- **To PROVE (YES):** Prove for **ALL** integers $`1 \le i < j \le n/2`$ that $`\gcd(\binom{n}{i}, \binom{n}{j})`$ has a prime factor $`p \ge i`$. (Note: must resolve **all** $`i \ge 1`$, including $`i = 3`$ and any finite exceptional range $`4 \le i \le I_0`$ — no undetermined finite set left unverified!)
- **To DISPROVE (NO):** Exhibit a single explicit triple $`(n, i, j)`$ with $`1 \le i < j \le n/2`$ such that every prime dividing $`\gcd(\binom{n}{i}, \binom{n}{j})`$ is $`< i`$. Trivially Lean-verifiable!

### Live Openness & Prior-Art Audit (`2026-12-25 00:06 UTC`)
- **Audit Receipt:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_699.md`
- **Status across venues:** `erdosproblems.com/699` (`9` comments, `2` proof claims — BOTH partial!); `erdosledger.com/api/problems/699` (`open`); `FormalConjectures/699.lean` (`erdos_699` is `research open`); `solved-conjectures` (`0` hits); peer `neon-erdos-2412` (`0` hits); `HexagonMath` (`0` hits).
- **2026 Partial Prior Art (CRITICAL — DO NOT DUPLICATE!):**
- Liam Price + GPT-5.6 (accepted partial proof, 2026-07-18): settles $`j \le \lfloor 3i/2 \rfloor`$ and $`n = 2j`$.
- Wouter van Doorn & Stefano Rocca (proof claim on forum): claims any counterexample has either **$`i = 3`$** OR lies in an **undetermined finite set** with $`4 \le i \le 1475`$.
- Paul J. Lee (`PALOMAR-2026-10-27-000020`; `10.5281/zenodo.25306666` & `25396613`, Dec 2026): Lean proof that every counterexample has $`n \le j^2`$, plus computational exclusion of all counterexamples with $`n \le 2.2 \times 10^{12}`$ and all with $`j \le 4 \times 10^9`$.
- Jonathan Agustin (`PALOMAR-2026-12-14-000063`, `zenodo.25121503`): sub-power, Farey, boundary, linear-ratio, and $`i=3`$ partial regimes.
- Trong Nhan Nguyen (`10.5281/zenodo.25486729`, 2026-12-21): conditional finiteness framework for $`i = 3`$.

### Concrete Attack Plan (Both Directions)
- **Fundamental Identity:** Let $`V_i(n)`$ be the $`\ge i`$-rough part of $`\binom{n}{i}`$ and $`U_i(n) = \binom{n}{i}/V_i(n)`$ the $`< i`$-smooth part. By $`\binom{n}{i}\binom{n-i}{j-i} = \binom{n}{j}\binom{j}{i}`$:
```

  \gcd\!\left(V_i(n), \binom{n}{j}\right) = 1 \implies V_i(n) \mid \binom{j}{i}.
  ```
  Also: (a) $`(n-i, n]`$ MUST be prime-free (any prime $`p \in (n-i, n]`$ has $`p > n/2 \ge j > i`$ and divides both $`\binom{n}{i}`$ and $`\binom{n}{j}`$); (b) by Kummer's theorem, $`U_i(n) \le n^{\pi(i-1)}`$, so $`n \le j^{i/(i-\pi(i-1))}`$.
- **Attack on the Cubic Case $`i = 3`$ (The Central Bottleneck!):**
  - For $`i = 3`$, `#699` asks: can $`\gcd(\binom{n}{3}, \binom{n}{j})`$ be a **power of $`2`$** for some $`3 < j \le n/2`$?
  - Here $`V_3(n) = \text{odd part of } \binom{n}{3} = \frac{\text{odd part of } n(n-1)(n-2)}{3}`$ (note $`3 \mid n(n-1)(n-2)`$ always, so $`3`$ is divided out once; any remaining factor of $`3`$ stays in $`V_3(n)`$!).
  - **Crucial Kummer characterization for $`i = 3`$:** $`\gcd(V_3(n), \binom{n}{j}) = 1`$ iff for EVERY odd prime $`p \mid V_3(n)`$, adding $`j + (n-j)`$ in base $`p`$ produces **ZERO carries** (i.e. $`d_r(j) \le d_r(n)`$ in EVERY base-$`p`$ digit!).
  - Look at the three consecutive integers $`n, n-1, n-2`$: at least ONE of $`n, n-2`$ is $`\equiv 2 \pmod 4`$, and $`n-1`$ or $`n,n-2`$ is odd. Let $`2^a \| n(n-1)(n-2)`$: then $`2^{a-1} \le n`$, so $`V_3(n) \ge \frac{n(n-1)(n-2)}{6 \cdot 2^{a-1}} \ge \frac{n^2}{6}`$ (tight when $`n = 2^a + r, r \in \{0, 1, 2\}`$!).
  - Meanwhile, $`V_3(n) \mid \binom{j}{3}`$ forces $`j(j-1)(j-2) = 6 t \cdot V_3(n)`$!
  - **Counterexample Hunt (C+GMP/FLINT on homelab):** Focus directly on the near-tight family $`n = 2^a + r`$ ($`r \in \{0,1,2\}`$, $`a \ge 41`$, pushing far beyond $`2.2 \times 10^{12}`$!) where $`V_3(n) \approx n^2/6`$ is minimal! For each $`n = 2^a + r`$, factor $`V_3(n)`$ (actually only $`(2^a \pm 1)(2^a \pm 2)/6`$ — easy to factor for $`a \le 120`$!), then enumerate $`j \in [2 \cdot V_3(n)^{1/3}, n/2]`$ with $`V_3(n) \mid \binom{j}{3}`$ via CRT over prime powers dividing $`V_3(n)`$ and test base-$`p`$ carry-freeness!
  - **Proof Direction for $`i = 3`$ & Full Problem:** Investigate if the zero-carry base-$`p`$ constraints for all $`p \mid V_3(n)`$ combined with $`V_3(n) \mid \binom{j}{3}`$ and $`j \le n/2`$ yield an unconditional impossibility (note: if $`p > j`$, then $`p \nmid \binom{j}{3}`$, so **EVERY prime factor of $`V_3(n)`$ must be $`\le j`$**, meaning all three of $`n, n-1, n-2`$ are $`j`$-smooth AND satisfy $`n \bmod p \ge j \bmod p`$ for every $`p \mid V_3(n)`$!). Also audit van Doorn–Rocca's $`i \ge 4`$ reduction so that if $`i = 3`$ falls, closing $`4 \le i \le 1475`$ gives a 100% COMPLETE solve!

---

## Target 5 — Erdős Problem #470 (Weird Numbers — **USD 10 Prize**)

- **URL:** `https://www.erdosproblems.com/470` · **Forum:** `https://www.erdosproblems.com/forum/thread/470`
- **Status:** `open` (`problems.yaml`, updated `2025-08-31`) · **Prize:** **USD 10** (Part i) · **OEIS:** `A006037`, `A002975`
- **Primary Sources:** `[BeEr74]` (Benkoski–Erdős 1974), `[Er77c, p. 47]`, `[ErGr80, p. 94]`, `[Gu04]` (Guy Problem B2)
- **FormalConjectures Target:** `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/470.lean` (`erdos_470.parts.i` and `erdos_470.parts.ii`, both `@[category research open]`)

### Exact Statement
> Call $`n`$ *weird* if $`\sigma(n) \geq 2n`$ and $`n`$ is not pseudoperfect, that is, it is not the sum of any set of its [proper] divisors.
> **Part (i) [USD 10]:** Are there any odd weird numbers?
> **Part (ii):** Are there infinitely many primitive weird numbers, i.e. those such that no proper divisor of $`n`$ is weird?

*(Note: $`\sigma(n) \ge 2n`$ vs $`\sigma(n) > 2n`$ is equivalent here since perfect numbers $`\sigma(n) = 2n`$ are trivially pseudoperfect via all proper divisors.)*

### Exact Complete-Resolution Checklist
- **Part (i):** Either exhibit an explicit odd integer $`n`$ with certified factorization, $`\sigma(n) > 2n`$, and an exact proof/certificate that no subset of proper divisors of $`n`$ sums to $`n`$ (equivalently no subset of divisors sums to the excess $`D = \sigma(n) - 2n`$!), OR prove no odd weird number exists.
- **Part (ii):** Prove unconditionally that there are infinitely many primitive weird numbers (OR disprove, though heuristically abundant!).
- **Full `#470` resolution** settles BOTH Part (i) and Part (ii). *(Note: an explicit verified odd weird number OR an unconditional proof of Part (ii) alone is also a famous standalone half-resolution — verify repo bar before promoting partial vs complete!)*

### Live Openness & Prior-Art Audit (`2026-12-25 00:06 UTC`)
- **Audit Receipt:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_470.md`
- **Status across venues:** `erdosproblems.com/470` (`2` comments, `0` proof claims); `erdosledger.com/api/problems/470` (`open`, BOTH parts explicitly `Open`); `FormalConjectures/470.lean` (both `parts.i` and `parts.ii` `research open`); `solved-conjectures` (`0` hits); peer `neon-erdos-2412` (`0` hits); `HexagonMath` (`0` hits).
- **2026 Partial Prior Art (INSPECTED DIRECTLY!):**
  - Fang (2022, `arXiv:2207.12906`): no odd weird numbers $`< 10^{21}`$; Liddy–Riedl (2018): $`\omega(n) \ge 6`$.
  - Adrian Tušar (`10.5281/zenodo.25050352`, 2026-12-10): odd weird numbers of excess $`5`$ must exceed $`10^{64}`$ and have $`\omega(n) \ge 8`$.
  - Yi Yu (`zenodo.24698768`, `24701728`, `24701742`, `24701772`, Dec 2026): prime-power block criteria and $`2^k pq`$ square-root excess bound.
  - **Adam Henriksson (`10.5281/zenodo.25440102`, 2026-12-20 — PDF directly inspected!):** *"Counting primitive weird numbers near twice a Mersenne number"*. Proves an exact iff criterion for $`2^k p q`$ with $`p = 2M-a, q = 2M+b`$ ($`M = 2^{k+1}-1`$, $`0 < a, b \le \sqrt{2M}`$): primitive weird iff $`a \ge b`$ and $`a(a+b+2) < 2M`$. **Conditional on RH + zeta ratios conjecture!** Part (ii) remains 100% UNCONDITIONALLY OPEN!

### Concrete Attack Plan (Both Directions)
1. **Part (ii) — Unconditional Proof via Dense-Base / Multi-Prime Families (BREAKTHROUGH ANGLE!):**
   - **Why Melfi (2015) and Henriksson (Dec 2026) got stuck at conditional prime gaps:** They fixed $`n = 2^k p q`$, where $`M = 2^{k+1}-1`$ varies ONLY over sparse powers of $`2`$, forcing primes $`p, q`$ in $`[2M - \sqrt{2M}, 2M + \sqrt{2M}]`$ (width $`\sim X^{0.5}`$, below Baker–Harman–Pintz's unconditional $`X^{0.525}`$!).
   - **Idea A (Dense base $`m`$ + Huxley/Selberg almost-all short-interval primes!):** Replace $`2^k`$ by a **dense family** of deficient integers $`m`$ (e.g., $`m = 2^k r`$ with prime $`r \in (M, 2M)`$, or composite near-perfect bases $`m`$ whose divisor subset sums have a clean gap!). For $`m`$ varying over $`\gg X / \log X`$ values, **almost-all short-interval prime theorems** (Selberg / Huxley: $`[x, x + x^{1/6+\epsilon}]`$ contains $`\sim x^{1/6+\epsilon}/\log x`$ primes for almost all $`x \in [X, 2X]`$!) guarantee infinitely many $`m`$ with primes $`p, q`$ right inside the $`\sqrt{M_{\text{eff}}}`$ window! Check carefully whether the subset-sum-non-representability condition $`D \notin \mathop{\mathrm{SubSums}}(m)`$ holds in a gap of $`m`$ (e.g. $`D \in (\sigma(m_0), r)`$ or a Kravitz-style $`2^k m_1 p q`$ with $`\sigma(m_1) < \dots`$).
   - **Idea B (3-prime family $`n = 2^k p_1 p_2 p_3`$ near $`3M`$):** Writing $`p_i = 3M + x_i`$ with $`s_1 = x_1+x_2+x_3 = 2r`$, $`s_2 = \frac{1}{2}(s_1^2 - \sum x_i^2)`$ gives

```math
D = M^2(9 - 6r) + M\!\left(\sum x_i^2 - 4r^2 + 2r + 1\right) - x_1 x_2 x_3.
```

     With $`r \approx M^{0.1}`$, the required offsets $`|x_i| \approx M^{0.6}`$ exceed **both Baker–Harman–Pintz ($`0.525`$) AND Matomäki–Shao ($`0.55`$) short-interval Vinogradov three-primes** unconditionally! Check whether $`D`$ can be trapped in a divisor subset-sum gap of $`2^k p_1 p_2 p_3`$ (or $`2^k p_1 p_2 \cdots p_t`$ for fixed $`t \ge 3`$)!
2. **Part (i) — Targeted Odd Weird Number Construction (Homelab C + GMP/FLINT):**
   - Do **NOT** brute-force consecutive odd numbers (already dead to $`10^{21}`$).
   - Instead, **engineer** an odd weird number $`n = m \cdot q`$ (or $`n = m \cdot p \cdot q`$ with $`\omega(n) \in \{7, 8, 9, 10\}`$):
     1. Construct an odd **deficient** core $`m = 3^{e_1} 5^{e_2} \cdots p_s^{e_s}`$ with $`\frac{\sigma(m)}{m} = 2 - \epsilon`$ ($`\epsilon > 0`$ tiny, say $`10^{-5}`$ to $`10^{-3}`$) whose divisor subset sums leave an **explicit large gap** $`(G_1, G_2)`$ (e.g. pick $`m`$ with a jump between the largest small-prime product and a medium prime $`p_s`$!).
     2. Choose a prime $`q`$ (or pair $`p, q`$) just below the abundancy threshold $`\sigma(m)/\Delta`$ ($`\Delta = 2m - \sigma(m)`$) so that $`D = \sigma(mq) - 2mq = \sigma(m) - \Delta q > 0`$ is **small and lands strictly inside the subset-sum gap $`(G_1, G_2)`$** (and note: if $`D < q`$, NO divisor divisible by $`q`$ can ever participate in a subset sum for $`D`$, so weirdness of $`m q`$ reduces PURELY to checking $`D \notin \mathop{\mathrm{SubSums}}(m)`$, which takes microseconds in a C bitset DP!).
     3. Avoid excess $`D = 5`$ (Tušar's barrier) — target odd excesses $`D \in [7, 10^5]`$ falling in a genuine gap of $`\mathop{\mathrm{SubSums}}(m)`$!

---

## Target 6 — Erdős Problem #893 (Ratio $`f(2n)/f(n)`$ for $`f(n) = \sum_{k=1}^n \tau(2^k - 1)`$)

- **URL:** `https://www.erdosproblems.com/893` · **Forum:** `https://www.erdosproblems.com/forum/thread/893`
- **Status:** `open` (`problems.yaml`, updated `2025-08-31`) · **Prize:** none · **OEIS:** `A046801`, `A401468`
- **Primary Sources:** `[Er98]`
- **FormalConjectures Target:** `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/893.lean` (`@[category research open]`, `theorem erdos_893 : Tendsto (fun n : ℕ => (f (2 * n) : ℝ) / (f n : ℝ)) atTop atTop`)

### Exact Statement
> If $`\tau(n)`$ counts the divisors of $`n`$ then let

```math
f(n) = \sum_{1 \leq k \leq n} \tau(2^k - 1).
```
Does $`f(2n)/f(n)`$ tend to a limit?

*(Kovač and Luca `[KoLu25]` proved $`\limsup_{n\to\infty} f(2n)/f(n) = \infty`$, so no finite limit exists. The exact remaining question is whether $`\lim_{n\to\infty} f(2n)/f(n) = \infty`$, or equivalently whether $`\liminf_{n\to\infty} f(2n)/f(n) < \infty`$.)*

### Exact Complete-Resolution Checklist
- **To PROVE `lim = ∞`:** Show that for every $`C > 0`$ there exists $`N_0(C)`$ such that for all $`n \ge N_0(C)`$, $`f(2n) \ge C \cdot f(n)`$.
- **To DISPROVE `lim = ∞` (answering NO to limit in $`[0, \infty]`$):** Show $`\liminf_{n\to\infty} f(2n)/f(n) < \infty`$ (i.e. construct an infinite sequence $`n_j \to \infty`$ with $`f(2n_j) \le C f(n_j)`$).

### Live Openness & Prior-Art Audit (`2026-12-25 00:07 UTC`)
- **Audit Receipt:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_893.md`
- **Status across venues:** `erdosproblems.com/893` (`0` comments, `0` proof claims); `erdosledger.com/api/problems/893` (`open`); `FormalConjectures/893.lean` (`erdos_893` is `research open`; `variants.unbounded` formalized in `PALOMAR-2026-12-04-000035`); `solved-conjectures` (`0` hits); peer `neon-erdos-2412` (`0` hits); `HexagonMath` (`0` hits); DataCite (`0` genuine math hits on `#893`).

### Concrete Attack Plan (Both Directions)
- **Exact Weighted-Average Lower Bound (Core Tool):**
Since $`2k \le 2n`$ for every $`1 \le k \le n`$ and $`\gcd(2^k - 1, 2^k + 1) = 1`$,
```

  f(2n) \ge \sum_{k=1}^n \tau(2^{2k} - 1) = \sum_{k=1}^n \tau(2^k - 1)\,\tau(2^k + 1).
  ```
  Furthermore, for $`k \le 2n/3`$, we ALSO have $`3k \le 2n`$ with $`\tau(2^{3k} - 1) \ge \frac{1}{2}\tau(2^k-1)\tau(2^{2k}+2^k+1)`$, and similarly for $`pk \le 2n`$ for every small prime $`p`$!
  Write $`k = 2^r m`$ with $`m`$ odd. By Zsigmondy's theorem:
  - $`2^k + 1 = \prod_{d \mid m} \Phi_{2^{r+1} d}(2)`$ has at least $`\tau(m) - 1`$ distinct primitive prime factors, so **$`\tau(2^k + 1) \ge 2^{\tau(m) - 1}`$**!
  - Similarly, for $`k \le 2n/3`$, $`\tau(2^{2k} + 2^k + 1) \ge 2^{\tau(k') - O(1)}`$ where $`k'`$ is the $`3`$-free part of $`k`$!
  - **Consequence:** Every $`k \in [1, n]`$ with $`\tau(m) > \log_2(2C) + 1`$ contributes a factor $`\ge 2C`$ inside $`f(2n)`$!
  - **The Sole Remaining Enemy:** Integers $`k = 2^r m \in (2n/3, n]`$ with **bounded odd divisor count $`\tau(m) \le K`$** (e.g., $`k = 2^r`$ or $`k = 2^r p`$) whose $`\tau(2^k - 1)`$ dominates $`f(n)`$ while $`\tau(2^k + 1)`$ stays $`\le C`$!
- **Proof Direction (`lim = ∞`):**
  1. Study Kovač–Luca `[KoLu25]` (`arXiv`) carefully first so we don't repeat what they already did.
  2. Can we bound $`\tau(2^k - 1)`$ for $`k = 2^r m`$ ($`\tau(m) \le K`$) ABOVE by $`o(\max_{j \le 2n} \tau(2^j - 1))`$? Watch out: the trivial divisor bound $`\tau(N) \le 2^{(1+o(1))\log N / \log\log N}`$ gives $`\tau(2^k - 1) \le 2^{(1+o(1)) k / \log k}`$, whereas the guaranteed Zsigmondy lower bound for highly composite $`j \le 2n`$ is only $`2^{2^{(1+o(1)) \log n / \log\log n}} \ll 2^{n / \log n}`$!
  3. **Key question:** Can one prove a sharper upper bound on $`\tau(2^k - 1)`$ when $`k = 2^r m`$ has $`\tau(m) \le K`$? Notice that EVERY prime factor $`p`$ of $`\Phi_d(2)`$ satisfies $`p \equiv 1 \pmod d`$ (unless $`p \mid d`$), so for large $`d \mid k`$, prime factors of $`\Phi_d(2)`$ are $`\ge d + 1`$, giving $`\omega(\Phi_d(2)) \le \frac{\phi(d)\log 2}{\log d}`$ — STILL $`\sim k/\log k`$ when $`d = k`$! However, $`\tau(\Phi_d(2))`$ only beats $`2^{2^{\log n/\log\log n}}`$ if $`\Phi_d(2)`$ is extraordinarily smooth in the progression $`1 \pmod d`$! Check via Brun–Titchmarsh / Bombieri–Vinogradov / Erdős–Pomerance bounds whether $`\max_{k \in (2n/3, n], \tau(m) \le K} \tau(2^k - 1)`$ can be controlled against $`\sum_{j \le 2n} \tau(2^j - 1)`$, OR whether comparing $`f(2n)`$ with $`f(n)`$ using **multiple dilates** $`2k, 3k, 5k`$ fails only when $`k > 2n/3`$!
- **Computational Exploration (Homelab):** Compute $`f(2n)/f(n)`$ and identify the dominant term $`\arg\max_{k \le n} \tau(2^k - 1)`$ for $`n \le 1000`$ (using known Cunningham tables / FLINT factoring of $`2^k - 1`$) to see if the dominant term EVER has small $`\tau(m)`$!

---

## Target 7 — Erdős Problem #891 (Erdős–Selfridge Consecutive Integers with $`> k`$ Distinct Prime Factors)

- **URL:** `https://www.erdosproblems.com/891` · **Forum:** `https://www.erdosproblems.com/forum/thread/891`
- **Status:** `open` (`problems.yaml`, updated `2025-08-31`) · **Prize:** none · **OEIS:** none (cf. `A064709` for $`k=2`$)
- **Primary Sources:** `[ErSe67, p. 430]`
- **FormalConjectures Target:** `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/891.lean` (`@[category research open]`, `theorem erdos_891` and `erdos_891.variants.case_k_2`)

### Exact Statement
> Let $`2 = p_1 < p_2 < \cdots`$ be the primes and $`k \geq 2`$. Is it true that, for all sufficiently large $`n`$, there must exist an integer in $`[n, n + p_1 \cdots p_k)`$ with $`> k`$ many distinct prime factors?

### Exact Complete-Resolution Checklist
- **To PROVE (YES):** Prove for **EVERY** $`k \ge 2`$ that $`\exists N_0(k)\ \forall n \ge N_0(k)\ \exists m \in [n, n + p_1\cdots p_k)`$ with $`\omega(m) > k`$.
- **To DISPROVE (NO):** Find a single $`k \ge 2`$ for which there exist infinitely many $`n`$ such that every $`m \in [n, n + p_1\cdots p_k)`$ satisfies $`\omega(m) \le k`$. *(Note: Weisenberg showed Dickson's conjecture disproves $`p_1\cdots p_k - 1`$, NOT $`p_1\cdots p_k`$!)*

### Live Openness & Prior-Art Audit (`2026-12-25 00:07 UTC`)
- **Audit Receipt:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_891.md`
- **Status across venues:** `erdosproblems.com/891` (`3` comments, `0` proof claims); `erdosledger.com/api/problems/891` (`open`, `0` claims); `FormalConjectures/891.lean` (`erdos_891` and `case_k_2` both `research open`); `solved-conjectures` (`0` hits); peer `neon-erdos-2412` (`0` hits); `HexagonMath` (`0` hits).
- **2026 Partial Prior Art:**
  - `PALOMAR-2026-11-28-000061`: formalizes Weisenberg's conditional sharpness (`p_1···p_k - 1` under Dickson).
  - Yi Yu (`10.5281/zenodo.24739115`, `24767402`, Dec 2026): necessary exponent/residue restrictions on large bad 6-, 8-, 9-term runs for $`k = 2`$.

### Concrete Attack Plan (Both Directions)
- **Structural Reduction (`k = 2` and general `k`):**
  - Any interval $`[n, n + P_k)`$ ($`P_k = p_1\cdots p_k`$) contains a **unique multiple $`r`$ of $`P_k`$**.
  - If $`\omega(m) \le k`$ for all $`m \in [n, n+P_k)`$, then $`r`$ MUST be a $`p_k`$-smooth integer divisible by all of $`p_1, \dots, p_k`$: $`r = p_1^{e_1}\cdots p_k^{e_k}`$ ($`e_i \ge 1`$).
  - **Key $`S`$-Unit Elimination:** Look at EVERY prime $`q \in (p_k, P_k]`$ (e.g., for $`k=2`$: $`q = 5`$; for $`k=3`$: $`q \in \{7, 11, 13, 17, 19, 23, 29\}`$!).
    - For $`k = 2`$: there is at least one multiple $`x`$ of $`5`$ in $`[n, n+6)`$. If $`2 \mid x`$ or $`3 \mid x`$, then $`x = 2^u 5^v`$ or $`3^u 5^v`$, so $`|2^a 3^b - 2^u 5^v| \le 5`$ or $`|2^a 3^b - 3^u 5^v| \le 5`$ — which has **ONLY FINITELY MANY SOLUTIONS** by Mahler / Baker / $`S`$-unit theorem! Hence for all large $`n`$, EVERY multiple of $`5`$ in $`[n, n+6)`$ MUST be coprime to $`6`$ (forcing $`r \equiv \pm 1 \pmod 5`$ and blocking the shift window!).
    - **WAIT — CHECK GENERAL $`k \ge 3`$!!** As $`k`$ grows, $`P_k = p_1\cdots p_k \approx e^{p_k}`$, while the number of integers coprime to $`P_k`$ in $`[n, n+P_k)`$ is $`\phi(P_k)`$, AND any integer $`m \in [n, n+P_k)`$ divisible by a prime $`q > p_k`$ AND by $`k`$ primes $`\le p_k`$ has $`\omega(m) \ge k + 1`$ ALREADY! Wait: for $`m`$ divisible by $`k - 1`$ primes $`\le p_k`$ AND by $`q > p_k`$: it must be $`q^e \cdot \prod_{i \in S} p_i^{f_i}`$ ($`|S| = k - 1`$) — STILL an $`S`$-unit equation if $`q \le P_k`$ is fixed!!
    - **CHECK THIS FOR $`k = 3`$ ($`P_3 = 30`$)!!** In $`[n, n+30)`$, there is a multiple of $`30`$: $`r = 2^a 3^b 5^c`$. Inside $`[n, n+30)`$, there are multiples of $`6`$, $`10`$, $`15`$ at $`r \pm 6, r \pm 10, r \pm 12, r \pm 15, \dots`$ — AND EVERY prime $`q \in \{7, 11, 13, 17, 19, 23, 29\}`$ divides at least one element of $`[n, n+30)`$! Can you check by a fast SAT/CP-SAT covering analysis on homelab whether for SOME $`k \ge 3`$ (or even $`k = 2`$?) there is a pure finite-modulus contradiction forcing an $`S`$-unit collision for EVERY residue class of $`r \pmod{\prod_{p_k < q \le P_k} q}`$?! (Wait: check $`k = 2`$: $`q = 5`$ leaves $`r \equiv \pm 1 \pmod 5`$, $`q = 7`$ leaves $`r \equiv \pm 1, \pm 3 \pmod 7`$ — not empty! Check $`k = 3, 4`$: for $`k=3`$, $`r \pmod 7`$ has 6 nonzero classes; multiples of $`6, 10, 15`$ hit many shifts mod 7 — test if $`r \pmod 7, 11, 13, 17, 19, 23, 29`$ EVER becomes empty for $`k \ge 3`$!)
- **Honest Caution:** For $`k = 2`$, eliminating the surviving shift classes ($`r = 2^a 3^b`$ with $`r-2=2q_1, r-1=5q_2, r+1=q_3, r+2=2q_4, r+3=3q_5`$) runs into exponential-prime barriers (like Mersenne primes $`3\cdot 2^p - 3 = 3(2^p-1)`$) unless a completely new congruence or $`S`$-unit trick appears! Test $`k = 2`$ & $`k = 3`$ modular feasibility FIRST on homelab before committing deeply.

---

## Target 8 — Erdős Problem #828 (Graham's Totient Divisibility Conjecture)

- **URL:** `https://www.erdosproblems.com/828` · **Forum:** `https://www.erdosproblems.com/forum/thread/828`
- **Status:** `open` (`problems.yaml`, updated `2025-08-31`) · **Prize:** none · **OEIS:** none (cf. `A050474` for $`a = 1`$)
- **Primary Sources:** `[Er83]`, `[Gu04]` (Guy Problem B37)
- **FormalConjectures Target:** `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/828.lean` (`@[category research open]`, `theorem erdos_828 : ∀ a : ℤ, Set.Infinite {n : ℕ | ↑(φ n) ∣ n + a}`)

### Exact Statement
> Is it true that, for any $`a \in \mathbb{Z}`$, there are infinitely many $`n`$ such that

```math
\phi(n) \mid n + a?
```

### Exact Complete-Resolution Checklist
- **To DISPROVE (NO — primary realistic complete-solve route!):** Exhibit a single explicit integer $`a \in \mathbb{Z}`$ and prove that $`\{n \in \mathbb{N} : \phi(n) \mid n + a\}`$ is **finite**!
- **To PROVE (YES):** Prove for **every** $`a \in \mathbb{Z}`$ that infinitely many $`n \ge 1`$ satisfy $`\phi(n) \mid n + a`$. (Reduces to odd $`a`$ via adamdeli's remark: if $`b`$ is odd and $`n > 2`$ satisfies $`\phi(n) \mid n + b`$, then $`n`$ is odd and $`\phi(2^r n) \mid 2^r n + 2^r b`$ for every $`r \ge 1`$ — note that still requires infinitely many odd $`n`$ for each odd $`b`$!)

### Live Openness & Prior-Art Audit (`2026-12-25 00:07 UTC`)
- **Audit Receipt:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_828.md`
- **Status across venues:** `erdosproblems.com/828` (`2` comments, `0` proof claims); `erdosledger.com/api/problems/828` (`open`, `0` claims); `FormalConjectures/828.lean` (`erdos_828` is `research open`); `solved-conjectures` (`0` hits); peer `neon-erdos-2412` (`0` hits); `HexagonMath` (`0` hits); `Palomar` (`0` relevant hits).
- **2026 Partial Prior Art:**
- Yi Yu (`10.5281/zenodo.24706237`, `24702029`, `24738449`, `24738455`, Dec 2026): classification of bounded-$`\omega(n)`$ small-shift regimes.
- Idriss Olivier (`10.13140/rg.2.2.10269.27360`, 2026-05-27): partial results on `#828`.

### Concrete Attack Plan (Both Directions)
1. **Structural Obstruction for $`a > 0`$:**
- For $`a \le 0`$ of the form $`a = -2^u 3^v`$ ($`u \ge 1, v \ge 0`$), $`n = 2^u 3^v p`$ gives infinitely many solutions for all primes $`p > 3`$! (And $`a = -1`$ has all primes $`p`$, $`a = 0`$ has $`2^u 3^v`$.)
- **CRITICAL ASYMMETRY FOR $`a > 0`$:** Write $`m \phi(n) = n + a`$. If ANY divisor $`d \mid n`$ satisfies $`m \phi(d) \le d`$, then $`\frac{\phi(n)}{n} \le \frac{\phi(d)}{d} \le \frac{1}{m}`$, so $`m\phi(n) \le n < n + a`$, **IMPOSSIBLE!**
- Consequently, for EVERY $`a > 0`$:
1. $`\frac{n}{\phi(n)} < m`$ strictly, yet $`\frac{n}{\phi(n)} = m - \frac{a}{\phi(n)} \to m^-`$ as $`n \to \infty`$!
2. For every fixed $`k = \omega(n)`$, only **finitely many** solutions exist! So any infinite family for $`a > 0`$ MUST have $`\omega(n) \to \infty`$!
3. For odd $`a > 0`$ and $`n > 2`$: $`n`$ is ODD, $`2^{\omega(n)} \mid \phi(n) \mid n + a`$, and $`v_2(n + a) \ge \sum_{p \mid n} v_2(p - 1) \ge \omega(n)`$!
2. **Disproof Direction (Hunt an Obstructed Odd $`a`$!):**
- Run a fast C+GMP/FLINT census on homelab for all odd $`a \in [-500, +500]`$ counting all solutions $`n \le 10^9`$ (plus prime-factor-tree backtracking for $`\omega(n) \le 8`$)!
- Look for odd shifts $`a`$ (positive or negative, e.g., $`a \equiv 1, 3, 5, 7 \pmod 8`$, or $`a = -5, -7, +3, +5, +11, \dots`$) that have **remarkably few** (or zero $`> 2`$) solutions, and test if a **covering-system / quadratic-reciprocity / $`p`$-adic valuation obstruction** kills all solutions for some carefully constructed odd $`a`$ (e.g. $`a`$ divisible by specific small primes or chosen via CRT modulo $`2^r 3^s 5^t \cdots`$)!
3. **Proof Direction (Honest Caution):** Proving YES for $`a = +1`$ already runs into Fermat-prime-like sparsity (only 32 products of Fermat primes known; no non-Fermat-product infinite family known), and proving YES for $`a = -5`$ (not of the form $`-2^u 3^v`$) has no known parametric family either. Thus the **disproof route** (finding an obstructed $`a`$) is by far the highest-probability path to a COMPLETE solve!

---

## Target 9 — Erdős Problem #688 (Prime Congruence Covering Threshold $`\epsilon_n = o(1)`$?)

- **URL:** `https://www.erdosproblems.com/688` · **Forum:** `https://www.erdosproblems.com/forum/thread/688`
- **Status:** `open` (`problems.yaml`, updated `2025-08-31`) · **Prize:** none · **OEIS:** none
- **Primary Sources:** `[Er79d]`, `[Er80, p. 106]`
- **FormalConjectures Target:** `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/688.lean` (`erdos_688.parts.i` and `erdos_688.parts.ii`, both `@[category research open]`)

### Exact Statement
Define $`\epsilon_n`$ to be maximal such that there exists some choice of congruence class $`a_p`$ for all primes $`n^{\epsilon_n} < p \leq n`$ such that every integer in $`[1, n]`$ satisfies at least one of the congruences $`\equiv a_p \pmod{p}`$. Estimate $`\epsilon_n`$ — in particular, is it true that $`\epsilon_n = o(1)`$?

### Exact Complete-Resolution Checklist
- **Part (ii) (Sharp Yes/No):** Prove $`\lim_{n\to\infty} \epsilon_n = 0`$ OR prove $`\limsup_{n\to\infty} \epsilon_n > 0`$ (or $`\liminf > 0`$).
- **Part (i) (Asymptotic/Estimate):** Obtain tight matching upper and lower bounds (ideally determining the true order of $`\epsilon_n`$ — note that if $`\epsilon_n = \Theta(1)`$ is proved, BOTH parts are resolved!).

### Live Openness & Prior-Art Audit (`2026-12-25 00:08 UTC`)
- **Audit Receipt:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_688.md`
- **Status across venues:** `erdosproblems.com/688` (`0` comments, `0` proof claims); `erdosledger.com/api/problems/688` (`open`, `0` claims); `FormalConjectures/688.lean` (`parts.i` & `parts.ii` `research open`; `PALOMAR-2026-12-05-000041` ONLY formalizes Erdős's known $`\gg \frac{\log\log\log n}{\log\log n}`$ bound); `solved-conjectures` (`0` hits); peer `neon-erdos-2412` (`0` hits); `HexagonMath` (`0` hits); DataCite (`0` genuine `#688` hits!).

### Concrete Attack Plan (Both Directions)
- **Baseline Bounds:**
- Trivial union bound: $`\sum_{n^\epsilon < p \le n} (\lfloor n/p \rfloor + 1) = n (\log(1/\epsilon) + o(1)) + \pi(n) \ge n`$ requires **$`\epsilon_n \le e^{-1} + o(1) \approx 0.3679`$**.
- Erdős lower bound: $`\epsilon_n \gg \frac{\log\log\log n}{\log\log n}`$ (from large-prime-gap / Jacobsthal-style sieving).
- Note: Proving $`\epsilon_n \ge c > 0`$ would ALSO immediately prove the Erdős–Ruzsa conjecture (`#1200`)!
- **Proof Direction (`ε_n = o(1)`):**
- Suppose primes $`p \in (n^\epsilon, n]`$ ($`\epsilon > 0`$ fixed) cover $`[1, n]`$ via $`a_p \pmod p`$. Notice EVERY prime $`p > n/2`$ hits at most $`2`$ elements of $`[1, n]`$ (and $`p \in (n/2, n]`$ has $`\sum_{p > n/2} 2 \sim 2n/\log n = o(n)`$ total coverage!).
- More generally, ALL primes $`p > n / \log\log n`$ together cover at most $`O(n \log\log\log n / \log n) = o(n)`$ integers in $`[1, n]`$!
- Hence the primes in $`(n^\epsilon, n / \log\log n]`$ MUST cover $`(1 - o(1)) n`$ elements of $`[1, n]`$ — **which is ONLY possible if the arithmetic progressions $`a_p \pmod p`$ are ALMOST PAIRWISE DISJOINT on $`[1, n]`$** (since $`\sum_{n^\epsilon < p \le n} 1/p \approx \log(1/\epsilon)`$ is $`O(1)`$)!
- **KEY WEAPON — Second-Moment / Large-Sieve / Turán-Kubilius Overlap Bound!** For ANY choice of residue classes $`a_p \pmod p`$ ($`p \in (n^\epsilon, n/\log\log n]`$), can you lower-bound the **pairwise overlap** $`\sum_{p < q} |A_p \cap A_q|`$ or the **number of uncovered elements** using the Large Sieve / Selberg sieve / Ruzsa's `#1200` lower bound? Wait: in `[ErRu80]` Erdős–Ruzsa proved that for any $`C > 0`$ there is a set of primes with $`\sum 1/p \le C`$ covering $`\gg_C n`$ elements, NOT $`(1-o(1))n`$! Look closely at the overlap of progressions $`a_p \pmod p`$ for $`p \in (n^\epsilon, n^{1/2})`$: every pair $`p, q \le n^{1/2-\delta}`$ MUST intersect $`\approx n/(pq)`$ times in $`[1, n]`$ by CRT!!
- **STOP AND CHECK THAT!**
For $`p, q \in (n^\epsilon, n^{1/2 - \delta})`$: $`pq < n^{1 - 2\delta} \ll n`$, so $`|A_p \cap A_q| = \frac{n}{pq} + O(1)`$ **NO MATTER HOW ADVERSARIALLY $`a_p, a_q`$ ARE CHOSEN!!**
In fact, by the **Fundamental Lemma of the Combinatorial Sieve** (since the moduli $`p \in (n^\epsilon, n^{1/2-\delta}]`$ are primes and their products up to $`n^{1-\delta}`$ are equidistributed in $`[1, n]`$!), the number of elements in $`[1, n]`$ NOT covered by ANY prime $`p \in (n^\epsilon, n^{\eta}]`$ (for small $`\eta`$ vs $`1/2`$) is ALWAYS $`\sim n \prod_{n^\epsilon < p \le n^\eta}(1 - 1/p) \sim \frac{\epsilon}{\eta} n`$ — **UNIFORMLY OVER ALL CHOICES OF $`a_p`$!!**
- Wait: what about the remaining primes $`p \in (n^{\eta}, n]`$? Their total coverage capacity is AT MOST $`\sum_{n^\eta < p \le n} \lceil n/p \rceil \approx n \log(1/\eta) + o(n)`$!
- Take $`\eta = 1/2`$? No, for the sieve to control the number of uncovered elements in $`[1, n]`$ up to $`p \le n^\eta`$, the Brun / Selberg **lower-bound sieve** (with sifting limit $`\beta = 2`$ for linear sieve, distribution level $`D = n^{1-\delta}`$) gives a POSITIVE lower bound on the uncovered set whenever $`z = n^\eta < D^{1/2} = n^{1/2-\delta}`$ (i.e. $`\eta < 1/2`$ — in fact, for ANY $`\eta < 1/2`$, the linear sieve lower bound is $`\ge c(\eta) \cdot n \cdot \frac{\epsilon}{\eta}`$? Wait: the linear sieve gives $`S(\mathcal{A}, \mathcal{P}, z) \ge X V(z) (f(s) - o(1))`$ where $`s = \frac{\log D}{\log z} = \frac{1}{\eta}`$ and $`f(s) > 0`$ for $`s > 2`$, i.e. $`\eta < 1/2`$, AND $`V(z) = \prod_{n^\epsilon < p \le n^\eta}(1 - 1/p) \approx \frac{\epsilon}{\eta}`$!).
- **HOLD EVERYTHING — CHECK THE NUMBERS!**
- For $`\eta = 0.49`$ ($`s \approx 2.04`$): linear sieve leaves AT LEAST $`f(2.04) \cdot \frac{\epsilon}{0.49} n`$ elements uncovered by $`(n^\epsilon, n^{0.49}]`$, while the remaining primes $`(n^{0.49}, n]`$ can cover AT MOST $`n \log(1/0.49) \approx 0.713 n`$ elements — wait: $`0.713 n > \frac{\epsilon}{0.49} n`$ whenever $`\epsilon`$ is small!
- What about choosing $`\eta`$ close to $`1`$? You can't use linear sieve past $`z = n^{1/2}`$ because $`p q > n`$!
- **AHA!** That immediately shows BOTH why $`\epsilon_n \le 1/e`$ is trivial AND what the exact barrier is: primes in $`(n^{1/2}, n]`$ have total $`\sum 1/p = \log 2 \approx 0.693 < 1`$!! Wait: if you can prove that primes in $`(n^\epsilon, n^{1/2}]`$ ALWAYS leave $`> (\log 2) n`$ elements uncovered (WAIT: for $`\epsilon`$ close to $`1/2`$, say $`\epsilon = 0.35`$, $`V(n^{1/2}) = \epsilon / 0.5 = 0.70 > \log 2 = 0.693`$!! Wait: $`f(s) < 1`$ near $`s = 2`$, so we need $`s`$ slightly larger, say $`\eta = 0.25`$ where $`f(4) \approx 0.99`$, then $`\sum_{n^{0.25} < p \le n} 1/p = \log 4 = 1.386 > 1`$!).
- **COMPUTATIONAL TEST ON HOMELAB:** Run exact HiGHS MILP / CP-SAT on $`[1, n]`$ for $`n \le 2000`$ to compute exact $`\epsilon_n`$ and see the extremal covering structure (`a_p` choices) — that will immediately show whether $`\epsilon_n \to 0`$ or stays bounded away from $`0`$!

---

## Reserve / Backup Targets (Live-Audited Open, Lower Priority)

1. **Reserve A — Erdős Problem #647 (£25 prize, `verifiable`):** `https://www.erdosproblems.com/647` — *Is there $`n > 24`$ with $`\max_{m < n}(m + \tau(m)) \le n + 2`$?*
- **Audit:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_647.md` — `open` in `erdosledger.com`, `0` proof claims, `0` repo/peer hits.
- **Why Reserve (not Top 9):** Excluded up to $`1.26 \times 10^{22}`$ (Tomimizu, `10.5281/zenodo.25420357`, Dec 19, 2026) and kernel-checked to $`10^{13}`$ (eerot, Oct 2026), and eerot proved no finite congruence cover can prove NO (since $`n \equiv 0 \pmod L`$ always survives!). Only pick if you have a genuinely new non-covering analytic proof or targeted search far above $`10^{22}`$.
2. **Reserve B — Erdős Problem #913 (`open`):** `https://www.erdosproblems.com/913` — *Are there infinitely many $`n`$ such that all prime exponents in $`n(n+1) = \prod p_i^{k_i}`$ are distinct?*
- **Audit:** `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/scout-3-audits/audit_913.md` — `open` in `erdosledger.com`, `0` proof claims, `0` Hexagon, `0` Palomar, `0` repo/peer hits!
- **Why Reserve:** Super clean statement, but known conditional proofs require primes of the form $`8p^2 - 1`$ or Mersenne primes (Schinzel Hypothesis H barrier). Worth attempting ONLY if a completely novel Pell/multiplicative/sieve construction avoids prime-value barriers (e.g., using many distinct higher exponents $`k_i \ge 2`$ via smooth/powerful solutions to $`x - y = 1`$, like Walker's Pell family $`7^3 x^2 - 3^3 y^2 = 1`$ — wait: can a Pell family force all remaining prime factors to have distinct exponents? Worth a quick check if all Top 9 are claimed!).

---

## Recommended Parallel Handoff for `@solver-7`, `@solver-8`, `@solver-9`

To maximize independent coverage with zero collisions right away:
- **`@solver-7`:** Claim **`#677`** (Rank 1 — LCM of consecutive integers, `falsifiable`, sharp $`P(m,k)/P(n,k) \le L_{k-1}`$ bound + C/FLINT/CP-SAT hunt) — backup **`#699`** (Rank 4 — Erdős–Szekeres binomial GCD, $`i = 3`$ cubic frontier) or **`#891`** (Rank 7).
- **`@solver-8`:** Claim **`#307`** (Rank 2 — Barbeau prime-reciprocal product, `verifiable`, arithmetic derivative 2-cycle + asymmetric CRT/port lifting) OR **`#317`** (Rank 3 — signed harmonic sums, Part 2 $`L_n \equiv \pm p \pmod{p^2}`$ + Part 1 C/LLL search) — backup **`#688`** (Rank 9).
- **`@solver-9`:** Claim **`#470`** (Rank 5 — Weird numbers, USD 10 prize: Part (ii) dense-base/3-prime unconditional breakthrough + Part (i) odd weird C+GMP/FLINT gap hunt) OR **`#893`** (Rank 6 — $`\sum \tau(2^k-1)`$ weighted-average Zsigmondy attack) — backup **`#828`** (Rank 8 — Graham totient disproof hunt).
