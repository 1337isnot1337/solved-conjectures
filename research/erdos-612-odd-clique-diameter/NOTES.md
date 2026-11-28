# Erdős #612 (Erdős–Pach–Pollack–Tuza), part (ii): research notes

Agent directory: this folder. Started 2026-11-28 ~10:43 (local clock).

## Verdict: PRIOR-ART-FOUND (Phase 1 stop)

Part (ii) is already settled for every $`r`$, all of it publicly before today.

| $`r`$ | forbidden clique | claim $`D \le \frac{3r-1}{r}\frac nd + O(1)`$ | resolved by |
|---|---|---|---|
| 1 | $`K_3`$ | true | Erdős–Pach–Pollack–Tuza 1989 |
| 2 | $`K_5`$ | **true**, with $`C=0`$ and no divisibility condition: $`2\delta(D+1)+4 \le 5n`$ | K. Kitamura, Lean proof, Sep 2026 (S. Cambie says he had an independent solution) |
| 3 | $`K_7`$ | **false** | K. Kitamura, explicit Lean-verified family, Sep 2026 (Cambie: "many constructions certify this") |
| $`\ge 4`$ | $`K_{2r+1}`$ | **false** | H. Chen and Y. Chen, arXiv:2609.03346, 2026-09-03 |

So the universal statement (ii) is false. Its only true cases are $`r=1,2`$.

The same sources also settle the Czabarka–Singgih–Székely amended conjecture. It holds for
$`k=3`$ and $`k=4`$ (Kitamura). It fails for $`k=5`$ and $`k=6`$ (Kitamura) and for all
$`k\ge 7`$ (Chen–Chen, including the $`k`$-colourable version).

A correction to the task wording: part (ii) at $`r`$ is the amended conjecture at $`k=2r`$,
an even $`k`$. "Odd" refers to the clique size $`2r+1`$.

## Sources and server-side dates

1. **erdosproblems.com forum thread 612**, https://www.erdosproblems.com/forum/thread/612
   (fetched 2026-11-28). There are 6 comments, with timestamps as the site renders them:
   - Alfaiz, 10:04 on 04 Sep 2026: "The $`K_{2r+1}`$-free case has been disproved for every
     $`r\ge4`$ by H. Chen and Y. Chen [ChCh26]". This links https://arxiv.org/pdf/2609.03346.
   - StijnC (Stijn Cambie), 10:10 on 04 Sep 2026: "r in {2,3} seems to be also settled".
   - KentaKitamura, 05:43 on 07 Sep 2026: posts the $`K_5`$ proof
     ($`2d(D+1)+4\le 5n`$) and the $`K_4`$ amended proof ($`3d(D+1)+6\le 7n`$), with links to
     the GitHub repo, the Lean4Web file and FC issue #828.
   - StijnC, 09:40 on 08 Sep 2026: "Both Kenta and I had solutions for both remaining cases:
     r=2 is true … r=3 is also false (many constructions certify this)".
   - KentaKitamura, 10:18 on 08 Sep 2026: posts Lean files for all remaining fixed-clique
     cases. The original conjecture holds at $`r=2`$ and is refuted at $`r=3`$. The amended
     conjecture holds at $`k=3,4`$ and is refuted at $`k=5,6`$.
   - Adenwalla, 12 Feb 2026: a question about the quantifiers (not relevant).
2. **Proof-claims page**, https://www.erdosproblems.com/forum/thread/612/proof-claims: "No proof
   claims have been submitted yet". The resolution sits only in ordinary forum comments,
   which is presumably why the screening (solved-conjectures issue #1147) missed it.
3. **Problem page**, https://www.erdosproblems.com/612: the remarks have not been updated.
   They still mention only CSS21, CDS09, CSS23 and CaJo25, show "Comments (6)" and have no
   status banner.
4. **teorth/erdosproblems problems.yaml**: 612 is `open`, last_update 2025-08-31. This is
   stale.
5. **arXiv:2609.03346v1**, H. Chen and Y. Chen, "Counterexamples to two conjectures on the
   diameter of clique-free graphs", published 2026-09-03T04:07:43Z per the arXiv API.
   - It disproves the CSS amended conjecture, including its $`k`$-colourable version, for
     every $`k\ge7`$ and large $`\delta`$.
   - It also disproves EPPT part (ii) when $`k=2r\ge8`$ and $`3r-1\mid\delta`$.
6. **GitHub KitaKen1/erdos-612-lean**, https://github.com/KitaKen1/erdos-612-lean
   - Repo `created_at` 2026-09-07T03:07:56Z; `pushed_at` 2026-09-08T09:56:37Z. These are
     server-side.
   - Commit 3fb07626, 2026-09-07T05:27:51Z: "Add Lean formalization and proofs for Erdos
     612" (the $`K_5`$ and $`K_4`$ proofs).
   - Commit ea64793e, 2026-09-08T08:53:30Z: "Add counterexamples for remaining K6 and K7
     cases".
   - Commit dates are set by the client. The issue comment in item 7 is a server-side
     timestamp that confirms the $`K_5`$ proof was public by 2026-09-07T05:32Z.
   - The README says all six targets are kernel-checked, with no `sorry` and only the axioms
     propext, Classical.choice and Quot.sound. The work was AI-assisted (Codex, Astra,
     ChatGPT).
7. **google-deepmind/formal-conjectures issue #828**,
   https://github.com/google-deepmind/formal-conjectures/issues/828. Opened 2025-10-06 by
   mo271 as "up for grabs". Comment by KitaKen1 at 2026-09-07T05:32:42Z (server-side) gives
   the draft statements and the $`K_5`$ and $`K_4`$ proofs.
   - `FormalConjectures/ErdosProblems/612.lean` does not exist in formal-conjectures (GitHub API
     returned HTTP 404 on 2026-11-28).
8. **competemath/tengoku** (`Tengoku/ErdosLean/ErdosLean/Erdos612All/Statement.lean`, imported
   2026-11-04). It formalises part (i) false for $`r\ge2`$ and part (ii) false for $`r\ge4`$
   (Chen–Chen Thm 2.7). It says explicitly that $`r=2`$ (true) and $`r=3`$ (false) "were
   formalised earlier by Kenta Kitamura".
9. **erdosproblemaday.com/report/612** (access date in the report: 2026-07-28). An earlier
   computer-assisted partial result for $`K_5`$-free graphs with $`\delta\in\{5,10,15,20\}`$.
   Kitamura's proof supersedes it.
10. **arXiv searches** ("Pollack AND Tuza AND diameter"; author Cambie; "diameter AND minimum
    degree AND clique"): no paper by Cambie on this problem after 2502.08626. One unrelated
    oriented-diameter paper turned up (2611.03169).
11. **DataCite / Zenodo**: no deposits for "Erdős problem 612" or EPPT beyond the arXiv DOIs.
12. **GitHub code search** "erdosproblems.com/612": many catalogue and stub repos, and nothing
    earlier than Kitamura or Chen–Chen. **solved-conjectures**: only #1147, our own
    reservation dated 2026-11-28T16:45:24Z, and the screening list #1138.

## Light independent sanity checks (no Lean; not a re-proof)

- `scripts/check_k7.py` (`python3 scripts/check_k7.py`) checks Kitamura's $`K_7`$-free family,
  with the data copied from `lean/K7Counterexample/Data.lean`.
  - The layers are complete multipartite. Consecutive layers are fully joined, except the two
    last parts when the part counts sum to 7.
  - Results: maximum clique 6, minimum degree exactly 800 ($`8\mid 800`$),
    $`n=21296p+960`$, $`D\ge 71p+1`$, and excess $`D-\tfrac83\tfrac n\delta = p/75-11/5\to\infty`$.
    All of these confirmed.
  - The coefficient margin is thin, about $`\tfrac83+\tfrac1{1997}`$, but the excess is
    unbounded, so no $`O(1)`$ works.
- `scripts/check_k5_local.py` runs a random test of the purely algebraic four-layer inequality
  `k5_local_four_layer` (potential $`\Phi(a,b,c)=\tfrac b2+c-\tfrac{(c-a)(2\delta-b)}{10(a+c)}`$).
  It found no violation in 1.86M admissible samples.
  - The graph-theoretic input (a greedy clique cover of a BFS window, size $`k\le4`$ because
    the graph is $`K_5`$-free) is only in Lean and was not re-checked here.
- The Lean target definitions (`lean/Erdos612/Conjectures.lean`, matching
  `FClikeLean/FClikeLean.lean`) use Mathlib's `SimpleGraph.diam`, `minDegree`, `CliqueFree` and
  `Connected`, with a uniform constant $`C`$. They faithfully encode the problem.

Downloaded copies are in `web/` (untrusted data; nothing in it was executed).

## Phase 2

Not started, per the brief: a complete earlier resolution exists, so no re-proof was attempted.
No PROOF.md.
