# The exact exceptions to the Erdős–Selfridge least-common-multiple bound

**Lean status:** complete. For every index at least two, Lean proves the required integer exists exactly outside 2, 3 and 6. The accepted proof uses the upstream estimates listed in the dependency guide. [Prove2Me](https://prove2.me/submissions/51518a5a-13fa-4eca-9351-ff99d532d57f). [Dependency guide](https://github.com/1337isnot1337/solved-conjectures/blob/f1476112266b8190a7f01a596ff6c089d9256ab2/integrations/mission-proofs/SUPPORT.md#schoenfeld-bound).

The only exceptions are **2, 3 and 6**. For every integer $`k\ge7`$, there is an integer $`n`$ strictly between $`k+1`$ and the least common multiple of $`1,\ldots,k`$ such that every prime divisor of $`\binom nk`$ exceeds $`k`$. The inequality also holds at 4 and 5. [Complete proof](PROOF.md)

**Shared Lean package.** For 2 ≤ k ≤ 5566 the only exceptions are 2, 3 and 6. For k ≥ 104000000 the sieve proves existence assuming an explicit Chebyshev estimate. The intervening range and the estimate remain outside this shared Lean check. [Lean source](../../lean/Conjectures/Erdos1095Ranges.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#erdos1095ranges)

Ecklund, Erdős and Selfridge introduced the least such integer $`g(k)`$ in 1974. On page 649 they suggested that $`g(k)<\mathrm{lcm}(1,\ldots,k)`$ throughout the range. Their table on page 647 already shows the small exceptions. In September 2026, Ethan Yang proved the inequality for every sufficiently large index and formalized that theorem in Lean. The result here makes the cutoff explicit and determines the entire exceptional set. The growth rate of $`g(k)`$ and the successive-ratio conjectures in Erdős problem 1095 remain open. [1974 paper](https://users.renyi.hu/~p_erdos/1974-01.pdf) · [Yang’s proof](https://github.com/ethn-y/erdos-1095-lean) · [Problem 1095](https://www.erdosproblems.com/1095)

A finite sieve based on Yang’s construction works for every $`k\ge4{,}000{,}000`$. Below that point, 740 interval certificates prove the required sieve estimates and 448 explicit witnesses cover the smallest range. The proof has received independent AI-agent review. Our proof of the exact classification uses computer-assisted bounds. [Review and source audit](REVIEW.md) · [Integer sieve verifier](bridge.py) · [Witness verifier](witnesses.py) · [Witness data](cert.txt)

**External Lean proof.** [@bhiaibogf’s accepted Lean submission](https://prove2.me/submissions/51518a5a-13fa-4eca-9351-ff99d532d57f) covers all three exceptions. It draws on Ethan Yang’s sieve and uses different finite cutoffs. The archive includes [Johan Mercedes’s proof of the error bound](https://prove2.me/submissions/9cfe30f9-d573-4e04-87cc-25a49858630a). For [nine analytic estimates](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#schoenfeld-bound) it stores the statements, with the proof libraries upstream on Prove2Me.

If you use this classification, please cite Cinna Davis’s project and the result record. Credit Ecklund, Erdős and Selfridge for the question and Ethan Yang for the eventual theorem and sieve construction. [Project](https://itsdavis.com/) · [Result source](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-1095-uniform-lcm)

## Prove2Me submissions

- [The binomial bound holds exactly outside three indices](../../integrations/prove2me/missions/erdos-1095-uniform-lcm/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_55/hex_95/Sol_Prove2MeErdos1095_exact_exceptions.lean) · [@bhiaibogf](https://prove2.me/submissions/51518a5a-13fa-4eca-9351-ff99d532d57f) · 2026-12-11. Includes Ethan Yang’s sieve. See the [analytic dependency](../../integrations/mission-proofs/SUPPORT.md#schoenfeld-bound). @bhiaibogf adapted Ethan Yang’s Lean arithmetic and sieve and used Cinna Davis’s exact-exceptions result for the finite certificates, with the Schoenfeld bound supplied through @Johan Mercedes’s analytic development. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/erdos-1095-uniform-lcm/README.md)

The mission classifies the three exceptions 2, 3 and 6.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
