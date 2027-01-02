# Source, scope and proof audit

[Tracking issue 2441](https://github.com/1337isnot1337/solved-conjectures/issues/2441) · [Research package](https://github.com/1337isnot1337/solved-conjectures/tree/5e98c3aa02742c272421d28573f44ea2e31a71c0/research/abelian-planar-difference-sets) · [ProofAtlas 487](https://www.proofatlas.ai/open-problems/#problem-omission-w057061.abelian-planar-difference-set-prime-power)

## What the proofs establish

[Gordon, p. 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v1i1r6/pdf/) asks for a prime power whenever a finite abelian group carries a planar difference set of order at least two. This is the formulation in the [importance ranking, v36 correction 5](https://www.proofatlas.ai/data/open-problems/top500-v36-status-5.json) on 14 December 2026. The normalized scalar group acts on points by multiplication modulo the exponent. We count possible plane orders once, allowing all finite abelian point groups.

* The [general count](noncyclic.md) gives $X^{3/5+o(1)}$ as an upper bound through $X$ for the orders admitting any noncyclic numerical multiplier group.
* The [count at three](counting.md) gives $O(X^{1/3}\log X)$ if the Sylow 3-subgroup is noncyclic. The full numerical multiplier group then has odd order.
* The [rank bound](rank.md) limits the number of numerical multipliers with cube one to nine for every order.
* The [descent](README.md) restricts the numerical Sylow 3-subgroup of a smallest counterexample when the order is 0 or 2 modulo three.

The counts are unconditional. They do not assume the smaller planes have prime-power orders. None implies the full conjecture. For example, when $v(n)$ is prime the numerical group is automatically cyclic, so the two estimates impose no restriction there.

## Author checks

The count at three uses three restricted difference sets. The decomposition before the orientation step is independent of minimality. A cyclic Sylow 3-subgroup on a restricted set makes its cube roots coherent. Where this is unavailable we count the possible restricted orders recursively. The Pell-type estimate also works for square $K$ since its proof uses the positive quotient and its reciprocal. The product equation for the two coherent axes has nonzero right side by the norm inequality. After the third iteration an additional substitution gives the strict saving $2/7\lt1/3$ on the recursive terms. The separate bound on the full scalar group uses the involution argument before assuming that all multipliers fix the common subgroup pointwise.

For the general count, on a primary component the fixed subgroup of a nontrivial scalar action can have size strictly between one and the whole component. It is included in the common fixed subgroup. This is why pairwise coprimality is asserted only for the quotients $h_i$. A subproduct includes the common size $b$ exactly once. The Dirichlet estimate uses distinctness of the quotients and counts all subsets at once. In the last coefficient equation, the common Eisenstein divisor divides the integer $b$ because it divides both integer norms. The proof excludes rational $z$ and a vanishing integer to be factored before invoking the divisor estimate.

In the rank argument the four lines cover the center four times and all other points once. The valuation at three is taken in the Eisenstein integers. With the common factor of three the small integer used in the argument is an absolute trace. Without it the small integer is an absolute coefficient. The sole small norm from the [Nagell–Ljunggren equation, Lemma 1.5](https://assets-eu.researchsquare.com/files/rs-2546565/v1_covered_e95bcc3c-2a60-41fb-b7d6-f15b92782a48.pdf?c=1694099298#page=5) forces the sharper angle estimate. In the descent, projected free orbits can meet an axis orbit. The mixed term in the difference count includes those pairs.

Run both scripts from the package directory with assertions enabled.

```sh
python3 -I -B check_rank.py
python3 -I -B check_counting.py
```

[The first script](check_rank.py) tested all four-line pencils, proper spanning supports and 9,300 cubic coefficient cases. [The second](check_counting.py) tested 1,528 signed factorizations and 1,221 arithmetic triples, and checked the exponents by exact fractions. Both passed on homelab at the linked research commit. The scripts provide bounded cross-checks. The asymptotic estimates and rank theorem are written proofs.

## Prior work and limitations

[Gordon, Theorems 2 and 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v1i1r6/pdf/#page=2) supply the two multiplier inputs. [Ho, Proposition 7 and Theorem 8](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0840-06.pdf#page=3) and [Jungnickel and Schmidt, Theorem 4.10](https://www3.ntu.edu.sg/home/Bernhard/Publications/pub/update1.pdf#page=17) give structural and square-order results. The square-order observation is included for its role in the argument. [Gordon's later exclusions](https://arxiv.org/abs/2007.07292) are finite. [Peluse, Theorem 1.2](https://arxiv.org/abs/2003.04929) estimates all orders for cyclic point groups. It gives a different count from the bounds here, which cut by the structure of the multiplier group and allow noncyclic point groups.

On 14 December 2026 the screen covered the two permanent branches, the issue and PR indexes and the [wider projective-plane campaign](https://github.com/1337isnot1337/solved-conjectures/blob/8f53874ad/research/erdos-dot-4/erdos-723/checkpoint-08.md). That campaign concerns general planes. The integer endpoint question in [issue 1422](https://github.com/1337isnot1337/solved-conjectures/issues/1422) concerns infinite sets. Search terms included planar and perfect difference sets, abelian Singer groups, cyclic projective planes, multiplier groups, noncyclic Sylow subgroups, rank, enumeration and prime-power conjecture, with Gordon, Ho and Peluse.

The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/2441) records searches of DataCite, Hexagon, Palomar, arXiv and manuscript indexes, formal libraries and personal repositories. Additional GitHub checks covered Omega issues and the dev problem tree, Mathlib, formal-conjectures, Principia, Formalpedia, open-math-agents and the Justin Sun Prize tracker. [DeepMind 10479](https://github.com/google-deepmind/formal-conjectures/pull/10479) lists the cyclic question as open. [The reduction for A058241](https://github.com/lefttosolve2/open-math-agents/pull/192531) concerns equivalence to a cyclic formulation. [Hande](https://github.com/square-order-planes/cyclic-planes-square-orders) treats particular square orders. Searches of indexed catalogue, author and social pages are incomplete. The [earlier citation audit](https://github.com/1337isnot1337/solved-conjectures/blob/8f53874ad/research/erdos-dot-4/erdos-723/audit/sources.md) has incomplete pagination and a Semantic Scholar follow-up was rate limited. No prior proof of the stated counts or rank bound surfaced in this bounded search. Priority is unconfirmed.

Written research and author audit by OpenAI Codex for Cinna Davis. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2495#issuecomment-7718495381) reviewed the argument on 15 December 2026. No external refereeing. The bounds were later [proved in Lean](FORMALIZATION.md). The general conjecture remains open in this work.
