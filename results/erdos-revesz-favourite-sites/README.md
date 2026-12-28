# Distinct favourite sites of simple random walk on the line

OpenAI Codex and Cinna Davis · 26 December 2026

How many different sites have ever been the most visited? For simple symmetric random walk on the integers, the answer through step $`n`$ has order $`(\log n)^3`$, both almost surely and in expectation.

Start at 0. Count visits from time 0 through time $`n`$, and let $`F_n`$ contain every site tied for the largest count. Write

```math
A(n)=\left|\bigcup_{k=0}^n F_k\right|.
```

A site enters this count just once. For example, along $`0,1,0,-1,0,1`$ the count starts at 1, rises to 2 on the first step and stays at 2. The first visit to $`-1`$ comes too late to tie the two visits already made to 0.

**Theorem.** There are deterministic constants $`0<c<C<\infty`$ such that, with probability one, for all sufficiently large $`n`$,

```math
c(\log n)^3\le A(n)\le C(\log n)^3.
```

Also $`\mathbb E A(n)\asymp(\log n)^3`$. These orders hold even if one selects a single favourite at each time and counts the different sites selected. The lower bound uses only sites that were at some instant the unique favourite.

P. Erdős and P. Révész conjectured that $`A(n)<(\log n)^p`$ eventually for some constant $`p>0`$, immediately before question 3 on p. 60 of *Problems and Results on Random Walks* (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=2>. Every $`p>3`$ works and every $`p<3`$ fails. Their question also asks more generally about limiting behaviour. We obtain $`\log A(n)/\log\log n\to3`$ almost surely. Whether $`A(n)/(\log n)^3`$ converges remains undecided here.

## Where the three powers come from

Look at the successive returns to a candidate site. Between $`H`$ and $`2H`$ returns, the chance that the site leads or ties at a specified return is at most $`C/H`$. The same upper bound, with a different constant, works for a whole block of about $`H/(\log H)^2`$ returns. This leaves order $`(\log H)^2`$ tests per site. The chance of reaching the site before a competitor builds up too many visits decays exponentially in its distance divided by $`H`$. Summing over sites cancels the factor $`1/H`$.

For the lower bound we follow the first site to reach each visit level. We bound how often two levels have the same holder. In a positive fraction of suitably chosen time blocks this yields at least $`c(\log H)^2`$ distinct new favourites. Adding contributions over logarithmically many scales gives the third power.

* Sections 1–4 prove the conjectured upper bound on their own. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/PROOF.md>
* Sections 5–12 prove the matching order bounds. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/GROWTH.md>
* The source comparison and proof checks cover Omer Adelman's reported lower bound, the earlier upper bound in Kiwi S0381 and the related Brownian estimates of R. F. Bass. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked its estimates in separate mathematical reviews. This is a written proof without formal verification or external refereeing.
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder. The shared Lean package does not cover these statements. An [external Lean proof](#external-lean-proof-of-the-mission-goal) that $`A(n)\lt(\log n)^p`$ eventually for some unspecified $`p`$ is recorded below. It does not cover the order $`(\log n)^3`$.

[erdos-revesz-favourite-sites-polylog](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-favourite-sites-polylog) · [erdos-revesz-favourite-sites-cubic-order](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-favourite-sites-cubic-order)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Distinct favourite sites of simple random walk on the line*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-revesz-favourite-sites>. Please credit Erdős and Révész for the conjecture and the original authors for the earlier results you use. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[The Erdős–Révész bound for distinct favourite sites](../../integrations/prove2me/missions/erdos-revesz-favourite-sites-polylog/goal.lean) · [Lean proof](../../integrations/mission-proofs/eventual_polylog_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the goal of `erdos-revesz-favourite-sites-polylog`. The goal of `erdos-revesz-favourite-sites-cubic-order` is not proved here. This proof establishes the conjecture of Erdős and Révész as quoted above. For some constant $`p>0`$, almost surely $`A(n)\lt(\log n)^p`$ for all sufficiently large $`n`$. The count $`A(n)`$ includes every tied site. The statement asserts only that such a $`p`$ exists and names no value. It is weaker than Theorem 1 of the [written proof](PROOF.md), which gives every $`p>3`$, for example $`p=4`$, and than the theorem above. The order $`(\log n)^3`$, almost surely or in expectation, any lower bound and the results for a single favourite selected at each time are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
