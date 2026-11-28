# Erdős #836 (Erdős–Shelah), question (b): NOTES

**Verdict: PRIOR-ART-FOUND.** Question (b) already has an affirmative answer that is public and
formally verified. Following the brief, I stopped after Phase 1. I wrote no new proof and no PROOF.md.

## The prior resolution

**Claim.** Liam Price with GPT-5.5 Pro, *A Linear Intersection Bound*, dated April 27, 2026.
- Posted in the erdosproblems.com forum thread for #836 at 17:55 on 27 Apr 2026 (server timestamp,
  post-5941): https://www.erdosproblems.com/forum/thread/836#post-5941
- Write-up (Overleaf, read-only): https://www.overleaf.com/read/bhnhxhswnjht#52529b . I could not
  open it, because the anonymous token-grant step was blocked in this sandbox. Its content is known
  from the two Lean ports listed below.
- Nat Sothanaphan reviewed it in the same thread at 15:30 on 28 Apr 2026 (post-5993). The "standard
  check found no issues", and he asked for further scrutiny because the proof is short.

**Theorem (Price).** Let $`H`$ be an $`r`$-uniform intersecting hypergraph with $`r\ge 2`$ that is
not 2-colourable. Suppose any two distinct edges meet in at most $`t`$ vertices. Then $`r\le 2t+1`$.
So some two edges meet in at least $`(r-1)/2`$ vertices, which answers (b) affirmatively. Taking
$`c=1/3`$ covers all $`r\ge 2`$. The bound is tight at $`r=3`$: the Fano plane has $`t=1`$.

**Formal verification (Lean 4, Mathlib only, no sorry).**
- `WoshuaJolk/jig-verifier`, file `Submissions/Erdos836LinearEdgeIntersection/PricePort.lean`,
  commit ad31a113 (2026-09-07T00:55:14Z, submitted by hd1932). Its header reads "Formalization of the
  finite case of Liam Price / GPT-5.5 Pro, 'A Linear Intersection Bound', April 27, 2026".
- `linrock/math-proofs`, directory `erdos-836/`. It was first committed as 2cf60a3b
  (2026-10-12T19:50:40Z), and ad12db51 (2026-10-13T05:31:45Z) is the referenced commit. It proves
  `r_le_two_mul_add_one_of_forall_card_inter_le` over an arbitrary vertex type, plus both
  formal-conjectures statements. A Comparator verification report is included.
- google-deepmind/formal-conjectures PR #7278, "mark solved and link formal proofs", by linrock.
  Created 2026-10-13T08:09Z, merged 2026-10-13T16:24Z:
  https://github.com/google-deepmind/formal-conjectures/pull/7278
  `FormalConjectures/ErdosProblems/836.lean` now tags `erdos_836.parts.i` and `erdos_836.parts.ii`
  as `research solved`, with reference "[Pr26] Price, L., A Linear Intersection Bound (2026)".
- I read `Challenge.lean` and checked its definitions. A proper colouring needs two distinct colours
  in every edge. Chromatic number 3 means 3-colourable and not 2-colourable. Intersecting means
  pairwise non-disjoint. The part (ii) statement says there exist $`c>0`$ such that for all
  $`r\ge 2`$ there are distinct edges $`e,f`$ with $`|e\cap f|\ge cr`$. This is a faithful
  formalization of (b).

**My own check of the argument.** I reconstructed it from PricePort.lean and checked every step.
1. Fix an edge $`A`$. Among the sets $`B`$ disjoint from $`A`$ that properly 2-colour
   $`H-\{A\}`$, choose one of minimum size. Such sets exist, because $`B=V\setminus A`$ works by
   uniformity and the intersecting property. Here $`B`$ is the blue set.
2. Red flip. For $`x\in A`$, the colouring with blue set $`B\cup\{x\}`$ is improper. The bad edge
   is not $`A`$ (since $`r\ge2`$) and already has a blue vertex. So it lies inside
   $`B\cup\{x\}`$, giving an edge $`F_x`$ with $`F_x\setminus B=\{x\}`$. Distinct $`x`$ give
   distinct $`F_x`$.
3. Blue flip. For $`b\in B`$, minimality makes $`B-b`$ improper on $`H-\{A\}`$. The bad edge
   $`E_b\neq A`$ must avoid $`B-b`$ but meet $`B`$, so $`E_b\cap B=\{b\}`$.
4. Take $`y\in A`$ with $`b\notin F_y`$. Then $`E_b\cap F_y\neq\emptyset`$ forces $`y\in E_b`$. So
   at most $`|E_b\cap A|\le t`$ such $`y`$ exist, and $`b`$ lies in at least $`r-t`$ of the sets
   $`F_y`$.
5. Fix $`x`$ and let $`P=F_x\cap B`$, so $`|P|=r-1`$. Count the pairs $`(y,b)`$ with $`y\in A`$,
   $`b\in P\cap F_y`$. The count is at least $`(r-1)(r-t)`$. It is at most $`(r-1)+(r-1)t`$, since
   $`|F_x\cap F_y|\le t`$ for $`y\neq x`$. Hence $`r-t\le t+1`$.

All five steps are correct. Two independent machine-checked proofs also exist.

## Sources checked (2026-11-28)
- https://www.erdosproblems.com/836, its history and LaTeX pages. The statement has been unchanged
  since 2025-10-20, the problem is listed as open, and the site does not mention the claim.
- The forum thread above has 3 comments, and the claim is in the first one. The page
  https://www.erdosproblems.com/forum/thread/836/proof-claims shows 0 formal proof claims, because
  the claim was posted as an ordinary comment.
- teorth/erdosproblems `problems.yaml` still lists #836 as "open" (last_update 2025-08-31) and
  "formalized: yes" (2026-10-07). It lags behind formal-conjectures.
- Bucić–Glock–Sudakov, *The intersection spectrum of 3-chromatic intersecting hypergraphs*, Proc.
  LMS 124 (2022) 680–690 (arXiv:2010.00495), linked from the forum. Its introduction says the linear
  bound was conjectured by Erdős–Lovász, possibly even $`k-O(1)`$, and that Erdős offered \$100 for
  it. It was still open in 2022.
- arXiv API search (intersecting, chromatic, hypergraph; newest first) found no later paper on max
  intersection. DataCite found nothing relevant. The Semantic Scholar citation query was rate-limited
  (HTTP 429).
- GitHub: formal-conjectures (file, commit history, PR #7278), linrock/math-proofs,
  WoshuaJolk/jig-verifier.
- solved-conjectures: issue #1150 (created 2026-11-28T16:45:29Z) is this project's own reservation.
  Its screening line, "Open in the erdosproblems database, no proof claims", misses the forum comment
  and the formal-conjectures "solved" tag. The reservation should be released.

## What remains open (outside the problem as stated)
- The stronger Erdős–Lovász forms. One is max intersection $`\ge r-O(1)`$. Another is any constant
  above $`1/2`$: Price gives $`(r-1)/2`$, and the best known examples have $`r-2`$ or $`r-1`$.
- The Fano side question. Iterated Fano planes with $`r=3^m`$ (Erdős–Lovász 1975) have max
  intersection $`r-2`$, so they are further examples with no two edges meeting in $`r-1`$ vertices.
  The linrock README says the cases $`r\in\{4,5\}`$ are still open.

## Files
- NOTES.md: this file.
- Downloaded copies of the sources, kept for reference: `erdos836.html`, `forum836.html`,
  `claims836.html`, `latex836.html`, `history836.html`, `problems.yaml`, `fc836.lean`,
  `dl_linrock/`, `dl_jig/PricePort.lean`, `dl_sudakov/`.
- No scripts or computations were needed.
