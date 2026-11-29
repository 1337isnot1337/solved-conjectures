# Erdős #1168 — working notes

Problem: prove in ZFC (no GCH) that $`\aleph_{\omega+1}\not\to(\aleph_{\omega+1},(3)_{\aleph_0})^2`$, i.e. find
$`c:[\omega_{\omega+1}]^2\to\omega`$ with no colour-0 homogeneous set of size $`\aleph_{\omega+1}`$ and no
monochromatic triangle in any colour $`n\ge 1`$.

## Phase 1 — prior-resolution check (2026-11-28)

Sources checked:
- https://www.erdosproblems.com/1168 — open; refs [ErHa71 p.21], [Va99 7.80], [Ko25b p.3]; page last edited 2026-09-01.
  LaTeX source and history (/latex/1168, /history/1168): only the EHR65 GCH remark.
- Forum https://www.erdosproblems.com/forum/thread/1168 — one comment (FanxinWu, 2026-05-21) pointing to Garti–Hayut–Shelah.
  Proof claims page: "No proof claims have been submitted yet."
- teorth/erdosproblems problems.yaml: state "not disprovable" (last_update 2026-10-26), forum posts 1, no proof_claims.
- google-deepmind/formal-conjectures `ErdosProblems/1168.lean`: `@[category research open]`; GCH variant marked solved.
  formal-conjectures issue #1992 is only a formalisation request (closed).
- 1337isnot1337/solved-conjectures: issue #1146 is the coordinator's reservation for this problem; nothing else.
- GitHub code search "erdosproblems.com/1168": only catalogue/wiki copies (plasma-ai/erdos wiki lists it open, records
  EHR65 Cor. 7 as the GCH proof and GHS as consistency only; przchojecki/agentic-erdos, rjwalters/lean-genius,
  erichou1, grandchallenge: no proofs).
- arXiv API (au:Garti, au:Garti AND au:Hayut; abstract searches) and WebSearch.
  Semantic Scholar: no recorded citations of arXiv:2502.16625.
- Komjáth, "The Erdős–Hajnal problem list", Bull. Symb. Logic (online 2025-01-06) — full text not accessible here; GHS
  quote it as recording no progress on this problem (Problem 5 of the Erdős–Hajnal 1971 list).

### The Garti–Hayut–Shelah paper (arXiv:2502.16625, v1 2025-02-23, v2 2026-06-25), "On a problem of Erdős and Hajnal"
Read in full from the arXiv source. What it proves:
- Thm 0.1 (EHMR Thm 20.2 form): $`\lambda`$ singular, $`2^\lambda=\lambda^+`$ ⇒ $`\lambda^+\not\to(\lambda^+,(3)_{\mathrm{cf}\lambda})^2`$.
  They note: if $`2^{\mathrm{cf}\lambda}\ge\lambda^+`$ the negative relation is trivial.
- Thm 1.2: $`\mu`$ singular, $`\mathrm{cf}\mu=\theta`$, $`\mu=\sup\mu_i`$ with each $`\mu_i`$ singular strong limit of
  cofinality $`\theta`$, $`2^{\mu_i}=\mu_i^+`$, and $`\mathrm{tcf}(\prod\mu_i^+,J^{bd})=\mu^+`$ ⇒ negative relation at $`\mu^+`$
  (first-difference lifting of the level colourings $`c_i`$ along a scale). Cannot handle $`\aleph_\omega`$.
- Claim 2.1: $`\kappa<\lambda`$ regular, $`\lambda^{<\kappa}=\lambda`$ ⇒ $`c:[\lambda]^2\to2`$ with colour 1 triangle-free and a
  $`\kappa`$-complete filter $`\mathscr D`$ such that every 0-homogeneous set is $`\mathscr D`$-null.
- Thm 2.2: lifting of such $`(c_i,\mathscr D_i)`$ along $`\langle\eta_\alpha:\alpha<\lambda^+\rangle\subseteq\prod\lambda_i`$ which is
  "$`\mathscr D`$-generic": for every $`(B_i)\in\prod\mathscr D_i`$, for all large $`\alpha`$, $`\eta_\alpha(i)\in B_i`$ for all large $`i`$.
  This genericity is forced (Hechler-type iteration over a supercompact, then extender-based Prikry with collapses).
  Result: Con(supercompact) ⇒ Con($`\aleph_\omega`$ strong limit, $`2^{\aleph_\omega}>\aleph_{\omega+1}`$, negative relation).
- Thm 3.?: $`\mathrm{stick}(\lambda)`$ (a family of $`\lambda^+`$ sets in $`[\lambda^+]^\lambda`$ such that every set in $`[\lambda^+]^{\lambda^+}`$
  contains one) ⇒ negative relation. Unknown whether stick($`\lambda`$) is consistent with $`2^\lambda>\lambda^+`$, $`\lambda`$ strong limit.
- Open (their words): whether the negative relation holds in ZFC. Their Question 1.4: is the POSITIVE relation
  $`\lambda^+\to(\lambda^+,(3)_{\mathrm{cf}\lambda})^2`$ consistent for strong limit singular $`\lambda`$, e.g. $`\aleph_\omega`$?
  They say "We believe that the positive relation ... is consistent".

Verdict of Phase 1: no complete earlier resolution and no public proof claim found. The ZFC question is open.

## Phase 2 — mathematics
(see below; updated as work proceeds)

## Coordinator note (2026-11-28, 14:00 CST): meet-based colourings cannot work in the non-strong-limit case

Setting: $`2^{\aleph_0}<\aleph_\omega`$ and $`\mu=\aleph_n`$ least with $`2^\mu\ge\aleph_{\omega+1}`$ ($`n\ge1`$). So $`2^{<\mu}=\theta<\aleph_\omega`$.
Embed $`\omega_{\omega+1}`$ as a set $`X`$ of branches of $`2^{<\mu}`$; every level of the tree has size at most $`\theta`$.

**Remark.** No colouring of the form $`c(x,y)=H(x\wedge y)`$ works, where $`H`$ is a function on tree nodes.

1. The three pairs of a triangle have meets $`s,s,t`$ with $`s\subsetneq t`$, so their colours are $`H(s),H(s),H(t)`$. Hence each nonzero colour class of $`H`$ is an antichain, and $`N=H^{-1}(\omega\setminus\{0\})`$ is a countable union of antichains.
2. Then every branch meets $`N`$ in a countable set. When $`\mu=\omega_1`$, that set lies below some level $`\beta_y<\omega_1`$. In general it lies below some level $`\beta_y<\mu`$, since countable sets are bounded in a regular uncountable $`\mu`$.
3. Pigeonhole over the pairs $`(\beta_y,\ y\restriction\beta_y)`$, of which there are at most $`\mu\cdot\theta<\aleph_{\omega+1}`$, gives $`\aleph_{\omega+1}`$ branches with the same $`\beta`$ that all pass through one node at level $`\beta`$.
4. Any two of these branches meet at height at least $`\beta`$, so outside $`N`$. That is a colour-0 homogeneous set of size $`\aleph_{\omega+1}`$.

So a ZFC colouring must use the well-order of $`\omega_{\omega+1}`$ (Sierpiński-type comparisons) or scales, not just the tree structure. The same pigeonhole kills every colouring that depends only on $`\Delta(x,y)`$.
