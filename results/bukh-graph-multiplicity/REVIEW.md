# Review and checks for Bukh’s eigenvalue conjecture

27 December 2026 · [Issue 3281](https://github.com/1337isnot1337/solved-conjectures/issues/3281)

## Scope

We read the inequality in [Conjecture 5, page 7 of the fifth arXiv version](https://arxiv.org/pdf/1508.00145v5#page=7). Both proofs fix $`\lambda`$ before varying the graph order. The graph is simple and undirected. Connectedness is not required. The multiplicity is for the ordinary adjacency matrix. Conjugacy gives the upper bound. The construction applies at every sufficiently large graph order and does not assert an error uniform in the algebraic integer.

The local model uses the work of [Mahmoud Elgamal, §§2–3](https://arxiv.org/pdf/2612.22046#page=3). [Bukh, Lemma 27 and §5.6](https://arxiv.org/pdf/1508.00145v5#page=19) gives the passage to graphs. OpenAI Codex and Cinna Davis supply the rank-one correction and the quantitative argument with one auxiliary coordinate. See the [prior-work record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/PRIOR-ART.md) for the scope of the literature search.

## Independent readings

An independent OpenAI Codex reader checked the source, the role of Elgamal’s Proposition 10 and both theorems of the [main proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/PROOF.md). The reader checked the two quadratic polynomials even when the second drops degree, selection of residues at 3, the rank-one identity, avoidance of old denominator primes and the last simultaneous approximation. The reading also covered the two cases of the reduction modulo 2, diagonalization by splitting off odd lines, the dual bases at odd primes, both signs in the affine construction and the order of the limits. The reader found no mathematical gap and suggested explaining convergence in the square-root calculation. The revised text specifies $`x=1`$ in the nilpotent case and explains the Cauchy sequence. The reader confirmed the revision.

An independent Claude reader checked the [quantitative proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/RATE.md), taking the fixed matrix with local bases and the graph construction from the main proof as inputs. The reader checked uniform precision for arbitrarily many steps, the norm congruences, the nonzero product modulo each exceptional prime, the bounds on minors, the pivot decomposition, denominator clearing and the final two error estimates. The reader found no gap and suggested making the empty set of exceptional primes and the unused vertices explicit. The reader confirmed both changes in the revised estimate.

| Text | SHA-256 |
| --- | --- |
| Main argument, first reading | `537ef0ea611951ad7a63cac5cb39faa0c23f724fa2e1bb7eea7fbd48a8ccf1d9` |
| Main argument, revised and confirmed | `9ade29bfe98a94aacc75751bddd11a95c28a50443edda37c2ad17bd700a5d7c2` |
| Estimate, first reading | `46cbdbcb861a485e56e61c818bacb6253d1005723426bc83bdf09f321dd5f96f` |
| Estimate, revised and confirmed | `abb910bc420ca9f2d185ffe00cbae000d9b7112289268de305510889f19108af` |

The digests above identify the [research texts](https://github.com/1337isnot1337/solved-conjectures/commit/645ded3b04f97e40016e0ed6d1199f6d3c9689e5). In the published proof the row break in the two-case formula starts the next line so that GitHub renders it correctly. The published estimate pins the link to the main proof to the research commit. These internal readings predate the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/FORMALIZATION.md). They used no external referee report or computational assumption.

## Hand checks

* The new-prime identity can be checked on $`X=\mathop{\mathrm{diag}}(0,1)`$ and $`v=(1,2)^{\mathsf T}`$. Here $`P=5`$, $`b=4`$ and $`y=(0,2)^{\mathsf T}`$. The integral part $`X-yy^{\mathsf T}/b`$ vanishes. The reflected matrix is the outer product of $`(-4,-3)^{\mathsf T}/5`$ with itself. In (2) the last term gives exactly that matrix since $`2v/P-y/b=(4,3)^{\mathsf T}/10`$. No division by $`b`$ occurs unless a new prime has been found and $`b`$ is a unit there.
* For the quantitative argument take two one-coordinate blocks and one extra coordinate, with reflecting columns $`(1,0,2)^{\mathsf T}`$ and $`(0,1,2)^{\mathsf T}`$. Both norms are 5. Their dot product is 4, and the entry in row 2, column 1 of the second reflection times the first is $`16/25`$. Thus the valuation can reach $`-2`$, while all minors of order two have valuation at least $`-2`$. Dividing by a pivot of that valuation leaves an integral remainder at 5.
* For a symmetric integer matrix of order $`4dm`$, multiplicity $`4m`$ would account for all eigenvalues by conjugacy. A rank-one subtraction can lose at most one dimension of the eigenspace, regardless of how many entries change. Thus $`4m-1`$ is sharp whenever exact representability fails. The graph estimate uses a different matrix of order $`4dm+1`$ and allows two lost dimensions.
* In the graph blocks the subtraction or addition of the appropriate diagonal has to work even at $`a=0`$. In that case the block is $`J-L_1`$. Distinct points get an entry of 1 just when they lie on different lines of the first direction. The equal-point entry is zero. For a fixed nonzero entry, agreement of distinct points in exactly one direction keeps the block binary. In the quantitative estimate all needed directions exist since $`C^m\le n^{1/10}\lt q`$ for large $`n`$.
