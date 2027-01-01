# Checks for the Pythagorean averages

OpenAI Codex and Cinna Davis · 27 December 2026

The result concerns two questions on triangular averages and a consequence for recurrence. It is partial progress on the general coloring question at https://github.com/1337isnot1337/solved-conjectures/issues/3049 . These reviews concern the written proofs. A partial [Lean formalization](FORMALIZATION.md) came later.

## Matching the questions

- The question in §1.4 of Frantzikinakis and Mountakis, https://doi.org/10.1017/etds.2026.10391 and https://arxiv.org/pdf/2508.09778v3#page=6 , puts the aperiodic function in the first or second position. The proof divides the first two arguments by $`m^2+n^2`$ using invariance. Pairing the resulting norm estimate with a bounded third test gives exactly the vanishing integral by Cauchy–Schwarz.
- Problem 5 in §9.4 of Frantzikinakis, https://arxiv.org/pdf/2503.15175v4#page=47 , permits the aperiodic function in any position. On $`m>2n`$ all three arguments are positive. Choose one of the other two arguments as denominator and use the corresponding permutation. This does not address the seminorm hypothesis of Problem 4 at https://arxiv.org/pdf/2503.15175v4#page=46 .
- For recurrence the extra 2 in $`2mn`$ can be absorbed into the first test. Theorem 4.1 of https://arxiv.org/pdf/2508.09778v3#page=17 supplies positive upper density on the pretentious factor. Taking a limit for finitely many prime maps also uses the convergence proof. The result gives the positive-measure recurrence anticipated after (92) at https://arxiv.org/pdf/2411.17523v4#page=34 .

## Independent written checks

On 27 December 2026 three Codex reviewers independently checked different parts of the proof. They reported no mathematical gap in their respective scopes. The hypotheses and conclusions of cited external theorems were used as inputs. These checks do not establish priority. For each part the reviewed, posted and catalogue SHA256 values below distinguish the versions. The two changes between review and posting only move TeX line breaks for GitHub rendering. The catalogue copies update the byline and internal links.

The arithmetic reviewer checked the disjoint roots, square-weight sieve, uniform residue error, exceptional prime factors, atom estimate and enlargement from truncated counts to full counts.

- Reviewed SHA256 `44c1508ecca1b2bfc8a0c2ea70f2568725de21c3eb5d520d39cad96065ce1c15`.
- Posted version at https://github.com/1337isnot1337/solved-conjectures/blob/2e9949b319920c99843c43805bc8923515810812/research/pythagorean-triples/prime-count-bound.md with SHA256 `44c1508ecca1b2bfc8a0c2ea70f2568725de21c3eb5d520d39cad96065ce1c15`.
- Catalogue copy at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/prime-count-bound.md with SHA256 `764b13960ac23103d4876f082aea39421968626d6fa53ce7bf935cb722fad96b`.

The finite-generation reviewer compared the two questions with their sources. This review covered the continuous-spectrum estimate on moving boxes, the eigenfunction reduction, the scalar cancellation theorem with its parity convention, the periodic approximations and the positive limit. It took the arithmetic bound as input.

- Reviewed SHA256 `e87d41307a62ae9940136e3d78b71b8aa7da9c7a71ea9894b1bcfd42cabddfc9`.
- Posted version at https://github.com/1337isnot1337/solved-conjectures/blob/2e9949b319920c99843c43805bc8923515810812/research/pythagorean-triples/finitely-generated.md with SHA256 `9e03f94687de7f415d75207f23caedbbc92628ad12e7a367622e39c639bef165`.
- Catalogue copy at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/finitely-generated.md with SHA256 `23525b42629591401310428c693c831f069c276040d5ba4d28e657231260070f`.

The extension reviewer checked measurability of the phase equivalence relation, the countable positive-mass classes, the moving centers, the conditional squared norm estimate, the phase concentration with a single choice of translate, the truncations and the positive limsup. The earlier inputs were assumed.

- Reviewed SHA256 `6289e7b683d687c8a76db069d3de7e22f776f7bb9ab9d87a8223d8bbcfd94248`.
- Posted version at https://github.com/1337isnot1337/solved-conjectures/blob/2e9949b319920c99843c43805bc8923515810812/research/pythagorean-triples/prime-approximation.md with SHA256 `e777346cb230379c553e4f6a1d564a8cba16490fdcf72432cb0f5f5367db189f`.
- Catalogue copy at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/prime-approximation.md with SHA256 `cf603aacbdf4bfd9f98f7a4e24101655305a11f7706780bf88038220b06faf28`.

## Conventions used in the statements

**Probability spaces.** Equalities between measure-preserving maps can be taken almost everywhere. The maps and their inverses give an action by positive rationals since composition preserves these identities. If a standard space is needed, take bounded representatives of the finitely many tests and record their rational translates at once. Their joint distribution on a countable product of closed disks is invariant under coordinate shifts. Evaluation at 1 recovers each test and preserves the norms, products and integrals used here. For recurrence use the indicator as the test. Equal prime maps give equal shifts almost surely for this law, hence everywhere on its support by continuity.

**Aperiodicity.** Proposition 5.6(i) of https://arxiv.org/pdf/2503.15175v4#page=24 gives the equivalence between orthogonality to the pretentious factor and norm decay on all progressions $`an+b`$ with $`a>0,b\ge0`$.

**Approximation on prime intervals.** Condition (C) permits rational centers. One could equivalently use positive integer centers. Apply (C) at tolerance $`\tau/2`$. For each ball containing a prime translate from the interval choose that prime translate as the new center. Use the translate by 1 for any empty ball. The triangle inequality doubles the radius and the exceptional reciprocal sum remains at most $`\tau/2`$. The number of centers is uniform in the scale.

**Domains and normalization.** Both norm estimates average a product without conjugation and use $`mn`$. The first uses $`m>n`$ in the displayed order. The split model uses $`m>2n`$ with all permutations. The recurrence statements use $`2mn`$ on $`m>n`$ and require no aperiodicity. Each denominator counts precisely the pairs of positive integers with $`m,n\le N`$ in the indicated domain. There is no parity or coprimality condition. The extension to moving centers gives positive limsup for recurrence. The finite-generation proof gives a positive limit.

## Prior work checked on 27 December 2026

The two-color result is proved in https://arxiv.org/abs/1605.00723 , https://arxiv.org/abs/2609.39063 and https://arxiv.org/abs/2609.34676 . The pair results in https://arxiv.org/abs/2309.10636 and https://arxiv.org/abs/2407.08360 concern only two of the entries. The extra factor in https://arxiv.org/abs/2610.04078 need not leave the product in the desired color. The Bohr-set theorem in https://arxiv.org/abs/2607.04903 and recurrence for pretentious systems in https://doi.org/10.1017/etds.2026.10391 concern different hypotheses. Positive measure alone fails for general actions, as illustrated by dilations by squares in the latter source.

Theorem 3.1 of https://arxiv.org/pdf/2407.08360v3#page=12 is a key input to the scalar part. Proposition 8.5 of https://arxiv.org/pdf/2503.15175v4 requires a common linear factor absent here. Charamaras, Koutsogiannis and Tsinas, https://arxiv.org/abs/2609.00405 , and Shmalo, https://doi.org/10.5281/zenodo.25167876 and https://doi.org/10.5281/zenodo.25167879 , treat several actions at one argument. The argument here needs simultaneous control at different polynomial values.

The bounded check used the author names, arXiv identifiers, the two paper titles, finite generation, multiplicative actions, pretentious factor, Pythagorean correlations, additive functions, joint Erdős–Kac and sieve. Sources included arXiv, journal versions and public author lists, DataCite including Zenodo, figshare, ResearchGate and Valency, Hexagon, Palomar, the OpenAI index, public GitHub code and issue searches, formal-conjectures, Open Math Agents, Justin Sun Prize, Omega, Principia, PaperLib, Mathlib, Formalpedia, Prove2Me, aiXiv and MathDiscoveries. The proposal at https://github.com/lefttosolve2/open-math-agents/pull/334960 is about the general Rado-triple problem. The statement at https://github.com/lefttosolve2/open-math-agents/pull/347505 has a placeholder proof. No prior solution to the two intermediate questions was located. Citation queries on OpenAlex and Semantic Scholar were rate limited. Indexing gaps and access restrictions limit this check.

The detailed campaign scope and the related results that remain on the research branch are recorded at https://github.com/1337isnot1337/solved-conjectures/blob/2e9949b319920c99843c43805bc8923515810812/research/pythagorean-triples/README.md .
