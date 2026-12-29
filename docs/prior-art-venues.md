# Prior-art venues

Before claiming a target, and again before publishing, check every venue on this page for an earlier resolution of the exact statement. Earlier resolutions of this collection's targets have mostly turned up here, not in journals or arXiv title searches. When an audit finds a miss in a venue that is not listed, add the venue.

The audits behind this list are the [26 November audit](https://github.com/1337isnot1337/solved-conjectures/pull/891) and the [29 November audit](verification/prior-art-audit-20261129/README.md). The withdrawals are recorded in [HISTORY.md](../HISTORY.md).

The [14 December review](verification/prior-art-audit-20261214/README.md) includes a [per-record ledger of queries, matches and scope decisions](prior-art-screen-20261214.tsv).

The [third catalogue review](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/third-catalogue-review-20261228.md) found an earlier preprint through a closed issue. Search comments and review threads as well as titles and opening descriptions. Follow links to attachments. Compare the theorem in the earliest available version with the exact project statement.

## Venues where earlier resolutions were found

**[Epoch AI](https://github.com/epoch-research/LeanOpenProblems-results) and [Plasma AI](https://github.com/plasma-ai/erdos).** Read the passing declarations and any lemmas supplying witnesses. Check research notes as well as claim summaries. Compare GitHub branch activity with the files at each revision. A force push can hide an earlier public proof. See the [examples for Erdős 66, 104 and 158](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/priority-20261228.md).

**[World Research State](https://worldresearchstate.com/) and its [public paper archive](https://github.com/eli3360593302-hue/published-preprints).** A DataCite abstract may remain available after the original deposit disappears. Search the archive by exact title, author and problem number. Compare the statement in the earlier version. For Beringer’s Conjecture B, [the registration](https://api.datacite.org/dois/10.5281/zenodo.25124625) dates the announcement to 12 December. A [public copy](https://github.com/eli3360593302-hue/published-preprints/blob/f52fecd9c37f67ba04f18824591652e4db908d3c/papers/n1212-p03-36473/v1.0/Strong%20kernel-perfectness%20of%20all%20private%20subdivisions%20does%20not%20imply%20Boolean%20safety.pdf) establishes that the [same counterexample](https://worldresearchstate.com/research/papers/WRS-P007867/v/1/paper.pdf#page=3) was available by 18 December, before the project's 27 December proof. A title match alone cannot establish that two PDFs are identical.

**Zenodo, figshare and ResearchGate, through DataCite.** This is where most misses were found.

- Search with `https://api.datacite.org/dois?query=<terms>&page%5Bsize%5D=50`. Use the conjecture authors' surnames and the object's name, and also quoted phrases. The Zenodo API may refuse automated requests, but DataCite answers.
- For numbered problems also search by the bare number and check authors’ lists of deposits. A generic title can hide a full paper. Compare the [file dates](https://zenodo.org/api/records/24988604/files) and [metadata revisions](https://api.datacite.org/dois/10.5281/zenodo.24988604/activities) against the actual theorems. The [Erdős 611 deposit](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/second-catalogue-review-20261228.md#clique-transversals) originally had just the title “611”. Check access and embargo history when available. A creation timestamp alone does not establish the date of public access.
- Date a record by `attributes.created`. Check `relatedIdentifiers` for later versions, and confirm that the dated version already contains the theorem.
- For a Zenodo concept DOI, identify the version that actually states the theorem. Record its own DOI, file name, checksum and release date. Check later revisions for changed hypotheses, withdrawals and corrected proofs. If only an abstract survives, identify the claim it announces and leave the contents of the missing file unverified.
- Earlier resolutions found here:
  - Kessler (Nuttall)
  - Koide on figshare (Ma–Tang)
  - Wu (Heim–Neuhauser)
  - River Zhang (Welton–Khudairi–Tuite)
  - Peng (Zhang's Question 8.4)
  - Ziegler (Higashitani–Kummer–Michałek)
  - Li–Yeroushalmi (Sokal)
  - Yao (Byrne–Tait)
  - Ye (Lambie-Hanson–Uhrik)
  - Ma (Dilcher–Kidwai–Tomkins)
- Partial overlaps found here: Li–Wang, Kumar, Yonezu.
- ResearchGate DOIs have the prefix 10.13140 and figshare DOIs 10.6084.

**The Omega Institute tracker** (`the-omega-institute/trureturing`).

- Check issues and pull requests, including open "preregistration" issues, which can already contain a complete proof. Also check the `Problems/*.md` records on branch `dev`, whose front matter gives the source DOI, and the research pages on trureturing.org.
- Search with `gh search issues --repo the-omega-institute/trureturing "<terms>"` and `gh search prs` with the same arguments.
- Date by issue or pull-request creation and merge times.
- Earlier resolutions found here:
  - issue 19829 (CUT Family B)
  - pull request 13635 (Zhang's Question 8.4)
  - issues 8611 and 23099 (Benfield–Lippard)
  - pull request 33676 (González D'León–Wachs)

**Principia Math** (`PrincipiaMathOrg/math-solutions`).

- Clone the repository and grep `mathdb/Principia/MathDB/Problem*.lean` and `site-backup/mathdb-*/*-solution.tex` for the source authors and arXiv numbers.
- Date by GitHub's push records, `gh api repos/PrincipiaMathOrg/math-solutions/activity`. Commit dates can be set by the author.
- Earlier resolutions found here: Juhnke (problem 405093), Wagner, Kovalev, Rowland–Sistos Barrón, and two Athanasiadis–Chapoton conjectures.

**Kiwi** (`aadrianvv/kiwi-math-slopdrop`).

- The [29 December source register](verification/kiwi-sources.md) lists unavailable links and preserves the original file paths. Use an accessible copy when possible and record the version and Git blob. If access fails, disclose the gap. An unsuccessful lookup is not evidence of novelty.
- With repository access, search the full history and the text at the tip of every branch for the source's arXiv number, the problem number and the proposers' surnames. Search the files that later commits deleted as well (`git log --all --diff-filter=D --name-only`). GitHub code search returns only part of the files.
- The default catalogue `catalog.tsv` on `main` omitted a [proof for Problem 6.19 of Hayman and Lingham](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#univalent-functions), which the earlier review located on the branch `opus-research`.
- Date by GitHub's push records, `gh api repos/aadrianvv/kiwi-math-slopdrop/activity`. An entry can have an earlier draft under another number.
- Earlier resolutions found here: Problems 7.48, 7.53, 8.19 and 6.19 of Hayman and Lingham (R429, S0156, R264 and the proof above).

**`Infinilux/xiaoti-kuangzuo`.** Written answers to questions from recent arXiv papers, some with Lean proofs.

- Clone the repository and search the full text at the tip of every branch for the source's arXiv number, the proposers' surnames and the objects. The repository had no issues on 27 December 2026, so a search of issues does not find it.
- Date by GitHub's push records, `gh api repos/Infinilux/xiaoti-kuangzuo/activity`.
- Earlier resolution found here: Question 3 of [Roldán-Pensado](https://arxiv.org/abs/2612.40327) on alternating Tverberg partitions. The [version with constant 24](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md) also implies the answer to the question of Alon and coauthors on interleaving points.

**Lee Marshall's `ai-math-results`.**

- Check the releases and the `results/` folders.
- Date by release publication time.
- Earlier resolutions found here: the tight six- and seven-speed Lonely Runner sets. Partial overlaps: the six-, seven- and eight-speed spectra.

**`google-deepmind/formal-conjectures`.** Check pull requests and statement docstrings, which often record "solved" with references. Earlier resolution found here: pull request 7250 (Erdős–Hajnal, problem 919).

**Personal Lean and proof repositories.** These are often linked from forum posts. Search with `gh search repos "<terms>"` and date by repository creation and push records. Examples:

- `mnn31/erdos-lean` (Erdős–Hajnal)
- `Andrewyzzz/erdos354` (Yu–Chen, Erdős 354)
- `WanfangChen/Erdos` (Erdős 279)
- `manman4/OEIS_04` (A401948)
- `Kyf-eng/diameter-six-chromatic-trees` (Stanley, diameter six, with Lean)
- `AnctyEnly453/tree-csf-research` (written diameter-six draft)
- `vatskishan03/Hadamard` (Kumar's order-2396 search notes)
- `NikolSavova/erdos-838-convex-subsets` (Erdős–Hammer coefficient one half)
- `rjwalters/lean-genius` (Erdős 85 Lean development)
- `rainwangphy/aftd-platform` (AFTD Lean results, with a blog of announcements)
- `shalunov/math` (planar graphs of bounded degree in one bounded-degree graph; its `invariants-and-universality/Source/index-problems.tex` lists many answered questions on universality and set theory)
- `Pengbinghui/pipeline-math` (Problems 4, 20, 27 and 30c of Cahen–Fontana–Frisch–Glaz on commutative rings, Erdős 477 and 1038 and several COLT problems, with papers and some Lean). `gh api -X GET search/issues` with the topic found it when arXiv, DataCite and web searches did not.
- `munimtechnologies/shifted-lonely-runner` and `NOELOO6/wild-number` (later results that credit earlier ones)

**Other AI result collections, through GitHub code search.** Search the source's arXiv number with `gh search code "<arXiv number>"`. This reads file contents, so it finds repositories that title and abstract searches miss. Earlier resolution found here: `kolinhuang0427/open-math-results` (Petyuk's conjecture on de Bruijn graphs, `targets/petyuk-2210.14762-conj1`). Its `targets/` folders are named by author and arXiv number and include audits with literature notes.

**The conjecture authors' own sites and repositories.** Ryan Halper's proof of Alexandersson's Fuss–Catalan conjecture was first posted on Alexandersson's site, `PerAlexandersson/symmetricfunctions.com`. Problem lists maintained by the authors can also mark solutions.

**Conjectures.io.** Check the [results catalogue](https://conjectures.io/results) by problem number, then read the certification date, review decision and downloadable proof. Compare the exact conclusion and conventions with the primary source. [Erdős 624](https://conjectures.io/results/6f349986-c876-4902-8b27-52f19652d5cb) was certified on 19 November 2026. The 29 November audit missed it. A withdrawn submission to a different registry can still have a certified counterpart here.

**AI-proof registries with Lean checks.** `lefttosolve2/open-math-agents` merges sorry-free Lean proofs of `formal-conjectures` statements. A full answer to Komjáth's property B problem appeared there two days after our partial result. Search its pull requests with `gh search prs --repo lefttosolve2/open-math-agents "<terms>"`.

**Prove2Me and Formalpedia.** Compare mission names and expanded definitions with the [solution archive](https://github.com/prove2me/formalpedia). Check the dated submission and its imports. The exported theorem stub alone does not supply a proof.

**Recent arXiv preprints on the same problem.** A full proof of Bourin's crossed-Heinz conjecture appeared on arXiv a day before our partial theorems. Search recent arXiv submissions by the conjecture's name and by the authors who published earlier partial results, not only forward citations.

**Later papers that imply the result without stating it.**

- Search the forward citations of the primary source: Semantic Scholar `https://api.semanticscholar.org/graph/v1/paper/arXiv:<id>/citations?fields=title,externalIds,publicationDate,abstract&limit=1000`, and OpenAlex `https://api.openalex.org/works?filter=cites:<W id>`.
- Read every citing title and abstract, and open anything on the same objects.
- Examples:
  - Garzón–Madrid (Steinerberger's one-sided delay conjecture)
  - Jin–Li–Hara–Chen (Han–Sabag–Kostina–Hassibi)
  - Salazar (Wang–Yang)
  - Adam–Chabert, a 2023 Springer chapter that answers Problem 17 of Cahen–Fontana–Frisch–Glaz in the last sentence of its abstract. Crossref has no abstract for it, but `ideas.repec.org` does.

## Other venues to check

These have produced partial overlaps or later duplicates, or hold many AI-assisted results.

- **hexagonmath.org.** Search with `https://hexagonmath.org/api/v1/works?q=<terms>&per_page=100`, which returns `createdAt` and `publishedAt`; TeX sources are at `/api/v1/works/<id>/source`. It holds many Erdős-problem papers, including Justin Sun Prize submissions. The search reads titles and abstracts. For a full pass, list a subject with `subject=math.CV` and follow `page.next_cursor`. An answer to [Hayman–Lingham 5.72](https://hexagonmath.org/abs/2612.08320v1) appeared here one day before ours, and our search had left this site out.
- **Dave Goel’s papers.** The site mathpreprints.org and the GitHub account `david44hello` hold several hundred papers from 2026, many on named questions in analysis. One of them answers [Hayman–Lingham 4.24](https://hexagonmath.org/abs/2611.00154v3).
- **The Palomar registry.** Search with `https://data.palomar-registry.org/api/v1/results?q=<terms>`; it lists Lean-backed claims.
- **Justin Sun Prize submissions.** These are pull requests on `TheJustinSunPrize/awards`, with catalogue numbers `JSP-…`.
- **Erdős problems.**
  - The page and forum thread at erdosproblems.com. Forum comments can contain proofs.
  - `https://www.ulam.ai/research/erdos<N>.pdf`.
  - The `ErdosProblems` folder of `formal-conjectures`.
- **OpenAI's manuscript collection.** The index with abstracts is at `https://raw.githubusercontent.com/openai/math/main/CONTENTS.md`.
- **AI-result registries and catalogues.**
  - `lefttosolve2/open-math-agents`, keyed by arXiv number.
  - mathdiscoveries.org.
  - The `graph-theory-AI` repositories, including `graph-conjectures` and `Graph-Theory-LLM-Proofs`.
  - `10m-u/open-problems-catalog`.
  - `suvrit/count-ex-machina`.
  - Valency Hub deposits, DataCite prefix 10.83295.
- **[certXiv](https://certxiv.org/).** Compare the [native records](https://certxiv.org/api/v1/papers?scope=native&view=full&limit=100&offset=0) with the theorem declarations and hypotheses at the linked revisions. The first listing date may precede the version being read.
- **[AI-Has-Taste](https://github.com/ArtificialZeng/AI-Has-Taste).** Search for the original paper identifier as well as the question number. Check the proposed statement, manuscript and audit side by side. See the [Brown comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/brown-mol/ALGEBRA_PRIOR_AUDIT.md).
- **Other forums and preprint servers.** Check [Erdős Problem a Day](https://erdosproblemaday.com/) and the [aiXiv corpus](https://aixiv.online/api/v1/corpus.jsonl). Follow the links to the actual manuscripts and compare their versions.
- **The source itself.** Check later arXiv versions of the source paper, its journal version, and the conjecture authors' later papers. Also check OEIS entry histories for OEIS conjectures and the Kourovka notebook marks for group-theory problems.
- **Named conjectures.** Check the "problems solved since 2015" section of Wikipedia's list of unsolved problems.
- **Social media.** The Graffiti.pc 318 proof was first posted on X.

## Dating and what counts

- Use server-side times. These are DataCite creation, arXiv version 1, GitHub issue and pull-request creation and merge times, release publication times, GitHub push records, and hexagonmath creation and publication times. This repository's date is the first issue or commit with the result.
- An earlier source counts if it proves or disproves the exact statement. A different counterexample or a stronger theorem counts.
- A later source working on the same problem also counts when the statement follows from its results by a short argument, even if the source does not state it.
- A short derivation from an older theorem that never addressed the question does not count. Neither does a partial result. Credit those on the result page instead.
- Third-party work dated after this repository's result, by any margin, does not remove an entry.

## Practical notes

- GitHub's search API allows about 30 requests a minute, shared by all agents on the account.
- The arXiv export API throttles under parallel load. DataCite's arXiv records (prefix 10.48550) and OpenAlex search are substitutes.
- In DataCite queries, do not mix `OR` and `AND` in one query string, which can make one term mandatory and hide matches. Run separate queries instead, and also search by creator name (`creators.name:<surname>`).
- For a partial result, also check whether the full problem has since been resolved, before or after our date, and update any "remains open" wording.
- Do not work around publisher bot protection. Record an unreadable source as a limit.
- Links to third-party GitHub issues or pull requests in a pull-request description or issue comment create backlinks on their pages. Put such links in repository files.
