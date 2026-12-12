# Research notebooks from 12 December 2026

**Draft branch only.** This is a preservation snapshot at the owner's wrap-up instruction. Do not merge the archive into the catalogue. The files are working programs, drafts and numerical experiments, including superseded ideas and failed approaches. No new conclusion follows just from an experiment in this archive. No independent review or Lean checks.

## Which results to read

- For [#1759](https://github.com/1337isnot1337/solved-conjectures/issues/1759), start with the [universal-expansion theorem](../komornik-upper-gaps/universal-expansions.md) and its [conjugate refinement](../komornik-upper-gaps/conjugates.md). The [tile argument for Garsia bases](../komornik-upper-gaps/garsia-draft.md) is an unreviewed candidate. The [remaining approaches](../komornik-upper-gaps/open-directions.md) record the obstacles in passing from orbit density to covering at a prescribed depth. The original conjecture remains open. The files under `kgap/finite` are the exact-polynomial and numerical return graph searches. `kgap/perron` also preserves an unintegrated publication patch generator and audit text for the refinement, intended to follow [#1921](https://github.com/1337isnot1337/solved-conjectures/pull/1921).
- For [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155), use the [published proof and checks](https://github.com/1337isnot1337/solved-conjectures/tree/c9f447dff4917b018e1f9896022dec2c262e1362/results/wild-number-complete-graphs) for the sixteen landed cases. See [paired closures](../wild-number-complete-graphs/paired-closures.md), [rooted starts](../wild-number-complete-graphs/rooted-starts.md), and [conditional cut overlaps](../wild-number-complete-graphs/conditional-overlap.md) on research for the follow-up at 15. Orders 15, 21, 22, 27, 28, 33 and 34 remain. The work on 15 reduces the number of possible failures and gives joint bounds. It still needs a uniform argument producing one valid layout. The order 33 experiments in the marked-cut search have no such certificate either.
- Under `wild`, the order and absolute-cover calculations are in `order` and `abs`. Subdivision and marked cut experiments are in `h7`, `h9` and `hmark`. Rooted and paired order-15 searches are in `fifteen`, including its `all`, `anchor` and `merge` subdirectories. The other directories contain the linear, semidefinite, moment and counting experiments. Use the checked verifiers for all published bounds. Numerical optimization here was used for discovery and may fail to certify a bound even when a later verifier succeeds.
- The `sail` scripts are literature-search helpers only. They do not claim any mathematical result.

## Provenance and use

The wild-number work builds on [NOELOO6's wild-number repository](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37). Credit the original authors for the existing proofs, data, constructions and verifier components. See each proof for the exact dependency revision. Some scripts expect a separate checkout named `ext`, working folders beside it, or input from another experiment. Hardware-specific paths have been removed. This archive is for recovering research, not a standalone build. The prototypes used C++20 and Python with packages including NumPy, SciPy, python-flint, CVXPY, Clarabel and HiGHS. Some scripts generate or overwrite data. Read the relevant driver first and use a disposable working directory.

The [reuse list](reuse.tsv) identifies files already present by Git blob ID on the listed branch or upstream revision. Original proof drafts are stored as plain text with the suffix `.md.txt` so that their superseded cross-references cannot be mistaken for current navigation. [Numerical outputs](tables.tar.gz) include coefficient tables, working certificates, diagnostic results and finite-search transcripts, with a [SHA-256 inventory](tables.sha256). The data archive contains no builds, toolchains or pickled Python objects. Regenerate disposable binaries and intermediate caches using the research sources. External papers, repository clones, private coordination and access data are excluded.

## Supplementary inputs

The final source inventory also recovered the [early root experiments](wild/side/) and their exploratory linear programs. In a fresh disposable directory, run `init.py` there to regenerate its own local pairs cache before using `lp2.py`. The original scripts assume local input paths. The reference snapshots for the literature searches are external dependencies. The two [inventory scripts](coordination/) used public issue and pull request data for reconciliation. Their local inputs are omitted.

| Working data | SHA-256 list | Contents |
| --- | --- | --- |
| [Additional tables](extra-tables.tar.gz) | [Hashes](extra-tables.sha256) | Numerical transcripts, coefficient tables, moment computations and price data |
| [NumPy arrays](arrays.tar.gz) | [Hashes](arrays.sha256) | Root scores, incidence matrices and reduced systems |
| [Pair indices](pair-indices.tar.gz) | [Hashes](pair-indices.sha256) | Order 15 enumeration used by [the merging experiment](wild/fifteen/merge/base.py), stored as little-endian signed 32-bit integers |

These data include exploratory calculations that were later superseded. The checksums verify preservation only. For mathematical statements use the proofs and verifiers linked above.
