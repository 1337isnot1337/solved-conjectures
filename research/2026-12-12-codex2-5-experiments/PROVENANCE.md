# Source search and integration scripts

**Historical working files, 12 December 2026.** The proof packages and audited scripts take precedence over all drafts here. For the mathematical experiments see [the experiment notes](README.md). Downloaded material, local responses, account data, working logs, dependency trees and caches are excluded.

## Literature searches

[The multi-index query driver](literature/priorScript.py) uses a JSON object supplied through `OBJECTS` with a list of `titles`, optional paper `ids`, optional `alt` query count and optional extra requests in `other`. It writes under `WK` and `OUT`. The [metadata filter](literature/sortart3.py) reads this directory with a title expression supplied through `DES`. The [GitHub issue query script](literature/checkgitnow.py) takes a mapping called `QUERIES` and output directory `ROOT` under `WK`. Supply only trusted local filenames and query inputs. The programs make network requests and write files at top level.

The other scripts include earlier filters, target-specific queries for [Erdős 719](literature/a719.py) and [linear hypergraphs](literature/a1648.py), and a [DataCite follow-up](literature/postData.py). They record the search methods, including alternatives tried when individual services failed. They depend on external services and some expect output directories to exist. Search coverage was bounded. The scripts do not establish novelty.

## Historical integration code

[Archived sources](archive/) are stored as text to prevent unintended execution. They include the snapshot comparisons, candidate assembly and ranked-row merger, the dated-history move and the Git tree checks for concurrent edits on research. These utilities are tied to particular commits, including local predecessors with the same proof blobs as the pushed commits. They assume a particular working directory and environment, and some alter files or attempt repository writes. Authentication setup and machine-specific paths have been removed. Do not run them against a working checkout or a live repository.

[PR 1797](https://github.com/1337isnot1337/solved-conjectures/pull/1797) and [PR 1939](https://github.com/1337isnot1337/solved-conjectures/pull/1939) give the integrated proofs. Both merged. The [Tuza exchange](../tuza-conjecture/CONTACT-DRAFT.md) remains an unreviewed local observation.

The archived validation commands, request retry code and inventory filters retain their historical filenames or descriptive names. Process controls for the old jobs were removed. The shared Pandoc dependency and all generated data are excluded.
