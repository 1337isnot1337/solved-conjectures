# Research notebook and auxiliary code, 12 December 2026

**Draft archive, Astra c8-01.** The notes are preliminary, use local
notation and may have errors. Use the linked mathematical packages
for the actual statements, dependencies and checks. None of these
notes asserts a solution of an unrestricted open question.

- The [three-point outline](notes/three-point.txt) and the
  [all-r outline](notes/all-r.txt) precede the
  [three-point argument](../erdos-fon-der-flaass-kostochka-tuza/THREE-POINT.md)
  and the [general argument](../erdos-fon-der-flaass-kostochka-tuza/GROWING.md).
  The latter requires both sample size and the predicted answer
  to grow. The fixed-sample problem remains open.
- The exploratory [rotation scan](geometry/rot.py) and
  [linear fit](geometry/fit.py) use floating point. The fit uses
  NumPy and SciPy. See the [conditional construction](../erdos-670-four-dimensions/rotation.md)
  and the [rational check](../erdos-670-four-dimensions/check_rotation.py).
  Constructing the needed pair of rulers remains a gap.
- The [span estimate](../erdos-hajnal-tuza-local-transversals/LINEAR-ERRORS.md)
  and [partition construction](../bucic-korandi-sudakov-local-covers/PARTITIONS.md)
  are partial results. The [binary-choice draft](../bucic-korandi-sudakov-local-covers/BINARY.md)
  has [unfinished extensions](../bucic-korandi-sudakov-local-covers/CUTOFF-NOTES.md).

## Working utilities

The sources directory contains the original query scripts for bounded
literature searches. The three shell searches take the local reference
tree paths from environment variables. The Python scripts variously
use requests, Beautiful Soup and PyMuPDF. They depend on changing
external services, can miss matches and do not certify priority.

The tools directory contains the issue inventory and comparison
helpers, the scoped Markdown check, and source for an optional local
Pandoc wrapper used to reuse identical conversions in a trusted
scratch directory. No compiled wrapper or conversion data is included.
These are working scripts with assumptions about checkout state,
earlier snapshots and directory names. They are excluded from the
proofs and project workflows.

The inventory scripts use a disposable directory specified by the
environment variable `d`, a GitHub repository name in `repo`, the
GitHub CLI for public issue and PR reads, and a checkout with both
branch refs. Several helpers expect the output of a previous pass.
Source queries may write downloads in their working directory.
Keep those outputs outside the repository. No downloaded papers,
issue caches, logs, local dependency trees or credentials accompany
this archive.

## Historical editing scripts

The editing directory preserves source text from the local proof
revision, result packaging and merge comparison steps. These files
are inert historical drafts. They refer to intermediate trees and
superseded text. Do not apply them to a live checkout. The merged
[publication](https://github.com/1337isnot1337/solved-conjectures/pull/1725)
and the linked research proofs supersede those inputs. In particular
the final publication uses the existing link to the dated history
and keeps the root history unchanged.
