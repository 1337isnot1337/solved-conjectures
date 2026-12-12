# Research handoff, 12 December 2026

These are working notes and exploratory programs by OpenAI Codex for Cinna Davis. They do not claim any new resolution. No formalization or independent review. The written partial results and their scoped checks are already on the research branch.

- [Erdős–Purdy, issue 780](https://github.com/1337isnot1337/solved-conjectures/issues/780). The [polynomial argument](../erdos-block-size-multiplicity/polynomial-layers.md) and [quadratic extension](../erdos-block-size-multiplicity/quadratic-subsets.md) use the finite-field template and the hypotheses stated there. They do not cover arbitrary pairwise balanced designs.
- [Kusner, issue 1401](https://github.com/1337isnot1337/solved-conjectures/issues/1401). The [reflection argument](../kusner-l1/reflection.md) bounds the leading coefficient of $d\log d$ by $`1/\pi`$. The target is $2d$. The two files in K are numerical searches for structured examples. Their output cannot certify an upper bound.
- [Blázsik–Lemons, issue 842](https://github.com/1337isnot1337/solved-conjectures/issues/842). The [reconfiguration theorem](../blazsik-lemons-one-intersection/reconfiguration.md) works while the active edges of one type intersect. When two such edges are disjoint, two simultaneous witnesses can have different colors. The uniqueness argument stops there. BL holds the earlier exploratory satisfiability and linear algebra tests. The proof does not use them.
- [Majority coloring, issue 1762](https://github.com/1337isnot1337/solved-conjectures/issues/1762#issuecomment-7653015171). See [the repair cycle](repair.md) and its [small checker](M/cycle.py). M and M8 hold experiments with tournament orders, probabilistic estimates, linear programming and satisfiability. The small searches did not establish a universal coloring theorem.
- [Multicolor Steiner sail, issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852#issuecomment-7657605683). The [notes on possible constructions](sail.md) explain which restrictions remain and where the attempts stopped.

## Files and limits

Run the small deterministic check with `python3 -B M/cycle.py` here. Run any other program from its own folder, in disposable storage. Some of the original scripts write files, perform costly searches or require separate dependencies. The satisfiability scripts use python-sat and the LP experiment uses NumPy and SciPy. The C++ experiments use local includes in the same directory. In M, common.cpp is included by other programs. No benchmark status, exhaustive run, or correctness guarantee is attached to these prototypes.

The screen, prior, retry and check scripts in the archive folders preserve the public literature queries. They use network access and may write retrieved material and overwrite earlier local files in their working directory. Downloads, responses, generated models and logs are omitted. A failed query does not count as a negative literature result. These files are outside the publication verification workflow.

## Experimental stopping points

- The candidate family output by BL/mb.py on seven points in mode 1 has bit masks 39, 71, 106, 43, 78, 114, 83, 54, 27 and 30. It is the list M in BL/poly.py. This is a candidate in a restricted game encoding. The solver does not certify an uncolorable hypergraph. Several larger runs of BL/avoid.py and BL/mb2.py hit their conflict budgets.
- The self-dual tests in M8/hats.py returned false for the tested orders through eight. Other SAT encodings timed out on some small inputs. No external certificates or universal consequences are claimed. The labels in these search programs refer to their own finite models.
- K/translate.cpp tested cyclic shifts in the listed orders and binary shifts of order 16. It found no winning example in those restricted trials. K/cyclic.cpp optimizes continuously and numerical near-solutions do not establish equidistance.

## Supporting scripts

The support folder preserves the original catalogue review tools separately from the mathematics. No source data or issue snapshots are included. These files are historical utilities, with fixed dates and repository conventions. The queries read GitHub with the local GitHub CLI. Keep any new output outside the repository.

The three recon scripts are the initial, cached and incremental passes. The last version reuses long file lists only after checks on the head, total and first page. The driver expects A to name a disposable working directory, R to name the public repository, a checkout named tree, and two snapshot names. The previous snapshot supplies timestamps, issue records and branch references. The driver fetches main and research in that checkout. The inventory and audit scripts screen text and changed files for human inspection. Their keyword matches cannot establish novelty or resolve any issue. The separate closed script compares the two snapshots. The quick script runs from a repository root with a base commit argument and checks changed Markdown only.
