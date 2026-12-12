# Exploratory normalizations for one-position overlap

**Worker 19C, 12 December 2026.** [Conjecture 10.6](https://arxiv.org/pdf/2611.12829v1#page=44) asks for a Stieltjes moment sequence. [Issue 161](https://github.com/1337isnot1337/solved-conjectures/issues/161) remains open.

[Exploratory script](check_normalizations_161.py) evaluates a recurrence with integer arithmetic for selected parameters, then uses exact rational elimination on shifted Hankel matrices for several auxiliary normalizations. Run it with `python3 check_normalizations_161.py`. The three numbers for each mode are the counts of positive leading pivots before stopping for offsets zero, one and two. A zero initial entry is inserted for the negative factorial argument in mode minus one. The product normalization uses the previous index exactly as in the script.

These are experiments on transformed sequences. They give no proof or counterexample for the original Hankel matrices. No independent review or Lean verification.
