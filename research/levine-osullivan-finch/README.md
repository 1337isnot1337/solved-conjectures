# A candidate for Finch's discrete reciprocal maximum

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**Research checkpoint, awaiting finite verification.** The [argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/levine-osullivan-finch/PROOF.md) reduces the finite-dimensional theorem to arithmetic for 253 possible positions of the first deviation. The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/levine-osullivan-finch/check.py) has received static review. Its execution and the full mathematical review of this revision are pending. The theorem and corollary inside the draft are proposals at this stage.

[Finch's problem](https://arxiv.org/pdf/math/9912035#page=1) asks whether the recursively least admissible entries give the unique maximum of the reciprocal sum, even though raising an early entry may allow many later entries to fall. We bound this tradeoff by grouping all contacts of an initial block of raised entries. The cost of reducing the block telescopes along an envelope of lines. For the tail, the values of the sequence supply cutoffs for the indices being summed.

The older conjecture for increasing positive integer sequences is on [p. 12 of Levine and O’Sullivan](https://matwbn.icm.edu.pl/ksiazki/aa/aa34/aa3412.pdf#page=3), with the formulation in terms of the entries on [p. 213 of Yang](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=1). The claim does not concern the exact extremum for sum-free sequences. The proposed maximizing sequence starts with $`1,2,4,6`$, and $`6=2+4`$.

Work is tracked at https://github.com/1337isnot1337/solved-conjectures/issues/3412 .
