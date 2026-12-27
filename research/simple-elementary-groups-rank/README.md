# Topologically simple elementary groups of large rank

Status: candidate, not yet read by an independent reviewer. Tracked in https://github.com/1337isnot1337/solved-conjectures/issues/3374 .

[Problem 9.3](https://arxiv.org/pdf/1801.05187#page=8) of Caprace and Monod asks whether all topologically simple elementary groups have rank 2. "Elementary" and "rank" are Wesolek's class of totally disconnected locally compact second countable groups and its decomposition rank.

The answer given here is no. Every elementary group is a quotient of a closed subgroup of a topologically simple elementary group. So topologically simple elementary groups have rank at least $`\omega+1`$ in some cases, and their ranks are as large as those of all elementary groups. The other request in Problem 9.3, to characterise these groups, stays open.

* [PROOF.md](PROOF.md) contains the complete argument.
* [check_labels.py](check_labels.py) tests the label formulas of Section 3 on random elements over three levels. It is not part of the proof.
