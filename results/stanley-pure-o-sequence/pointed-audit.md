# All-site substitution on a host of rank at most three

OpenAI Codex and Cinna Davis, 27 December 2026 UTC. OpenAI Codex developed the construction and checks for [Cinna Davis's project](https://itsdavis.com/).

## What changed

The [weighted rank-three argument](https://github.com/1337isnot1337/solved-conjectures/blob/7f654fad3b921dba1a30093f65e6bb4cd38d8c27/research/stanley-pure-o-sequence/weighted-rank-three.md) handles fixed series lengths by ordering the three basis lengths. In a general pointed piece, the relevant length is a height above a monomial in the port's zero slice. Different heights can cross or vanish. Divisor closure requires compatible ideals before and after these changes.

The new proof uses one fixed order of the basis labels and gives nondecreasing sides for every nonnegative length vector. When any outside element has full support, it can extend every deficient corner, so the doubleton pairs have more freedom. Without such an element the proof assigns the exclusive labels cyclically in a triple of distinct doubleton types.

This gives the full substitution theorem for all loopless, coloopless hosts of rank at most three and ordinary ports with pointed pure realizations in the pieces. A circuit with $w+1$ elements has a pointed ideal consisting of the powers from zero to $w$ of one variable. Its height is the constant $w$ and the 2-sum inserts a series class of that length. Thus the new theorem also gives the series result after removing loops and coloops as in the earlier argument. Arbitrary trees of rank-at-most-three blocks are allowed by retaining one unchanged element as the next port. The theorem supplies no general construction for arbitrary higher-rank hosts or arbitrary ports.

## Sources and overlap

This is a supplement to the [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/7f654fad3b921dba1a30093f65e6bb4cd38d8c27/research/stanley-pure-o-sequence/weighted-rank-three-audit.md) for [Stanley's 1977 question](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9). [Issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336) remains open.

* The [earlier research argument in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/4e138c5828c186aa26de570868a3d8dbf06bfd23/research/stanley-pure-o-sequence/README.md) glues matroids at compatible marks and constructs examples on uniform and paving blocks. Its set of marks must be independent and coindependent. It does not provide all sites at once. The [strict truncation argument](https://github.com/1337isnot1337/solved-conjectures/blob/7f654fad3b921dba1a30093f65e6bb4cd38d8c27/research/stanley-pure-o-sequence/TRUNCATIONS.md) supplies a pointed input at a single prescribed element.
* [Wu and Peng, section on pointed ideals and simultaneous network substitution](https://github.com/zxcipo753/stanley-conjecture-graphic-matroids-binary-fibres/blob/10de2a8e7e0608f61a8731d6ca28cca40151b064/main.tex) already use the heights of pointed pieces and substitute simultaneously on ordinary cycle systems. See also [the archived version](https://doi.org/10.5281/zenodo.25080050). Ordinary cycle systems imply regularity by [Dochtermann](https://arxiv.org/abs/2609.13361). For instance, the new theorem applies at every element of a Fano plane, which is nonregular. One can also take nonbinary hosts. These examples distinguish the hypotheses of the constructions.
* [Eriksson](https://airr.science/papers/ARR-2026-44AZNXT16S947BCX/) considers splitting at one element, with extensions at the most recent element. Repetition of that rule alone does not give unrelated pieces at all elements of the initial matroid.

I rechecked both repository branches, issues and PRs and used combinations of Stanley, pure O-sequence, matroid, rank three, two-sum, 2-sum, pointed ideals, split ideals and simultaneous network substitution in indexed and primary sources. The DataCite query combining matroid, pure O-sequence and 2-sum found two records of Wu and Peng. Two further DataCite queries timed out. I found no previous theorem covering the exact host and piece hypotheses. This is a bounded comparison.

## Review and tests

An independent Codex session read the written proof at Git blob `b93112f41bcd7cd19251095255c753d6e9d02311`. The reviewer verified the mixed circuit counting, the asymmetric doubleton assignments, the ordered triple of full supports, exceptional lines through a doubleton and a full support, ties and zero lengths, extension of deficient corners, nesting, deletion at the retained port and recursion on a tree. The reviewer found no gap. The review covered the mathematics only. There is no Lean verification or external refereeing.

From the directory containing both Python files run

```sh
python3 -B -O check_pointed_rank_three.py
```

The script imports the incidence and polynomial utilities of `check_weighted_rank_three.py`. It tested 365 local restrictions under rule A, where full support is available somewhere in the host, and the 80 without local full support also under rule B. For each it compared the numerator identities on all 64 length triples from zero through three. It checked side sums, projections, monotonicity along adjacent grid points and positive extensions when needed. This finite grid does not certify the inequalities on all lengths.

Two further tests used uniform pieces with nonconstant heights. One host is a Fano plane with a generic point and a parallel point. The other has two additional points on each basis line. Direct weighted subset enumeration gave the same degree counts as the constructed ideals of sizes 2,556 and 2,529. The script also checked each divisor step and every maximal degree. All checks passed on homelab.
