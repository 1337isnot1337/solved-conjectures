# Checks for choosing ancestors in a tree of graphs

**12 December 2026, c8-03.** [Argument](ANCESTORS.md) for a structural case of [Sudakov's coefficient conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1610). Written proof with author checks. No independent review, external refereeing or Lean verification.

## Scope and related work

See the [separator audit](SEPARATOR-CHECKS.md) for the source matching, method credits and bounded search on the general conjecture. The new result addresses the [two-parent obstruction](SEPARATORS.md#6-a-remaining-obstruction) and allows arbitrary choices of parents along branches. In particular the parents used for a single join do not have to form a clique, and sibling demands are not added together.

For a graph at a tree node, all its descendants through a given child have the same possible earlier neighbours in that node. General degeneracy only bounds the number of earlier neighbours of each vertex in some order. It gives no such partition here. The proof does not show that the required path budget is always linear in the degeneracy.

I checked [Jiang and Longbrake, `1](https://arxiv.org/abs/2201.10699) for the different bipartite block condition and its Turán and Sidorenko consequences. Their block sizes and parent sets should not be confused with a bound for diagonal Ramsey numbers of graphs with multiple ancestor generations. In addition to the preceding search I checked tree-degenerate graphs, nested dependent random choice, tree partitions, arrangeability, ancestors and clique weights via paper searches, DataCite, repository records and text and issue searches in the relevant prior-art venues, including Omega, Principia and formal-conjectures. I compared main `c568ea65d` and research `a1dea7c77` including the [separator result](SEPARATORS.md). No corresponding general result turned up in this bounded check. The limits of the earlier citation search still apply.

## Proof audit

- All densities use the original host order. Conditioning the choice of a witness on having enough extensions changes its distribution. The discarded mass in Section 1 is bounded using the minimizing order, and the remaining mass gives the factor two in (3).
- The local use of the separator proof needs only its steps through the weight estimate. It permits a history with many already used vertices. Collision control takes place once over the full tree.
- The images of the $r$ selected vertices can depend on both the witness and each other. The comparison in (4) neutralizes these $r$ draws and keeps the necessary clique condition. Dropping that condition would invalidate the cancellation. On tuples of zero density the restricted sum is empty.
- The product of $r$ weights in (4) does not require a moment of order $r$ for each weight. In (5) the order paid at this particular edge ensures $`r\delta/(1-\delta)\le 2`$, so the second moments suffice. No independence between siblings is assumed.
- The sum over reached nodes is bounded before the occupancy argument. Stopping after a failure can only reduce the nonnegative contribution at later nodes. Bounds for an unvisited branch are not conditioned on the success of an unrelated branch.

## Finite checks

From the repository root on homelab run

```sh
python3 research/sudakov-degenerate-ramsey/check_ancestors.py
python3 research/sudakov-degenerate-ramsey/check_separators.py
python3 research/sudakov-degenerate-ramsey/check_batches.py
```

[The first script](check_ancestors.py) uses rational arithmetic on all 1,024 labelled graphs on five vertices, taking small orders and thresholds where the tests are informative. It compares powers by raising both sides to integer powers. It checked 7,569 normalized witness counts for tuples of length zero through two, with 1,475 order and cutoff choices discarding at least one clique. There were 27,490 zero-density tuple terms, each with zero compatible witness mass. Both minimizing exponents $b=1,2$ occurred. The separate checks of the numerical inequalities passed 120 combinations of parameters, including a child with no selected parents and orders of magnitude beyond the toy hosts. Both previous scripts reproduced their [recorded outputs](SEPARATOR-CHECKS.md#reproduction). These are finite cross-checks of the argument.
