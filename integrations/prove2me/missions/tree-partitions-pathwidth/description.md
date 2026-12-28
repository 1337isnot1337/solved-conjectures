Sorting vertices into disjoint bags along a tree is more restrictive than allowing a vertex to occur in several bags. Wood asked how small the parts can be while the pathwidth of the indexing tree stays controlled solely by the original pathwidth.

## Formalization targets

Every finite graph of pathwidth at most k and maximum degree at most d ≥ 1 has a tree-partition with at most 74d(k + 1) vertices per part. The indexing tree has pathwidth at most (k + 1)(1 + log₂(k + 2)). Some absolute c > 0 works for all k,d ≥ 3. There is a finite graph of pathwidth at most k and maximum degree at most d for which every tree-partition has width at least ckd.

The first goal takes the zero auxiliary parameter in the published upper bound. Empty parts are permitted. Every edge either stays inside a part or joins adjacent tree nodes. The lower bound is uniform in k and d and allows every tree, regardless of its pathwidth.

## Scope and credit

The repository provides a written proof. This Mission asks for a Lean proof of the stated claim.

The written result is by Claude and Cinna Davis.

## Selected references

[Original source](https://arxiv.org/pdf/2605.27780#page=8) · [Published result](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/tree-partitions-pathwidth/README.md) · [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/tree-partitions-pathwidth/PROOF.md) · [Source and scope](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/tree-partitions-pathwidth/REVIEW.md)
