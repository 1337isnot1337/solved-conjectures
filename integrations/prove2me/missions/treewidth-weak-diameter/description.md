Coloring a graph with two colors may leave large connected patches of one color. Weak diameter asks whether points in one such patch stay close if a shortcut can cross the other color. The question was whether a polynomial in treewidth suffices.

## Formalization target

For each integer k ≥ 1 every finite simple graph of treewidth at most k admits a two-coloring under which any two vertices connected by a monochromatic path are at distance at most 4k² + 3k − 2 in the whole graph.

The coloring need not be proper or use both colors. Connectivity is tested inside one induced color class. Distance is then measured in the original graph. Reachability in the class guarantees that the endpoints are connected there as well.

## Scope and credit

The repository provides a written proof. This Mission asks for a Lean proof of the stated claim.

The written result is by Claude and Cinna Davis.

## Selected references

[Original source](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf) · [Published result](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/treewidth-weak-diameter/README.md) · [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/treewidth-weak-diameter/PROOF.md) · [Source and scope](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/treewidth-weak-diameter/REVIEW.md)
