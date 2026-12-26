# Checking the finite examples

The counterexample and ratio estimate are proved on paper. The small examples below test the definitions and closure argument. Their independence ratios are too large to give the counterexample by the bound in the proof.

The script uses Python 3.10 or later and only the standard library. Use Python with assertions enabled. It constructs the base and lists and checks the explicit full coloring. It then exhausts proper full colorings with the two colors on each connecting edge identified under their independent swap symmetry. For each coloring it constructs the missing sets and runs the source's closure directly. It checks the forced connecting edges, the degree bound, reachability of the incident colors and the inclusion of the claimed edges in the conflict graph. With at most six centers it tests the gain bound over all subsets of centers. Every eligible leaf can be included at once, since every eligible leaf is isolated in the conflict graph.

## Expected counts

These counts can be checked without running the script. For one copy of $F$, first choose at each center $x$ the incident edge $s(x)$ whose color $p_{s(x)}$ the leaves do not use. This determines the leaf colors uniquely by the two directions along the path of consecutive pairs. An edge $xy$ can then take $p_{xy}$ in place of $c_{xy}$ exactly when $s(x)=s(y)=xy$. Such edges form a matching. Equivalently choose the matching $M$ that takes its $p$ colors first, then choose $s(x)$ arbitrarily at all remaining vertices. Thus the count per copy is

```math
 Z(F)=\sum_{M\text{ a matching of }F}\prod_{x\notin V(M)}\deg_F(x).
```

The copies contribute independently after fixing the connecting colors. For a single edge, a path on three vertices, and a five-cycle, the values of $Z$ are respectively $2$, $4$, and $32+5\cdot8+5\cdot2=82$. In order, the four examples should give

| Base | Number of copies | Full colorings up to swaps | Subset comparisons |
|---|---:|---:|---:|
| Single edge | 2 | 4 | 64 |
| Three-vertex path | 2 | 16 | 1,024 |
| Three-vertex path | 4 | 256 | 0 |
| Five-cycle | 2 | 6,724 | 0 |

The independent reviewer also calculated these four counts. They are predictions from the construction. An execution report, if supplied, is separate. No Lean verification is claimed.
