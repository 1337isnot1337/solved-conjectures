# Designs on labelled points

For a nonnegative integer $`v`$, let $`V_v=\{i\in\mathbb N:i<v\}`$, with $`0\in\mathbb N`$. A line family is a set of subsets of $`V_v`$. Neither points within a line nor lines within a family have multiplicities.

## Designs and near-pencils

For $`S\subseteq V_v`$, a family $`\mathcal L`$ is a **two-design on $`S`$** if every line lies in $`S`$ and has at least two points, and each pair of distinct points of $`S`$ belongs to exactly one line of $`\mathcal L`$. Line sizes may vary. If $`|S|\le 1`$, only the empty family qualifies. If $`|S|\ge 2`$, the single line $`S`$ itself forms a design.

A **near-pencil** is a two-design on all of $`V_v`$ with some line $`L`$ satisfying $`|L|+1=v`$. Thus $`v\ge 3`$. The definition asks only for the existence of such a line, which need not be unique.

## Planes and the replacement of a line

For a nonnegative integer $`n`$, put $`v=n^2+n+1`$. The line families of parameter $`n`$ are all subsets of $`\mathcal P(V_v)`$, with no incidence conditions imposed by the parameter alone.

A **projective plane of order $`n`$** requires $`n\ge 2`$ and is a two-design on $`V_v`$ in which every line has exactly $`n+1`$ points. These are all the defining conditions.

A family $`\mathcal L`$ is a **one-line break** of order $`n`$ if there exist a projective plane $`\mathcal P`$ of order $`n`$, a line $`L\in\mathcal P`$, and a two-design $`\mathcal R`$ on $`L`$ with at least two distinct lines such that
```math
\mathcal L=(\mathcal P\setminus\{L\})\cup\mathcal R.
```
The replacement uses the original labels of the points of $`L`$. Its lines need not have equal sizes. The lower bound on their number excludes the trivial replacement $`\{L\}`$. For $`n=0`$ or $`1`$, neither a projective plane nor a one-line break qualifies.
