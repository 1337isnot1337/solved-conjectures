# A lower bound on the number of lines in a two-design

Let $`n\ge 3`$ be an integer, put $`v=n^2+n+1`$, and let $`V=\{0,1,\ldots,v-1\}`$. For $`S\subseteq V`$, a **two-design on $`S`$** is a set of distinct subsets of $`S`$, called lines, each with at least two points, such that every pair of distinct points of $`S`$ lies on exactly one line. Line sizes may vary.

Consider the following three classes of designs on $`V`$.

A **near-pencil** contains a line of size $`v-1`$.

A **projective plane of order $`n`$** has exactly $`n+1`$ points on every line.

A **one-line break** is a family of the form
```math
(\mathcal P\setminus\{L\})\cup\mathcal R,
```
where $`\mathcal P`$ is a projective plane of order $`n`$ on $`V`$, $`L\in\mathcal P`$, and $`\mathcal R`$ is a two-design on the point set $`L`$ with at least two distinct lines. The replacement retains the original point labels and may have lines of different sizes.

Every two-design $`\mathcal L`$ on $`V`$ with at least two lines that belongs to none of these three classes satisfies
```math
|\mathcal L|\ge n^2+3n+1.
```

The requirement of at least two lines excludes the design $`\{V\}`$. The exclusion of one-line breaks applies whenever even one choice of $`\mathcal P,L,\mathcal R`$ yields $`\mathcal L`$. The bound includes $`n=3`$ and allows equality.
