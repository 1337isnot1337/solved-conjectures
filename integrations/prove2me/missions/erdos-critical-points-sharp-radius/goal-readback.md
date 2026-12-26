# Sharp radius for prescribed critical points

Prove that $`\sqrt{3}`$, the positive square root of $`3`$, is the least real number $`R`$ with the following property.

For every integer $`n\ge 1`$ and every ordered list $`(z_0,\ldots,z_{n-1})`$ of complex numbers satisfying $`|z_i|\le 1`$ for all $`0\le i<n`$, there exists a polynomial $`P\in\mathbb C[X]`$ of degree exactly $`n+1`$ such that
```math
P'(z_i)=0\quad(0\le i\lt n)
\qquad\text{and}\qquad
|w|\le R\quad\text{for every }w\in\mathbb C\text{ with }P(w)=0.
```

Here $`|\cdot|`$ is the complex modulus and $`P'`$ is the formal derivative. The list may contain repetitions. Repeating a point imposes no higher multiplicity on the corresponding zero of $`P'`$. Additional critical points are allowed. The polynomial may depend on the length and entries of the list.

The claim has two parts.

1. For every such list, one can choose $`P`$ with all its roots in the closed disk $`\{w\in\mathbb C:|w|\le\sqrt{3}\}`$.
2. For every real $`R<\sqrt{3}`$, including negative values, there exist an integer $`n\ge 1`$ and a list of $`n`$ points in the closed unit disk such that every complex polynomial $`P`$ of degree exactly $`n+1`$ satisfying $`P'(z_i)=0`$ for all $`0\le i<n`$ has at least one root $`w`$ with $`|w|>R`$.
