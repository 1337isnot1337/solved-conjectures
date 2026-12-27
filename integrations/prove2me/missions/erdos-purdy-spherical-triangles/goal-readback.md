# G1 — Uniform triangle bound in English

For every real $`\varepsilon>0`$ there exists a real constant $`C>0`$, depending only on $`\varepsilon`$, with the following property.

Choose any center $`o\in\mathbb R^3`$, any real radius $`r>0`$, and any finite set $`P`$ of points all at Euclidean distance exactly $`r`$ from $`o`$. Choose any real side lengths satisfying
```math
  0\lt a\le b\le c\lt a+b.
```
Then at most
```math
  C\,|P|^{12/7+\varepsilon}
```
unordered three-element subsets of $`P`$ form triangles similar to the triangle with sides $`a,b,c`$. Specifically, a subset counts once if its three points admit a labeling $`x,y,z`$ and a common scale $`t>0`$ for which the straight-line distances from $`x`$ to $`y`$, from $`y`$ to $`z`$, and from $`z`$ to $`x`$ are respectively $`ta,tb,tc`$.

The bound holds for every size of $`P`$. The same constant works for all spheres, point sets and allowed shapes, with the count taken separately for each shape.
