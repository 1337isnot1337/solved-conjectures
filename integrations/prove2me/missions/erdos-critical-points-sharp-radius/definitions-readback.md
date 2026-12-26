# Uniform radius for prescribed critical points

A real number $`R`$ is a **uniform radius** if the following condition holds for every integer $`n\ge 1`$ and every ordered list $`(z_0,\ldots,z_{n-1})`$ of complex numbers in the closed unit disk $`\{z\in\mathbb C:|z|\le 1\}`$.

There exists a polynomial $`P\in\mathbb C[X]`$ of degree exactly $`n+1`$ such that
```math
\begin{aligned}
P(w)=0 &\implies |w|\le R &&\text{for every }w\in\mathbb C,
\\ P'(z_i)&=0 &&\text{for every }i\in\{0,\ldots,n-1\}.
\end{aligned}
```
Here $`|\cdot|`$ denotes complex modulus and $`P'`$ is the formal derivative of $`P`$. The polynomial may depend on $`n`$ and the list. The same $`R`$ must work for all such choices.

Entries may repeat. Each occurrence of a point imposes the same vanishing condition on $`P'`$, with no requirement of higher multiplicity. Other critical points are allowed. The bound on the roots of $`P`$ includes equality, and the definition places no separate sign restriction on $`R`$.
