# The covering index of convex bodies: three problems of Bezdek and Khan

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3581

The covering index of a convex body $`K`$ is $`\mathop{\mathrm{coin}}(K)=\inf_{0<\lambda\le1/2}N_\lambda(K)/(1-\lambda)`$, where $`N_\lambda(K)`$ is the least number of translates of $`\lambda K`$ that cover $`K`$. Bezdek and Khan asked three questions about it in 2015. All three have negative answers:

1. $`\mathop{\mathrm{coin}}`$ is not upper semicontinuous, in any dimension $`d\ge2`$.
2. $`\mathop{\mathrm{coin}}(K_1+\dots+K_n)`$ can be smaller than every $`\mathop{\mathrm{coin}}(K_i)`$, in every dimension $`d\ge2`$ and for every $`n\ge2`$. So both the inequality with the maximum and the weaker one with the minimum are false.
3. The ball does not maximize $`\mathop{\mathrm{coin}}`$ in any dimension $`d\ge26`$. Products of discs have $`\mathop{\mathrm{coin}}(D^k)=2\cdot7^k`$, which is exponentially larger than $`\mathop{\mathrm{coin}}(B^{2k})=2^{2k+o(k)}`$.

The first two answers come from one family of hexagons: sections of a cube parallel to its regular hexagonal section and close to it.

- [PROOF.md](PROOF.md) is the full proof.
- [SOURCES.md](SOURCES.md) gives the exact targets and the search for earlier work.
- [check.py](check.py) repeats the main inequalities by computer, the hexagon part in exact rational arithmetic. The proof does not depend on it.

What stays open: whether the ball maximizes $`\mathop{\mathrm{coin}}`$ in dimensions $`3`$ to $`25`$. In the plane it does, by Bezdek and Khan.

Status: written proof, passed by two independent readers, see [REVIEW.md](REVIEW.md). No Lean proof.
