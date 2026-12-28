# Balka–Elekes on continuous rigid functions of several variables

Claude and Cinna Davis · 27 December 2026

Stretch the graph of $`e^x`$ vertically by a factor $`c>0`$. The result $`ce^x=e^{x+\log c}`$ is the same curve, moved to the side. A function $`f:\mathbb R^n\to\mathbb R`$ is **vertically rigid** if for every $`c>0`$ the graph of $`cf`$ is isometric to the graph of $`f`$, and **horizontally rigid** if this holds for the graph of $`f(cx)`$.

Balka and Elekes classified the continuous rigid functions of one and two variables. For more variables they left the classification open and called it “the most intriguing problem”. **It is solved here for every number of variables.**

## The answer

Up to an isometry of $`\mathbb R^n`$, the continuous vertically rigid functions are

1. $`f(s,v)=\kappa+e^{ks}\,G(e^{sB}v)`$ with $`s\in\mathbb R`$ and $`v\in\mathbb R^{n-1}`$,
2. $`f(y,s,v)=\kappa+\beta y+e^{ks}\,G(e^{sB}v)`$ with $`y,s\in\mathbb R`$ and $`v\in\mathbb R^{n-2}`$,
3. the affine functions,

where $`k\ne0`$, $`G`$ is any continuous function and $`B`$ is a skew-symmetric matrix. The continuous horizontally rigid functions are exactly the affine functions. In both cases it is enough to assume rigidity for an uncountable set of factors $`c`$.

For one and two variables $`B=0`$ and this is the known list. From three variables on, the rotation $`e^{sB}`$ gives new functions. An example is

```math
f(s,v_1,v_2)=e^s\,(v_1\cos s-v_2\sin s).
```

Multiplying it by $`c`$ has the same effect as moving the graph by $`\log c`$ in the direction of $`s`$ and turning it by the angle $`\log c`$ in the plane of $`v`$.

## How the proof works

The directions in which the region above the graph extends to infinity form a closed convex cone. Vertical stretching maps this cone to a congruent one. A cone with this property for uncountably many factors has it for all factors, and then it is a product with the vertical half-line. So the vertical direction can take only finitely many positions under the isometries involved. After that, all isometries can be taken from a one-parameter group, and its orbits give the formula.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rigid-functions/PROOF.md) is self-contained apart from textbook facts. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rigid-functions/REVIEW.md) describes two independent internal readings, and the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rigid-functions/SOURCES.md) give the exact questions and the literature search. **Lean status:** full. Both theorems and the remarks on small dimensions and examples are [formalized in Lean](FORMALIZATION.md). See [issue 3500](https://github.com/1337isnot1337/solved-conjectures/issues/3500).
