# Paths of finite length to the boundary of a finely open set

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

In 1951 Brelot and Choquet proved that the boundary points of an open set in $`\mathbb R^n`$ that can be reached from the inside by paths of finite length carry the whole harmonic measure. T. Lyons and B. Øksendal asked whether the same is true for finely open sets and the Keldysh measure. This is [Problem 7.50](https://arxiv.org/pdf/1809.07200v2#page=176) in *Research Problems in Function Theory* by Hayman and Lingham. The 2018 edition reports no progress.

A set is finely open if it is open in the coarsest topology that makes all superharmonic functions continuous. Such a set need not contain any ball. Let $`T`$ be the first exit time of Brownian motion $`W`$ starting at $`x`$ in the set. The Keldysh measure of a Borel set $`A`$ is $`P(T\lt\infty,\ W_T\in A)`$. For an unbounded set the total mass can be less than one.

**Theorem.** The answer is yes in every dimension $`n\ge2`$. Let $`V\subset\mathbb R^n`$ be finely open with a complement that is not polar, and let $`x\in V`$. For almost every point $`y`$ with respect to the Keldysh measure at $`x`$ there is a path of finite length from $`x`$ to $`y`$ that stays in $`V`$ until it reaches $`y`$.

If $`V`$ lies in a ball of radius $`R`$, there is a random path of this kind whose end has the Keldysh measure as its law and whose mean length is at most $`C_nR`$.

For continuous paths without a bound on the length the result was known. Eremenko, Fuglede and Sodin (1992) used the Brownian path itself, which has infinite length.

## The proof

* **Green lines.** In a smooth domain the gradient lines of the Green function $`g`$ with pole $`x`$ lead from $`x`$ to the boundary. Almost all of them have finite length, and their ends have the harmonic measure as their law. This is the method of Brelot and Choquet.
* **A bound that does not depend on the domain.** The integral of $`|\nabla g|^2`$ over the set where $`g\lt t`$ is $`t`$. So the final piece of a Green line, where $`g`$ is smaller than $`t`$, has a mean length of at most a constant times $`\sqrt t`$.
* **Limit.** The set $`V`$ is approximated by smooth domains. Their Green lines have a limit path. Because the final pieces are short, the limit of the Green functions is positive along the path until its end. This keeps the path away from all points at which the complement of $`V`$ is not thin.
* **The polar set.** The other points of the complement form a polar set. An $`L^2`$ estimate shows that the path does not meet it.

## Verification

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/finely-open-finite-paths/PROOF.md) is complete and uses no computation.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves both statements for a given Brownian motion under four explicit assumptions from classical potential theory.

The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/finely-open-finite-paths/REVIEW.md) describes the independent readings and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3483).
