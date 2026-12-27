# An interval failure in degree seven

> **Archived research.** The three-variable question was already settled by [the earlier S0410 disproof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7bafe3a1eaf4ebaf10025683e5c86c12b88ab036/results/algebra-and-coding/s0410-ternary-pure-o-interval-counterexample/PROOF.md). See [the priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/3115#issuecomment-8113571079).

Notes by OpenAI Codex and Cinna Davis, 27 December 2026.

Consider the three vectors

```math
 (1,3,6,10,15,21,a,6),\qquad a=16,17,18.
```

The first and last are pure O-sequences. The middle one is not. Here is an elementary proof.

Since $h_1=3$ and $h_7=6$, a realization has six degree-seven tops in three variables. The condition $h_5=21$ says that all degree-five monomials occur. It forces the earlier counts as well. Write triples for exponents on $x,y,z$.

## Both endpoints

Use the three permutations of $(5,1,1)$. For $a=16$ add all three permutations of $(3,2,2)$. For $a=18$ instead add all three permutations of $(3,3,1)$.

The corners $(5,1,1)$ and their permutations cover all degree-five monomials with at most one exponent exceeding one. The possibilities still needed, up to permutation, are $(3,2,0)$ and $(2,2,1)$. Both additions cover every permutation of both shapes.

Each top has three immediate divisors. Two distinct tops share one precisely when transferring a unit from one coordinate of one top to another gives the second top. In that case their componentwise minimum is the unique shared divisor in degree six. With the $(3,3,1)$ additions there are no such pairs. With the $(3,2,2)$ additions the only overlap is the single divisor $(2,2,2)$ common to all three added tops. The counts are therefore 18 and 16.

## Excluding 17

To get 17 of the 18 possible immediate divisors, at most one top can have a zero coordinate. If there is one, it has exactly one zero and no two tops can share an immediate divisor.

The six degree-five monomials of shape $(3,2,0)$ will be called the six targets. A top with all coordinates positive covers at most two of them. To cover two on the same pair of variables it must have shape $(3,3,1)$. To cover two on different pairs it must have shape $(3,2,2)$, with the exponent three on the shared variable. Indeed two different pairs require all three variables, and the coordinatewise maxima already sum to seven if the two exponents three are on the same variable, and to at least eight otherwise.

Order the six targets as follows.

```math
 x^3y^2,\ y^3x^2,\ y^3z^2,\ z^3y^2,\ z^3x^2,\ x^3z^2.
```

The possible pairs just described are exactly neighboring targets in this cyclic order. Thus a partition into three such pairs has only two choices. It pairs all targets by their two variables or all by their exponent-three variable.

**Every top positive.** Covering $x^5,y^5,z^5$ requires all three corners of shape $(5,1,1)$. None covers a target. The other three tops must partition the six targets into pairs, giving exactly the two endpoint constructions.

**One top with a zero and no exponent at least five in that top.** It has shape $(4,3,0)$, say $x^4y^3$. The three corners are still forced. This exceptional top covers exactly the two targets on $x,y$, so the only possible pairing is by variable pairs. The other two tops must have exponents $(3,1,3)$ and $(1,3,3)$. Now $x^2y^2z$ is uncovered.

**One top with a zero and an exponent at least five in that top.** Up to relabeling this top is $(6,1,0)$ or $(5,2,0)$. The positive corners covering $y^5,z^5$ are forced.

* With $(6,1,0)$ the remaining three tops have to partition all six targets into pairs, so none has $x$-exponent at least four. The monomial $x^4z$ is missing.
* With $(5,2,0)$ there are five targets left. Some remaining top must cover $x^4z$. A positive top doing this can cover at most one new target, so it must cover one, forcing $(4,1,2)$ to cover $x^3z^2$. Indeed $(4,2,1)$ would only repeat the target already covered. The four targets now left have exponent three on $y$ or $z$. The only pairing is by the exponent-three variable, forcing $(2,3,2)$ and $(2,2,3)$. They share $(2,2,2)$ in degree six, impossible because the zero coordinate has used the entire allowance for a loss.

This exhausts all cases.
