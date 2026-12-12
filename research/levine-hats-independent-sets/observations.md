# What must each observer learn in Levine's hat game?

Written partial result, 12 December 2026. [Issue 1452](https://github.com/1337isnot1337/solved-conjectures/issues/1452) · [Earlier group-sum result](README.md) · [Source checks](SOURCES.md) · [Finite checks](check_observations.py).

In [Alon, Friedgut, Kalai and Kindler, Conjecture 1.1](https://arxiv.org/pdf/2208.06858v2#page=1), $`t`$ players have independent stacks $`X_i`$ of $`n`$ independent fair signs each. Write $`+1`$ for black. Player $`i`$ selects $`J_i`$ from the other stacks. Write $`W`$ for the event that $`X_{i,J_i}=1`$ for every player and $`p=\Pr(W)`$. One can fix any random coins in advance when taking upper bounds uniform over strategies. We use the original rule allowing **any** black hat.

## Results

* Suppose each observer receives a fixed $`k`$-bit function of each other stack. Even if all $`t(t-1)`$ functions differ and observers process these messages arbitrarily, $`p=O(k/\log t)`$ for $`k\ge1`$. In particular, $`o(\log t)`$ bits per ordered pair force vanishing success.
* Suppose instead each observer learns the first black position on each other stack, with a special value for an all-white stack. Each ordered pair may use a different fixed order. Then $`p\le(2+o(1))/\log_2 t`$. The order in $`t`$ is sharp. Theorem 8 of [Buhler et al.](https://arxiv.org/pdf/1407.4711#page=24) restricts what players must **select**. Here we restrict only what they **see**.
* The same method allows the observation rules to depend on other stacks, under the restriction below. For example, if each rule can inspect up to $`t^{1-\eta}`$ other stacks to decide which $`k`$-bit function to use, for fixed $`0<\eta\le1`$, the bound is $`O_\eta(k/\log t)`$.
* With unrestricted observation, the estimate implies $`p=o(1)`$ for $`n\le(1+o(1))\log_2 t`$. This range includes $`n=\lceil\log_2 t\rceil`$, where simply asking that all stacks contain some black hat gives no vanishing bound.

For the lower bound in the second statement, put $`q=\lceil\log_2 t+2\log_2\log_2(t+2)\rceil`$ and take $`n=q`$. Use the same order for all observers. Assign each stack a residue modulo $`q`$ by its first black position, with an arbitrary fallback. By averaging, some residue is the sum of these labels together with no fallback with probability at least $`(1-2^{-q})^t/q`$. Each player can solve for their own label under that hypothesis. This is the sum strategy attributed to Peter Winkler in the literature, giving $`p\ge(1-o(1))/\log_2 t`$.

## A conditional two-player estimate

Fix a number $`0\le L\le n`$. In stack $`i`$, take a set $`S_i`$ of $`L`$ positions with the largest unconditional probabilities $`q_{ia}=\Pr(J_i=a)`$. Break ties arbitrarily. Let $`A_i`$ be the event that all those positions are white. Put

```math
\alpha=2^{-L},\qquad H_i={\bf1}_{A_i}/\alpha,\qquad
D_i=H_i{\bf1}_{J_i\notin S_i}X_{i,J_i}.
```

On $`W`$ we have $`D_i=H_i`$. For any $`i`$, the conditional mean of $`D_i`$ given all other stacks is zero, since every sign outside $`S_i`$ remains fair on $`A_i`$. Write bars for means over players. As $`1-\overline H+\overline D=1`$ on $`W`$, squaring gives

```math
p\le\mathbb E(1-\overline H+\overline D)^2
\le \frac{2^{L+1}-1}{t}
   +\frac1{t^2}\sum_{i\ne j}\mathbb E[D_iD_j].
\tag{1}
```

Indeed the $`H_i`$ are independent, $`\mathbb E D_i^2\le 1/\alpha`$, and all mixed terms $`\mathbb E[H_jD_i]`$ vanish, including for $`j=i`$.

For an ordered pair $`i,j`$ let $`U`$ be the stacks other than $`i,j`$. Fix $`U=u`$. On this slice the choice $`J_j`$ depends only on $`X_i`$. Define

```math
h_{ij,a}(u)
=\mathbb E\left[
    \mathbb E[X_{i,a}\mid J_j,U=u,A_i]^2
    \ \middle|\ U=u,A_i
  \right]\qquad (a\notin S_i)
```

and put it equal to zero for $`a\in S_i`$. The order of the subscripts means that $`j`$ observes $`i`$.

Condition on $`U=u,A_i,A_j`$. The two rows are still independent. Write $`r_a,s_b`$ for the distributions of $`J_i,J_j`$ under this conditioning. Given choices $`a,b`$ of positive probability, the two rows are still independent, since each choice depends only on the opposite row. The conditional means of the selected signs are

```math
v_{ab}=\mathbb E[X_{i,a}\mid J_j=b,U=u,A_i],\qquad
w_{ba}=\mathbb E[X_{j,b}\mid J_i=a,U=u,A_j].
```

Thus $`\mathbb E[D_iD_j\mid U=u]`$ is the sum of $`r_as_bv_{ab}w_{ba}`$ over $`a\notin S_i,b\notin S_j`$. The factor $`\alpha^{-2}`$ cancels the probability of the conditioning events. Apply $`2vw\le v^2+w^2`$ and drop the restriction on $`b`$ in the first square and on $`a`$ in the second. Averaging and summing over ordered pairs gives

```math
\frac1{t^2}\sum_{i\ne j}\mathbb E[D_iD_j]
\le \frac1{t^2}\sum_{i\ne j}\mathbb E[H_j h_{ij,J_i}(U)].
\tag{2}
```

Equations (1) and (2) have no observation restriction. Their right sides involve the choice of a hat and the amount that another player's choice reveals about that particular hat.

## Fixed observations

For each ordered pair let $`Z_{ij}`$ be a fixed function of $`X_i`$. Require only that for every fixed $`u`$, player $`j`$'s choice as a function of $`X_i`$ factors through $`Z_{ij}`$. Define $`b_{ij,a}`$ by the formula for $`h_{ij,a}`$ with $`Z_{ij}`$ in place of $`J_j`$ and no $`U`$. Again set the entries on $`S_i`$ to zero. By conditional Jensen,

```math
0\le h_{ij,a}(u)\le b_{ij,a}\le1.
```

Set $`b_{ii,a}=0`$ and $`K=t^{-2}\sum_{i,j,a} b_{ij,a}`$. Then

```math
\boxed{\displaystyle
 p\le \frac{2^{L+1}-1}{t}+\frac{K}{L+1}
          +\sqrt{\frac{(2^L-1)K}{t}}.}
\tag{3}
```

To prove this, replace $`h`$ by $`b`$ in (2) and first take the term with $`H_j`$ replaced by one. Each $`q_{ia}`$ off $`S_i`$ is at most $`1/(L+1)`$, so the term is at most $`K/(L+1)`$. The choice $`J_i`$ may depend on all the $`H_j`$ for $`j\ne i`$. For the remainder put

```math
R_{ia}=\frac1t\sum_j(H_j-1)b_{ij,a}.
```

Its contribution has absolute value at most

```math
\frac1t\sum_i\mathbb E|R_{i,J_i}|
 \le \left(\frac1t\sum_{i,a}\mathbb E R_{ia}^2\right)^{1/2}
 = \left(\frac{2^L-1}{t^3}\sum_{i,j,a} b_{ij,a}^2\right)^{1/2}.
```

This proves (3) since $`b^2\le b`$. An exceptional set of ordered pairs may be ignored in $`K`$ if its size divided by $`t^2`$ is added to (3), by using $`h\le1`$ directly in (2) on those pairs.

### Estimating the sum of squared biases

Under the law conditional on $`A_i`$ the hats off $`S_i`$ are independent fair signs. With information in bits, a sign with posterior mean $`v`$ loses $`1-H_2((1+v)/2)\ge v^2/(2\ln 2)`$ bits of entropy relative to a fair sign. The inequality follows by differentiating twice. Independence before observing the message and subadditivity of conditional entropy give

```math
\sum_{a\notin S_i} b_{ij,a}
 \le 2\ln 2\sum_{a\notin S_i} I(X_{i,a}\,; Z_{ij}\mid A_i)
 \le 2\ln 2\,H(Z_{ij}\mid A_i).
```

Here and throughout, conditioning on $`A_i`$ means the event occurs. Thus $`k`$ bits give $`K\le 2k\ln 2`$ even after the conditioning. For the first black position, delete the forced whites from the observer's order. For the $`r`$-th remaining position the posterior sign is known if the first $`r-1`$ remaining positions are white and has mean zero otherwise. Hence $`b_{ij,a}=2^{1-r}`$ and $`K\le2`$. For full observation, $`K\le n-L`$.

Take $`L=\min\{n,\lfloor\log_2 t-4\log_2\log_2 t\rfloor\}`$ for sufficiently large $`t`$. If $`L=n`$, then $`K=0`$. Otherwise $`L\sim\log_2 t`$ and $`2^L/t\le(\log_2 t)^{-4}`$. Substitution gives the stated estimates. The finite-stack bounds for the two restricted rules are uniform in stack size. They also apply to countably many hats with measurable observations by using the $`L`$ most probable positions and taking increasing finite sums in the information and variance bounds.

## Observation rules chosen using other rows

Fix $`2\le m\le t`$ with $`t\ge3`$. For each ordered pair, allow a decision tree to inspect up to $`d`$ entire stacks from $`U`$, adaptively. The inspected rows determine a function $`Z_{ij}`$ of $`X_i`$. On any slice with $`U=u`$ the choice $`J_j`$ as a function of $`X_i`$ must factor through that function. Assume each permitted function has total squared bias at most $`B`$ on the remaining hats after **any** $`L`$ positions are fixed white. This holds with the same bounds as above for $`k`$-bit functions or first black positions.

Choose $`m`$ players uniformly, freeze the stacks outside that group and require success only in the group. For each ordered pair inside the group run its tree until it finishes or attempts to read another group member. The latter case marks an exceptional pair, determined by the frozen stacks. Every other pair now has a fixed observation. Apply (3) to the group, choosing its sets $`S_i`$ after freezing, and average. This gives

```math
p\le \frac{2^{L+1}-1}{m}+\frac{B}{L+1}
          +\sqrt{\frac{(2^L-1)B}{m}}
          +\frac{d(m-2)}{t-2}.
```

Indeed, condition on the full input and the inclusion of $`i,j`$. The full tree path is fixed and each row it inspects is included with probability $`(m-2)/(t-2)`$. The union bound gives the last term. If $`d\le t^{1-\eta}`$, take $`m=\lfloor t^{\eta/2}\rfloor`$ and choose $`L`$ as before with $`m`$ replacing $`t`$. For $`L=n`$ one can take $`B=0`$. This proves the asserted extension.

## Remaining obstacle

With unrestricted observations and tall stacks, (2) still holds. Its squared biases can concentrate on a few positions depending on all of $`U`$. The same context also influences $`J_i`$, so bounding the average bias at each fixed position does not justify replacing these numbers by fixed $`b_{ij,a}`$ in (3). The unrestricted conjecture remains open here. The argument has no independent review or Lean verification.
