# Choosing a sublist after the Gaussian sample

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. Partial work on <https://github.com/1337isnot1337/solved-conjectures/issues/351>.

The Gaussian entropy argument for a fixed list of blocks does not extend with the same coefficient to every random sublist. This note gives a variational estimate in which the selected sublist can depend on the Gaussian sample. Its cost involves ordinary binary entropies. The matching input is stated as a hypothesis so that its verification is separate from the information estimate.

## Setup

Let $`I`$ be a finite vertex set, let $`\gamma`$ be a probability measure, and let $`L_i`$ be real measurable functions with

```math
 R_U=\int\exp\left(\sum_{i\in U}L_i(z)\right)d\gamma(z)
 \in (0,\infty)\qquad(U\subseteq I).
```

For the cubic application $`\gamma`$ is standard complex Gaussian measure and $`L_i=\log|Q_i|^2`$ for normalized split cubics, with arbitrary values assigned on their null sets.

Suppose $`\lambda\ge1`$ and a graph on $`I`$ has positive edge weights $`w_e`$ such that for every $`U`$

```math
 R_I^\lambda\ge R_U^\lambda
 \sum_{M:\,V(M)\cap U=\varnothing}\prod_{e\in M}w_e ,
 \tag{1}
```

where the sum is over matchings including the empty one and $`V(M)`$ is the set they cover. This is the input to the random selection step of Peng and Wu (<https://github.com/zxcipo753/lieb-1966-marcus-1965-permanental-dominance-resolution/blob/27d8653d18ee0d3676b2149f5a321a8caf1596c9/sec_a3_cubic.tex>). In their notation the edge weights in (1) are $`\lambda W_e`$. It suffices to have supermultiplicativity of $`R`$ on disjoint sets and the matching lower bound on each complement. Taking the empty graph requires only $`R_I\ge R_U`$.

Let $`M`$ now have any fixed law on the matchings, with entropy $`H(M)`$ in nats. Write $`m_i=\Pr(i\in V(M))`$ and $`F_i=1-m_i`$. Independently sample $`Z`$ from a law $`\mu`$ with finite relative entropy $`D(\mu\Vert\gamma)`$ and integrable $`L_i`$. Choose measurable $`a_i(z)\in[0,1]`$ and write $`b_i=\mathbb E_\mu a_i`$. Use binary entropy $`H`$ on scalar arguments. Put

```math
 J_i=\mathbb E_\mu[a_i L_i+H(a_i)]-H(b_i),\qquad
 C_i=H(F_i b_i)-F_i H(b_i).
```

**Proposition.** Under (1),

```math
 \log R_I\ge
 -D(\mu\Vert\gamma)+\sum_i F_i J_i+
 \frac1\lambda\left[
 H(M)+\mathbb E\sum_{e\in M}\log w_e-\sum_i C_i
 \right].
 \tag{2}
```

In particular a constant choice $`a_i=b_i`$ gives the usual term $`b_i\mathbb E_\mu L_i`$. The best possible value at the same mean is

```math
 J_i^*(b)=
 \inf_{t\in\mathbb R}\left\{
 \mathbb E_\mu\log(1+e^{t+L_i})-bt-H(b)\right\}.
 \tag{3}
```

By the cylinder comparison (<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lieb-permanental-dominance/gaussian-cylinders.md>), for a nonsingular Gaussian tilt the three linear factors in a cubic can be replaced in (3) by independent factors with the same variances to obtain a lower bound. Keep the original normalizing constant. This comparison applies for each $`t`$ and therefore passes to the infimum.

## Proof

Given $`M,Z`$, include only free vertices in a set $`U`$, independently with probabilities $`a_i(Z)`$. Let $`P`$ denote the unconditioned product law of a set with inclusion probabilities $`F_i b_i`$. This auxiliary law has the same one-point marginals as $`U`$.

Multiply (1) by $`P(U)`$ and sum over sets. Apply the finite log-sum inequality to the result, using the joint law of $`M,U`$ as the trial distribution. Every pair of positive trial probability has positive reference weight, even when there are deterministic coordinates. We obtain

```math
 \log R_I\ge \mathbb E\log R_U+
 \frac1\lambda\left[
 H(M)+\mathbb E\sum_{e\in M}\log w_e+
 H(U\mid M)-\sum_i H(F_i b_i)\right].
 \tag{4}
```

For each pair $`M,U`$ of positive probability, bound $`\log R_U`$ by changing measure to the conditional law of $`Z`$ given that pair and applying Jensen. The expected relative entropy paid is $`D(\mu\Vert\gamma)+I(Z;U\mid M)`$ by the chain rule and independence of $`Z,M`$. Here $`I`$ with arguments denotes mutual information. Consequently

```math
 \mathbb E\log R_U\ge
 \sum_i F_i\mathbb E_\mu[a_i L_i]-D(\mu\Vert\gamma)-I(Z;U\mid M).
```

Conditional independence gives $`H(U\mid M,Z)=\sum_i F_i \mathbb E_\mu H(a_i)`$, whereas subadditivity gives $`H(U\mid M)\le\sum_i F_i H(b_i)`$. The net coefficient of $`H(U\mid M)`$ in (4) after subtracting the information is $`1/\lambda-1\le0`$. Substitution proves (2). If desired the nonnegative term

```math
 (1-1/\lambda)\left[\sum_i F_i H(b_i)-H(U\mid M)\right]
```

can be retained on the right.

Finally, for each real $`t`$, pointwise maximization gives $`a(t+L_i)+H(a)\le\log(1+e^{t+L_i})`$, with equality at $`a=(1+e^{-t-L_i})^{-1}`$. The mean of this maximizer is continuous and increases from zero to one as $`t`$ ranges over the line. Thus every interior prescribed mean is attained. At the two endpoints use constant choices and take limits by dominated convergence, using integrability of $`L_i`$. This proves (3).

The estimate accounts for the information learned about the Gaussian sample from the chosen set. It leaves a scalar optimization and a comparison with the entropy of the block permutation. It does not assert the missing random-sublist bound or the permanent conjecture.
