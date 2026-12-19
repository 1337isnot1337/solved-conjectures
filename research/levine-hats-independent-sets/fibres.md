# Large messages and small inverse images in Levine's game

A [previous estimate](observations.md) proves vanishing success for players whose information about each other stack fits in $`o(\log t)`$ bits. This note allows arbitrarily large messages. The restriction here is on how many different messages can lead to the **same** choice with the other inputs fixed.

This is a partial result on [Alon, Friedgut, Kalai and Kindler, Conjecture 1.1](https://arxiv.org/pdf/2208.06858v2#page=1), tracked in [issue 1452](https://github.com/1337isnot1337/solved-conjectures/issues/1452). There is no bound here tending to zero for all strategies. All logarithms below are natural unless marked otherwise.

## Statement

There are $`t`$ independent stacks $`X_i`$ of $`n`$ independent fair signs each. Player $`i`$ selects a position $`J_i`$ from all other stacks. Let $`p`$ be the probability that every selected hat is black, represented by $`+1`$. As usual it suffices to consider deterministic strategies.

For an ordered pair $`i,j`$ of distinct players let $`U`$ denote the stacks other than $`X_i,X_j`$. Allow a fixed message $`Z_{ij}=Z_{ij}(X_i)`$ and suppose

```math
J_j=g_{ij,U}(Z_{ij}).
```

The maps and the message alphabets can be different for every ordered pair. The map for a fixed context $`U=u`$ can depend on the whole context.

**Theorem.** Suppose the inverse image of each output of every $`g_{ij,u}`$ has size at most $`d`$ on possible messages. Uniformly in the stack lengths, message alphabets and maps,

```math
p=O\!\left(\frac{\log d+\log\log t}{\log t}\right).
```

In particular $`d=t^{o(1)}`$ suffices. For $`d=1`$ an observer may use a different injective naming of the messages in every context.

* As an example, give each ordered pair an arbitrary group-valued function of the observed stack. Each player multiplies the messages in a prescribed order, then applies an injective decoder to choose a position. Multiplication on either side is a bijection, so $`d=1`$. No distribution assumption or commutativity is needed. The [earlier group result](README.md) permits arbitrary decoders under different assumptions.
* More generally each observer can use any function of the messages that is injective in each argument separately. This includes combining messages by Latin squares. The bound is uniform even if each message has much more than $`\log t`$ bits of entropy.
* If an observer takes the first black position of another stack as a message and then uses that message in an arbitrary way, the inverse image can be large. The [earlier estimate](observations.md#estimating-the-sum-of-squared-biases) handles this case by its small entropy.

The next inequality gives an average version. It also shows that a positive limiting success probability requires a substantial loss of information between the message and the output on some slices.

## A conditional estimate

Use the [two-player estimate and its notation](observations.md#a-conditional-two-player-estimate). For each $`i`$, let $`S_i`$ consist of the $`L`$ most likely values of $`J_i`$, with $`0\le L\le n`$ and ties broken in advance. Let $`A_i`$ be the event that its own hats at $`S_i`$ are all white. Write

```math
H_i=2^L{\bf1}_{A_i},\qquad
D_i=H_i{\bf1}_{J_i\notin S_i} X_{i,J_i}.
```

Given $`A_i`$, let $`p_z`$ denote the probability of $`Z_{ij}=z`$. For a fixed $`u`$, write $`s_b(u)`$ for the sum of these probabilities in the inverse image of $`b`$ under $`g_{ij,u}`$. For $`r\ge0`$ define

```math
\beta_{ij}(r)=
\Pr\left(\left.\frac{p_{Z_{ij}}}{s_{J_j}(U)}\lt e^{-r}\ \right|\ A_i\right),
\qquad
\beta(r)=\frac1{t^2}\sum_{i\ne j}\beta_{ij}(r).
```

The ratio is the conditional probability of the actual message given the output and context, after forcing the selected list of hats in stack $`i`$ white. It is evaluated only on outcomes of positive probability.

**Estimate.** For any $`s\ge1`$, put $`h=r+s`$. Then

```math
p\le \frac{2^{L+1}-1}{t}
 +\frac{2h}{L+1}
 +\sqrt{\frac{(2^L-1)2h}{t}}
 +2\beta(r)+2\sqrt{2s e^{-s}}.
```

### A bound on the vector of sign averages

Given $`A_i`$, all remaining signs in row $`i`$ are independent and fair. For an event $`E`$ on this row of conditional probability $`v>0`$,

```math
\sum_{a\notin S_i} \mathbb E[X_{i,a}\mid E,A_i]^2
 \le 2\log(1/v).
```

Indeed, conditioning on $`E`$ subtracts $`\log(1/v)`$ from the entropy of the uniform distribution on the free signs. Subadditivity bounds the sum of the individual entropy losses by this quantity. A single fair sign biased to mean $`x`$ loses at least $`x^2/2`$ in natural units, as is seen by differentiating twice. This argument uses the event version of the [earlier entropy bound](observations.md#estimating-the-sum-of-squared-biases).

### Splitting the two matrices

Fix $`i,j,U=u`$. Condition also on $`A_i,A_j`$. The two remaining rows are independent. In this paragraph all expectations are conditional on these choices. For $`a\notin S_i,b\notin S_j`$ put

```math
M_{ab}=\mathbb E[X_{i,a}{\bf1}_{J_j=b}],\qquad
N_{ab}=\mathbb E[X_{j,b}{\bf1}_{J_i=a}].
```

Then $`\mathbb E[D_iD_j\mid U=u]=\langle M,N\rangle`$, since the two factors $`2^L`$ cancel the cost of imposing the white events. The same identity holds with any additional restrictions on the respective row events. Both matrices have Frobenius norm at most one, even after any such restrictions. Indeed, for each output event, Bessel's inequality for the free signs bounds the sum of squared coefficients by its probability, and the events for distinct outputs are disjoint.

Use three disjoint parts of $`M`$, by restricting the event $`J_j=b`$ in its definition. Use the corresponding parts of $`N`$ with the roles exchanged.

1. Keep messages with $`p_z\ge e^{-h}`$ in the first part.
2. Among the remaining messages take those with $`p_z/s_b(u)\lt e^{-r}`$ in the second part.
3. All remaining events have $`s_b(u)\le e^{-s}`$, since $`p_z\lt e^{-h}`$ and $`p_z/s_b(u)\ge e^{-r}`$.

Terms involving the second part cost at most $`\beta_{ij}(r)+\beta_{ji}(r)`$ after averaging in $`u`$. Indeed, before taking the expectation this contribution is supported on the union of the two corresponding events and the product of the two signs has absolute value one. The conditioning on the other stack being white does not affect the message on this stack.

For the third part of $`M`$, write $`v_b`$ for the probability of the restricted event at output $`b`$. The squared norm is at most

```math
\sum_{b:v_b>0}2v_b^2\log(1/v_b)\le 2s e^{-s}.
```

Here $`v_b\le e^{-s}`$, the function $`x\log(1/x)`$ is increasing up to $`e^{-1}`$, and $`\sum_b v_b\le1`$. Cauchy–Schwarz against the other matrix, with its second part removed, costs at most $`\sqrt{2s e^{-s}}`$. Applying the same bound in the other direction against the first part alone accounts for every term except the product of the first parts.

### The part with large message probabilities

Let $`M^+,N^+`$ denote the first parts, and let $`r_a'`$ be the conditional probability of $`J_i=a`$ on this slice. Write $`s_b=s_b(u)`$. In sums omit zero denominators, whose corresponding terms vanish. Then

```math
\langle M^+,N^+\rangle\le
\frac12\sum_{a,b}
\left(r_a'\frac{(M^+_{ab})^2}{s_b}
     +s_b\frac{(N^+_{ab})^2}{r_a'}\right).
```

Set $`b_{ij,a}=0`$ on $`S_i`$ or for $`i=j`$, and otherwise set

```math
b_{ij,a}=\sum_{z:p_z\ge e^{-h}}
p_z\mathbb E[X_{i,a}\mid Z_{ij}=z,A_i]^2.
```

For each $`b`$, Cauchy–Schwarz over its inverse image gives

```math
\sum_b\frac{(M^+_{ab})^2}{s_b}\le b_{ij,a}.
```

The denominator includes the probabilities of all messages at that output. The right side is independent of $`u`$, bounded by one, and its sum over $`a`$ is at most $`2h`$ by the sign estimate.

Average over $`u`$ and ordered pairs. By symmetry the first-part contribution is at most

```math
\frac{1}{t^2}\sum_{i,j}\mathbb E[H_j b_{ij,J_i}].
```

To see the weight, $`r_a'`$ is the law of $`J_i`$ under the white event for row $`j`$ given $`u`$. Applying the [variance calculation for fixed bias vectors](observations.md#fixed-observations) bounds the last display by

```math
\frac{2h}{L+1}+\sqrt{\frac{(2^L-1)2h}{t}}.
```

This calculation needs only that the vectors are fixed and have the stated bounds. In particular it does not assume independence between $`H_j`$ and $`J_i`$. Adding the other two parts and using inequality (1) of the [two-player estimate](observations.md#a-conditional-two-player-estimate) proves the claimed estimate.

## Consequences

For large $`t`$ use $`L=\min\{n,\lfloor(\log_2 t)/2\rfloor\}`$. If $`L=n`$, then a stack is entirely white with probability $`2^{-n}`$ and $`p\le (1-2^{-n})^t\le e^{-\sqrt t}`$. Otherwise set $`s=4\log\log t`$.

With at most $`d`$ messages per inverse image, take $`h=\log d+s`$. In the matrix proof one can omit part 2 and put **all** messages with $`p_z\lt e^{-h}`$ in part 3. At each output their combined probability is at most $`d e^{-h}=e^{-s}`$, exactly the bound needed on $`v_b`$. Thus the estimate holds without the $`2\beta(r)`$ term. Substitution proves the theorem, using the trivial bound one if $`\log d>\log t`$.

For arbitrary maps let

```math
K=\frac1{t^2}\sum_{i\ne j} H(Z_{ij}\mid J_j,U,A_i),
```

where $`H`$ now denotes entropy in natural units under the law conditional on the event $`A_i`$. The mean of the negative logarithm of the probability ratio in $`\beta_{ij}`$ is this conditional entropy for the pair. Markov's inequality gives $`\beta(r)\le K/r`$ for $`r>0`$. Taking $`r=\max\{1,\sqrt{K\log t}\}`$ gives

```math
p=O\!\left(\sqrt{\frac{K}{\log t}}+\frac{\log\log t}{\log t}\right).
```

Again the case $`K>\log t`$ is trivial. Thus even a small **average** loss of information, $`K=o(\log t)`$, forces decay. For fixed observations one can always use the entire row as the message, but the information loss of that choice can be large. Neither the inverse-image assumption nor the entropy hypothesis is known to hold for unrestricted optimal strategies.

The result uses the author-side [checks](check_fibres.py) to test the finite expressions. The proof is analytic. There is no independent review or Lean verification.
