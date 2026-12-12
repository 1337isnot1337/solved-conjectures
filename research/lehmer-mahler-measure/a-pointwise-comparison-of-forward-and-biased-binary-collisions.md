# Comparing collisions on the forward and biased affine graphs

On the residues modulo an odd prime $`p`$ let $`f_b(z)=xz+b`$ for $`x\ne0`$ and $`b=0,1`$. At each step take an independent fair bit. The forward walk applies $`f_b`$. Its collision probability $`J_t`$ is the probability that two independent binary sums of $`1,x,\ldots,x^{t-1}`$ agree. The biased walk applies $`f_b`$ with probability $`(1+v)/2`$ and its inverse otherwise. Let $`C_t(v;z)`$ be the collision probability of two such walks from $`z`$ at time $`t`$. Set $`w=|v|`$ and $`A_t=-\log J_t`$.

For every fixed $`0\lt w\le1`$ there is a constant $`K_w`$ such that, for every $`p,x,z`$ and integer $`t\ge1`$,

```math
 \frac{w^2}{2}\left(1-\frac{\log2}{8}\right)A_t
 \le -\log C_t(v;z)\le K_w A_t.                                      \tag{1}
```

This compares even sublinear collision exponents at the same time and multiplier. It applies equally to the negative logarithm of the average collision over all starts. That average is the sum of the squared singular values of the biased transition matrix at time $`t`$, divided by $`p`$. [Definitions and the fixed-bias growth test](forward-bias-and-collisions-on-the-four-edge-affine-graph.md)

## Identical one-step spectra and different forward growth

For the forward transition matrix $`P`$, the character $`u\mapsto\exp(2\pi i h u/p)`$ is carried to the character at $`xh`$ times $`(1+\exp(2\pi i h/p))/2`$. For a primitive root $`x`$, the nonzero characters form a single cycle of length $`p-1`$. The product of the numerators around that cycle is one, by evaluating the cyclotomic polynomial $`\Phi_p`$ at $`-1`$. The eigenvalues on nonconstant functions are therefore precisely one half times the $`(p-1)`$-st roots of unity for every primitive multiplier.

For example, modulo $`29`$ both $`2`$ and $`3`$ are primitive. Iterating $`S_0=\{0\}`$, $`S_{i+1}=xS_i\cup(xS_i+1)`$ gives respectively $`29`$ and $`22`$ endpoints at time five. The singular values at time $`t`$ retain the ordering of the frequencies that the eigenvalues lose. Their squares are $`\prod_{0\le j\lt t}|\cos(\pi h x^j/p)|^2`$ for $`h\in\mathbb F_p`$. Their mean is $`J_t`$. Equivalently $`J_t`$ is the return probability to zero of the difference walk $`u\mapsto xu+\eta`$, where the independent digit $`\eta`$ has probabilities $`1/4,1/2,1/4`$ on $`-1,0,1`$.

## An upper bound from the range of the directions

Compose the independent maps in reverse time order, which preserves their joint law. Appending a forward map on the right of $`u\mapsto x^hu+y`$ adds $`b x^h`$ to its translation and raises the integer height by one. An inverse map adds $`-b x^{h-1}`$ and lowers it by one. For fixed directions, select the first crossing of each edge level. If the height range has length $`R`$, these crossings provide one fair bit on each of $`R`$ consecutive levels. Complement the selected bits on downward crossings. The conditional endpoint law is a convolution of a translated and dilated forward $`R`$-step law with an independent distribution.

Requiring two forward words to collide in both of two consecutive blocks gives $`J_{a+b}\ge J_aJ_b`$. By contraction under convolution $`J_a`$ decreases in $`a`$. Splitting into blocks of length at most $`k`$ gives, for $`1\le k\le t`$,

```math
 J_k\le J_t^{1/\lceil t/k\rceil}\le e^{-kA_t/(2t)}.
```

By Cauchy–Schwarz the conditional overlap for two paths is at most $`\sqrt{J_RJ_{R'}}`$. Each range covers the absolute terminal height. Orient the height in the direction of the drift, and write $`H_t`$ for the terminal height. With $`d=wA_t/(4t)`$ this gives

```math
 C_t(v;z)\le\left(\mathbb E e^{-A_t|H_t|/(4t)}\right)^2
 \le(\cosh d-w\sinh d)^{2t}.
```

The logarithm of the one-step moment is at most $`-wd+d^2/2`$ since its second derivative is the variance of a tilted sign and is at most one. Substituting $`A_t\le t\log2`$ proves the left side of (1).

## A lower bound on the original edge levels

Suppose $`v=w>0`$. Extend the directions to an infinite walk from height zero. Write $`E`$ for the event of never hitting $`-1`$. Set $`a=(1-w)/(1+w)`$. From height $`j\ge0`$ the survival probability is $`g(j)=1-a^{j+1}`$, by the hitting probability of the biased nearest-neighbor walk. Put $`\lambda=g(0)=2w/(1+w)`$. Under survival the return probability from $`j+1`$ to $`j`$ is $`a g(j)/g(j+1)\le a`$ by the Markov property. The walk tends to positive infinity also under this conditioning. The expected total number of crossings of each edge is at most $`1+2a/(1-a)=1/w`$. Its first $`t`$ steps use only levels $`0,\ldots,t-1`$.

Let $`N_j`$ count crossings at edge level $`j`$ through time $`t`$ and put $`m_j(h)=|\cos(\pi h x^j/p)|`$. An upward crossing gives a Fourier factor $`(1+\exp(2\pi i h x^j/p))/2`$, and a downward crossing gives its conjugate. At a fixed terminal height $`k`$, the excess of upcrossings over downcrossings at each edge is fixed. All paths with that height therefore give the same Fourier phase at $`h`$, including the phase from $`x^kz`$. Their moduli are $`\prod_{0\le j\lt t}m_j(h)^{N_j}`$ under survival.

Keep pairs whose two direction paths survive and whose terminal heights agree. Parseval at each height and Cauchy–Schwarz over at most $`t+1`$ heights give

```math
 C_t(v;z)\ge
 \frac{\lambda^2}{t+1}\frac1p\sum_h
 \left(\mathbb E\left[\prod_{0\le j\lt t}m_j(h)^{N_j}\,\middle|\,E\right]\right)^2
 \ge\frac{\lambda^2}{t+1}\frac1p\sum_h
              \left(\prod_{0\le j\lt t}m_j(h)^2\right)^{1/w}
 \ge\frac{\lambda^2}{t+1}J_t^{1/w}.                                  \tag{2}
```

The middle bound is Jensen's inequality for the exponential, using the expected crossings and $`0\lt m_j(h)\le1`$. The last is Jensen over uniform frequencies. For negative drift reflect heights. The weights $`x^{-1},\ldots,x^{-t}`$ are the original weights in reverse order multiplied by $`x^{-t}`$, which preserves their Fourier average. At $`w=1`$ the two collision probabilities are equal.

## Absorbing the height factor at every time

Hölder's inequality and permutation of the frequencies by each $`x^j`$ give

```math
 J_t=\frac1p\sum_h\prod_{0\le j\lt t}m_j(h)^2
 \le\frac1p\sum_h|\cos(\pi h/p)|^{2t}
 \le\frac1p+\frac{1}{\sqrt{\pi t}}.                                  \tag{3}
```

For the last inequality use $`\cos u\le e^{-u^2/2}`$ on $`[0,\pi/2]`$ and bound the decreasing Gaussian sum on positive indices by its integral. If $`p\le\sqrt t`$, (3) gives $`\log p\le A_t+O(1)`$, and every collision is at least $`1/p`$. If $`p>\sqrt t`$, (3) gives $`\log(t+1)\le2A_t+O(1)`$, so apply (2). In both cases $`A_t\ge\log2`$ by $`J_t\le J_1=1/2`$. This proves (1).

At logarithmic time this identifies the two walks pointwise, also for exceptionally slow multipliers. A uniform positive rate over all eligible multipliers outside the allowed exceptional primes remains open. [Reachability and small-set expansion in the finite-field formulation](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)
