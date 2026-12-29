# The centered Euclidean ball maximal problem in the revised preprint

**Version check, 29 December.** [Spector and Stockdale, Theorem 1.1](https://arxiv.org/pdf/2609.05377v2#page=1) give a bound of order $`\sqrt n\log(1+n)`$ for centered Euclidean balls. [Wang, Yu, F. Zhang, X. Zhang and Zhao, version 4, page 4](https://arxiv.org/pdf/2612.15441v4#page=4) cite this dimension-dependent bound. Their [Theorem B on page 5](https://arxiv.org/pdf/2612.15441v4#page=5) still gives an absolute bound for the ball and heat constants, including restricted times. The version of 22 December therefore preserves the conclusion of the review below.

**Publication review, 15 December 2026.** The status statements in the
[heat peak argument](heat-oscillations.md) and the [linear tests](linear-tests.md)
reflect the first version of the source. The revision changes the eligibility
of [issue 2452](https://github.com/1337isnot1337/solved-conjectures/issues/2452)
for publication.

[Stein and Strömberg, Problem (1)](https://doi.org/10.1007/BF02384314)
asks for a dimension-independent weak $(1,1)$ bound for the centered maximal
operator over Euclidean balls with Lebesgue measure. In
[v1, pp. 4–5](https://arxiv.org/pdf/2612.15441v1#page=4),
Zhouzhe Wang, Jiayang Yu, Feinuo Zhang, Xu Zhang and Shiliang Zhao compare
the ball and heat constants in Theorem B. Their Theorem C there gives a
dimension-dependent estimate.

In [v2](https://arxiv.org/abs/2612.15441v2), submitted 13 December,
[equation (1.1)](https://arxiv.org/pdf/2612.15441v2#page=2) uses the same
centered operator, all positive radii and Lebesgue measure. Equation (1.7)
uses Gaussian convolution, including the time interval $[1,2]$ in our notes.
[Theorem B, page 5](https://arxiv.org/pdf/2612.15441v2#page=5) now asserts

```math
K_n \le H_n \le C_n \le C_0 K_n \le C_1
```

with absolute constants. Here $C_n$ is the ball constant, $H_n$ is the
all-time heat constant and $K_n$ is the restricted-time heat constant.
In particular the claimed bound covers every dimension, integrable input
and positive level in the original question. If correct, it excludes the
failure scenario motivating both notes.

This check establishes agreement of statements. The proof in the revised
preprint has not been independently verified here. Retain the two arguments
as research history and withhold promotion. Reassess eligibility if a
withdrawal, correction or specific gap affects Theorem B.
