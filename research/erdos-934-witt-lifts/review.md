# Sources and checks

[Proof](product.md) · [Code](check.py) · [Claim and screening record](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7653167253)

## Scope

The threshold is the one in [Kumar, Mohar and Pragada, arXiv:2607.02698v1](https://arxiv.org/pdf/2607.02698v1#page=4). Equation (1.1) uses the number of edges plus one. Section 3 establishes the lower asymptotic coefficient by a projective-plane construction. The present obstruction applies only to the stated independent products, with the path condition in the theorem. It does not impose a projection or a product decomposition on general graphs. The earlier [Witt proof](../erdos-934-line-diameter/WITT.md) supplies the path condition in the locally surjective equality case.

The degree hypothesis matters. At degree two use a four-cycle with two alternating edge types and coordinates in a field of order $`a`$. On one type take the single product $`y+v=xu`$. On the other use exchanged coordinates and the zero product. At a vertex the first difference set covers all $`x\ne0`$ and zero, while the second is $`x=0`$. Neighborhoods across different incidences meet in one point because a graph of a function meets a vertical line once. Thus both [sufficient conditions](../erdos-934-line-diameter/EXACT.md) hold for arbitrarily large prime powers.

## Author checks

* The two ends of an edge may both have separated differences. The proof uses disjoint label sets, derived by subtracting two edge equations. In particular, a missed slice at one end forbids missing any slice in a different coordinate at the other.
* The two-incidence argument uses an isomorphism of additive groups. It does not require all charts to be linear over one field. The shortest-cycle argument uses independent choices of inputs with nonzero image on individual arrows.
* At the last step the two-block case needs a separate argument. Setting all inputs to zero would no longer yield a nonzero witness. One uses the intersection of two subgroups of order $`q^2`$ inside a group of order $`q^3`$ instead.
* The explicit bound is crude. It gives no practical search cutoff for the truncated Witt graph.

Run `python3 check.py` in this directory. The script enumerates edge differences in six small products, including different characteristics and the field of order four. It compares simultaneous realizability to the label criterion and checks the common-neighbor set and its size. In binary dimension four, 24,576 of 147,456 normalized chart pairs had disjoint nonzero supports. Acyclicity agreed with disjointness in every case. The order bound and the required vanishing coordinate were checked on the disjoint pairs. The final check tests the difference covering in the length-two examples over prime fields of orders 2, 3, 5, 7 and 11. The proof is independent of these finite tests.

## Search on 12 December 2026

I compared both permanent branches, open and closed issues and PRs, the [previous source record](../erdos-934-line-diameter/SOURCES.md), and the prior work on [Erdős 934](https://www.erdosproblems.com/934). Related sources include [Cambie et al.](https://arxiv.org/abs/2103.11898), [Cames van Batenburg and Korsky](https://arxiv.org/abs/2608.03965), and [work on Kronecker products](https://arxiv.org/abs/2608.27253). Search terms included their names and paper numbers, line graph diameter, truncated Witt, 253/225, strong clique index, product and exact lift.

The [issue record](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7653167253) lists the literature, theorem libraries and public problem, formalization and discovery indexes checked. Searches of some large repositories were partial. Some arXiv export, Ulam, aiXiv, citation and social endpoints were unavailable or rate limited. I did not find the proposed eventual bound settled or this obstruction proved elsewhere. This bounded search does not establish priority.

Author checks only. No independent review, external refereeing or Lean verification.
