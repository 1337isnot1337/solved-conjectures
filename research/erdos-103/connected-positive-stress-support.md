# Every positive equilibrium has a connected unit support

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This extends the two-diameter connectivity assertion in [the forced-core checkpoint](forced-stress-core.md) to arbitrarily many positive diameter coefficients. It applies to any finite unit-separated planar packing of diameter $`D>1`$, whether or not optimal.

Let $`\lambda_e\ge0`$ on unit pairs and $`\mu_f\ge0`$ on diametral pairs be a nonzero equilibrium, with compression on units and tension on diameters. Let $`Z`$ be the endpoints of the positive diameter edges, and $`G_\lambda`$ the support graph of positive unit edges, keeping only their incident vertices.

**Proposition.** $`G_\lambda`$ is connected and contains all of $`Z`$. In particular any two such nonzero equilibria in the same packing have positive unit supports sharing at least one site.

First, both types of coefficients are present: evaluating equilibrium on the global scaling velocity gives $`\sum_e\lambda_e=D^2\sum_f\mu_f`$. Every anchor $`z\in Z`$ has nonzero resultant cable force, because it is an extreme vertex and all outward vectors $`z-z'`$ for the incident positive diameter edges have strictly positive projection along any strict supporting normal there. Thus $`z`$ belongs to $`G_\lambda`$. Each component of $`G_\lambda`$ contains an anchor, by harmonicity (a positive-edge component with no cable force would have both coordinates constant).

Suppose $`G_\lambda`$ has at least two components. Their anchor labels form a noncrossing partition of the cyclic list $`Z`$: if two components alternate at four distinct anchors, their unit paths joining the alternating sites would have to meet, but unit edges from distinct components cannot intersect in a unit-separated set. Hence some component has a proper consecutive block of anchors, by the [noncrossing interval argument](disconnected-contact-graphs-flex.md). Let $`C`$ be this component. Its anchor block and the complementary anchors are strictly line-separable. Meanwhile summing force balance over the sites of $`C`$ cancels all positive unit forces (none of these cross components) and all diameter forces internal to $`C`$. Consequently
```math
            \sum_{\substack{a\in Z\cap C\\ b\in Z\setminus C}}
                         \mu_{ab}(a-b)=0,
```
where the sum ranges over positive cross diameter edges. By strict separation each vector $`a-b`$ in this sum has strictly positive projection on the same normal. Thus there are no positive cross diameters. As every anchor is incident to a positive diameter, at least one positive diameter lies wholly in the chosen anchor block and at least one wholly in its complement. Their segments are in opposite open half-planes, so they do not meet. This contradicts the crossing property of disjoint planar diameter edges. Therefore $`G_\lambda`$ is connected.

For the last claim, sum the two nonnegative equilibria. The positive unit support of the sum is the union of the two supports. By the proposition the union is connected, so the two supports share a vertex.

One consequence at an exact optimizer is that **all** forced unit edges of the initial first-order cone belong to one connected core containing every forced diameter endpoint; the summed equilibrium of the [forced-core argument](forced-stress-core.md) has exactly that support. A core with just two anchors is a collinear unit chain. These are restrictions on the support, not on the rank of the forced bar-length map. The remaining problem is to control the singular connected core or to build new minimizers outside it.
