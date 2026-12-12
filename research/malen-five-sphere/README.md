# Malen's five-colour sphere question

[Written proof](proof.md) · [Sources and author audit](audit.md) · [Exact checks](verify.py) · [Issue 1744](https://github.com/1337isnot1337/solved-conjectures/issues/1744)

**Answer.** Yes. For some $`\epsilon>0`$ the measurable chromatic number for unit chord length is exactly five on every two-sphere of radius

```math
 1/\sqrt3-\epsilon\lt r\le1/\sqrt3.
```

In particular $`r=1/\sqrt3`$ answers [Greg Malen's question in Section 5](https://arxiv.org/pdf/1412.2091v1#page=8). At this radius the upper bound of five is due to Straus, as recorded by [Simmons](https://doi.org/10.1017/S1446788700019315). The lower bound allows an uncovered null set and holds for every $`r\ge1/\sqrt3`$ except $`1/\sqrt2`$. It leaves the ordinary chromatic number at $`1/\sqrt3`$ open.

**Idea.** At the example radius, neighbours of a point form a circle on which opposite points are a unit apart. If a positive-length family of these circles used two fixed colours, the splitting of a tangency between nearby circles would force a division into monochromatic semicircles. Two typical circles of the same orientation then disagree about the colour of their second intersection. This restricts how many colour classes can have positive area near a point. A cover of the sphere of multiplicity at most two would force the identity map to factor up to homotopy through a graph.

**Verification.** Written proof with author review. No independent mathematical review, external refereeing or Lean formalization. The [finite checks](verify.py) cover selected exact geometric identities. They do not verify the analytic or topological argument.
