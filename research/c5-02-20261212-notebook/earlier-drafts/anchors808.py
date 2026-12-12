from pathlib import Path
def change(name,old,new):
    p=Path(name)
    text=p.read_text()
    assert text.count(old)==1
    p.write_text(text.replace(old,new))
change('docs/verification.md',"""## Written partial results on open problems

The [partial-results catalogue](../CONTENTS.md#partial-results-on-open-problems) links the statements, proofs, primary sources and open cases. The following checkers reproduce finite parts of these arguments. Their conclusions and scope are described on the individual result pages.""","""## Written results on eleven open problems

Of the five executable checks in the [original publication](https://github.com/1337isnot1337/solved-conjectures/pull/863), the grid certificate now appears with [the full five-vertex proof](../results/gyarfas-nearly-bipartite/). The following four checks concern the [partial results](../CONTENTS.md#partial-results-on-open-problems). Their landing pages give the statements and scope.""")
change('docs/lean-status.md','The [partial-results catalogue](../CONTENTS.md#partial-results-on-open-problems) gives each statement, and the [verification record](verification.md#written-results-on-eleven-open-problems) identifies the five executable checks.', 'See the [partial-results catalogue](../CONTENTS.md#partial-results-on-open-problems) and the [five original checks](verification.md#written-results-on-eleven-open-problems). The [five-vertex theorem](../results/gyarfas-nearly-bipartite/) now covers the full odd-cycle problem and remains without Lean verification.')
