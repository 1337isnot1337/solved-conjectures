# Quantitative decision lower bound for the permanent graph

**Related separation.** [Samuel Everett and Claude Fable 5.2](https://github.com/samueleverett01/NP_R-neq-PAR_R/blob/0dbcbbdf59adf6654c0d6611792e5c18ed4878a0/README.md#L5-L22) use the Anthropic border lower bound to rule out short real certificates for the permanent graph, including existential and universal certificates. Their Lean development assumes explicit hypotheses. This note treats the size of deterministic complex computation trees.

Status: complete written derivation from two imported results, with three completed internal adversarial reviews. Anthropic's VP ≠ VNP theorem and its pinned border lower bound are treated as valid under the repository's [standing research assumption](../../AGENTS.md#standing-research-assumption-anthropics-vp-versus-vnp-proof); Bürgisser's factor theorem is the other imported input. This is a consequence of the imported theorems, not a newly solved named conjecture. No Lean formalization of this deduction or independent formal verification of the imported theorem is claimed.

There are constants $`b>0`$ and $`m_1`$ such that, for every $`m\ge m_1`$, any deterministic complex algebraic computation tree deciding

```math
G_m=\{(X,y)\in\mathbb C^{m^2+1}:y=\mathop{\mathrm{per}}_m(X)\}
```

requires at least $`2^{b(\log_2 m)^{4/3}}`$ operations in the worst case. Each field addition, subtraction, multiplication, defined division, and equality branch costs one. Arbitrary complex constants are allowed, including different constants for different matrix sizes.

The proof obtains the explicit comparison

```math
\overline S(\mathop{\mathrm{per}}_m)
\le K m^2\log_2(m+1)(T+1),
```

where $`T`$ is the decision-tree cost and $`\overline S`$ uses the pinned Anthropic paper's convention of counting input, constant, addition, and multiplication gates. Its border lower bound therefore retains the exponent $`4/3`$ after the transfer. A separate elementary estimate with loss $`K m^{10}(T+1)`$ follows directly from the general factor theorem and also suffices.

The same obstruction applies to a uniform BSS machine with any fixed finite list of complex constants. Fixing the input length and unrolling its computation changes path length by at most a machine-dependent constant factor. The union of these graph problems is consequently outside $`\mathsf P_{\mathbb C}`$.

- [Full proof and model definitions](PROOF.md).
- [Sources, exact versions, and scope of the audit](SOURCES.md).
- [Adversarial review and validation record](REVIEW.md).
- [Tracking issue #247](https://github.com/1337isnot1337/solved-conjectures/issues/247).
- [Separate P_C versus NP_C campaign, issue #248](https://github.com/1337isnot1337/solved-conjectures/issues/248).

The graph's membership in $`\mathsf{NP}_{\mathbb C}`$ or a fixed level of the uniform complex polynomial hierarchy is a separate unresolved implication in that campaign. This note does not prove a lower bound for Hilbert's Nullstellensatz feasibility or separate $`\mathsf P_{\mathbb C}`$ from $`\mathsf{NP}_{\mathbb C}`$.
