# A finite mixing window

Let $`P`$ be a symmetric stochastic matrix on a finite set with spectral gap at least $`\gamma>0`$, and let $`u`$ be uniform.
Suppose $`\mu`$ is a strictly positive probability law, $`\mathop{\mathrm{Var}}_\mu(-\log\mu)\le B`$, and $`\|\mu-u\|_{\rm TV}\le 1-\varepsilon`$ for $`0\lt \varepsilon\lt 1/2`$.
For $`s\ge0`$, [`ExpanderCutoff.finite_mixing_window`](Window.lean#L673) gives

```math
\gamma s\ge\sqrt{4B/\varepsilon}+\tfrac12\log(4/\varepsilon)+\log(1/\varepsilon)
\quad\Longrightarrow\quad
\|e^{s(P-I)}\mu-u\|_{\rm TV}\le\varepsilon .
```

Apply [`varentropy_to_tv_window`](Window.lean#L392) with $`\delta=\varepsilon/4`$, so $`1-\varepsilon\lt 1-2\delta`$.
The variance bound is a hypothesis in this step of the [orbit](../orbit-coupling.md#from-information-to-mixing) and [conjugacy-class](../reach.md) arguments.

From `lean/` run `lake env lean ../research/transitive-expander-cutoff/window/Window.lean`.

Adapted from [Adam Betka’s Lean proof](https://github.com/adambetka2/solved-conjectures/blob/783cd72cc208310b3805967398b98d6f74fbf322/conjectures/partial/vertex-transitive-expander-cutoff/lean/ExpanderCutoff/Basic.lean) ([MIT](LICENSE)).
