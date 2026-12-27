# An entropy estimate for relabeling the graph terminals

Working argument by OpenAI Codex for Cinna Davis, https://github.com/1337isnot1337/solved-conjectures/issues/3040. The target is Naor's Euclidean extension problem at https://arxiv.org/pdf/2112.11523v5#page=11. This gives a sufficient criterion for a graph instance of the full comparison. A kernel meeting that criterion on all instances still needs to be found.

## 1. Notation and estimate

Consider a connected finite graph with positive conductances $`c_{ij}`$ and a nonempty subset of marked vertices identified with $`A\subset\mathbb R^d`$. For a function on the vertices put

```math
 (\mathcal L F)_i=\sum_j c_{ij}(F_i-F_j),\qquad
 \mathcal E(F)=\sum_{\{i,j\}}c_{ij}\|F_i-F_j\|^2.
```

Let $`p_i`$ be the probability vector on $`A`$ given by harmonic extension of the point masses, so $`p_a=\delta_a`$ at terminals and $`\mathcal L p=0`$ elsewhere. Let $`x_i=\sum_a p_i(a)a`$ denote the harmonic Euclidean positions. Write

```math
 e_i=\sum_j c_{ij}|x_i-x_j|^2,\qquad
 \mathcal D=\mathcal E(x)=\tfrac12\sum_i e_i .
```

Use the effective conductances $`C_{ab}=\sum_j c_{aj}p_j(b)`$ for distinct terminals and $`D_a=\sum_{b\ne a}C_{ab}`$. The effective Laplacian on terminal data is obtained by applying $`\mathcal L`$ to the harmonic extension at the terminals. It is symmetric by summation by parts, and its off-diagonal entries are $`-C_{ab}`$. In particular

```math
 \mathcal E(p_{\cdot}(a))=D_a,\qquad
 \mathcal D=\sum_{\{a,b\}} C_{ab}|a-b|^2 .
```

Choose a family of probability vectors $`K_a`$ on a finite set $`S`$, with strictly positive entries, and a decoder $`z:S\to A`$. Let $`q_i=\sum_a p_i(a) K_a`$. Use natural logarithms, entropy $`H`$ and relative entropy $`D`$. Put

```math
 I_i=H(q_i)-\sum_a p_i(a)H(K_a),\qquad
 R_a^2=\sum_s K_a(s)|z(s)-a|^2 .
```

Take $`V_a`$ and $`\tau`$ so that for every real 1-Lipschitz $`h`$ on $`A`$,

```math
 \mathop{\mathrm{Var}}_{K_a}(h\circ z)\le V_a,\qquad
 |\mathbb E_{K_a}h(z)-\mathbb E_{K_b}h(z)|\le\tau |a-b| .
```

**Proposition.** Any 1-Lipschitz $`f:A\to Y`$ into a Banach space has an extension $`F`$ to the graph vertices with

```math
 \mathcal E(F)\le C\left[
 \tau^2\left(\mathcal D+\sum_i I_i e_i\right)
 +\sum_a V_a\sum_{b\ne a} C_{ab}D(K_b\Vert K_a)
 +\sum_a D_a R_a^2\right]. \qquad (1)
```

The constant $`C`$ is universal. The last two terms involve only the terminal network. The direction of the divergence in the second term matters when the variances differ.

## 2. A weighted information identity

For $`i`$ put $`\Gamma_i=\sum_j c_{ij}D(q_j\Vert q_i)`$. At unmarked vertices $`\Gamma_i=(\mathcal L I)_i`$ by expansion of the entropy and harmonicity of $`q`$. At marked vertices,

```math
 \Gamma_a=(\mathcal L I)_a+\sum_{b\ne a} C_{ab}D(K_b\Vert K_a).
 \qquad (2)
```

Indeed, for each neighbor $`j`$ the conditional entropy identity reads

```math
 D(q_j\Vert K_a)=\sum_b p_j(b)D(K_b\Vert K_a)-I_j .
```

Now $`I_a=0`$ and summing gives (2). For $`u_i=\sum_a p_i(a)|a-x_i|^2`$ and $`v_i=\sum_a p_i(a)V_a`$, one has

```math
 \sum_i u_i\Gamma_i=\sum_i I_i e_i,\qquad
 \sum_i v_i\Gamma_i=
 \sum_a V_a\sum_{b\ne a}C_{ab}D(K_b\Vert K_a). \qquad (3)
```

To see the first equation, $`u`$ is the harmonic extension of the squared lengths minus $`|x_i|^2`$. Thus $`u_a=0`$ on terminals and $`(\mathcal L u)_i=e_i`$ elsewhere. Apply symmetry of $`\mathcal L`$. For the second equation use harmonicity of $`v`$ in the same way.

## 3. Harmonic averaging followed by correction

First put $`G_i=\sum_s q_i(s) f(z(s))`$. For an edge, take a real norm-one functional on $`Y`$ attaining the norm of $`G_i-G_j`$, using a trivial bound if the difference vanishes. Its composition with $`f`$ is a scalar 1-Lipschitz function $`h`$. The function $`a\mapsto\mathbb E_{K_a} h(z)`$ has a scalar $`\tau`$-Lipschitz extension to all of Euclidean space. Let $`b`$ be the value of this extension at the midpoint of $`x_i,x_j`$. The two conditional second moments give

```math
 \sum_s(q_i(s)+q_j(s))|h(z(s))-b|^2
 \le v_i+v_j+\tau^2\left(u_i+u_j+|x_i-x_j|^2/2\right).
```

Multiply by $`T_{ij}=\sum_s (q_i(s)-q_j(s))^2/(q_i(s)+q_j(s))`$ and apply Cauchy–Schwarz. This bounds $`\|G_i-G_j\|^2`$. One has $`T_{ij}\le2`$ and $`T_{ij}\le2D(q_j\Vert q_i)`$ in either direction, since the squared difference of two square roots multiplied by two bounds each fraction and the sum of squared root differences is at most relative entropy. For the latter inequality apply $`-\log t\ge1-t`$ to the square root of the density ratio. Use the bound two on the position term, and orient the entropy bound toward each of the two variance terms. Summing over edges and applying (3) gives

```math
 \mathcal E(G)\le\tau^2\mathcal D+2\tau^2\sum_i I_i e_i+
 2\sum_a V_a\sum_{b\ne a} C_{ab}D(K_b\Vert K_a).
```

Finally use the extension

```math
 F_i=G_i+\sum_a (2p_i(a)-1)_+\big(f(a)-G_a\big).
```

It takes the required terminal values. At most one coefficient is positive at each vertex. Each edge difference of the correction thus contains at most two nonzero summands, with coefficient differences bounded by $`2|p_i(a)-p_j(a)|`$ and data differences bounded by $`R_a`$. Its energy is at most $`8\sum_a D_a R_a^2`$. This proves (1).

## 4. Two checks

For the unmodified harmonic rule, $`S=A`$, $`K_a=\delta_a`$ and $`z`$ equal to the identity, one can omit strict positivity. Namely $`v`$ vanishes identically, $`u`$ vanishes on the terminals and only finite interior entropies are used. At an unmarked vertex every neighbor's support is contained in its support. Thus the edge estimate for the term with $`u_i`$ uses a finite divergence when that term is nonzero, and

```math
 \mathcal E(G)\le\mathcal D+2\sum_i H(p_i)e_i
 \le (1+4\log |A|)\mathcal D .
```

For a singleton $`S`$ with the decoder choosing a single fixed anchor, $`\tau=0`$ and only the last term in (1) survives. Choosing instead a fixed anchor at random with probabilities proportional to $`D_a`$ and averaging this bound yields an estimate of order $`\mathcal D/\lambda`$, where $`\lambda`$ is the first positive eigenvalue of the normalized effective Laplacian. Indeed the weighted pair variance about the weighted mean of the Euclidean positions is bounded by $`\mathcal D/\lambda`$ by the spectral theorem, and the independent pair average is twice that variance. Here one assumes at least two anchors. In particular a gap of order at least $`1/\sqrt d`$ suffices for the desired fourth-root bound on this instance.

The difficult regime includes instances where substantial Euclidean energy is at high-entropy vertices and the effective spectral gap is small. A family of kernels with both small terminal perturbation and controlled information on that part of the network would improve the comparison.

## Verification

An independent OpenAI Codex session checked the written argument at SHA256 0c9021eff8ac8fc301c754e10aeffd264902a2f745e3b3588827a04d3fb3cfd3 on 27 December 2026, including the order of the relative entropies, the two weighted summations and the correction cost. I specified the identity decoder and the singleton observation space in the two checks. This is a sufficient criterion for a finite graph instance. No formal verification or novelty claim is made.
