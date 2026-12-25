# Erdős Problem #50 — Working Notes & Barrier Summary

- **Problem URL**: https://www.erdosproblems.com/50
- **Status**: Released due to sibling megaswarm collision (`7322c762` in `ACTIVE_SIBLING_EXCLUSIONS.txt`) and technical barrier below.
- **Exact Statement**: Schoenberg proved that for every $c \in [0,1]$ the density of $`\{n \in \mathbb{N} : \phi(n) < cn\}`$ exists. Let this density be denoted by $f(c)$. Is it true that there are no $x$ such that $f'(x)$ exists and is positive?

## Findings (Additive Reformulation $Y = -\log(\phi(n)/n) = \sum_p X_p w_p$)

With $w_p = \log(p/(p-1))$ and independent $X_p \sim \mathrm{Bernoulli}(1/p)$, $g(t) = \mathbb{P}(Y \le t) = 1 - f(e^{-t})$ satisfies $f'(e^{-t}) = e^t g'(t)$.

1. **Truncation Lemma**: Assuming $g'(t) = L \in (0,\infty)$, for any cutoff $Q = Q(h)$ with $Q \log Q \gg 1/h$ (so $`\mathbb{E}[Y_{>Q}] \sim (Q \log Q)^{-1} = o(h)`$), the tail event $`\{Y_{>Q} > \varepsilon h\}`$ contributes $o(h)$ to $\mathbb{P}(Y \in (t+ah, t+bh])$ (using differentiability of $g$ near $t$ on $w \in [\varepsilon h, \eta/2]$ and exponential tilting $\lambda = Q \log\log Q$ on $w > \eta/2$). Hence $\mathbb{P}(Y_{\le Q} \in (t+ah, t+bh]) = (L(b-a)+o(1))h$.
2. **No-Big-Atom Condition**: Consequently, $\max_{y \in [t-h, t+h]} \mathbb{P}(Y_{\le 1/h} = y) = o(h)$, so every squarefree $m$ with $y_m = -\log(\phi(m)/m) \to t$ satisfies $(\phi(m) \log\max(P^+(m), |t-y_m|^{-1}))^{-1} = o(|t-y_m|)$.
3. **Single-Prime Peeling**: Partitioning $`\{Y_{\le Q} \in (t, t+h]\}`$ by the largest prime $`p^* \le Q`$ with $`X_{p^*}=1`$ and applying Huxley's short-interval PNT on $p \in (Q^\theta, Q]$ ($\theta > 12/17$) shows $`\mathbb{P}(Y_{\le Q} \in (t,t+h], p^* \in (Q^\theta, Q]) = (1-\theta+o(1)) L h`$. Subtracting and dividing by $\prod_{Q^\theta < q \le Q}(1-1/q) \sim \theta$ yields $\mathbb{P}(Y_{\le P} \in (t+aP^{-\gamma}, t+bP^{-\gamma}]) = (L(b-a)+o(1)) P^{-\gamma}$ for every $\gamma < 17/12$.
4. **Barriers**:
   - Single-prime peeling hits a hard wall at $\gamma = 2$ ($h = P^{-2}$), since prime intervals $[1/(u+h), 1/u]$ have length $h P^2 < 1$ below that threshold (matching the $\gamma < 200/113$ frontier of Italiano, Dec 22, 2026).
   - Even proving $\mathbb{P}(Y_{\le P} \in (t, t+P^{-\gamma}]) \sim L P^{-\gamma}$ for every fixed $\gamma > 0$ does not contradict $L > 0$ via smooth-number counting alone, since $\mathbb{P}(M_{\le P} > P^\gamma) \approx \rho(\gamma) > 0$ is constant rather than $o(P^{-\gamma})$; one needs $\gamma \asymp \log P / \log\log P$ or a genuinely new multi-prime/Diophantine invariant.
   - Constructive disproof attempts riding single-prime shadows of atoms $y_m$ fail by a factor of $\log(1/u)$ on the left secant slope (since $\psi(u) = 1/\log(1/u)$ has $\psi(u)/(u\psi'(u)) = \log(1/u) \to \infty$).
