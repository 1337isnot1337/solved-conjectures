# Inverting the prime sum

We derive the [expansion in the theorem](README.md#stronger-estimates). Fix $`k\ge2`$ and write $`w=1/k`$, $`\alpha=1+w`$, $`\rho=\rho_k`$. For $`s`$ large put $`L=\log s`$. Then

```math
H(s)=\rho\sum_{i=1}^s p_i^w
=\frac{\rho}{\alpha}s^\alpha L^w
\left(1+\frac{w(\log L-1-1/\alpha)}{L}
+O_k\left(\frac{(\log L)^2}{L^2}\right)\right).
```

Indeed [Cipolla's expansion, as given in Axler (1.2)](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.pdf#page=1), gives

```math
p_i=i\left(\log i+\log\log i-1+
O\left(\frac{\log\log i}{\log i}\right)\right).
```

Raise this to the power $`w`$ by Taylor expansion. The first term $`i^w(\log i)^w`$ contributes

```math
\frac{s^\alpha L^w}{\alpha}
\left(1-\frac{w}{\alpha L}+O_k(L^{-2})\right)
```

by integral comparison and two integrations by parts. The next term $`wi^w(\log i)^{w-1}(\log\log i-1)`$ contributes $`ws^\alpha L^{w-1}(\log L-1)/\alpha`$ with error $`O_k(s^\alpha L^{w-2}\log L)`$ by one integration by parts. The summed Taylor error is $`O_k(s^\alpha L^{w-2}(\log L)^2)`$, by bounding separately the terms below and above $`\sqrt s`$. This proves the formula.

Put $`T=\log h`$ and $`A=\alpha\rho^{-1/\alpha}`$. For

```math
s=A h^{1/\alpha}T^{-w/\alpha}
\left(1+\frac{u}{T}\right),\qquad u=O_k(\log T),
```

use its integer part in $`H`$. Rounding contributes a relative $`O_k(1/s)`$. Substituting $`L=T/\alpha-(w/\alpha)\log T+\log A+O_k((\log T)/T)`$ gives

```math
\frac{H(\lfloor s\rfloor)}{h}
=1+\frac{\alpha u+w(\log T-\log\rho-\alpha-1)}{T}
+O_k\left(\frac{(\log T)^2}{T^2}\right).
```

Choosing $`u=(\log\rho+\alpha+1-\log T)/(k+1)`$ cancels the correction. Changing $`s`$ by a sufficiently large constant times $`s(\log T)^2/T^2`$ on either side brackets the inverse $`V_k(h)`$, since increments there are comparable to $`h/s`$. The [power-saving error](proof.md) in the count is smaller than this uncertainty. This proves the expansion.

Finally, $`\underline R(k)=\rho/k`$ by the [cyclic estimate](diameter.md), so

```math
A=\frac{k+1}{k^2}\,k^{1/(k+1)}
\underline R(k)^{-k/(k+1)}.
```

This is the constant in [Hegarty (1.6) and (1.9)](https://arxiv.org/pdf/0807.0463v1#page=2).
