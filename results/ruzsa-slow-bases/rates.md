# A range of two-sided bounds

**Theorem.** For every fixed $`0\lt\alpha\lt 1/2`$ there is a set $`A`$ of positive integers with

```math
 r_A(n)\asymp_\alpha\frac{\log n}{(\log\log n)^\alpha}
```

for every sufficiently large integer $`n`$. The set may depend on $`\alpha`$.

We give the changes to the [proof with exponent 1/100](proof.md). The point of keeping numerical parameters in that proof is that a single instance suffices to answer the qualitative question. Here we check which inequalities limit the range of that argument.

## 1. Parameters

Let $`\eta=(1/2-\alpha)/16`$, so $`0\lt\eta\lt1/32`$. Set

```math
 d=(\log j)^{1-\eta},\quad z=j/d,\quad
 T=\exp(d^{1+\eta/2}),\quad
 g=j/d^\gamma,\qquad
 \gamma=\frac{\alpha}{1-\eta}\lt 1/2-15\eta .
```

In every estimate write $`D=\exp(O_\alpha(d\log d))`$ as before. We have $`D^C=o(T)`$ for each fixed $`C`$, and every fixed power of $`T`$ is $`j^{o(1)}`$. Keep $`R\asymp j`$, $`\log p\asymp z`$, $`J_p\asymp d^4`$ and $`s_p\asymp d^{10}`$. All constants and thresholds may depend on $`\alpha`$.

Use the following exponents of $`d`$ in the indicated quantities throughout the proof. The common factors $`z`$ where present are unchanged.

| Quantity | Original exponent | Replacement |
| --- | --- | --- |
| Dimension cutoff and loss in the interval estimate | 0.49 | $`1/2-\eta`$ |
| Interval saving $`b/z`$ | 0.53 | $`1/2+2\eta`$ |
| Auxiliary size $`(\log\sigma)/z`$ and correction bounds | 0.60 | $`1/2+3\eta`$ |
| Gap at which to start the interval estimate, divided by $`z`$ | 0.65 | $`1/2+4\eta`$ |
| High part $`h/z`$ | 0.70 | $`1/2+5\eta`$ |
| Number of marked pairs | 0.80 | $`1/2+6\eta`$ |
| Upper bound for $`2^r`$ | 0.01 | $`\eta`$ |

Here and below the probability exponents $`-0.49h`$ and $`-0.2h`$ in the last step of [the proof](proof.md) remain unchanged. The first row refers only to exponents of $`d`$.

## 2. Structural and arithmetic estimates

In the [schedule](schedule.md) take $`M=2^{\lceil256/\eta\rceil}`$. Then $`r\le100\log_M d+O_M(1)`$ gives $`2^r\le d^\eta`$ eventually. Use $`T^3`$ in every spacing and plateau requirement in place of $`\exp(3d^2)`$. Polynomially many such slots take $`o(z)`$ stages. The auxiliary gaps have size $`o(h)`$, and $`h=o(j)`$. For $`0\le j-k\le 10h`$, the mean value theorem gives

```math
 h-h_k=O_\alpha(h^2/j)=O_\alpha(z d^{10\eta})=o(z d^{1/2+3\eta}).
```

Thus both $`\log H_i`$ are $`h+O_\alpha(z d^{1/2+3\eta})`$ and the same bound on decreases, $`h/100`$, holds. All extra ordinary digit pairs between these stages fit within the marked suffix since $`h/z=o(d^{1/2+6\eta})`$.

The scalar tests of [the field argument](fields.md) still cost $`j^{O(1)}D`$ times degrees at most $`2^{O(d)}`$, negligible compared with $`p`$. The rotation proof there applies with the new $`T`$ and absolute error $`R_{\min}/T`$. Its use of the weighted sum of frequencies is important here. The number of separate frequencies can now be larger than $`j`$. Summing the discrepancy errors over carries, phases and solutions still costs only $`O(RD/T)=o(R)`$.

## 3. The two longer ranges

In the [interval estimate](ranks.md) the saving times the dimension cutoff is at least $`z d^{1+\eta}=j d^\eta`$. This pays for the same $`2^{O(j)}`$ possibilities. The loss $`O_\alpha(z d^{1/2-\eta})`$ in the logarithm of the raw list size is smaller than $`\log\sigma`$ by a factor tending to zero. Testing $`\lceil d^{1/2}\rceil`$ distinct points therefore gives an exponent at most $`-\Omega_\alpha(j d^{3\eta})`$ before summing over targets. The short-interval injectivity estimate is unchanged.

In the [intermediate range](middle.md) the switch occurs at $`t_0=z d^{1/2+4\eta}`$. Below it the extra factor for the expectation is $`j^{O(1)}D`$, with logarithm $`o(T)`$. Above it the logarithmic loss $`O_\alpha(z d^{1/2+3\eta})`$ is $`o(t_0)`$. Since $`T=o(t_0)`$ and $`t_0=o(h)`$, the expectation is still $`2^{-\Omega_\alpha(T)}`$ after summing, and the degree bounds still fit within $`2^{h/4}`$.

## 4. Concentration

The [nearby graphs](near.md) have weights at most $`C_\alpha d^\eta`$. The [description length](lists.md) for each union is now

```math
 O_\alpha(z d^{1/2+6\eta})+T^{O_\alpha(1)}
 =o\left(\frac{j}{d^{1/2-8\eta}}\right).
```

Indeed only the common structural data cost as much as the first term. The remaining cost is bounded by $`O_\alpha((1+T)D(d\log(2R)+T+1))`$. The nearby deviation exponent has magnitude at least a constant times $`g/d^\eta=j/d^{\gamma+\eta}`$, which dominates this description length. For the intermediate graphs $`Tg/D`$ still dominates $`j`$. Finally $`hd/j\to\infty`$ and $`d^2 D=o(g)`$, as required for discarding adjacent selected edges. This proves all the summability assertions in the [last step](proof.md) with the new parameters and gives the claimed result.

This parameter substitution stops short of $`\alpha=1/2`$. A [change of construction](guards.md) reaches every fixed exponent below one.
