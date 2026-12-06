# Two-sided resultant concentration for exact-degree cyclotomic products

Choose uniformly a monic product $`C=\prod_q\Phi_q^{m_q}`$ of degree exactly $`D`$, counting each polynomial once. Let $`P`$ be the minimal polynomial of a nonzero nontorsion algebraic integer of degree $`d`$, with $`H=\log M(P)`$ and $`R_q=|\mathop{\rm Res}(P,\Phi_q)|`$. One may retain all orders, or only $`q>2`$ when $`D`$ is even. The statements hold for every distribution of the conjugates of $`P`$.

For any prescribed real weights $`0\le w_q\le\log R_q`$ put $`W(C)=\sum_q m_q w_q`$. Taking $`w_q=\log R_q`$ gives the logarithm of the absolute resultant with $`C`$. Taking the logarithms after deleting specified prime factors permits a different deletion at each order. Set $`L=\log(3dD)`$ and $`A=\sqrt{d(L+H)L}`$. The following finite sum predicts the value of $`W(C)`$ up to a small fraction of $`DH`$:

```math
 b_D=\sum_{\varphi(q)\le D}
       \frac{\min(w_q,H\varphi(q))}{e^{t\varphi(q)}-1}.
```

Here and below summation runs over the retained orders. The parameter $`t`$ depends only on $`D`$ and the choice of orders. It is the positive solution of $`\sum_{q\ne q_0}\varphi(q)/(e^{t\varphi(q)}-1)=D`$, where $`q_0=1`$ for all orders and $`q_0=3`$ for the even-degree model without orders one and two. For $`0<\epsilon\le1`$ and all sufficiently large $`D`$, absolute constants give

```math
 \mathbb P_D\{|W(C)-b_D|\ge\epsilon DH\}
 \le e^{O(\log(3D))}
   \left(e^{-c\epsilon^2\sqrt D}
          +e^{-c\epsilon\sqrt D\,H/A}\right).                           \tag{1}
```

The upper tail above $`(1+\epsilon)DH`$ satisfies the second exponential bound alone with the same polynomial prefactor. In particular, at $`D=d^2`$ both tails in (1) tend to zero for each fixed tolerance as $`d\to\infty`$, uniformly in $`P`$, its height and the permitted weights. More generally the conclusion holds when $`\sqrt D\,H/(A\log(3D))\to\infty`$. For the raw norm, if also $`c(P)=o(\sqrt D)`$, where $`c(P)`$ counts exact unit-circle conjugates, and $`\sqrt D/ D_d\to\infty`$ with $`D_d=\sqrt d\,\log^4(3d)/(\log\log(3d))^3`$, then $`W(C)/(DH)\to1`$ in probability. The prediction for arbitrary deleted prime factors remains the explicit sum $`b_D`$. [Global exceptional-order count and its unit-circle correction](only-unit-circle-conjugates-contribute-a-linear-exceptional-order-count.md).

## Conditioning independent multiplicities on exact degree

Write $`v_q=\varphi(q)`$. Let $`M_q`$ be independent geometric random variables with $`\mathbb P(M_q=m)=(1-e^{-tv_q})e^{-tmv_q}`$ for $`m\ge0`$. Bateman's totient count $`\#\{q:v_q\le x\}\sim Bx`$, where $`B=\zeta(2)\zeta(3)/\zeta(6)`$, implies $`\sum_q e^{-tv_q}<\infty`$. The total degree $`S=\sum_q v_qM_q`$ is finite almost surely. Conditional on $`S=D`$ each multiplicity vector has identical probability by unique factorization and the common factor $`e^{-tD}`$ in its likelihood. [Bateman's totient count](https://doi.org/10.4064/aa-21-1-329-345).

Let $`S'=S-v_{q_0}M_{q_0}`$. Its mean is strictly decreasing and continuous from infinity to zero as $`t`$ increases. At the specified choice of $`t`$ one has $`t\sim\sqrt{B\zeta(2)/D}`$. Indeed $`t^2\mathbb E S'\to B\int_0^\infty u/(e^u-1)\,du=B\zeta(2)`$ by partial summation; omitting finitely many orders has no effect. Similarly the variance is comparable to $`t^{-3}`$ and the sum of the centered absolute third moments of the summands is $`O(t^{-4})`$. To see these last bounds, each geometric variable with ratio $`p=e^{-tv_q}`$ has variance $`p/(1-p)^2`$ and third absolute centered moment at most $`C p/(1-p)^3`$. Multiply by $`v_q^2`$ or $`v_q^3`$ and sum with the totient count. The interval $`1\le tv_q\le2`$ supplies the variance lower bound.

The Berry–Esseen bound for $`S'`$ is therefore $`O(\sqrt t)`$ in Kolmogorov distance after standardization. Truncation gives the same conclusion for the infinite sum, whose tail tends to zero in mean square. For a sufficiently large fixed $`J`$, the interval $`[D-J/t,D]`$ has Gaussian probability at least a sufficiently large constant times $`\sqrt t`$. Hence $`S'`$ lands there with probability $`\gg\sqrt t`$. Each attainable deficit in this interval is a nonnegative multiple of $`v_{q_0}`$. The reserved variable fills it independently with probability at least $`(1-e^{-tv_{q_0}})e^{-J}\gg t`$. In both models this yields

```math
                     \mathbb P(S=D)\gg t^{3/2}\asymp D^{-3/4}.          \tag{2}
```

This polynomial cost permits tail estimates at a scale smaller than $`\sqrt D`$ in the exponent. [Berry–Esseen for independent summands, Theorem 0.1](https://www.math.uci.edu/~rvershyn/papers/berry-esseen.pdf#page=1).

## Arithmetic weights under the degree constraint

In the following sums use only $`v_q\le D`$, as every other multiplicity vanishes when $`S=D`$. Write $`w_q=b_q+e_q`$ with $`b_q=\min(w_q,Hv_q)`$ and $`e_q\ge0`$. Under the independent law the mean of $`Y=\sum_q b_q M_q`$ is $`b_D`$. For $`|s|\le t/(2H)`$ the second derivative of its logarithmic moment generating function is at most

```math
    H^2\sum_q\frac{v_q^2 e^{-tv_q/2}}{(1-e^{-tv_q/2})^2}
       \ll H^2t^{-3}.
```

This follows by tilting each geometric ratio to $`\exp(-tv_q+s b_q)`$. Taylor's theorem and exponential Markov with $`s=\pm c_1\epsilon t/H`$ give an upper bound $`2e^{-c_2\epsilon^2\sqrt D}`$ for the probability that $`|Y-b_D|\ge\epsilon DH/2`$.

For $`1\le X\le D`$ the positive-deviation subset bound gives $`\sum_{v_q\le X}e_q\ll AX`$. Indeed $`e_q\le(\log R_q-Hv_q)_+`$, and the orders of positive deviation in the cutoff have total degree $`O(X^2)`$ by Bateman. The square-root error of the one-sided estimate is at most a constant times $`AX`$, including its dependence on $`H`$. In particular $`e_q\le C_0 A v_q`$. [Uniform bound over subsets of cyclotomic orders](the-median-cyclotomic-resultant-at-the-degree-of-the-input.md#a-global-count-of-exceptional-cyclotomic-norms).

Put $`Z=\sum_qe_q M_q`$ and $`s=t/(2C_0A)`$. Integrating the derivative of its logarithmic moment generating function yields

```math
 \log\mathbb E e^{sZ}
    \le s\sum_{v_q\le D}\frac{e_q}{e^{tv_q/2}-1}
    \ll s A t^{-1}\log(3D)\ll\log(3D).
```

For $`v_q\le1/t`$ the middle sum without $`s`$ is bounded by summing $`e_q/(tv_q)`$ on dyadic intervals. Above $`1/t`$ its geometric decay gives $`O(A/t)`$ by the same partial-sum bound. Thus $`Z\ge\epsilon DH/2`$ has probability at most $`\exp(O(\log(3D))-c\epsilon\sqrt D\,H/A)`$. Combining this with the two tails for $`Y`$ and dividing by (2) proves (1). For the upper tail above $`(1+\epsilon)DH`$ one only needs $`Z`$, since on the event $`S=D`$ one has $`Y\le DH`$ deterministically.

At $`D=d^2`$ the exponent $`\sqrt D\,H/A`$ dominates $`\log(3D)`$ uniformly by Dobrowolski's lower bound and monotonicity of $`H/\sqrt{L+H}`$. For the final raw-norm assertion fix $`\delta>0`$. Under its hypotheses the global low set $`\{\log R_q<(1-\delta)Hv_q\}`$ has $`o(\sqrt D)`$ orders. Each removes at most $`H/t`$ from the prediction relative to its full weight. The full mean degree up to $`D`$ is $`D+O(1/t)+o(1)`$ since only the reserved degree was omitted in defining $`t`$ and the tail with $`v_q>D`$ is exponentially small by Bateman. It follows that $`b_D/(DH)\ge1-\delta-o(1)`$ and $`b_D/(DH)\le1+o(1)`$. Let $`\delta`$ decrease to zero and apply (1). [Dobrowolski's height estimate](https://doi.org/10.4064/aa-34-4-391-401).
