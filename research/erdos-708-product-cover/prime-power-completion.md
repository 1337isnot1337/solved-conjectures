# Completing a harmonic divisor by one prime power

Fix $M\ge3$. Let $Y_p$ for primes $p\le M$ be independent with $\Pr(Y_p\ge j)=p^{-j}$. Put $Y=\prod_{p\le M}p^{Y_p}$ and $L=\log M$. There is a random divisor $J$ of $Y$ and a random $Q$, either one or a prime power, with $N=JQ\le M$, such that for every integer $2\le a\le M$,

```math
M\Pr(N=a)\ge 1-C(1+W(a))/L,
\qquad W(a)=\sum_{p^j\mid a,\ j\ge1}\frac1j.
```

The constant is absolute. The pointwise estimate is needed when inputs form an arbitrary prescribed sparse subset of $[1,M]$.

## Proof

Write $H_M=\sum_{d\le M}1/d$. Arratia constructs a divisor $J\le M$ of $Y$ whose mass at every $d\le M$ is $(1+O(1/L))/(dH_M)$. We use his uniform relative estimate (55) in Lemma 3. His subsequent completion chooses a prime or one uniformly. Here the extra coordinate can be a power of a prime. [Arratia, On the amount of dependence in the prime factorization of a uniform random integer, §3.5–3.7](https://arxiv.org/abs/1305.0941)

Conditional on $J=d$, set $z=M/d$. Give $Q=1$ weight one and each prime power $Q=p^j\le z$ weight $1/j$, then normalize by their weight sum $K(z)$. The prime number theorem with its classical remainder gives

```math
K(z)=\frac{z}{\log z}+O\left(\frac{z}{(\log z)^2}\right)\qquad(z\ge3).
```

Indeed the powers with exponent at least two contribute $O(\sqrt z\log z)$. Consequently $z/K(z)\ge\log z-C_0$ for all real $z\ge1$. Summing the contributions with $J=a/p^j$ and keeping the nonnegative contribution with $Q=1$ optional gives a lower bound for $M\Pr(N=a)$ of

```math
\frac{1-O(1/L)}{H_M}
\left(\log a+W(a)\log(M/a)-C_0W(a)\right).
```

Here $\sum_{p^j\mid a}(\log(p^j))/j=\log a$, including all exponents $1\le j\le v_p(a)$. As $W(a)\ge1$ and $H_M=L+O(1)$, this proves the estimate.

For a given input set $A$, write $f(a)=\Pr(N=a)$. Mark a sample of value $a\in A$ with probability $\min(1,1/(Mf(a)))$ and give other samples no mark. The resulting mass per input is $(1-\delta_a)/M$ with

```math
0\le\delta_a=\max(0,1-Mf(a))\le C(1+W(a))/L.
```

Each marked input differs from its divisor $J$ in at most one prime coordinate, regardless of the exponent of $Q$.
