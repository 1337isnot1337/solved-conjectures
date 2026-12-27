Let $`\mathbb N=\{0,1,2,\ldots\}`$ and let $s,t,X\colon\mathbb N\to\mathbb N$ be sequences. The set of **finite sums** of $s$ is

```math
\Sigma(s)=\left\{\sum_{i\in I}s_i \;\middle|\; I\subseteq\mathbb N,\ I\text{ finite}\right\}.
```

A number $m\in\mathbb N$ is such a sum if $m\in\Sigma(s)$. Each index can be used at most once. Equal terms at different indices may both be used. The empty sum is $0$.

The sequence $s$ is **complete** if there exists $N\in\mathbb N$ such that every $m\in\mathbb N$ with $m\ge N$ belongs to $\Sigma(s)$.

The sequence $s$ is **subcomplete** if there exist $a,d\in\mathbb N$ with $d>0$ such that $a+kd\in\Sigma(s)$ for every $k\in\mathbb N$.

The sequence $t$ is an **upward perturbation** of $s$ with bound $X$ if $`s_n\le t_n\le s_n+X_n`$ for every $n\in\mathbb N$.

Let $\varphi=(1+\sqrt{5})/2$. The bound $X$ admits an **obstruction to subcompleteness** if there exists a sequence $s\colon\mathbb N\to\mathbb N$ with $s_n>0$ for every $n$ and

```math
\lim_{n\to\infty}\frac{s_{n+1}}{s_n}=\varphi
```

such that every upward perturbation of $s$ with bound $X$ fails to be subcomplete.
