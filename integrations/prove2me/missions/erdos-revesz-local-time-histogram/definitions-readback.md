# Local times of a simple symmetric walk on the integers

Write $`\mathbb N=\{0,1,2,\ldots\}`$. On
$`\Omega=\{\mathrm{false},\mathrm{true}\}^{\mathbb N}`$ take the product
$\sigma$-algebra of the discrete two-point spaces and the probability measure
```math
\mathbb P=\bigotimes_{i\in\mathbb N}
\left(\tfrac12\delta_{\mathrm{false}}+\tfrac12\delta_{\mathrm{true}}\right).
```
Thus the coordinates $\omega_i$ are independent fair bits.

For $\omega\in\Omega$ and $n\in\mathbb N$, the position at time $n$ is the integer
```math
S_n(\omega)=\sum_{i=0}^{n-1} X_i(\omega),\qquad
X_i(\omega)=
\begin{cases}
 1 & \text{if }\omega_i=\mathrm{true},
\\ -1 & \text{if }\omega_i=\mathrm{false}.
\end{cases}
```
The empty sum gives $S_0=0$. The step $X_i$ takes the walk from time $i$ to time $i+1$.

For $x\in\mathbb Z$, its local time through time $n$ is
```math
L_n(\omega,x)=\#\{k\in\mathbb N:1\le k\le n,\ S_k(\omega)=x\}.
```
The initial position at time zero contributes no visit. A later return to zero counts.

Let $`V_n(\omega)=\{S_k(\omega):1\le k\le n\}`$ be the set of distinct sites visited during these times. The maximum multiplicity is
```math
M_n(\omega)=\max_{\substack{r\in\mathbb N\\1\le r\le n}}
\#\{x\in V_n(\omega):L_n(\omega,x)=r\}.
```
Each count is the number of distinct sites with exactly $r$ visits. Only positive visit counts enter the maximum. Both $L_n(\omega,x)$ and $M_n(\omega)$ are natural numbers. At $n=0$ the set of sites is empty, all local times are zero, and the empty maximum is defined to be zero.

The scaled maximum is the real number
```math
A_n(\omega)=\frac{M_n(\omega)\,\log(\log n)}{\log n},
```
where $n$ and $M_n(\omega)$ are viewed as real numbers and $\log$ is the natural logarithm. The intended range is $n\ge3$. The formula is defined for all $n\in\mathbb N$ by taking $\log 0=0$ and division by zero to give zero. Thus $`A_0=A_1=0`$, and $A_2$ uses the displayed formula with $\log(\log 2)<0$.
