# Favourite sites of a simple symmetric walk on the integers

Write $`\mathbb N_0=\{0,1,2,\ldots\}`$. Take the sample space
$`\Omega=\{\mathrm{false},\mathrm{true}\}^{\mathbb N_0}`$ with the product
$\sigma$-algebra of the discrete two-point spaces and the product probability
measure $\mathbb P$ that gives each bit value probability $1/2$ in every
coordinate. Thus for every finite $I\subseteq\mathbb N_0$ and every assignment
of values to the coordinates in $I$, the event that all those values occur
has probability $2^{-|I|}$.

For every $\omega\in\Omega$ and $i,n\in\mathbb N_0$, put
```math
X_i(\omega)=
\begin{cases}
  1 & \text{if }\omega_i=\mathrm{true},
 \\ -1 & \text{if }\omega_i=\mathrm{false},
\end{cases}
\qquad
S_n(\omega)=\sum_{0\le i\lt n}X_i(\omega)\in\mathbb Z.
```
The empty sum gives $S_0=0$. Bit $i$ determines the step from $S_i$ to $S_{i+1}$.

For the same path and every $n\in\mathbb N_0$, define the local time at each
$x\in\mathbb Z$ and the set of sites visited by time $n$ by
```math
L_n(x)=\#\{k\in\mathbb N_0:0\le k\le n,\ S_k=x\},
\qquad
V_n=\{S_k:0\le k\le n\}.
```
Both endpoints count. Each $L_n(x)$ is a nonnegative integer. The finite set
$V_n$ contains $0$, so $M_n=\max_{y\in V_n}L_n(y)$ exists and is at least one.
Every $x\notin V_n$ has $L_n(x)=0$, so taking the maximum over all integers
gives the same value and the same maximizers.

The set of favourites at time $n$ and the number of distinct favourites
through time $n$ are respectively
```math
F_n=\{x\in V_n:L_n(x)=M_n\},
\qquad
D_n=\#\bigcup_{k=0}^{n}F_k.
```
All sites tied for the maximum belong to $F_n$. Each site contributes once
to $D_n$ if it was ever a favourite by time $n$, even if it later lost that
status or regained it. At time zero $L_0(0)=1$, $`F_0=\{0\}`$ and $D_0=1$.
