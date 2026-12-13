# Caccetta–Häggkvist: December 11, 2026 primary-source audit

Status: **open; partial threshold improvement only.** This note records an arithmetic and scope audit of a recent exact-rational flag-algebra preprint. It does not claim a resolution, independent reproduction of the certificate files, or priority for any intermediate observation.

## Candidate and current status

The named conjecture is the 1978 Caccetta–Häggkvist conjecture:

> Every finite oriented graph $D$ on $n$ vertices with minimum outdegree $\delta^+(D)\ge n/\ell$ contains a directed cycle of length at most $\ell$.

The triangle case is the $\ell=3$ assertion $\delta^+(D)\ge n/3\Rightarrow C_3\subseteq D$. Grzesik–Jaworska–Kuc (arXiv:2611.22909, November 17, 2026) still labels the conjecture one of the best known open problems and studies a different exact-cycle problem; its theorems do not prove the short-cycle conjecture.

A December 1, 2026 preprint by Chucheng Xiang (hexagon:2612.00396v1) gives two exact-rational order-6 flag-algebra certificates for triangle-free oriented graphs:

* under the published Chen–Karson–Liu–Shen feedback-arc-set premise, $\delta^+(D)\ge (677/2000)n=0.3385n$ forces a directed triangle;
* under only the Chudnovsky–Seymour–Sullivan premise, $\delta^+(D)\ge (3387/10000)n=0.3387n$ forces a directed triangle.

The paper reports exact integer Cholesky and AM–GM certificates, but this checkpoint treats those as the authors' claimed proof package, not as independently rerun here.

## Exact finite-order consequence

At order $n$, the conjecture assumes minimum outdegree at least $\lceil n/3\rceil$. To apply a density threshold $c$, one needs $\lceil n/3\rceil\ge cn$. For $c=677/2000$ this gives the following cases.

* For $n=3k$ with $k>0$, the inequality fails because $2000k<2031k$. The density threshold alone does not cover these orders.
* For $n=3k+1$, the inequality $2000(k+1)\ge677(3k+1)$ reduces to $31k\le1323$, so $k\le42$ and $n\le127$.
* For $n=3k+2$, the inequality $2000(k+1)\ge677(3k+2)$ reduces to $31k\le646$, so $k\le20$ and $n\le62$.

The same calculation with $c=3387/10000$ gives upper limits of $124$ and $62$ for the two nonzero residue classes, respectively. It also leaves multiples of three uncovered.

## Comparison with the earlier threshold

The Hladký–Kráľ–Norin threshold $0.3465$ gives upper limits of $49$ and $23$ in those same two classes. The reported $0.3385$ certificate raises these limits to $127$ and $62$, respectively.

## Remaining gap

The asymptotic obstruction remains the $1/3$ endpoint. The circulants $C_{3r+1}(1,\ldots,r)$ are triangle-free with minimum outdegree $r=(n-1)/3$, so no constant above $1/3$ can prove the conjecture. A genuine resolution still requires the exact $1/3$ threshold (with the floor/rounding quantifiers) for all finite oriented graphs, or a counterexample.

References:
* Caccetta–Häggkvist (1978), *On minimal digraphs with given girth*.
* Hladký–Kráľ–Norin (2017), *Counting flags in triangle-free digraphs*, Combinatorica.
* Xiang (2026), [Improved Out-Degree Density Thresholds...](https://hexagonmath.org/pdf/2612.00396v1).
* Grzesik–Jaworska–Kuc (2026), [Minimum outdegree forcing directed cycles](https://arxiv.org/abs/2611.22909).
