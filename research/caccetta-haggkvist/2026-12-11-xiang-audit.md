# Caccetta–Häggkvist: December 11, 2026 primary-source audit

Status: **open; partial threshold improvement only.** This note records an arithmetic and scope audit of a recent exact-rational flag-algebra preprint. It does not claim a resolution, independent reproduction of the certificate files, or priority for any intermediate observation.

## Candidate and current status

The named conjecture is the 1978 Caccetta–Häggkvist conjecture:

> Every finite oriented graph (D) on (n) vertices with minimum outdegree (delta^+(D)ge n/ell) contains a directed cycle of length at most (ell).

The triangle case is the (ell=3) assertion (delta^+(D)ge n/3Rightarrow C_3). Grzesik–Jaworska–Kuc (arXiv:2611.22909, November 17, 2026) still labels the conjecture one of the best known open problems and studies a different exact-cycle problem; its theorems do not prove the short-cycle conjecture.

A December 1, 2026 preprint by Chucheng Xiang (hexagon:2612.00396v1) gives two exact-rational order-6 flag-algebra certificates for triangle-free oriented graphs:

* under the published Chen–Karson–Liu–Shen feedback-arc-set premise, (delta^+(D)ge (677/2000)n=0.3385n) forces a directed triangle;
* under only the Chudnovsky–Seymour–Sullivan premise, (delta^+(D)ge (3387/10000)n=0.3387n) forces a directed triangle.

The paper reports exact integer Cholesky and AM–GM certificates, but this checkpoint treats those as the authors' claimed proof package, not as independently rerun here.

## Exact finite-order consequence

For the stronger threshold (c=677/2000), the integer Caccetta–Häggkvist triangle condition (delta^+(D)gelfloor n/3
floor) follows whenever (lfloor n/3
floorge cn).

* If (n=3k), this holds for every (k), since (kge (677/2000)(3k)).
* If (n=3k+1), it is equivalent to
  [
  k+1ge \frac{677}{2000}(3k+1)
  iff 31kle1323,
  ]
  hence (kle42), i.e. (nle127).
* If (n=3k+2), it is equivalent to
  [
  k+1ge \frac{677}{2000}(3k+2)
  iff 31kle646,
  ]
  hence (kle20), i.e. (nle62).

Thus the cited certificate implies the exact triangle conjecture for every (nequiv0pmod3), for (nequiv1pmod3) through (127), and for (nequiv2pmod3) through (62). The corresponding (c=3387/10000) certificate gives (nequiv1pmod3) through (124) and (nequiv2pmod3) through (62), while also covering every (nequiv0pmod3).

## Comparison with the previous published threshold

Hladký–Kráľ–Norin's published (0.3465n) threshold gives the same integer implication only through (nequiv1pmod3), (nle49), and (nequiv2pmod3), (nle23). The reported (0.3385n) certificate therefore extends the checked residue-class ranges to (127) and (62), respectively. This is a finite-order consequence of a stronger density theorem, not a hillclimb claim and not a full CH proof.

## Remaining gap

The asymptotic obstruction remains the (1/3) endpoint. The circulants (C_{3r+1}(1,ldots,r)) are triangle-free with minimum outdegree (r=(n-1)/3), so no constant above (1/3) can prove the conjecture. A genuine resolution still requires the exact (1/3) threshold (with the floor/rounding quantifiers) for all finite oriented graphs, or a counterexample.

References:
* Caccetta–Häggkvist (1978), *On minimal digraphs with given girth*.
* Hladký–Kráľ–Norin (2017), *Counting flags in triangle-free digraphs*, Combinatorica.
* Xiang (2026), [Improved Out-Degree Density Thresholds...](https://hexagonmath.org/pdf/2612.00396v1).
* Grzesik–Jaworska–Kuc (2026), [Minimum outdegree forcing directed cycles](https://arxiv.org/abs/2611.22909).
