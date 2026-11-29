# lpf agent notes (least prime factor problems: #462, #385/#430, #463, #413)

Session 31900ac9, 2026-11-28. Working notes; overwritten/extended as I go.

## Status evidence

### #462
- Page (cached): screen/pages/462.html. Statement: first sum over n not prime; SECOND sum (the question) has NO
  "n composite" restriction as written. Formal-conjectures erdos_462: sum over all n in Icc x floor(x + C sqrt(x) log^2 x)
  of minFac(n)/n (primes INCLUDED), category research open.
- Forum thread https://www.erdosproblems.com/forum/thread/462 (2 comments):
  - TerenceTao 28 Sep 2025: ambiguous whether primes excluded. If included: weaker Legendre. If excluded: semiprimes pq,
    p,q = x^{1/2} log^{O(1)} x in intervals of length O(x^{1/2} log^2 x).
  - Alfaiz 18 Sep 2026: "A thorough discussion ... X. Zhang [Zh26]" -> arXiv:2608.24930.
- Zhang, "On the sum of least prime factors in short intervals", arXiv:2608.24930 (v1 22 Aug 2026, v2 21 Oct 2026):
  composite-only reading. c = 8; window mean 4C; second moment O_C(1) (almost-all result); uniform result ONLY under
  "Hypothesis 1.5" (bounded fluctuations: c1 h/log y <= pi(y+h)-pi(y) <= c2 h/log y for all h >= C0 log^2 y), which is
  a Cramer-type hypothesis far stronger than RH. Paper never mentions RH/Selberg. Says unconditional uniform statement open.
  Refs [16] Zeraoulia ResearchGate 2025 (composite-only frameworks), [17] Chojecki agentic-erdos GitHub (numerics).

### #385 / #430
- Tao blog 2024-08-19 "Erdos problem #385, the parity problem, and Siegel zeroes":
  https://terrytao.wordpress.com/2024/08/19/erdos-problem-385-the-parity-problem-and-siegel-zeroes/
  Key points: bad n <=> residue classes 0 mod p (p<=h) cover composites of [n-h,n] for all h. Need semiprimes with
  factors in [x^{1/u}, x^{1-1/u}] (2<u<3) with gaps o(x^{1/u}). Even on RH the best semiprime gap bound ~ sqrt(x) log x,
  cannot reach x^{1/u}. "Remote possibility" near u=2 with strong GUE-type input; skeptical. Siegel zeros are an enemy;
  GRH alone not expected to suffice ("not clear Siegel zeroes are the only enemy").
  Comments: CKS: bad n = p+1 (p prime); largest bad 267680 (with 267672). CKS: F(p^2+1)-n >= p-2 so limsup F(n)-n = inf.
  Will Sawin: function-field GRH analysis: error (n-m-1)^2 q^{n/2} per character vs main q^n; GRH alone insufficient,
  GUE-amplitude alone insufficient; maybe ratios conjecture. Tao agrees.
  Tao (comment): zero-density version (almost all n good) within reach via Huxley/Guth-Maynard.
- Forum 385 (2 comments): computations to 1.0011e12: no bad n beyond 267680; min F(n)-n per shard grows (~0.9 sqrt n).

## Mathematics
(see below)
